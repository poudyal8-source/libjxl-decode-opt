/-
# Formalization: `weighted::State::Predict` rounding-clamping commutation

Kernel: `weighted::State::Predict` lines 205-214 in
`refs/libjxl/lib/jxl/modular/encoding/context_predict.h`:

    if (((teN ^ teW) | (teN ^ teNW)) > 0) {
      return (pred + 4) >> 3;
    }
    mx = max(W<<3, max(NE<<3, N<<3));
    mn = min(W<<3, min(NE<<3, N<<3));
    pred = max(mn, min(mx, pred));
    return (pred + 4) >> 3;

Main non-trivial theorem (`clamp_round_commute`):
For ALL integers `pred`, `mn`, `mx` with `mn ≤ mx`,
    `((max (mn * 8) (min (mx * 8) pred)) + 4) / 8 = max mn (min mx ((pred + 4) / 8))`
where `/` is floor division (`Int.ediv`, matching two's-complement arithmetic
right shift `>> 3` in C++20 / ARM64 `asr` / x86 `sar`).

Optimization unlocked:
- `mn = min(raw_W, min(raw_NE, raw_N))` and `mx = max(raw_W, max(raw_NE, raw_N))`
  can be computed in 32-bit directly on unshifted pixels in parallel with
  `WeightedAverage`, off the critical dependency chain of `pred`, and applied
  AFTER `(pred + 4) >> 3`!
-/

namespace SignClampProof

def clampInt (lo hi x : Int) : Int :=
  max lo (min hi x)

/-- Arithmetic right shift by 3 (`>> 3` on two's complement) is `Int.ediv _ 8`. -/
def roundShift3 (x : Int) : Int :=
  (x + 4) / 8

/-- Main theorem: clamping to `[mn * 8, mx * 8]` BEFORE rounding right shift by 3
is mathematically identical to rounding right shift by 3 FIRST and then clamping
to `[mn, mx]`, for all `pred, mn, mx : Int` with `mn ≤ mx`. -/
theorem clamp_round_commute (pred mn mx : Int) (h : mn ≤ mx) :
    roundShift3 (clampInt (mn * 8) (mx * 8) pred) =
    clampInt mn mx (roundShift3 pred) := by
  unfold roundShift3 clampInt
  omega

/-- Corollary for the 3-neighbor min/max `(W, NE, N)` used in `Predict`:
`min(W, min(NE, N)) ≤ max(W, max(NE, N))` always holds, so clamping the
rounded prediction to `[min3, max3]` is bit-identical to clamping `pred`
to `[min3 << 3, max3 << 3]` before rounding. -/
theorem predict_clamp_commute (pred W NE N : Int) :
    roundShift3 (clampInt (min (W * 8) (min (NE * 8) (N * 8)))
                          (max (W * 8) (max (NE * 8) (N * 8))) pred) =
    clampInt (min W (min NE N)) (max W (max NE N)) (roundShift3 pred) := by
  have hmin : min (W * 8) (min (NE * 8) (N * 8)) = min W (min NE N) * 8 := by omega
  have hmax : max (W * 8) (max (NE * 8) (N * 8)) = max W (max NE N) * 8 := by omega
  rw [hmin, hmax]
  exact clamp_round_commute pred (min W (min NE N)) (max W (max NE N)) (by omega)

end SignClampProof
