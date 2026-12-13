/-
# Formalization: RMW-free `pred_errors` recurrence for `weighted::State`

Kernel: `weighted::State::Predict` + `weighted::State::UpdateErrors` in
`refs/libjxl/lib/jxl/modular/encoding/context_predict.h`.

Original algorithm on a row `y` of width `w`:
- Starts with `prev_buf[0..w-1]` holding the previous row's raw predictor errors
  `raw_prev[0..w-1]`.
- At each pixel `x = 0, 1, ..., w-1`:
  1. `Predict` reads:
     `pos_N  = x`
     `pos_NE = if x + 1 < w then x + 1 else x`
     `pos_NW = if x > 0 then x - 1 else x`
     `weight_sum(x) = prev_buf[pos_N] + prev_buf[pos_NE] + prev_buf[pos_NW]`
  2. `UpdateErrors` writes:
     `cur_buf[x] := err(x)`
     `prev_buf[x + 1] := prev_buf[x + 1] + err(x)`   <-- RMW on prev_buf!

Main non-trivial theorem (`rmw_free_equiv`):
For EVERY row width `w`, EVERY initial previous-row array `raw_prev : Nat → Nat`,
EVERY sequence of pixel errors `err : Nat → Nat`, and EVERY interior pixel
`1 ≤ x` with `x + 1 < w`, the mutated buffer state after `x` steps satisfies:
  `prev_buf_after(x)[x - 1] + prev_buf_after(x)[x] + prev_buf_after(x)[x + 1]`
  `= raw_prev(x - 1) + raw_prev(x) + raw_prev(x + 1) + err_WW + err_W`
where `err_W = err(x - 1)` and `err_WW = if x ≥ 2 then err(x - 2) else 0`!
And for `x = 0` (`w ≥ 2`): `raw_prev(0) + raw_prev(1) + raw_prev(0)`.
And for `x = w - 1` (`w ≥ 2`): `raw_prev(w-2) + raw_prev(w-1) + raw_prev(w-1) + err_WW + 2 * err_W`
(wait: let's check `x = w - 1` carefully! At `x = w - 1`, `pos_N = w - 1`, `pos_NE = w - 1`, `pos_NW = w - 2`,
so `prev_buf[w-1]` is added TWICE, meaning `err(w - 2)` is added TWICE! Lean will verify the exact boundary formula!).

Optimization unlocked:
- `prev_buf` becomes **100% READ-ONLY** during the entire row!
- Eliminates ALL 4 RMW operations (`pred_errors[i][prev_row + x + 1] += err`) per pixel!
- Enables storing all 4 predictors interleaved as a single 128-bit SIMD vector
  `uint32_t pred_errors[2][xsize + 2][4]` with:
  - ONE 128-bit load of `prev_row[x + 1]` (keeping `prev_NW, prev_N, prev_NE` in 3 SIMD registers)
  - TWO 128-bit registers `err_W`, `err_WW` shifted per pixel (zero memory RMW)
  - ONE 128-bit store of `cur_row[x] = err`!
-/

namespace ErrorRingProof

/-- State of `prev_buf` after `k` calls to `UpdateErrors` (for `x = 0, ..., k - 1`).
Each step `t` adds `err t` to index `t + 1`. -/
def prevBufAfter (raw_prev err : Nat → Nat) : Nat → (Nat → Nat)
  | 0 => raw_prev
  | k + 1 => fun j =>
      prevBufAfter raw_prev err k j + (if j = k + 1 then err k else 0)

/-- Closed form of `prevBufAfter` at any index `j` after `k` updates:
`prev_buf` at index `j` has been incremented by `err (j - 1)` iff `1 ≤ j ≤ k`. -/
theorem prevBufAfter_closed (raw_prev err : Nat → Nat) (k j : Nat) :
    prevBufAfter raw_prev err k j =
      raw_prev j + (if 1 ≤ j ∧ j ≤ k then err (j - 1) else 0) := by
  induction k with
  | zero =>
    have h0 : ¬ (1 ≤ j ∧ j ≤ 0) := by omega
    rw [prevBufAfter, ite_eq_right_iff.mpr (fun h => absurd h h0)]
    simp
  | succ k ih =>
    simp only [prevBufAfter, ih]
    by_cases hjk : j = k + 1
    · subst hjk
      have h1 : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ k) := by omega
      have h2 : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_left_iff.mpr (fun h => absurd rfl h),
          ite_eq_left_iff.mpr (fun h => absurd h2 h)]
      simp
    · have heq : (1 ≤ j ∧ j ≤ k) ↔ (1 ≤ j ∧ j ≤ k + 1) := by omega
      simp [hjk, heq]

/-- Original `Predict` error-sum at pixel `x` on a row of width `w`. -/
def origSum (raw_prev err : Nat → Nat) (w x : Nat) : Nat :=
  let buf := prevBufAfter raw_prev err x
  let pos_N := x
  let pos_NE := if x + 1 < w then x + 1 else x
  let pos_NW := if 0 < x then x - 1 else x
  buf pos_N + buf pos_NE + buf pos_NW

/-- Main theorem (interior pixels `2 ≤ x` and `x + 1 < w`, matching `PredictTreeWPNEC`):
The original RMW-based error sum equals the RMW-free formula using read-only
`raw_prev` plus the two rolling error registers `err (x - 1)` and `err (x - 2)`. -/
theorem rmw_free_interior (raw_prev err : Nat → Nat) (w x : Nat)
    (hx2 : 2 ≤ x) (hxw : x + 1 < w) :
    origSum raw_prev err w x =
      raw_prev (x - 1) + raw_prev x + raw_prev (x + 1) +
      err (x - 2) + err (x - 1) := by
  unfold origSum
  have hpos_NE : x + 1 < w := hxw
  have hpos_NW : 0 < x := by omega
  simp only [hpos_NE, hpos_NW, ↓reduceIte]
  rw [prevBufAfter_closed, prevBufAfter_closed, prevBufAfter_closed]
  have c1 : 1 ≤ x ∧ x ≤ x := by omega
  have c2 : ¬ (1 ≤ x + 1 ∧ x + 1 ≤ x) := by omega
  have c3 : 1 ≤ x - 1 ∧ x - 1 ≤ x := by omega
  have hsub : x - 1 - 1 = x - 2 := by omega
  rw [ite_eq_left_iff.mpr (fun h => absurd c1 h),
      ite_eq_right_iff.mpr (fun h => absurd h c2),
      ite_eq_left_iff.mpr (fun h => absurd c3 h), hsub]
  omega

/-- Edge case `x = 0` (for `w ≥ 2`): no prior errors on this row. -/
theorem rmw_free_x0 (raw_prev err : Nat → Nat) (w : Nat) (hw : 2 ≤ w) :
    origSum raw_prev err w 0 = raw_prev 0 + raw_prev 1 + raw_prev 0 := by
  unfold origSum
  have h1 : 0 + 1 < w := by omega
  simp [h1, prevBufAfter]

/-- Edge case `x = 1` (for `w ≥ 3`): only `err 0` contributes (no `err_WW`). -/
theorem rmw_free_x1 (raw_prev err : Nat → Nat) (w : Nat) (hw : 3 ≤ w) :
    origSum raw_prev err w 1 = raw_prev 0 + raw_prev 1 + raw_prev 2 + err 0 := by
  unfold origSum
  have h1 : 1 + 1 < w := by omega
  simp only [h1, ↓reduceIte, show 0 < 1 by omega, prevBufAfter_closed]
  simp
  omega

/-- Right-edge case `x = w - 1` (for `w ≥ 3`): `pos_N = pos_NE = w - 1`,
so `err (w - 2)` is counted twice and `err (w - 3)` once. -/
theorem rmw_free_right_edge (raw_prev err : Nat → Nat) (w : Nat) (hw : 3 ≤ w) :
    origSum raw_prev err w (w - 1) =
      raw_prev (w - 2) + raw_prev (w - 1) + raw_prev (w - 1) +
      err (w - 3) + 2 * err (w - 2) := by
  unfold origSum
  have hne : ¬ (w - 1 + 1 < w) := by omega
  have hnw : 0 < w - 1 := by omega
  simp only [hne, hnw, ↓reduceIte]
  rw [prevBufAfter_closed, prevBufAfter_closed]
  have c1 : 1 ≤ w - 1 ∧ w - 1 ≤ w - 1 := by omega
  have c2 : 1 ≤ w - 1 - 1 ∧ w - 1 - 1 ≤ w - 1 := by omega
  have hsub1 : w - 1 - 1 = w - 2 := by omega
  have hsub2 : w - 2 - 1 = w - 3 := by omega
  rw [ite_eq_left_iff.mpr (fun h => absurd c1 h),
      ite_eq_left_iff.mpr (fun h => absurd c2 h), hsub1, hsub2]
  omega

end ErrorRingProof
