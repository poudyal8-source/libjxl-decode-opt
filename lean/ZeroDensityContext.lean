/-
# Formalization: `ZeroDensityContext` bounds & 8×8 DCT (`covered_blocks = 1`) specialization

Kernel: `ZeroDensityContext` in `lib/jxl/ac_context.h:63-83` — called on EVERY
AC coefficient inside `DecodeACVarBlock` (~27% of lossy decode).

Proves:
1. `zdc_covered1_equiv`: For standard 8×8 DCT blocks (`covered_blocks = 1`,
   `log2_covered_blocks = 0`), the shift/ceil adjustments
     `(nonzeros_left + 1 - 1) >>> 0` and `k >>> 0`
   are identities, reducing `ZeroDensityContext` to a direct lookup.
2. `zdc_lt_count`: For ALL valid `(nz, k, prev)` with `1 ≤ nz < 64`,
   `1 ≤ k < 64`, `nz + k < 65`, `prev < 2`,
     `ZeroDensityContext(nz, k, 1, 0, prev) < 458` (`kZeroDensityContextCount`).
3. `zdc_lt_limit`: Even WITHOUT the `nz + k < 65` invariant (matching the
   comment in `ac_context.h:74-80`), for ALL `1 ≤ nz < 64`, `1 ≤ k < 64`, `prev < 2`,
     `ZeroDensityContext(nz, k, 1, 0, prev) < 474` (`kZeroDensityContextLimit`).
-/

namespace ZeroDensityContextProof

def kCoeffFreqContext : Array Nat := #[
  0xBAD, 0,  1,  2,  3,  4,  5,  6,  7,  8,  9,  10, 11, 12, 13, 14,
  15,    15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22,
  23,    23, 23, 23, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26,
  27,    27, 27, 27, 28, 28, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30
]

def kCoeffNumNonzeroContext : Array Nat := #[
  0xBAD, 0,   31,  62,  62,  93,  93,  93,  93,  123, 123, 123, 123,
  152,   152, 152, 152, 152, 152, 152, 152, 180, 180, 180, 180, 180,
  180,   180, 180, 180, 180, 180, 180, 206, 206, 206, 206, 206, 206,
  206,   206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206,
  206,   206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206
]

def zeroDensityContext (nz k covered log2Cov prev : Nat) : Nat :=
  let nz' := (nz + covered - 1) >>> log2Cov
  let k' := k >>> log2Cov
  (kCoeffNumNonzeroContext[nz']! + kCoeffFreqContext[k']!) * 2 + prev

def zeroDensityContext8x8 (nz k prev : Nat) : Nat :=
  (kCoeffNumNonzeroContext[nz]! + kCoeffFreqContext[k]!) * 2 + prev

/-- Theorem 1: For 8×8 DCT (`covered = 1, log2Cov = 0`), shifts vanish identically. -/
theorem zdc_covered1_equiv (nz k prev : Nat) :
    zeroDensityContext nz k 1 0 prev = zeroDensityContext8x8 nz k prev := by
  unfold zeroDensityContext zeroDensityContext8x8
  simp

theorem freq_le_30 : ∀ k : Fin 64, 1 ≤ k.val → kCoeffFreqContext[k.val]! ≤ 30 := by
  decide

theorem freq_le_22_of_le_31 : ∀ k : Fin 64, 1 ≤ k.val → k.val ≤ 31 → kCoeffFreqContext[k.val]! ≤ 22 := by
  decide

theorem nz_le_206 : ∀ nz : Fin 64, 1 ≤ nz.val → kCoeffNumNonzeroContext[nz.val]! ≤ 206 := by
  decide

theorem nz_le_180_of_le_32 : ∀ nz : Fin 64, 1 ≤ nz.val → nz.val ≤ 32 → kCoeffNumNonzeroContext[nz.val]! ≤ 180 := by
  decide

/-- Theorem 2: Under `nz + k < 65`, output is strictly `< 458` (`kZeroDensityContextCount`). -/
theorem zdc_lt_count (nz k : Fin 64) (prev : Fin 2)
    (hnz : 1 ≤ nz.val) (hk : 1 ≤ k.val) (hsum : nz.val + k.val < 65) :
    zeroDensityContext8x8 nz.val k.val prev.val < 458 := by
  unfold zeroDensityContext8x8
  by_cases h : nz.val ≤ 32
  · have h1 := nz_le_180_of_le_32 nz hnz h
    have h2 := freq_le_30 k hk
    omega
  · have hk31 : k.val ≤ 31 := by omega
    have h1 := nz_le_206 nz hnz
    have h2 := freq_le_22_of_le_31 k hk hk31
    omega

/-- Theorem 3: Even without `nz + k < 65`, output is strictly `< 474` (`kZeroDensityContextLimit`). -/
theorem zdc_lt_limit (nz k : Fin 64) (prev : Fin 2)
    (hnz : 1 ≤ nz.val) (hk : 1 ≤ k.val) :
    zeroDensityContext8x8 nz.val k.val prev.val < 474 := by
  unfold zeroDensityContext8x8
  have h1 := nz_le_206 nz hnz
  have h2 := freq_le_30 k hk
  omega

end ZeroDensityContextProof
