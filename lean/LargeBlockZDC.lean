/-
# I2_J11: large-block `kZDC2D` + dc0 early exit, on S5

Kernel: `DecodeACVarBlock` (`lib/jxl/dec_group.cc`), combined with the
helpers in `lib/jxl/ac_context.h` from iteration J11.

In the C++, writing `L = log2_covered_blocks` and `c = 2^L =
covered_blocks`, the decoder checks `nzeros <= size - c = 63 * c` before
the coefficient loop.  The scaled row index is
`nz' = (nzeros + c - 1) >> L` and the scaled frequency index of
coefficient `k` is `k' = k >> L`.  This file proves, for `L <= 4`:

* the scaled bounds `1 <= nz' < 64` and `1 <= k' < 64` when
  `1 <= nzeros <= 63 * 2^L` and `2^L <= k < 64 * 2^L`;
* the equivalence
  `kZDC2D[nz'][k'] + prev = ZeroDensityContext nzeros k (2^L) L prev`,
  i.e. the hoisted row pointer reproduces the per-coefficient call;
* the grouped form used by the patch: for `k = j * 2^L + i` with
  `i < 2^L`, `k >> L = j` is constant across the group, so hoisting the
  single entry `nz_ctx[j]` (`base`) is exact;
* unconditional row refresh safety: the scaled index stays in `[0, 63]`
  even when a decrement makes `nzeros` become `0` (row `0`);
* the `L = 0` single store: the AcStrategy LUTs give
  `covered_blocks_x = covered_blocks_y = 1`, the scaled value is
  `nzeros` itself, and the old nested loop writes exactly `[(bx, nzeros)]`;
* the `nzeros == 0` early exit: an abstract model of the coefficient
  loop (`runLoop`) shows the loop reads nothing and finishes with
  remaining count `0` when the initial count is `0`, and the scaled
  `row_nzeros` values written before the exit are all `0` — exactly the
  outcome of the original loop-then-check path.
-/

namespace I2J11AcLargeAndDc0Proof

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
  206,   206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206
]

/-- The precomputed 2D table `kZDC2D[nz][k] = (kCoeffNumNonzeroContext[nz] +
kCoeffFreqContext[k]) * 2`, mirroring `MakeZeroDensityContext2D`. -/
def kZDC2D : Array (Array Nat) :=
  Array.ofFn fun nz : Fin 64 => Array.ofFn fun k : Fin 64 =>
    (kCoeffNumNonzeroContext[nz.val]! + kCoeffFreqContext[k.val]!) * 2

/-- Exact form of `ZeroDensityContext` (C++ shifts are division by `2^L`). -/
def ZeroDensityContext (nz k covered log2Cov prev : Nat) : Nat :=
  let nz' := (nz + covered - 1) >>> log2Cov
  let k' := k >>> log2Cov
  (kCoeffNumNonzeroContext[nz']! + kCoeffFreqContext[k']!) * 2 + prev

theorem kZDC2D_entry (nz k : Nat) (hnz : nz < 64) (hk : k < 64) :
    kZDC2D[nz]![k]! =
      (kCoeffNumNonzeroContext[nz]! + kCoeffFreqContext[k]!) * 2 := by
  simp [kZDC2D, hnz, hk]

theorem two_pow_pos (L : Nat) : 0 < 2 ^ L :=
  Nat.two_pow_pos L

/-- Main scaled statement: for `L <= 4`, `1 <= nz <= 63 * 2^L` and
`2^L <= k < 64 * 2^L`, the scaled indices lie in `[1, 64)` and
`kZDC2D[nz'][k'] + prev = ZeroDensityContext nz k (2^L) L prev`. -/
theorem scaled_zdc_equiv_le_four :
    ∀ L ≤ 4, ∀ nz k prev : Nat,
      1 ≤ nz → nz ≤ 63 * 2 ^ L → 2 ^ L ≤ k → k < 64 * 2 ^ L →
      1 ≤ (nz + 2 ^ L - 1) / 2 ^ L ∧ (nz + 2 ^ L - 1) / 2 ^ L < 64 ∧
        1 ≤ k / 2 ^ L ∧ k / 2 ^ L < 64 ∧
        kZDC2D[(nz + 2 ^ L - 1) / 2 ^ L]![k / 2 ^ L]! + prev =
          ZeroDensityContext nz k (2 ^ L) L prev := by
  intro L _hL nz k prev hnz1 hnz2 hk1 hk2
  have hc : 0 < 2 ^ L := two_pow_pos L
  have hnz'1 : 1 ≤ (nz + 2 ^ L - 1) / 2 ^ L :=
    (Nat.le_div_iff_mul_le hc).mpr (by omega)
  have hnz'64 : (nz + 2 ^ L - 1) / 2 ^ L < 64 :=
    (Nat.div_lt_iff_lt_mul hc).mpr (by omega)
  have hk'1 : 1 ≤ k / 2 ^ L :=
    (Nat.le_div_iff_mul_le hc).mpr (by omega)
  have hk'64 : k / 2 ^ L < 64 :=
    (Nat.div_lt_iff_lt_mul hc).mpr (by omega)
  refine ⟨hnz'1, hnz'64, hk'1, hk'64, ?_⟩
  rw [kZDC2D_entry _ _ hnz'64 hk'64]
  unfold ZeroDensityContext
  simp only [Nat.shiftRight_eq_div_pow]

/-- Guardrail valid for every `L`: whenever `nz <= 63 * 2^L` (including
`nz = 0`), the scaled row index is `<= 63`, a valid index into the
64 rows of `kZDC2D`.  This is what makes the unconditional refresh
after `--nzeros` (possibly reaching `0`) in bounds. -/
theorem scaled_index_le_63 :
    ∀ L nz : Nat, nz ≤ 63 * 2 ^ L → (nz + 2 ^ L - 1) / 2 ^ L ≤ 63 := by
  intro L nz hnz
  have hc : 0 < 2 ^ L := two_pow_pos L
  have hle : nz + 2 ^ L - 1 ≤ 2 ^ L * 63 + (2 ^ L - 1) := by omega
  exact (Nat.div_le_iff_le_mul_add_pred hc).mpr hle

/-- The `nz = 0` scaled index made explicit: row `0`. -/
theorem scaled_index_zero :
    ∀ L : Nat, (0 + 2 ^ L - 1) / 2 ^ L = 0 := by
  intro L
  have hc : 0 < 2 ^ L := two_pow_pos L
  exact Nat.div_eq_of_lt (by omega)

/-- Unconditional refresh after one decrement: if `1 <= nz <= 63 * 2^L`
then the refreshed index for `nz - 1` (possibly `0`) is still `< 64`,
and with `j < 64` the entry `kZDC2D[scaled][j]` is in bounds. -/
theorem unconditional_refresh_in_bounds :
    ∀ L nz j : Nat, nz ≤ 63 * 2 ^ L → j < 64 →
      (nz - 1 + 2 ^ L - 1) / 2 ^ L < 64 ∧ j < 64 := by
  intro L nz j hnz hj
  refine ⟨?_, hj⟩
  have hle : nz - 1 ≤ 63 * 2 ^ L := by omega
  have := scaled_index_le_63 L (nz - 1) hle
  omega

/-- Grouping fact: `k = j * 2^L + i` with `i < 2^L` gives
`(j * 2^L + i) / 2^L = j`; i.e. the shifted index `k >> L` is the same
`j` for every coefficient in the group of `2^L` consecutive `k`. -/
theorem grouped_shift (L j i : Nat) (hi : i < 2 ^ L) :
    (j * 2 ^ L + i) / 2 ^ L = j := by
  have hc : 0 < 2 ^ L := two_pow_pos L
  have hcomm : j * 2 ^ L + i = i + 2 ^ L * j := by
    calc j * 2 ^ L + i = i + j * 2 ^ L := Nat.add_comm _ _
      _ = i + 2 ^ L * j := by rw [Nat.mul_comm j (2 ^ L)]
  rw [hcomm, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hi, Nat.zero_add]

/-- Grouped equivalence: coefficient `k = j * 2^L + i` (one group of the
patched loops) satisfies the bounds of the main theorem and
`kZDC2D[nz'][j] + prev = ZeroDensityContext nz k (2^L) L prev`, where
the hoisted `base = nz_ctx[j]` is exactly the patched lookup. -/
theorem scaled_zdc_grouped_equiv_le_four :
    ∀ L ≤ 4, ∀ nz j i prev : Nat,
      1 ≤ nz → nz ≤ 63 * 2 ^ L → 1 ≤ j → j < 64 → i < 2 ^ L →
      1 ≤ (nz + 2 ^ L - 1) / 2 ^ L ∧ (nz + 2 ^ L - 1) / 2 ^ L < 64 ∧
        (j * 2 ^ L + i) / 2 ^ L = j ∧
        2 ^ L ≤ j * 2 ^ L + i ∧ j * 2 ^ L + i < 64 * 2 ^ L ∧
        kZDC2D[(nz + 2 ^ L - 1) / 2 ^ L]![j]! + prev =
          ZeroDensityContext nz (j * 2 ^ L + i) (2 ^ L) L prev := by
  intro L hL nz j i prev hnz1 hnz2 hj1 hj64 hi
  have hc : 0 < 2 ^ L := two_pow_pos L
  have hj63 : j ≤ 63 := by omega
  have hlow1 : 2 ^ L ≤ j * 2 ^ L := by
    calc 2 ^ L = 1 * 2 ^ L := (Nat.one_mul _).symm
      _ ≤ j * 2 ^ L := Nat.mul_le_mul_right _ hj1
  have hlow : 2 ^ L ≤ j * 2 ^ L + i := by omega
  have hhigh1 : j * 2 ^ L ≤ 63 * 2 ^ L := Nat.mul_le_mul_right _ hj63
  have hhigh : j * 2 ^ L + i < 64 * 2 ^ L := by omega
  obtain ⟨h1, h2, _h3, _h4, heq⟩ :=
    scaled_zdc_equiv_le_four L hL nz (j * 2 ^ L + i) prev hnz1 hnz2 hlow hhigh
  rw [grouped_shift L j i hi] at heq
  exact ⟨h1, h2, grouped_shift L j i hi, hlow, hhigh, heq⟩

/-- Row index written by the pre-loop `row_nzeros` update. -/
def rowIndex (bx stride x y : Nat) : Nat :=
  bx + x + y * stride

/-- The old nested-loop writes as `(index, value)` pairs. -/
def oldRowWrites (bx stride cx cy val : Nat) : List (Nat × Nat) :=
  (List.range cy).flatMap fun y =>
    (List.range cx).map fun x => (rowIndex bx stride x y, val)

/-- For `L = 0` the scaled count is `nzeros` itself (`c = 1`). -/
theorem scaled_at_log2_zero (nz : Nat) : (nz + 2 ^ 0 - 1) / 2 ^ 0 = nz := by
  simp

/-- With `covered_blocks_x = covered_blocks_y = 1` (the `L = 0` case of
the AcStrategy LUTs), the old nested loop writes exactly one pair,
at index `bx`. -/
theorem oldRowWrites_one_one (bx stride val : Nat) :
    oldRowWrites bx stride 1 1 val = [(bx, val)] := by
  simp [oldRowWrites, rowIndex]

/-- Single-store equivalence at `L = 0`: the old nested loop with the
scaled value produces exactly `[(bx, nzeros)]`, the patch's single
store `row_nzeros[bx] = nzeros`. -/
theorem single_store_eq_old_writes (nz bx stride : Nat) :
    oldRowWrites bx stride 1 1 ((nz + 2 ^ 0 - 1) / 2 ^ 0) = [(bx, nz)] := by
  rw [scaled_at_log2_zero]
  exact oldRowWrites_one_one bx stride nz

/-- Abstract model of the coefficient loop: `us` is the sequence of
`u_coeff` values the bitstream would supply; the result is
`(remaining nzeros, symbols read)`.  The loop stops reading as soon
as the remaining count reaches `0`, mirroring `nzeros != 0` in the
C++ loop conditions, and it decrements exactly on nonzero symbols. -/
def runLoop : Nat → List Nat → Nat × Nat
  | nz, [] => (nz, 0)
  | 0, _ :: _ => (0, 0)
  | nz + 1, u :: us =>
      if u = 0 then
        let r := runLoop (nz + 1) us
        (r.1, r.2 + 1)
      else
        let r := runLoop nz us
        (r.1, r.2 + 1)

/-- Original path outcome: `(success?, symbols read, remaining)`, where
success is remaining `= 0` (the decoder's final `nzeros` check). -/
def oldOutcome (nz : Nat) (us : List Nat) : Nat × Nat × Nat :=
  let r := runLoop nz us
  (if r.1 = 0 then 1 else 0, r.2, r.1)

/-- Patched path outcome: the `nzeros == 0` early return (taken after
the `row_nzeros` writes) fires before any coefficient is read. -/
def newOutcome (nz : Nat) (us : List Nat) : Nat × Nat × Nat :=
  if nz = 0 then (1, 0, 0) else oldOutcome nz us

theorem runLoop_zero (us : List Nat) : runLoop 0 us = (0, 0) := by
  cases us with
  | nil => rfl
  | cons _ _ => rfl

/-- Early-exit equivalence for the coefficient loop: for every initial
count and every symbol stream, early return at `nzeros == 0` gives
exactly the original loop-then-check outcome. -/
theorem early_exit_equiv (nz : Nat) (us : List Nat) :
    oldOutcome nz us = newOutcome nz us := by
  by_cases h : nz = 0
  · subst h
    simp [newOutcome, oldOutcome, runLoop_zero]
  · simp [newOutcome, h]

/-- Scaled `row_nzeros` values written before the early exit: when
`nzeros = 0` every written value is `0`, for every `L` and index list. -/
theorem row_values_at_zero (L : Nat) (idxs : List Nat) :
    idxs.map (fun _ => (0 + 2 ^ L - 1) / 2 ^ L) = idxs.map (fun _ => 0) := by
  simp only [scaled_index_zero]

/-- Combined `dc0` statement: at `nzeros = 0`, the patched early exit
preserves both the coefficient-loop outcome (successful, nothing read)
and the `row_nzeros` values (all zero, as the pre-exit writes produce). -/
theorem dc0_early_exit_equiv (L : Nat) (us idxs : List Nat) :
    oldOutcome 0 us = newOutcome 0 us ∧
      idxs.map (fun _ => (0 + 2 ^ L - 1) / 2 ^ L) = idxs.map (fun _ => 0) := by
  exact ⟨early_exit_equiv 0 us, row_values_at_zero L idxs⟩

end I2J11AcLargeAndDc0Proof
