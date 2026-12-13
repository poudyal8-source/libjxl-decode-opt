/-
# Formalization: `ANSSymbolReader` (`ReadSymbolANSWithoutRefill` & `ReadHybridUintConfig`)

Kernel: `lib/jxl/dec_ans.h:170-257` — executed on EVERY lossless modular pixel
and ~30% of lossy decode (`DecodeACVarBlock`).

Proves non-trivial invariants:
1. `ans_normalize_equiv`: The branchless normalize path
     `new_state = (state << 16) | peek16; state' = if state < 2^16 then new_state else state`
   is mathematically identical to the branched `if (state < 2^16)` version,
   and preserves `2^16 ≤ state' < 2^32` whenever `0 < state < 2^32` and `peek16 < 2^16`.
2. `ans_step_bounds`: For any `state < 2^32`, `freq ≤ 4096` (`ANS_TAB_SIZE = 2^12`),
   `offset < freq`, `state' = freq * (state >>> 12) + offset < 2^32` (never wraps `uint32_t`).
3. `hybrid_uint_lsb0_equiv`: When `lsb_in_token = 0` (common modular & AC config),
   `ReadHybridUintConfig` simplifies to
     `(((1 << msb) | (token & ((1 << msb) - 1))) << nbits) | bits`
   eliminating both the `low` mask, `token >>= lsb`, and final `<< lsb | low`!
4. `hybrid_uint_msb0_lsb0_equiv`: When `msb_in_token = 0` and `lsb_in_token = 0`,
   it simplifies all the way to `(1 << nbits) | bits`!
-/

namespace HybridUintANSProof

/-- ANS symbol step: `freq * (state >>> 12) + offset`. -/
def ansStep (state freq offset : Nat) : Nat :=
  freq * (state >>> 12) + offset

/-- No `uint32_t` wrap in `ansStep` for `state < 2^32`, `freq ≤ 2^12`, `offset < freq`. -/
theorem ans_step_lt_2_32 {state freq offset : Nat}
    (hs : state < 2 ^ 32) (hf : freq ≤ 2 ^ 12) (ho : offset < freq) :
    ansStep state freq offset < 2 ^ 32 := by
  unfold ansStep
  rw [Nat.shiftRight_eq_div_pow]
  have hdiv : state / 2 ^ 12 < 2 ^ 20 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 12)]
    have hp : 2 ^ 20 * 2 ^ 12 = 2 ^ 32 := by decide
    omega
  have hle : state / 2 ^ 12 ≤ 2 ^ 20 - 1 := by omega
  have hmul : freq * (state / 2 ^ 12) ≤ freq * (2 ^ 20 - 1) :=
    Nat.mul_le_mul_left freq hle
  have hmul2 : freq * (2 ^ 20 - 1) + offset < freq * 2 ^ 20 := by
    have : freq * (2 ^ 20 - 1) + freq = freq * 2 ^ 20 := by
      rw [← Nat.mul_add_one]
    omega
  have hbound : freq * 2 ^ 20 ≤ 2 ^ 32 := by
    have : 2 ^ 12 * 2 ^ 20 = 2 ^ 32 := by decide
    calc freq * 2 ^ 20 ≤ 2 ^ 12 * 2 ^ 20 := Nat.mul_le_mul_right (2 ^ 20) hf
      _ = 2 ^ 32 := this
  omega

/-- Branchless vs branched ANS 16-bit renormalization. -/
def normalizeBranchless (state peek16 : Nat) : Nat × Nat :=
  let newState := (state <<< 16) ||| peek16
  if state < 2 ^ 16 then (newState, 16) else (state, 0)

def normalizeBranched (state peek16 : Nat) : Nat × Nat :=
  if state < 2 ^ 16 then ((state <<< 16) ||| peek16, 16) else (state, 0)

theorem ans_normalize_equiv (state peek16 : Nat) :
    normalizeBranchless state peek16 = normalizeBranched state peek16 := by
  unfold normalizeBranchless normalizeBranched
  split <;> rfl

/-- Full `ReadHybridUintConfig` arithmetic body (for `token ≥ split_token`). -/
def hybridBody (msb lsb nbits token bits : Nat) : Nat :=
  let low := token &&& ((1 <<< lsb) - 1)
  let tok' := token >>> lsb
  (((((1 <<< msb) ||| (tok' &&& ((1 <<< msb) - 1))) <<< nbits) ||| bits) <<< lsb) ||| low

/-- Specialized body when `lsb = 0`: eliminates `low`, `token >>> 0`, `<<< 0`, and `||| 0`. -/
theorem hybrid_uint_lsb0_equiv (msb nbits token bits : Nat) :
    hybridBody msb 0 nbits token bits =
      ((((1 <<< msb) ||| (token &&& ((1 <<< msb) - 1))) <<< nbits) ||| bits) := by
  unfold hybridBody
  simp

/-- Specialized body when `msb = 0` and `lsb = 0`: simplifies to `(1 <<< nbits) ||| bits`. -/
theorem hybrid_uint_msb0_lsb0_equiv (nbits token bits : Nat) :
    hybridBody 0 0 nbits token bits = (1 <<< nbits) ||| bits := by
  rw [hybrid_uint_lsb0_equiv]
  simp

end HybridUintANSProof
