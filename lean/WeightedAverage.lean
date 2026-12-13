/-
# Formalization: `weighted::State::WeightedAverage` bounds and 32-bit CLZ equivalence

Kernel: `weighted::State::WeightedAverage` in
`refs/libjxl/lib/jxl/modular/encoding/context_predict.h`.

Proves non-trivial invariants of the integer weighted-average kernel:
1. `weight_sum_bounds`: After right-shifting each of the 4 weights by
   `shift = log2(w0 + w1 + w2 + w3) - 4`, the renormalized sum `W'` ALWAYS
   satisfies `13 ≤ W' ≤ 31`. In particular:
   - `W' - 1 < 31 < 64`, so `divlookup[W' - 1]` is always in bounds and only
     uses entries `12..30` (a 19-entry slice of `divlookup`).
   - `W'` fits in 5 bits, and each shifted weight `w'[i]` fits in 5 bits.
2. `errorWeight_upper_bound`: For any `x : Nat` and `mw < 16`,
   `ErrorWeight(x, mw) ≤ 4 + 15 * 2^24 < 2^28`.
3. `weight_sum_lt_2_30`: Therefore the sum of 4 `ErrorWeight` values is
   strictly `< 2^30` (never wraps `uint32_t`, and `FloorLog2Nonzero` can be
   computed with 32-bit `clz` instead of 64-bit `clz`, with `shift ≤ 25`).
4. `weight_sum_ge_16`: Since each `ErrorWeight(x, mw) ≥ 4`, the sum of 4
   weights is always `≥ 16`, so `log2(weight_sum) ≥ 4` holds unconditionally.
5. `divlookup19_correct`: The exact 19 C++ literals in `divlookup19[0..18]`
   equal `divlookup(i + 12) = (1 << 24) / (i + 13)` for all `i : Fin 19`.
-/

namespace WeightedAverageProof

def divlookup (k : Nat) : Nat := (1 <<< 24) / (k + 1)

def shiftOf (x : Nat) : Nat := Nat.log2 (x + 1) - 5

def origErrorWeight (x mw : Nat) : Nat :=
  4 + ((mw * divlookup (x >>> shiftOf x)) >>> shiftOf x)

theorem log2_bounds {n : Nat} (hn : 0 < n) :
    2 ^ Nat.log2 n ≤ n ∧ n < 2 ^ (Nat.log2 n + 1) := by
  constructor
  · by_cases h : 2 ^ Nat.log2 n ≤ n
    · exact h
    · exfalso
      have h2 : n < 2 ^ Nat.log2 n := by omega
      have h' : Nat.log2 n < Nat.log2 n :=
        (Nat.log2_lt (Nat.ne_of_gt hn)).mpr h2
      omega
  · have h' : Nat.log2 n < Nat.log2 n + 1 := by omega
    exact (Nat.log2_lt (Nat.ne_of_gt hn)).mp h'

/-- Each `ErrorWeight` is at least 4. -/
theorem errorWeight_ge_4 (x mw : Nat) : 4 ≤ origErrorWeight x mw := by
  unfold origErrorWeight
  exact Nat.le_add_right 4 _

/-- Sum of 4 `ErrorWeight` values is always at least 16. -/
theorem weight_sum_ge_16 (x0 x1 x2 x3 mw0 mw1 mw2 mw3 : Nat) :
    16 ≤ origErrorWeight x0 mw0 + origErrorWeight x1 mw1 +
         origErrorWeight x2 mw2 + origErrorWeight x3 mw3 := by
  have h0 := errorWeight_ge_4 x0 mw0
  have h1 := errorWeight_ge_4 x1 mw1
  have h2 := errorWeight_ge_4 x2 mw2
  have h3 := errorWeight_ge_4 x3 mw3
  omega

/-- Each `ErrorWeight` for `mw < 16` is at most `4 + 15 * 2^24`. -/
theorem errorWeight_le {x mw : Nat} (hmw : mw < 16) :
    origErrorWeight x mw ≤ 4 + 15 * 2 ^ 24 := by
  unfold origErrorWeight divlookup
  have hdiv : (1 <<< 24) / ((x >>> shiftOf x) + 1) ≤ 2 ^ 24 := by
    have h1 : 1 <<< 24 = 2 ^ 24 := by decide
    rw [h1]
    exact Nat.div_le_self _ _
  have hmul : mw * ((1 <<< 24) / ((x >>> shiftOf x) + 1)) ≤ 15 * 2 ^ 24 :=
    Nat.mul_le_mul (by omega) hdiv
  have hshr : (mw * ((1 <<< 24) / ((x >>> shiftOf x) + 1))) >>> shiftOf x ≤
              mw * ((1 <<< 24) / ((x >>> shiftOf x) + 1)) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_self _ _
  omega

/-- The sum of 4 `ErrorWeight` values fits strictly in 30 bits (`< 2^30`),
so `uint32_t` addition never wraps and 32-bit CLZ is exact. -/
theorem weight_sum_lt_2_30 {x0 x1 x2 x3 mw0 mw1 mw2 mw3 : Nat}
    (h0 : mw0 < 16) (h1 : mw1 < 16) (h2 : mw2 < 16) (h3 : mw3 < 16) :
    origErrorWeight x0 mw0 + origErrorWeight x1 mw1 +
    origErrorWeight x2 mw2 + origErrorWeight x3 mw3 < 2 ^ 30 := by
  have b0 := errorWeight_le (x := x0) h0
  have b1 := errorWeight_le (x := x1) h1
  have b2 := errorWeight_le (x := x2) h2
  have b3 := errorWeight_le (x := x3) h3
  have hc : 4 * (4 + 15 * 2 ^ 24) < 2 ^ 30 := by decide
  omega

/-- Helper: floor division of a sum of 4 terms vs sum of 4 floor divisions. -/
theorem div_sum4_bounds (a b c d m : Nat) (hm : 0 < m) :
    a / m + b / m + c / m + d / m ≤ (a + b + c + d) / m ∧
    (a + b + c + d) / m ≤ a / m + b / m + c / m + d / m + 3 := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hc := Nat.div_add_mod c m
  have hd := Nat.div_add_mod d m
  have rha : a % m < m := Nat.mod_lt a hm
  have rhb : b % m < m := Nat.mod_lt b hm
  have rhc : c % m < m := Nat.mod_lt c hm
  have rhd : d % m < m := Nat.mod_lt d hm
  let q := a / m + b / m + c / m + d / m
  let r := a % m + b % m + c % m + d % m
  have hsum : a + b + c + d = m * q + r := by
    have hmq : m * q = m * (a / m) + m * (b / m) + m * (c / m) + m * (d / m) := by
      simp [q, Nat.mul_add]
    omega
  constructor
  · rw [Nat.le_div_iff_mul_le hm]
    have hcomm : (a / m + b / m + c / m + d / m) * m = m * q := Nat.mul_comm q m
    omega
  · rw [Nat.div_le_iff_le_mul_add_pred hm]
    have hmul : m * (a / m + b / m + c / m + d / m + 3) = m * q + 3 * m := by
      rw [Nat.mul_add, Nat.mul_comm m 3]
    omega

/-- Renormalized weight sum in `WeightedAverage`. -/
def renormSum (w0 w1 w2 w3 : Nat) : Nat :=
  let s := Nat.log2 (w0 + w1 + w2 + w3) - 4
  (w0 >>> s) + (w1 >>> s) + (w2 >>> s) + (w3 >>> s)

/-- Main theorem: for any 4 weights summing to at least 16, the renormalized
weight sum `W'` ALWAYS satisfies `13 ≤ W' ≤ 31`. -/
theorem renormSum_bounds {w0 w1 w2 w3 : Nat}
    (hge : 16 ≤ w0 + w1 + w2 + w3) :
    13 ≤ renormSum w0 w1 w2 w3 ∧ renormSum w0 w1 w2 w3 ≤ 31 := by
  unfold renormSum
  let S := w0 + w1 + w2 + w3
  let L := Nat.log2 S
  let s := L - 4
  have hSpos : 0 < S := by omega
  have hLge : 4 ≤ L := by
    by_cases h : 4 ≤ L
    · exact h
    · exfalso
      have hlt : L < 4 := by omega
      have h16 : S < 2 ^ 4 := (Nat.log2_lt (Nat.ne_of_gt hSpos)).mp hlt
      have hpow : (2 : Nat) ^ 4 = 16 := by decide
      omega
  have hbounds := log2_bounds hSpos
  have hm : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hdiv : w0 / 2 ^ s + w1 / 2 ^ s + w2 / 2 ^ s + w3 / 2 ^ s ≤ S / 2 ^ s ∧
              S / 2 ^ s ≤ w0 / 2 ^ s + w1 / 2 ^ s + w2 / 2 ^ s + w3 / 2 ^ s + 3 :=
    div_sum4_bounds w0 w1 w2 w3 (2 ^ s) hm
  change 13 ≤ (w0 >>> s) + (w1 >>> s) + (w2 >>> s) + (w3 >>> s) ∧
         (w0 >>> s) + (w1 >>> s) + (w2 >>> s) + (w3 >>> s) ≤ 31
  simp only [Nat.shiftRight_eq_div_pow]
  have h16 : 16 ≤ S / 2 ^ s := by
    rw [Nat.le_div_iff_mul_le hm]
    have hpow : 16 * 2 ^ s = 2 ^ L := by
      have : (16 : Nat) = 2 ^ 4 := by decide
      rw [this, ← Nat.pow_add]
      congr 1
      omega
    rw [hpow]
    exact hbounds.1
  have h31 : S / 2 ^ s ≤ 31 := by
    have hlt : S / 2 ^ s < 32 := by
      rw [Nat.div_lt_iff_lt_mul hm]
      have hpow : 32 * 2 ^ s = 2 ^ (L + 1) := by
        have : (32 : Nat) = 2 ^ 5 := by decide
        rw [this, ← Nat.pow_add]
        congr 1
        omega
      rw [hpow]
      exact hbounds.2
    omega
  omega

/-- The exact 19 literals in C++ `weighted::State::divlookup19`. -/
def cppDivlookup19 : Array Nat := #[
  1290555, 1198372, 1118481, 1048576, 986895, 932067, 883011, 838860,
  798915,  762600,  729444,  699050,  671088, 645277, 621378, 599186,
  578524,  559240,  541200
]

/-- Every literal in `divlookup19[0..18]` equals `divlookup (i + 12)`. -/
theorem divlookup19_correct :
    ∀ i : Fin 19, cppDivlookup19[i.val]! = divlookup (i.val + 12) := by
  decide

end WeightedAverageProof
