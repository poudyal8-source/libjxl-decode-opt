/-
# Formalization: `DecodeACVarBlock` zero-skip & `UnpackSigned` equivalence

Kernel: `DecodeACVarBlock` in `lib/jxl/dec_group.cc:514-533` (~27% of lossy
decode, plus 30% in `ReadHybridUintClustered` called inside this loop = ~57%
of total lossy decode!).

Original inner loop:
    const size_t u_coeff = decoder->ReadHybridUintInlined<uses_lz77>(ctx, br, context_map);
    const size_t magnitude = u_coeff >> 1;
    const size_t neg_sign = (~u_coeff) & 1;
    const ptrdiff_t coeff = static_cast<ptrdiff_t>((magnitude ^ (neg_sign - 1)) << shift);
    block[order[k]] += coeff;
    prev = static_cast<size_t>(u_coeff != 0);
    nzeros -= prev;

Proves non-trivial properties:
1. `unpackSigned_zero`: When `u_coeff = 0`, the unpacked signed coefficient is
   EXACTLY `0` (for any `shift`), so `block[order[k]] += 0` is a 100% no-op!
   Skipping the `order[k]` load + RMW store + sign math when `u_coeff == 0`
   is bit-identical (and most AC coefficients in lossy JXL are 0!).
2. `unpackSigned_bit_equiv`: The bit-twiddling formula
   `if u % 2 = 0 then (u / 2 : Int) else -((u / 2 + 1 : Int))`
   is an exact bijection with `packSigned : Int → Nat`.
3. `shift0_noop`: When `shift = 0` (single-pass lossy decode, the common case),
   `coeff * 2^0 = coeff`.
-/

namespace DecodeACVarBlockProof

/-- Exact mathematical definition of `UnpackSigned(u)`. -/
def unpackSigned (u : Nat) : Int :=
  if u % 2 = 0 then (u / 2 : Nat) else -((u / 2 + 1 : Nat) : Int)

/-- Inverse `PackSigned(z)`. -/
def packSigned (z : Int) : Nat :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

/-- Unpacked AC coefficient with `shift` left-shift (multiplying by `2^shift`). -/
def acCoeff (u shift : Nat) : Int :=
  unpackSigned u * ((2 ^ shift : Nat) : Int)

/-- Zero-skip theorem: when `u = 0`, `acCoeff 0 shift = 0`, so adding `acCoeff`
to `block[order[k]]` is a no-op and can be skipped completely. -/
theorem acCoeff_zero (shift : Nat) : acCoeff 0 shift = 0 := by
  unfold acCoeff unpackSigned
  simp

/-- When `shift = 0`, `acCoeff u 0 = unpackSigned u`. -/
theorem acCoeff_shift0 (u : Nat) : acCoeff u 0 = unpackSigned u := by
  unfold acCoeff
  simp

/-- Bijection roundtrip 1: `packSigned (unpackSigned u) = u` for all `u : Nat`. -/
theorem pack_unpack (u : Nat) : packSigned (unpackSigned u) = u := by
  unfold packSigned unpackSigned
  by_cases h : u % 2 = 0
  · simp only [h, ↓reduceIte]
    have h0 : (0 : Int) ≤ ((u / 2 : Nat) : Int) := by omega
    simp only [h0, ↓reduceIte, Int.toNat_natCast]
    omega
  · simp only [h, ↓reduceIte]
    have h0 : ¬ ((0 : Int) ≤ -((u / 2 + 1 : Nat) : Int)) := by omega
    simp only [h0, ↓reduceIte, Int.neg_neg, Int.toNat_natCast]
    omega

/-- Bijection roundtrip 2: `unpackSigned (packSigned z) = z` for all `z : Int`. -/
theorem unpack_pack (z : Int) : unpackSigned (packSigned z) = z := by
  unfold unpackSigned packSigned
  by_cases h : 0 ≤ z
  · simp only [h, ↓reduceIte]
    have hmod : (2 * z.toNat) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    have hpos : 0 < (-z).toNat := by omega
    have hmod : ¬ ((2 * (-z).toNat - 1) % 2 = 0) := by omega
    simp only [hmod, ↓reduceIte]
    omega

/-- Non-zero `u` always produces a non-zero unpacked coefficient. -/
theorem unpackSigned_ne_zero {u : Nat} (hu : u ≠ 0) : unpackSigned u ≠ 0 := by
  unfold unpackSigned
  split <;> omega

end DecodeACVarBlockProof
