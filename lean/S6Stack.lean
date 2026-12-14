/- S6_hardened: Lean 4.36 composition proof for the unified
   S6 + J07(split-prefetch) stack on S5 (J01 + J02 + J06b + J13 + J07),
   with the adversarial-audit fixes: `packEntry_fields` and
   `normalize_shift_equiv` proved by bit extensionality / simp / omega,
   `oldClampedGrad` (original ternary) proved equal to `clampedGrad` by
   omega, unconditional `ansStep32_mod_eq`, and `lookup32_equiv`,
   `hybridValue_lsb0`, and `cur_prev_disjoint` included in
   `stack_S6_composition`.
   Components, each proved in its own namespace below:
   - J07: 32-bit ANS update never wraps, branchless normalize equals the
     ternary refill, Lookup32 unpacking equals the structured lookup.
   - J06b: uniform HybridUintConfig decode equals per-context decode,
     including the exact (4,2,0) and (4,1,0) specializations.
   - J01: default weighted-predictor coefficients fast forms equal the
     generic forms for all integers (floor shifts).
   - J02: interior row-pointer indices equal the generic indices under
     the encoding-loop precondition, and the half rows are disjoint.
   - J13: int64 clamped gradient equals the median clamp form.
   `stack_S6_composition` bundles all of these into one conjunction. -/


namespace J07AnsAlias32BitProof

/-- Required exact no-wrap statement for the 32-bit ANS state update. -/
theorem ans_state_update_no_wrap :
    ∀ s : UInt32, ∀ f o : Nat, f ≤ 4096 → o < 4096 →
      (s.toNat / 4096) * f + o < 2 ^ 32 := by
  intro s f o hf ho
  have hs : s.toNat < 2 ^ 32 := UInt32.toNat_lt s
  have hdiv : s.toNat / 4096 < 2 ^ 20 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)]
    have hpow : 2 ^ 20 * 4096 = 2 ^ 32 := by rfl
    omega
  have hmul : (s.toNat / 4096) * f ≤ (2 ^ 20 - 1) * 4096 :=
    Nat.mul_le_mul (by omega : s.toNat / 4096 ≤ 2 ^ 20 - 1) hf
  have hval : (2 ^ 20 - 1) * 4096 = 2 ^ 32 - 4096 := by rfl
  omega

/-- The bound is tight: attained at `s = 2^32 - 1`, `f = 4096`, `o = 4095`. -/
theorem ans_state_update_tight :
    ∃ s : UInt32, ∃ f o : Nat, f ≤ 4096 ∧ o < 4096 ∧
      (s.toNat / 4096) * f + o = 2 ^ 32 - 1 := by
  refine ⟨0xFFFFFFFF, 4096, 4095, ?_, ?_, ?_⟩ <;> decide

/-- ANS state update computed entirely in `UInt32` (`dec_ans.h`). -/
def ansStep32 (st freq offset : UInt32) : UInt32 :=
  freq * (st >>> 12) + offset

/-- `UInt32` evaluation of `ansStep32` equals the natural-number update:
no wrap / truncation occurs under `freq ≤ 4096`, `offset < 4096`. -/
theorem ansStep32_toNat (st freq offset : UInt32)
    (hf : freq.toNat ≤ 4096) (ho : offset.toNat < 4096) :
    (ansStep32 st freq offset).toNat =
      freq.toNat * (st.toNat / 4096) + offset.toNat := by
  have hbound := ans_state_update_no_wrap st freq.toNat offset.toNat hf ho
  have hshift : (st >>> 12).toNat = st.toNat / 4096 := by
    simp [Nat.shiftRight_eq_div_pow]
  have hsum : freq.toNat * (st.toNat / 4096) + offset.toNat < 2 ^ 32 := by
    rw [Nat.mul_comm freq.toNat (st.toNat / 4096)]
    exact hbound
  have hprod : freq.toNat * (st.toNat / 4096) < 2 ^ 32 := by omega
  unfold ansStep32
  rw [UInt32.toNat_add, UInt32.toNat_mul, hshift,
    Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hsum]

/-- Unconditional mod-2^32 form of the 32-bit ANS state update: for all
`UInt32` inputs (no `freq ≤ 4096` assumption needed), the `UInt32`
multiply-add equals the natural-number update reduced mod `2^32`. -/
theorem ansStep32_mod_eq : ∀ s f o : UInt32,
    (ansStep32 s f o).toNat =
      (f.toNat * (s.toNat / 4096) + o.toNat) % 2 ^ 32 := by
  intro s f o
  have hshift : (s >>> 12).toNat = s.toNat / 4096 := by
    simp [Nat.shiftRight_eq_div_pow]
  unfold ansStep32
  rw [UInt32.toNat_add, UInt32.toNat_mul, hshift]
  omega

/-- Exact final-state constant: `ANS_SIGNATURE (0x13) << 16 = 0x130000`. -/
theorem ans_signature_shift : ((0x13 : UInt32) <<< 16) = 0x130000 := by
  decide

/-- Branchless shift/mask normalize from patched `ReadHybridUintANSLocal`:
returns `(new_state, bits_consumed)`. -/
def normalizeShift32 (st refill16 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let shift : BitVec 32 := if st < (65536#32) then (16#32) else (0#32)
  (((st <<< shift) ||| (refill16 &&& (0 - (shift >>> 4)))), shift)

/-- Original ternary normalize: refill 16 bits iff `st < 2^16`. -/
def normalizeTernary32 (st refill16 : BitVec 32) : BitVec 32 × BitVec 32 :=
  if st < (65536#32) then
    (((st <<< 16) ||| refill16), (16#32))
  else
    (st, (0#32))

/-- The shift/mask normalize is exactly the ternary refill semantics. -/
theorem normalize_shift_equiv (st refill16 : BitVec 32) :
    J07AnsAlias32BitProof.normalizeShift32 st refill16 = J07AnsAlias32BitProof.normalizeTernary32 st refill16 := by
  by_cases h : st < (65536#32)
  · simp only [normalizeShift32, normalizeTernary32, h, ite_true]
    have hmask : (0 - ((16#32) >>> 4)) = BitVec.allOnes 32 := by decide
    rw [hmask, BitVec.and_allOnes]
    rfl
  · simp only [normalizeShift32, normalizeTernary32, h, ite_false]
    simp

/-- `AliasTable::Entry` fields, in packed declaration order. -/
structure Entry where
  cutoff : BitVec 8
  rightValue : BitVec 8
  freq0 : BitVec 16
  offsets1 : BitVec 16
  freq1XorFreq0 : BitVec 16
deriving DecidableEq, Repr

/-- Little-endian packed 64-bit entry word word-for-word as in the C++:
`cutoff | right_value<<8 | freq0<<16 | offsets1<<32 | fx<<48`. -/
def packEntry (e : Entry) : BitVec 64 :=
  e.freq1XorFreq0.zeroExtend 64 <<< 48 |||
  e.offsets1.zeroExtend 64 <<< 32 |||
  e.freq0.zeroExtend 64 <<< 16 |||
  e.rightValue.zeroExtend 64 <<< 8 |||
  e.cutoff.zeroExtend 64

/-- All five packed fields extract back to the structure fields.
Proved per bit by `BitVec` extensionality: the bit index ranges over
`< 8` or `< 16`, so omega enumerates it and simp evaluates the
`getLsbD` shift/or/truncate expressions at each concrete index. -/
theorem packEntry_fields (e : Entry) :
    (packEntry e).truncate 8 = e.cutoff ∧
    ((packEntry e) >>> 8).truncate 8 = e.rightValue ∧
    ((packEntry e) >>> 16).truncate 16 = e.freq0 ∧
    ((packEntry e) >>> 32).truncate 16 = e.offsets1 ∧
    ((packEntry e) >>> 48).truncate 16 = e.freq1XorFreq0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i hi
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [packEntry]
  · ext i hi
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [packEntry]
  · ext i hi
    have hi16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
        i = 14 ∨ i = 15 := by omega
    rcases hi16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [packEntry]
  · ext i hi
    have hi16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
        i = 14 ∨ i = 15 := by omega
    rcases hi16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [packEntry]
  · ext i hi
    have hi16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
        i = 14 ∨ i = 15 := by omega
    rcases hi16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [packEntry]

/-- `Lookup32` core on already-computed `(i, pos)`, in `BitVec 32`
(= C++ `uint32_t` arithmetic): packed-word extracts, CMOV-style
conditional zeroing of `offsets1`/`freq1_xor_freq0`, XOR freq select.
(`(cond >>> 48)` in C++ is ≤ `0xFFFF`, i.e. `truncate 16` here.) -/
def lookup32Core (e : Entry) (i pos : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 :=
  let w := packEntry e
  let cutoff : BitVec 32 := (w.truncate 8).zeroExtend 32
  let rightValue : BitVec 32 := ((w >>> 8).truncate 8).zeroExtend 32
  let freq0 : BitVec 32 := ((w >>> 16).truncate 16).zeroExtend 32
  let greater := pos ≥ cutoff
  let cond : BitVec 64 := if greater then w else 0
  let offsets1Or0 : BitVec 32 := ((cond >>> 32).truncate 16).zeroExtend 32
  let freq1XorFreq0Or0 : BitVec 32 := ((cond >>> 48).truncate 16).zeroExtend 32
  ((if greater then rightValue else i),
   offsets1Or0 + pos,
   freq0 ^^^ freq1XorFreq0Or0)

/-- Structured (field-access) reference: the non-packed `Lookup` semantics. -/
def lookupRefCore (e : Entry) (i pos : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 :=
  let greater := pos ≥ e.cutoff.zeroExtend 32
  let freq1 : BitVec 16 := e.freq0 ^^^ e.freq1XorFreq0
  ((if greater then e.rightValue.zeroExtend 32 else i),
   ((if greater then e.offsets1.zeroExtend 32 else (0#32)) + pos),
   (if greater then freq1.zeroExtend 32 else e.freq0.zeroExtend 32))

/-- Exact equivalence of `Lookup32` bit-unpacking against `Entry` fields. -/
theorem lookup32Core_equiv (e : Entry) (i pos : BitVec 32) :
    lookup32Core e i pos = lookupRefCore e i pos := by
  obtain ⟨hcut, hright, hfreq0, hoff, hfx⟩ := packEntry_fields e
  have hzx : ∀ a b : BitVec 16,
      (a ^^^ b).zeroExtend 32 = a.zeroExtend 32 ^^^ b.zeroExtend 32 := by
    intro a b
    simp
  by_cases hg : pos ≥ e.cutoff.zeroExtend 32
  · have hg' : pos ≥ ((packEntry e).truncate 8).zeroExtend 32 := by
      rwa [hcut]
    simp [lookup32Core, lookupRefCore, hg, hg', hright, hfreq0, hoff, hfx, hzx]
  · have hg' : ¬ pos ≥ ((packEntry e).truncate 8).zeroExtend 32 := by
      rwa [hcut]
    simp [lookup32Core, lookupRefCore, hg, hg', hfreq0]

/-- Full `Lookup32` signature level: `i = value >> log_entry_size`,
`pos = value & entry_size_minus_1` (all `uint32_t`). -/
def lookup32 (e : Entry) (value logEntrySize entrySizeMinus1 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 :=
  lookup32Core e (value >>> logEntrySize) (value &&& entrySizeMinus1)

def lookupRef32 (e : Entry) (value logEntrySize entrySizeMinus1 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 :=
  lookupRefCore e (value >>> logEntrySize) (value &&& entrySizeMinus1)

/-- `Lookup32` at full signature level equals the structured reference. -/
theorem lookup32_equiv (e : Entry) (value logEntrySize entrySizeMinus1 : BitVec 32) :
    lookup32 e value logEntrySize entrySizeMinus1 =
      lookupRef32 e value logEntrySize entrySizeMinus1 :=
  lookup32Core_equiv e _ _

end J07AnsAlias32BitProof

/-
# J06b: uniform `HybridUintConfig` specialization for `ANSSymbolReader`

Model of the hybrid-uint arithmetic in `lib/jxl/dec_ans.h`
(`HybridNbits` / `HybridValue` / the token < split_token fast path of
`ReadHybridUintANSLocal`), over unbounded `Nat` (the C++ `uint32_t` cast of
the result preserves these equalities, and for valid configs the
precomputed C++ fields `split_exp_minus_msb_lsb` / `msb_plus_lsb` /
`msb_bit` / `msb_mask` equal the expressions used here).

Proves:
1. `uniform_decode_eq`: if every per-histogram config equals a single
   config `c`, decoding with `cfgs ctx` is identical to decoding with `c`
   (so the J06b stored-uniform-config path may replace `configs[ctx]`).
2. `decode420_eq` / `decode410_eq`: the exact (4,2,0) and (4,1,0)
   specialized bit formulas used in the patch equal the generic
   `HybridNbits` + `HybridValue` decode for all tokens and bit streams.
3. `hybridNbits_le_31`: the `& 31u` mask bound (shifts stay < 32 even on
   malformed tokens), and `hybridValue_lsb0`, the generic lsb==0 body
   simplification behind the J06 `kLsbZero` path.
-/

namespace J06bUniformCfg

/-- A `HybridUintConfig` as four natural numbers. -/
structure Cfg where
  splitExp : Nat
  splitTok : Nat
  msb : Nat
  lsb : Nat
deriving DecidableEq

/-- `ANSSymbolReader::HybridNbits`, including the `& 31u` mask. -/
def hybridNbits (c : Cfg) (tok : Nat) : Nat :=
  (c.splitExp - (c.msb + c.lsb) + ((tok - c.splitTok) >>> (c.msb + c.lsb))) &&& 31

/-- `ANSSymbolReader::HybridValue` body (pre-cast `size_t` result). -/
def hybridValue (c : Cfg) (tok nbits bits : Nat) : Nat :=
  let low := tok &&& ((1 <<< c.lsb) - 1)
  let tok' := tok >>> c.lsb
  (((((1 <<< c.msb) ||| (tok' &&& ((1 <<< c.msb) - 1))) <<< nbits) ||| bits)
    <<< c.lsb) ||| low

/-- Generic decode: fast path for `tok < splitTok`, else hybrid body. -/
def decode (c : Cfg) (tok bits : Nat) : Nat :=
  if tok < c.splitTok then tok
  else hybridValue c tok (hybridNbits c tok) bits

/-- Required uniform-config specialization equivalence. -/
theorem uniform_decode_eq :
    ∀ (cfgs : Nat → Cfg) (c : Cfg), (∀ i, cfgs i = c) →
      ∀ (ctx tok bits : Nat), decode (cfgs ctx) tok bits = decode c tok bits := by
  intro cfgs c hc ctx tok bits
  rw [hc ctx]

/-- The masked nbits bound: `nbits & 31 ≤ 31` for every config and token. -/
theorem hybridNbits_le_31 (c : Cfg) (tok : Nat) : hybridNbits c tok ≤ 31 :=
  Nat.and_le_right

/-- Fast path: tokens below `splitTok` decode to themselves. -/
theorem decode_lt_splitTok {c : Cfg} {tok bits : Nat}
    (h : tok < c.splitTok) : decode c tok bits = tok := by
  unfold decode
  rw [ite_eq_left h]

/-- Slow path: tokens at or above `splitTok` take the hybrid body. -/
theorem decode_not_lt_splitTok {c : Cfg} {tok bits : Nat}
    (h : ¬ tok < c.splitTok) :
    decode c tok bits = hybridValue c tok (hybridNbits c tok) bits := by
  unfold decode
  rw [ite_eq_right h]

/-- Generic lsb==0 body simplification (the `kUniformLsb0` / J06 path). -/
theorem hybridValue_lsb0 (splitExp splitTok msb tok nbits bits : Nat) :
    hybridValue ⟨splitExp, splitTok, msb, 0⟩ tok nbits bits =
      (((1 <<< msb) ||| (tok &&& ((1 <<< msb) - 1))) <<< nbits) ||| bits := by
  unfold hybridValue
  simp

/-- The common (split_exponent=4, msb_in_token=2, lsb_in_token=0) config. -/
def cfg420 : Cfg := ⟨4, 16, 2, 0⟩

/-- Specialized nbits for (4,2,0): `(2 + ((tok - 16) >>> 2)) &&& 31`. -/
def nbits420 (tok : Nat) : Nat := (2 + ((tok - 16) >>> 2)) &&& 31

/-- Specialized value for (4,2,0): `((4 ||| (tok &&& 3)) <<< nbits) ||| bits`. -/
def value420 (tok nbits bits : Nat) : Nat :=
  (((4 ||| (tok &&& 3)) <<< nbits) ||| bits)

/-- Specialized (4,2,0) decode, exactly as in the patch. -/
def decode420 (tok bits : Nat) : Nat :=
  if tok < 16 then tok else value420 tok (nbits420 tok) bits

theorem hybridNbits420 (tok : Nat) : hybridNbits cfg420 tok = nbits420 tok := by
  rfl

theorem hybridValue420 (tok nbits bits : Nat) :
    hybridValue cfg420 tok nbits bits = value420 tok nbits bits := by
  unfold hybridValue value420 cfg420
  simp

/-- Exact (4,2,0) formula equals generic HybridNbits + HybridValue decode. -/
theorem decode420_eq (tok bits : Nat) :
    decode420 tok bits = decode cfg420 tok bits := by
  by_cases h : tok < 16
  · have h1 : decode420 tok bits = tok := by
      unfold decode420
      rw [ite_eq_left h]
    have h2 : decode cfg420 tok bits = tok := decode_lt_splitTok h
    rw [h1, h2]
  · have h1 : decode420 tok bits = value420 tok (nbits420 tok) bits := by
      unfold decode420
      rw [ite_eq_right h]
    have h2 : decode cfg420 tok bits =
        hybridValue cfg420 tok (hybridNbits cfg420 tok) bits :=
      decode_not_lt_splitTok h
    rw [h1, h2, hybridNbits420, hybridValue420]

/-- The common (split_exponent=4, msb_in_token=1, lsb_in_token=0) config. -/
def cfg410 : Cfg := ⟨4, 16, 1, 0⟩

/-- Specialized nbits for (4,1,0): `(3 + ((tok - 16) >>> 1)) &&& 31`. -/
def nbits410 (tok : Nat) : Nat := (3 + ((tok - 16) >>> 1)) &&& 31

/-- Specialized value for (4,1,0): `((2 ||| (tok &&& 1)) <<< nbits) ||| bits`. -/
def value410 (tok nbits bits : Nat) : Nat :=
  (((2 ||| (tok &&& 1)) <<< nbits) ||| bits)

/-- Specialized (4,1,0) decode, exactly as in the patch. -/
def decode410 (tok bits : Nat) : Nat :=
  if tok < 16 then tok else value410 tok (nbits410 tok) bits

theorem hybridNbits410 (tok : Nat) : hybridNbits cfg410 tok = nbits410 tok := by
  rfl

theorem hybridValue410 (tok nbits bits : Nat) :
    hybridValue cfg410 tok nbits bits = value410 tok nbits bits := by
  unfold hybridValue value410 cfg410
  simp

/-- Exact (4,1,0) formula equals generic HybridNbits + HybridValue decode. -/
theorem decode410_eq (tok bits : Nat) :
    decode410 tok bits = decode cfg410 tok bits := by
  by_cases h : tok < 16
  · have h1 : decode410 tok bits = tok := by
      unfold decode410
      rw [ite_eq_left h]
    have h2 : decode cfg410 tok bits = tok := decode_lt_splitTok h
    rw [h1, h2]
  · have h1 : decode410 tok bits = value410 tok (nbits410 tok) bits := by
      unfold decode410
      rw [ite_eq_right h]
    have h2 : decode cfg410 tok bits =
        hybridValue cfg410 tok (hybridNbits cfg410 tok) bits :=
      decode_not_lt_splitTok h
    rw [h1, h2, hybridNbits410, hybridValue410]

/-- Uniform (4,2,0) streams: per-context decode equals the specialized one. -/
theorem uniform420_decode_eq :
    ∀ (cfgs : Nat → Cfg), (∀ i, cfgs i = cfg420) →
      ∀ (ctx tok bits : Nat), decode (cfgs ctx) tok bits = decode420 tok bits := by
  intro cfgs hc ctx tok bits
  rw [uniform_decode_eq cfgs cfg420 hc ctx tok bits, decode420_eq]

/-- Uniform (4,1,0) streams: per-context decode equals the specialized one. -/
theorem uniform410_decode_eq :
    ∀ (cfgs : Nat → Cfg), (∀ i, cfgs i = cfg410) →
      ∀ (ctx tok bits : Nat), decode (cfgs ctx) tok bits = decode410 tok bits := by
  intro cfgs hc ctx tok bits
  rw [uniform_decode_eq cfgs cfg410 hc ctx tok bits, decode410_eq]

end J06bUniformCfg

-- J01_wp_default_header: formal verification of the default-coefficient
-- fast path in weighted::State::Predict (lib/jxl/modular/encoding/context_predict.h).
--
-- Model: all Int variables are the values *after* AddBits in Predict
-- (N, W, NE, NW, NN are the scaled neighbour pixels; teN/teW/teNE/teNW are
-- the stored neighbour errors). C++ arithmetic right shift on the signed
-- pixel_type_w (int64_t) is floor division by 2^k, i.e. Int.ediv by 2^k;
-- in Lean this is `Int.shiftRight` (>>>), linked to Int.ediv below by
-- Int.shiftRight_eq_div_pow. Coefficients are the defaults
-- p1C = 16, p2C = 10, p3Ca = p3Cb = p3Cc = 7, p3Cd = p3Ce = 0.
-- No Mathlib: core Lean 4.36 only.

namespace J01WpDefaultHeader

/-- C++ `(x >> 1)` == floor(x / 2) == Int.ediv x 2. -/
theorem shiftRight_one_eq_ediv_two (x : Int) :
    Int.shiftRight x 1 = Int.ediv x 2 := by
  rw [← Int.shiftRight_eq, Int.shiftRight_eq_div_pow]
  rfl

/-- C++ `(x >> 4)` == floor(x / 16) == Int.ediv x 16. -/
theorem shiftRight_four_eq_ediv_sixteen (x : Int) :
    Int.shiftRight x 4 = Int.ediv x 16 := by
  rw [← Int.shiftRight_eq, Int.shiftRight_eq_div_pow]
  rfl

/-- C++ `(x >> 5)` == floor(x / 32) == Int.ediv x 32. -/
theorem shiftRight_five_eq_ediv_thirtytwo (x : Int) :
    Int.shiftRight x 5 = Int.ediv x 32 := by
  rw [← Int.shiftRight_eq, Int.shiftRight_eq_div_pow]
  rfl

/-- Generic prediction[1]: N - (((teN + teW + teNE) * p1C) >> 5), p1C = 16. -/
def pred1_generic (teN teW teNE _teNW N _W _NE _NW _NN : Int) : Int :=
  N - (((teN + teW + teNE) * 16) >>> 5)

/-- Fast prediction[1] with defaults: N - ((teN + teW + teNE) >> 1).
    Since ((x * 16) >> 5) = floor(16x / 32) = floor(x / 2) = (x >> 1)
    for every integer x, including negatives (floor division). -/
def pred1_fast (teN teW teNE _teNW N _W _NE _NW _NN : Int) : Int :=
  N - ((teN + teW + teNE) >>> 1)

/-- Generic prediction[2]: W - (((teN + teW + teNW) * p2C) >> 5), p2C = 10. -/
def pred2_generic (teN teW _teNE teNW _N W _NE _NW _NN : Int) : Int :=
  W - (((teN + teW + teNW) * 10) >>> 5)

/-- Fast prediction[2] with defaults: W - (((teN + teW + teNW) * 5) >> 4).
    Since ((x * 10) >> 5) = floor(10x / 32) = floor(5x / 16) = ((x * 5) >> 4)
    for every integer x, including negatives. -/
def pred2_fast (teN teW _teNE teNW _N W _NE _NW _NN : Int) : Int :=
  W - (((teN + teW + teNW) * 5) >>> 4)

/-- Generic prediction[3] with p3Ca = p3Cb = p3Cc = 7, p3Cd = p3Ce = 0:
    N - ((teNW*7 + teN*7 + teNE*7 + (NN-N)*0 + (NW-W)*0) >> 5).
    The NN/NW pixel terms vanish, but teNW (error at NW) does not. -/
def pred3_generic (teN _teW teNE teNW N W _NE NW NN : Int) : Int :=
  N - ((teNW * 7 + teN * 7 + teNE * 7 + (NN - N) * 0 + (NW - W) * 0) >>> 5)

/-- Fast prediction[3] with defaults: N - (((teNW + teN + teNE) * 7) >> 5).
    The numerator is identical by distributivity (7a+7b+7c = 7(a+b+c)), and
    the >> 5 is unchanged, so this holds for all integers. -/
def pred3_fast (teN _teW teNE teNW N _W _NE _NW _NN : Int) : Int :=
  N - (((teNW + teN + teNE) * 7) >>> 5)

theorem pred1_fast_eq_pred1_generic
    (teN teW teNE teNW N W NE NW NN : Int) :
    pred1_fast teN teW teNE teNW N W NE NW NN =
      pred1_generic teN teW teNE teNW N W NE NW NN := by
  simp only [pred1_fast, pred1_generic, Int.shiftRight_eq_div_pow]
  omega

theorem pred2_fast_eq_pred2_generic
    (teN teW teNE teNW N W NE NW NN : Int) :
    pred2_fast teN teW teNE teNW N W NE NW NN =
      pred2_generic teN teW teNE teNW N W NE NW NN := by
  simp only [pred2_fast, pred2_generic, Int.shiftRight_eq_div_pow]
  omega

theorem pred3_fast_eq_pred3_generic
    (teN teW teNE teNW N W NE NW NN : Int) :
    pred3_fast teN teW teNE teNW N W NE NW NN =
      pred3_generic teN teW teNE teNW N W NE NW NN := by
  simp only [pred3_fast, pred3_generic, Int.shiftRight_eq_div_pow]
  omega

end J01WpDefaultHeader

namespace I2Interior

-- J02_wp_interior_ptrs: index model for the weighted-predictor interior path.
--
-- Generic C++ (weighted::State::Predict / UpdateErrors):
--   cur_row = y & 1 ? 0 : xsize + 2;  prev_row = y & 1 ? xsize + 2 : 0
--   pos_N = prev_row + x
--   pos_NE = x < xsize - 1 ? pos_N + 1 : pos_N
--   pos_NW = x > 0 ? pos_N - 1 : pos_N
--   teW index = cur_row + x - 1          (guarded by x == 0 in the value)
-- Interior C++ (kInterior = true, row pointers hoisted once per row):
--   pe_prev[i][x - 1], pe_prev[i][x], pe_prev[i][x + 1]  (base prev_row)
--   err_cur[x - 1], err_prev[x - 1], err_prev[x], err_prev[x + 1]
--   pe_prev[i][x + 1] += err             (base prev_row, offset x + 1)

def cur_row (y xsize : Nat) : Nat :=
  if y &&& 1 = 1 then 0 else xsize + 2

def prev_row (y xsize : Nat) : Nat :=
  if y &&& 1 = 1 then xsize + 2 else 0

def pos_N_generic (x y xsize : Nat) : Nat :=
  prev_row y xsize + x

def pos_NE_generic (x y xsize : Nat) : Nat :=
  if x < xsize - 1 then pos_N_generic x y xsize + 1 else pos_N_generic x y xsize

def pos_NW_generic (x y xsize : Nat) : Nat :=
  if 0 < x then pos_N_generic x y xsize - 1 else pos_N_generic x y xsize

def teW_idx_generic (x y xsize : Nat) : Nat :=
  if x = 0 then 0 else cur_row y xsize + x - 1

def pos_N_interior (x y xsize : Nat) : Nat :=
  prev_row y xsize + x

def pos_NE_interior (x y xsize : Nat) : Nat :=
  prev_row y xsize + (x + 1)

def pos_NW_interior (x y xsize : Nat) : Nat :=
  prev_row y xsize + (x - 1)

def teW_idx_interior (x y xsize : Nat) : Nat :=
  cur_row y xsize + (x - 1)

/-- The C++ test `y & 1` is the low bit, i.e. `y % 2` for naturals. -/
theorem land_one_eq_mod_two (y : Nat) : (y &&& 1) = y % 2 :=
  Nat.and_one_is_mod y

theorem cur_row_of_odd {y xsize : Nat} (h : y % 2 = 1) :
    cur_row y xsize = 0 := by
  simp [cur_row, Nat.and_one_is_mod, h]

theorem cur_row_of_even {y xsize : Nat} (h : y % 2 ≠ 1) :
    cur_row y xsize = xsize + 2 := by
  simp [cur_row, Nat.and_one_is_mod, h]

theorem prev_row_of_odd {y xsize : Nat} (h : y % 2 = 1) :
    prev_row y xsize = xsize + 2 := by
  simp [prev_row, Nat.and_one_is_mod, h]

theorem prev_row_of_even {y xsize : Nat} (h : y % 2 ≠ 1) :
    prev_row y xsize = 0 := by
  simp [prev_row, Nat.and_one_is_mod, h]

theorem cur_row_add_prev_row (y xsize : Nat) :
    cur_row y xsize + prev_row y xsize = xsize + 2 := by
  by_cases h : y % 2 = 1
  · rw [cur_row_of_odd h, prev_row_of_odd h]; omega
  · rw [cur_row_of_even h, prev_row_of_even h]

/-- Interior and generic `pos_N` agree unconditionally. -/
theorem pos_N_interior_eq_generic (x y xsize : Nat) :
    pos_N_interior x y xsize = pos_N_generic x y xsize :=
  rfl

/-- Under the interior precondition the NE guard `x < xsize - 1` holds,
    so `pos_NE` is `pos_N + 1` in both paths. -/
theorem pos_NE_interior_eq_generic (x y xsize : Nat)
    (_hx : 0 < x) (hx1 : x + 1 < xsize) :
    pos_NE_interior x y xsize = pos_NE_generic x y xsize := by
  have h : x < xsize - 1 := by omega
  unfold pos_NE_interior pos_NE_generic pos_N_generic
  rw [ite_eq_left h]; omega

/-- Under the interior precondition the NW guard `x > 0` holds,
    so `pos_NW` is `pos_N - 1 = prev_row + (x - 1)` in both paths. -/
theorem pos_NW_interior_eq_generic (x y xsize : Nat)
    (hx : 0 < x) (_hx1 : x + 1 < xsize) :
    pos_NW_interior x y xsize = pos_NW_generic x y xsize := by
  unfold pos_NW_interior pos_NW_generic pos_N_generic
  rw [ite_eq_left hx]; omega

/-- Under the interior precondition the W-error index is
    `cur_row + (x - 1)` in both paths (no `x == 0` case). -/
theorem teW_idx_interior_eq_generic (x y xsize : Nat)
    (hx : 0 < x) (_hx1 : x + 1 < xsize) :
    teW_idx_interior x y xsize = teW_idx_generic x y xsize := by
  have hx0 : x ≠ 0 := by omega
  unfold teW_idx_interior teW_idx_generic
  rw [ite_eq_right hx0]; omega

/-- Bundled form: all four interior indices equal the generic indices
    whenever `0 < x` and `x + 1 < xsize`. -/
theorem interior_indices_eq_generic (x y xsize : Nat)
    (hx : 0 < x) (hx1 : x + 1 < xsize) :
    (pos_N_interior x y xsize, pos_NE_interior x y xsize,
     pos_NW_interior x y xsize, teW_idx_interior x y xsize) =
    (pos_N_generic x y xsize, pos_NE_generic x y xsize,
     pos_NW_generic x y xsize, teW_idx_generic x y xsize) := by
  rw [pos_N_interior_eq_generic x y xsize,
      pos_NE_interior_eq_generic x y xsize hx hx1,
      pos_NW_interior_eq_generic x y xsize hx hx1,
      teW_idx_interior_eq_generic x y xsize hx hx1]

/-- Membership in a half-row range `[lo, lo + len)`. -/
def in_half_row (lo len k : Nat) : Prop :=
  lo ≤ k ∧ k < lo + len

/-- The current and previous half rows are disjoint ranges. -/
theorem cur_prev_disjoint (y xsize k : Nat) :
    in_half_row (cur_row y xsize) (xsize + 2) k →
    ¬ in_half_row (prev_row y xsize) (xsize + 2) k := by
  intro hcur hprev
  unfold in_half_row at hcur hprev
  by_cases hodd : y % 2 = 1
  · rw [cur_row_of_odd hodd] at hcur
    rw [prev_row_of_odd hodd] at hprev
    omega
  · rw [cur_row_of_even hodd] at hcur
    rw [prev_row_of_even hodd] at hprev
    omega

/-- Bundled form: no index lies in both half rows. Each
    `pred_errors[i]` has length `2 * (xsize + 2)`; `pe_cur` covers the
    first half and `pe_prev` the second (order swapped by row parity),
    so restrict-qualified accesses through them cannot alias. -/
theorem cur_prev_ranges_disjoint (y xsize k : Nat) :
    ¬ (in_half_row (cur_row y xsize) (xsize + 2) k ∧
       in_half_row (prev_row y xsize) (xsize + 2) k) := by
  intro h
  exact cur_prev_disjoint y xsize k h.1 h.2

/-- The NE update target `prev_row + x + 1` (as in
    `pe_prev[i][x + 1] += err`) is in bounds under the precondition. -/
theorem prev_row_add_x_add_one_lt (x y xsize : Nat)
    (hx1 : x + 1 < xsize) :
    prev_row y xsize + x + 1 < 2 * (xsize + 2) := by
  by_cases hodd : y % 2 = 1
  · rw [prev_row_of_odd hodd]; omega
  · rw [prev_row_of_even hodd]; omega

/-- Same bound for the row-pointer offset form `prev_row + (x + 1)`. -/
theorem prev_row_add_offset_x_add_one_lt (x y xsize : Nat)
    (hx1 : x + 1 < xsize) :
    prev_row y xsize + (x + 1) < 2 * (xsize + 2) := by
  have h := prev_row_add_x_add_one_lt x y xsize hx1
  omega

/-- Every index touched by the interior path is in bounds. -/
theorem interior_indices_in_bounds (x y xsize : Nat)
    (hx : 0 < x) (hx1 : x + 1 < xsize) :
    prev_row y xsize + (x - 1) < 2 * (xsize + 2) ∧
    prev_row y xsize + x < 2 * (xsize + 2) ∧
    prev_row y xsize + (x + 1) < 2 * (xsize + 2) ∧
    cur_row y xsize + (x - 1) < 2 * (xsize + 2) ∧
    cur_row y xsize + x < 2 * (xsize + 2) := by
  have hprev : prev_row y xsize ≤ xsize + 2 := by
    by_cases hodd : y % 2 = 1
    · rw [prev_row_of_odd hodd]; omega
    · rw [prev_row_of_even hodd]; omega
  have hcur : cur_row y xsize ≤ xsize + 2 := by
    by_cases hodd : y % 2 = 1
    · rw [cur_row_of_odd hodd]; omega
    · rw [cur_row_of_even hodd]; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- The encoding loop `for x = 2; x < w - 2; x++` under the guard
    `w > 8` satisfies the interior precondition `0 < x ∧ x + 1 < w`
    (in fact the stronger `x + 1 < w - 1`). -/
theorem interior_loop_precondition {w x : Nat}
    (hw : 8 < w) (hx0 : 2 ≤ x) (hx1 : x < w - 2) :
    0 < x ∧ x + 1 < w ∧ x + 1 < w - 1 := by
  omega

/-- Hence every iteration of that loop may use the interior indices. -/
theorem interior_loop_indices_eq_generic {w x y : Nat}
    (hw : 8 < w) (hx0 : 2 ≤ x) (hx1 : x < w - 2) :
    (pos_N_interior x y w, pos_NE_interior x y w,
     pos_NW_interior x y w, teW_idx_interior x y w) =
    (pos_N_generic x y w, pos_NE_generic x y w,
     pos_NW_generic x y w, teW_idx_generic x y w) := by
  obtain ⟨h0, h1, -⟩ := interior_loop_precondition hw hx0 hx1
  exact interior_indices_eq_generic x y w h0 h1

end I2Interior

namespace I2Grad

-- J13: formal model of the patched libjxl ClampedGradient (context_predict.h).
-- The C++ code computes, in pixel_type_w (int64_t):
--   grad = N + W - NW, m = min N W, M = max N W, result = max m (min M grad)
-- clampedGrad below mirrors those steps over mathematical integers.
-- The int64 non-overflow theorems show the int64 intermediate is faithful
-- for int32-range pixels, and the clamped result always fits int32.

def clampedGrad (N W NW : Int) : Int :=
  let m : Int := min N W
  let M : Int := max N W
  let grad : Int := N + W - NW
  max m (min M grad)

/-- Original (pre-patch) C++ ternary clamped gradient over mathematical
integers: with `m = min N W`, `M = max N W`, `g = N + W - NW`, the result
is `m` if `NW > M`, else `M` if `NW < m`, else `g`. -/
def oldClampedGrad (N W NW : Int) : Int :=
  let m := min N W
  let M := max N W
  let g := N + W - NW
  if NW > M then m else if NW < m then M else g

/-- The original ternary form equals the patched clamp form
(`clampedGrad`, i.e. `max (min N W) (min (max N W) (N + W - NW))`) for
all integers, by omega case analysis on the ternary conditions. -/
theorem oldClampedGrad_eq_clampedGrad :
    ∀ N W NW : Int, oldClampedGrad N W NW = clampedGrad N W NW := by
  intro N W NW
  show (if NW > max N W then min N W
        else if NW < min N W then max N W else N + W - NW) =
      max (min N W) (min (max N W) (N + W - NW))
  omega

-- Required equivalence: C++ clamp form equals the median-of-3 form
-- median(N, W, N + W - NW) written as max (min N W) (min (max N W) grad).
theorem clampedGrad_eq_clamp_median :
    ∀ N W NW : Int, clampedGrad N W NW =
      max (min N W) (min (max N W) (N + W - NW)) := by
  intro N W NW
  simp [clampedGrad]

-- The same median via the alternative sorting network.
theorem clampedGrad_eq_median_alt (N W NW : Int) :
    clampedGrad N W NW =
      min (max N W) (max (min N W) (N + W - NW)) := by
  show max (min N W) (min (max N W) (N + W - NW)) =
    min (max N W) (max (min N W) (N + W - NW))
  omega

theorem clampedGrad_ge_min (N W NW : Int) :
    min N W ≤ clampedGrad N W NW := by
  show min N W ≤ max (min N W) (min (max N W) (N + W - NW))
  omega

theorem clampedGrad_le_max (N W NW : Int) :
    clampedGrad N W NW ≤ max N W := by
  show max (min N W) (min (max N W) (N + W - NW)) ≤ max N W
  omega

-- NW at or below both neighbours: gradient overshoots, clamped to max.
theorem clampedGrad_eq_max_of_le (N W NW : Int) (h : NW ≤ min N W) :
    clampedGrad N W NW = max N W := by
  show max (min N W) (min (max N W) (N + W - NW)) = max N W
  omega

-- NW at or above both neighbours: gradient undershoots, clamped to min.
theorem clampedGrad_eq_min_of_ge (N W NW : Int) (h : max N W ≤ NW) :
    clampedGrad N W NW = min N W := by
  show max (min N W) (min (max N W) (N + W - NW)) = min N W
  omega

-- NW between the neighbours: the raw gradient is already in range.
theorem clampedGrad_eq_grad_of_between (N W NW : Int)
    (h1 : min N W ≤ NW) (h2 : NW ≤ max N W) :
    clampedGrad N W NW = N + W - NW := by
  show max (min N W) (min (max N W) (N + W - NW)) = N + W - NW
  omega

-- Int64 non-overflow bound for inputs with absolute value < 2^31, i.e.
-- -2147483648 < x < 2147483648 for each pixel. Then |N + W - NW| < 2^33,
-- far inside int64 range, while the clamped result stays within int32.
theorem grad_int64_bound (N W NW : Int)
    (hN1 : -2147483648 < N) (hN2 : N < 2147483648)
    (hW1 : -2147483648 < W) (hW2 : W < 2147483648)
    (hNW1 : -2147483648 < NW) (hNW2 : NW < 2147483648) :
    -8589934592 < N + W - NW ∧ N + W - NW < 8589934592 ∧
    -(9223372036854775808 : Int) ≤ N + W - NW ∧
    N + W - NW < 9223372036854775808 ∧
    -2147483648 < clampedGrad N W NW ∧ clampedGrad N W NW < 2147483648 ∧
    -2147483648 ≤ clampedGrad N W NW ∧
    clampedGrad N W NW ≤ 2147483647 := by
  show -8589934592 < N + W - NW ∧ N + W - NW < 8589934592 ∧
    -(9223372036854775808 : Int) ≤ N + W - NW ∧
    N + W - NW < 9223372036854775808 ∧
    -2147483648 < max (min N W) (min (max N W) (N + W - NW)) ∧
    max (min N W) (min (max N W) (N + W - NW)) < 2147483648 ∧
    -2147483648 ≤ max (min N W) (min (max N W) (N + W - NW)) ∧
    max (min N W) (min (max N W) (N + W - NW)) ≤ 2147483647
  omega

-- Same bound at the exact int32 endpoints, including -2147483648.
theorem grad_int64_bound_int32 (N W NW : Int)
    (hN1 : -2147483648 ≤ N) (hN2 : N ≤ 2147483647)
    (hW1 : -2147483648 ≤ W) (hW2 : W ≤ 2147483647)
    (hNW1 : -2147483648 ≤ NW) (hNW2 : NW ≤ 2147483647) :
    -6442450943 ≤ N + W - NW ∧ N + W - NW ≤ 6442450942 ∧
    -(9223372036854775808 : Int) ≤ N + W - NW ∧
    N + W - NW < 9223372036854775808 ∧
    -2147483648 ≤ clampedGrad N W NW ∧
    clampedGrad N W NW ≤ 2147483647 := by
  show -6442450943 ≤ N + W - NW ∧ N + W - NW ≤ 6442450942 ∧
    -(9223372036854775808 : Int) ≤ N + W - NW ∧
    N + W - NW < 9223372036854775808 ∧
    -2147483648 ≤ max (min N W) (min (max N W) (N + W - NW)) ∧
    max (min N W) (min (max N W) (N + W - NW)) ≤ 2147483647
  omega

end I2Grad

namespace I2StackComposition

theorem stack_S6_composition :
    (∀ s : UInt32, ∀ f o : Nat, f ≤ 4096 → o < 4096 →
      (s.toNat / 4096) * f + o < 2 ^ 32) ∧
    (∀ st refill16 : BitVec 32,
      J07AnsAlias32BitProof.normalizeShift32 st refill16 = J07AnsAlias32BitProof.normalizeTernary32 st refill16) ∧
    (∀ (cfgs : Nat → J06bUniformCfg.Cfg),
      (∀ i, cfgs i = J06bUniformCfg.cfg420) →
      ∀ (ctx tok bits : Nat),
        J06bUniformCfg.decode (cfgs ctx) tok bits =
          J06bUniformCfg.decode420 tok bits) ∧
    (∀ (cfgs : Nat → J06bUniformCfg.Cfg),
      (∀ i, cfgs i = J06bUniformCfg.cfg410) →
      ∀ (ctx tok bits : Nat),
        J06bUniformCfg.decode (cfgs ctx) tok bits =
          J06bUniformCfg.decode410 tok bits) ∧
    (∀ teN teW teNE teNW N W NE NW NN : Int,
      J01WpDefaultHeader.pred1_fast teN teW teNE teNW N W NE NW NN =
        J01WpDefaultHeader.pred1_generic teN teW teNE teNW N W NE NW NN ∧
      J01WpDefaultHeader.pred2_fast teN teW teNE teNW N W NE NW NN =
        J01WpDefaultHeader.pred2_generic teN teW teNE teNW N W NE NW NN ∧
      J01WpDefaultHeader.pred3_fast teN teW teNE teNW N W NE NW NN =
        J01WpDefaultHeader.pred3_generic teN teW teNE teNW N W NE NW NN) ∧
    (∀ {w x y : Nat}, 8 < w → 2 ≤ x → x < w - 2 →
      (I2Interior.pos_N_interior x y w, I2Interior.pos_NE_interior x y w,
       I2Interior.pos_NW_interior x y w, I2Interior.teW_idx_interior x y w) =
      (I2Interior.pos_N_generic x y w, I2Interior.pos_NE_generic x y w,
       I2Interior.pos_NW_generic x y w, I2Interior.teW_idx_generic x y w)) ∧
    (∀ N W NW : Int, I2Grad.clampedGrad N W NW =
      max (min N W) (min (max N W) (N + W - NW))) ∧
    (∀ N W NW : Int, I2Grad.oldClampedGrad N W NW =
      I2Grad.clampedGrad N W NW) ∧
    (∀ s f o : UInt32,
      (J07AnsAlias32BitProof.ansStep32 s f o).toNat =
        (f.toNat * (s.toNat / 4096) + o.toNat) % 2 ^ 32) ∧
    (∀ (e : J07AnsAlias32BitProof.Entry)
       (value logEntrySize entrySizeMinus1 : BitVec 32),
      J07AnsAlias32BitProof.lookup32 e value logEntrySize entrySizeMinus1 =
        J07AnsAlias32BitProof.lookupRef32 e value logEntrySize
          entrySizeMinus1) ∧
    (∀ (splitExp splitTok msb tok nbits bits : Nat),
      J06bUniformCfg.hybridValue ⟨splitExp, splitTok, msb, 0⟩ tok nbits bits =
        (((1 <<< msb) ||| (tok &&& ((1 <<< msb) - 1))) <<< nbits) |||
          bits) ∧
    (∀ (y xsize k : Nat),
      I2Interior.in_half_row (I2Interior.cur_row y xsize) (xsize + 2) k →
      ¬ I2Interior.in_half_row (I2Interior.prev_row y xsize) (xsize + 2)
        k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s f o hf ho
    exact J07AnsAlias32BitProof.ans_state_update_no_wrap s f o hf ho
  · intro st r
    exact J07AnsAlias32BitProof.normalize_shift_equiv st r
  · intro cfgs hc ctx tok bits
    exact J06bUniformCfg.uniform420_decode_eq cfgs hc ctx tok bits
  · intro cfgs hc ctx tok bits
    exact J06bUniformCfg.uniform410_decode_eq cfgs hc ctx tok bits
  · intro teN teW teNE teNW N W NE NW NN
    exact ⟨J01WpDefaultHeader.pred1_fast_eq_pred1_generic teN teW teNE teNW N W NE NW NN,
           J01WpDefaultHeader.pred2_fast_eq_pred2_generic teN teW teNE teNW N W NE NW NN,
           J01WpDefaultHeader.pred3_fast_eq_pred3_generic teN teW teNE teNW N W NE NW NN⟩
  · intro w x y hw hx0 hx1
    exact I2Interior.interior_loop_indices_eq_generic hw hx0 hx1
  · intro N W NW
    exact I2Grad.clampedGrad_eq_clamp_median N W NW
  · intro N W NW
    exact I2Grad.oldClampedGrad_eq_clampedGrad N W NW
  · intro s f o
    exact J07AnsAlias32BitProof.ansStep32_mod_eq s f o
  · intro e value logEntrySize entrySizeMinus1
    exact J07AnsAlias32BitProof.lookup32_equiv e value logEntrySize
      entrySizeMinus1
  · intro splitExp splitTok msb tok nbits bits
    exact J06bUniformCfg.hybridValue_lsb0 splitExp splitTok msb tok nbits
      bits
  · intro y xsize k
    exact I2Interior.cur_prev_disjoint y xsize k

end I2StackComposition
