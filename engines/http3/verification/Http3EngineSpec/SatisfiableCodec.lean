import QpackProtoSpec

/-!
# A QPACK codec meeting `Qpack.Interface.CodecObligations`

The QPACK protocol specification states what a codec proves
(`Qpack.Interface.CodecObligations`) but gives no witness. Its readers are
the specification's own parsers. Its writers are total: every encoder
instruction, every decoder instruction and every field section, for every
maximum table capacity, Required Insert Count and Base, must have an
encoding. This file shows that they do, with shortest integers and no
Huffman coding, and so that the obligations hold together.

RFC 9204 section 4.1.1 and RFC 7541 section 5.1 place no upper bound on a
prefixed integer; `Limits` only puts floors on what a decoder accepts, so
each encoding is read back under limits large enough for its own values.
-/

namespace Qpack
namespace Satisfiable

/-- Limits that accept every value and length up to `n`. -/
def wide (n : Nat) : Limits where
  maxValue := fun _ => n + 2 ^ 62
  maxOctets := fun _ => n + 9
  maxStringLength := n
  value_floor := fun _ => Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _)
  octets_floor := fun _ => Nat.le_add_left _ _

theorem toNat_small {k : Nat} (h : k < 256) : k.toUInt8.toNat = k := UInt8.toNat_ofNat_of_lt' h

theorem go_ne_nil : ∀ {f : Nat} (v : Nat), 0 < f → base128.go f v ≠ []
  | f + 1, v, _ => by
    unfold base128.go
    split <;> simp

theorem contBytes_cons (d : Nat) {l : List Nat} (h : l ≠ []) :
    contBytes (d :: l) = (d + 128).toUInt8 :: contBytes l := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- RFC 7541 section 5.1: the continuation octets of `w` read back as `w`. -/
theorem readIntCont_go (lim : Limits) (u : IntUse) :
    ∀ (f w acc m count : Nat) (rest : Bytes), w < f →
      acc + w * 2 ^ m ≤ lim.maxValue u → count + f ≤ lim.maxOctets u →
      readIntCont lim u acc m count (contBytes (base128.go f w) ++ rest) =
        .ok (acc + w * 2 ^ m, rest)
  | 0, _, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, w, acc, m, count, rest, hw, hv, ho => by
    unfold base128.go
    by_cases small : w < 128
    · simp only [small, ite_true, contBytes, List.cons_append, List.nil_append]
      unfold readIntCont
      have byte : (w.toUInt8).toNat = w := toNat_small (by omega)
      have digit : w % 128 = w := Nat.mod_eq_of_lt small
      simp only [byte, digit]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [small, ite_false]
      have nonempty := go_ne_nil (f := f) (w / 128) (by omega)
      rw [contBytes_cons _ nonempty, List.cons_append]
      unfold readIntCont
      have byte : ((w % 128 + 128).toUInt8).toNat = w % 128 + 128 :=
        toNat_small (by have := Nat.mod_lt w (by decide : 128 > 0); omega)
      have digit : (w % 128 + 128) % 128 = w % 128 := by simp
      have split : w * 2 ^ m = w % 128 * 2 ^ m + w / 128 * 2 ^ (m + 7) := by
        have h := Nat.mod_add_div w 128
        rw [Nat.pow_add, show (2 : Nat) ^ 7 = 128 from rfl]
        calc w * 2 ^ m = (w % 128 + 128 * (w / 128)) * 2 ^ m := by rw [h]
          _ = w % 128 * 2 ^ m + w / 128 * (2 ^ m * 128) := by
            rw [Nat.add_mul, Nat.mul_comm 128 (w / 128), Nat.mul_assoc, Nat.mul_comm 128 (2 ^ m)]
      simp only [byte, digit]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [readIntCont_go lim u f (w / 128) _ (m + 7) (count + 1) rest (by omega) (by omega) (by omega)]
      rw [Nat.add_assoc, ← split]

/-- RFC 7541 section 5.1: a prefixed integer reads back, and its first octet
keeps the bits above the prefix. -/
theorem readInt_encode (n hi v : Nat) (aligned : hi % 2 ^ n = 0) (room : hi + 2 ^ n ≤ 256)
    (lim : Limits) (u : IntUse) (hv : v ≤ lim.maxValue u) (ho : v + 1 ≤ lim.maxOctets u)
    (rest : Bytes) :
    ∃ b0 r0, intEncode n hi v = b0 :: r0 ∧ hi ≤ b0.toNat ∧ b0.toNat < hi + 2 ^ n ∧
      readInt lim u n b0 (r0 ++ rest) = .ok (v, rest) := by
  have pos : 0 < 2 ^ n := Nat.two_pow_pos n
  unfold intEncode
  by_cases small : v < 2 ^ n - 1
  · simp only [small, ite_true]
    have byte : ((hi + v).toUInt8).toNat = hi + v := toNat_small (by omega)
    refine ⟨_, [], rfl, by rw [byte]; omega, by rw [byte]; omega, ?_⟩
    unfold readInt
    have low : (hi + v) % 2 ^ n = v := by
      rw [Nat.add_mod, aligned, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [byte, low, small, ite_true, List.nil_append]
  · simp only [small, ite_false]
    have byte : ((hi + (2 ^ n - 1)).toUInt8).toNat = hi + (2 ^ n - 1) := toNat_small (by omega)
    refine ⟨_, _, rfl, by rw [byte]; omega, by rw [byte]; omega, ?_⟩
    unfold readInt
    have low : (hi + (2 ^ n - 1)) % 2 ^ n = 2 ^ n - 1 := by
      rw [Nat.add_mod, aligned, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [byte, low, Nat.lt_irrefl, ite_false]
    unfold base128
    rw [readIntCont_go lim u _ _ _ 0 0 rest (Nat.lt_succ_self _) (by simp; omega) (by omega)]
    congr 2
    simp
    omega

/-- RFC 9204 section 4.1.2: a string literal without Huffman coding reads
back. `clear` says the Huffman flag bit is clear under the high bits. -/
theorem readStr_encode (N hi : Nat) (s : Bytes)
    (aligned : hi % 2 ^ (N - 1) = 0) (room : hi + 2 ^ (N - 1) ≤ 256)
    (clear : ∀ p < 2 ^ (N - 1), (hi + p) / 2 ^ (N - 1) % 2 = 0)
    (lim : Limits) (hv : s.length ≤ lim.maxValue .stringLength)
    (ho : s.length + 1 ≤ lim.maxOctets .stringLength) (hs : s.length ≤ lim.maxStringLength)
    (rest : Bytes) :
    ∃ b0 r0, strEncode N hi false s = b0 :: r0 ∧ hi ≤ b0.toNat ∧ b0.toNat < hi + 2 ^ (N - 1) ∧
      readStr lim N b0 (r0 ++ rest) = .ok (s, rest) := by
  obtain ⟨b0, r0, enc, lo, hi', read⟩ :=
    readInt_encode (N - 1) hi s.length aligned room lim .stringLength hv ho (s ++ rest)
  refine ⟨b0, r0 ++ s, ?_, lo, hi', ?_⟩
  · simp [strEncode, enc]
  · unfold readStr
    have flag : (b0.toNat / 2 ^ (N - 1) % 2 == 1) = false := by
      have := clear (b0.toNat - hi) (by omega)
      rw [show hi + (b0.toNat - hi) = b0.toNat by omega] at this
      simp [this]
    rw [List.append_assoc, read, flag]
    simp only [show ¬ s.length > lim.maxStringLength by omega, ite_false, List.length_append,
      show ¬ s.length + rest.length < s.length by omega, List.take_left', List.drop_left',
      Bool.false_eq_true]

/-- An integer under `wide n` limits, for `v ≤ n`. -/
theorem readInt_wide (n hi v : Nat) (aligned : hi % 2 ^ n = 0) (room : hi + 2 ^ n ≤ 256)
    (N : Nat) (small : v ≤ N) (u : IntUse) (rest : Bytes) :
    ∃ b0 r0, intEncode n hi v = b0 :: r0 ∧ hi ≤ b0.toNat ∧ b0.toNat < hi + 2 ^ n ∧
      readInt (wide N) u n b0 (r0 ++ rest) = .ok (v, rest) :=
  readInt_encode n hi v aligned room (wide N) u (by simp [wide]; omega) (by simp [wide]; omega) rest

/-- A string under `wide n` limits, for a length at most `n`. -/
theorem readStr_wide (M hi : Nat) (s : Bytes)
    (aligned : hi % 2 ^ (M - 1) = 0) (room : hi + 2 ^ (M - 1) ≤ 256)
    (clear : ∀ p < 2 ^ (M - 1), (hi + p) / 2 ^ (M - 1) % 2 = 0)
    (N : Nat) (small : s.length ≤ N) (rest : Bytes) :
    ∃ b0 r0, strEncode M hi false s = b0 :: r0 ∧ hi ≤ b0.toNat ∧ b0.toNat < hi + 2 ^ (M - 1) ∧
      readStr (wide N) M b0 (r0 ++ rest) = .ok (s, rest) :=
  readStr_encode M hi s aligned room clear (wide N) (by simp [wide]; omega) (by simp [wide]; omega)
    (by simp [wide]; omega) rest

/-- An 8-bit prefix string literal, as encoder instructions and field
lines carry values. -/
theorem readStr8_wide (s : Bytes) (N : Nat) (small : s.length ≤ N) (rest : Bytes) :
    readStr8 (wide N) (strEncode 8 0 false s ++ rest) = .ok (s, rest) := by
  obtain ⟨b0, r0, enc, _, _, read⟩ :=
    readStr_wide 8 0 s (by decide) (by decide) (by decide) N small rest
  rw [enc, List.cons_append]
  exact read

theorem readStr8_whole (s : Bytes) (N : Nat) (small : s.length ≤ N) :
    readStr8 (wide N) (strEncode 8 0 false s) = .ok (s, []) := by
  have h := readStr8_wide s N small []
  rwa [List.append_nil] at h

/-! ## Encoder and decoder instructions (RFC 9204 sections 4.3 and 4.4) -/

/-- The largest number an encoder instruction carries. -/
def encoderSize : EncoderInstr → Nat
  | .setCapacity c => c
  | .insertNameRef (.static i) v => i + v.length
  | .insertNameRef (.dynamic i) v => i + v.length
  | .insertLiteral n v => n.length + v.length
  | .duplicate i => i

theorem encoder_reads (i : EncoderInstr) (rest : Bytes) :
    parseEncoderInstr (wide (encoderSize i)) (i.encode false false ++ rest) = .ok (i, rest) := by
  cases i with
  | setCapacity c =>
    obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
      readInt_wide 5 0x20 c (by decide) (by decide) c (Nat.le_refl _) .capacity rest
    simp only [EncoderInstr.encode, encoderSize, enc, List.cons_append]
    unfold parseEncoderInstr
    simp only [show ¬ b0.toNat ≥ 0x80 by omega, show ¬ b0.toNat ≥ 0x40 by omega,
      show b0.toNat ≥ 0x20 by omega, ite_false, ite_true, read]
  | insertNameRef name value =>
    cases name with
    | static index =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 6 0xC0 index (by decide) (by decide) (index + value.length) (by omega) .nameIndex
          (strEncode 8 0 false value ++ rest)
      simp only [EncoderInstr.encode, encoderSize, enc, List.cons_append, List.append_assoc]
      unfold parseEncoderInstr
      simp only [show b0.toNat ≥ 0x80 by omega, ite_true, read,
        readStr8_wide value (index + value.length) (by omega) rest,
        show b0.toNat / 0x40 % 2 = 1 by omega]
      simp
    | dynamic index =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 6 0x80 index (by decide) (by decide) (index + value.length) (by omega) .nameIndex
          (strEncode 8 0 false value ++ rest)
      simp only [EncoderInstr.encode, encoderSize, enc, List.cons_append, List.append_assoc]
      unfold parseEncoderInstr
      simp only [show b0.toNat ≥ 0x80 by omega, ite_true, read,
        readStr8_wide value (index + value.length) (by omega) rest,
        show b0.toNat / 0x40 % 2 = 0 by omega]
      simp
  | insertLiteral name value =>
    obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
      readStr_wide 6 0x40 name (by decide) (by decide) (by decide) (name.length + value.length)
        (by omega) (strEncode 8 0 false value ++ rest)
    simp only [EncoderInstr.encode, encoderSize, enc, List.cons_append, List.append_assoc]
    unfold parseEncoderInstr
    simp only [show ¬ b0.toNat ≥ 0x80 by omega, show b0.toNat ≥ 0x40 by omega, ite_false, ite_true,
      read, readStr8_wide value (name.length + value.length) (by omega) rest]
  | duplicate index =>
    obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
      readInt_wide 5 0x00 index (by decide) (by decide) index (Nat.le_refl _) .duplicateIndex rest
    simp only [EncoderInstr.encode, encoderSize, enc, List.cons_append]
    unfold parseEncoderInstr
    simp only [show ¬ b0.toNat ≥ 0x80 by omega, show ¬ b0.toNat ≥ 0x40 by omega,
      show ¬ b0.toNat ≥ 0x20 by omega, ite_false, read]

/-- The number a decoder instruction carries. -/
def decoderSize : DecoderInstr → Nat
  | .sectionAck s => s
  | .streamCancel s => s
  | .insertCountIncrement k => k

theorem decoder_reads (i : DecoderInstr) (rest : Bytes) :
    parseDecoderInstr (wide (decoderSize i)) (i.encode ++ rest) = .ok (i, rest) := by
  cases i with
  | sectionAck s =>
    obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
      readInt_wide 7 0x80 s (by decide) (by decide) s (Nat.le_refl _) .streamId rest
    simp only [DecoderInstr.encode, decoderSize, enc, List.cons_append]
    unfold parseDecoderInstr
    simp only [show b0.toNat ≥ 0x80 by omega, ite_true, read]
  | streamCancel s =>
    obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
      readInt_wide 6 0x40 s (by decide) (by decide) s (Nat.le_refl _) .streamId rest
    simp only [DecoderInstr.encode, decoderSize, enc, List.cons_append]
    unfold parseDecoderInstr
    simp only [show ¬ b0.toNat ≥ 0x80 by omega, show b0.toNat ≥ 0x40 by omega, ite_false, ite_true,
      read]
  | insertCountIncrement k =>
    obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
      readInt_wide 6 0x00 k (by decide) (by decide) k (Nat.le_refl _) .increment rest
    simp only [DecoderInstr.encode, decoderSize, enc, List.cons_append]
    unfold parseDecoderInstr
    simp only [show ¬ b0.toNat ≥ 0x80 by omega, show ¬ b0.toNat ≥ 0x40 by omega, ite_false, read]

/-! ## Field line representations and sections (RFC 9204 section 4.5) -/

/-- One encoding of a representation: shortest integers, no Huffman coding,
the first-octet patterns of sections 4.5.2 to 4.5.6. -/
def repBytes : Rep → Bytes
  | .indexed (.static i) => intEncode 6 0xC0 i
  | .indexed (.relative i) => intEncode 6 0x80 i
  | .indexed (.postBase i) => intEncode 4 0x10 i
  | .literalRef n (.static i) v => intEncode 4 (if n then 0x70 else 0x50) i ++ strEncode 8 0 false v
  | .literalRef n (.relative i) v => intEncode 4 (if n then 0x60 else 0x40) i ++ strEncode 8 0 false v
  | .literalRef n (.postBase i) v => intEncode 3 (if n then 0x08 else 0) i ++ strEncode 8 0 false v
  | .literal n name v => strEncode 4 (if n then 0x30 else 0x20) false name ++ strEncode 8 0 false v

def repSize : Rep → Nat
  | .indexed (.static i) | .indexed (.relative i) | .indexed (.postBase i) => i
  | .literalRef _ (.static i) v | .literalRef _ (.relative i) v | .literalRef _ (.postBase i) v =>
    i + v.length
  | .literal _ name v => name.length + v.length

theorem rep_reads (r : Rep) : parseRep (wide (repSize r)) (repBytes r) = .ok (r, []) := by
  cases r with
  | indexed ref =>
    cases ref with
    | static i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 6 0xC0 i (by decide) (by decide) i (Nat.le_refl _) .fieldIndex []
      rw [List.append_nil] at read
      simp only [repBytes, repSize, enc]
      unfold parseRep
      simp only [show b0.toNat ≥ 0x80 by omega, ite_true, read, show b0.toNat / 0x40 % 2 = 1 by omega]
      simp
    | relative i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 6 0x80 i (by decide) (by decide) i (Nat.le_refl _) .fieldIndex []
      rw [List.append_nil] at read
      simp only [repBytes, repSize, enc]
      unfold parseRep
      simp only [show b0.toNat ≥ 0x80 by omega, ite_true, read, show b0.toNat / 0x40 % 2 = 0 by omega]
      simp
    | postBase i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 4 0x10 i (by decide) (by decide) i (Nat.le_refl _) .fieldIndex []
      rw [List.append_nil] at read
      simp only [repBytes, repSize, enc]
      unfold parseRep
      simp only [show ¬ b0.toNat ≥ 0x80 by omega, show ¬ b0.toNat ≥ 0x40 by omega,
        show ¬ b0.toNat ≥ 0x20 by omega, show b0.toNat ≥ 0x10 by omega, ite_true, ite_false, read]
  | literalRef never ref value =>
    cases ref with
    | static i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 4 (if never then 0x70 else 0x50) i (by cases never <;> decide)
          (by cases never <;> decide) (i + value.length) (by omega) .fieldIndex
          (strEncode 8 0 false value)
      simp only [repBytes, repSize, enc, List.cons_append]
      unfold parseRep
      have flags : b0.toNat / 0x10 % 2 = 1 ∧ (b0.toNat / 0x20 % 2 == 1) = never := by
        cases never <;> simp at lo hi <;> simp <;> omega
      simp only [show ¬ b0.toNat ≥ 0x80 by cases never <;> simp at hi <;> omega,
        show b0.toNat ≥ 0x40 by cases never <;> simp at lo <;> omega, ite_true, ite_false, read,
        readStr8_whole value (i + value.length) (by omega), flags.1, flags.2]
      simp
    | relative i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 4 (if never then 0x60 else 0x40) i (by cases never <;> decide)
          (by cases never <;> decide) (i + value.length) (by omega) .fieldIndex
          (strEncode 8 0 false value)
      simp only [repBytes, repSize, enc, List.cons_append]
      unfold parseRep
      have flags : b0.toNat / 0x10 % 2 = 0 ∧ (b0.toNat / 0x20 % 2 == 1) = never := by
        cases never <;> simp at lo hi <;> simp <;> omega
      simp only [show ¬ b0.toNat ≥ 0x80 by cases never <;> simp at hi <;> omega,
        show b0.toNat ≥ 0x40 by cases never <;> simp at lo <;> omega, ite_true, ite_false, read,
        readStr8_whole value (i + value.length) (by omega), flags.1, flags.2]
      simp
    | postBase i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 3 (if never then 0x08 else 0) i (by cases never <;> decide)
          (by cases never <;> decide) (i + value.length) (by omega) .fieldIndex
          (strEncode 8 0 false value)
      simp only [repBytes, repSize, enc, List.cons_append]
      unfold parseRep
      have flag : (b0.toNat / 0x08 % 2 == 1) = never := by
        cases never <;> simp at lo hi <;> simp <;> omega
      have low : b0.toNat < 0x10 := by cases never <;> simp at hi <;> omega
      simp only [show ¬ b0.toNat ≥ 0x80 by omega, show ¬ b0.toNat ≥ 0x40 by omega,
        show ¬ b0.toNat ≥ 0x20 by omega, show ¬ b0.toNat ≥ 0x10 by omega, ite_false, read,
        readStr8_whole value (i + value.length) (by omega), flag]
  | literal never name value =>
    obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
      readStr_wide 4 (if never then 0x30 else 0x20) name (by cases never <;> decide)
        (by cases never <;> decide) (by cases never <;> decide) (name.length + value.length)
        (by omega) (strEncode 8 0 false value)
    simp only [repBytes, repSize, enc, List.cons_append]
    unfold parseRep
    have flag : (b0.toNat / 0x10 % 2 == 1) = never := by
      cases never <;> simp at lo hi <;> simp <;> omega
    simp only [show ¬ b0.toNat ≥ 0x80 by cases never <;> simp at hi <;> omega,
      show ¬ b0.toNat ≥ 0x40 by cases never <;> simp at hi <;> omega,
      show b0.toNat ≥ 0x20 by cases never <;> simp at lo <;> omega, ite_true, ite_false, read,
      readStr8_whole value (name.length + value.length) (by omega), flag]

def repsBytes : List Rep → Bytes
  | [] => []
  | r :: rs => repBytes r ++ repsBytes rs

theorem reps_octets : ∀ reps : List Rep, Interface.RepsOctets reps (repsBytes reps)
  | [] => .nil
  | r :: rs => .cons ⟨wide (repSize r), rep_reads r⟩ (reps_octets rs)

/-- Section 4.5.1: the prefix the specification's encoder writes is one the
decoder reads back with the actual Required Insert Count and Base. -/
theorem prefix_octets (maximum ric base : Nat) :
    PrefixOctets maximum ric base (encodePrefix maximum ric base) := by
  unfold encodePrefix
  generalize henc : encodeRequiredInsertCount maximum ric = enc
  by_cases sign : ric ≤ base
  · obtain ⟨b1, r2, enc1, lo1, hi1, read1⟩ :=
      readInt_wide 7 0x00 (base - ric) (by decide) (by decide) (enc + base + ric) (by omega)
        .deltaBase []
    obtain ⟨b0, r0, enc0, lo0, hi0, read0⟩ :=
      readInt_wide 8 0 enc (by decide) (by decide) (enc + base + ric) (by omega)
        .requiredInsertCount (intEncode 7 0x00 (base - ric))
    rw [List.append_nil] at read1
    simp only [sign, ite_true]
    rw [enc0, List.cons_append]
    refine ⟨wide (enc + base + ric), b0, r0 ++ intEncode 7 0x00 (base - ric), enc, _, b1, r2,
      base - ric, rfl, read0, henc.symm, by rw [enc1], read1, ?_⟩
    simp only [decodeBase, show ¬ b1.toNat ≥ 0x80 by omega, decide_false]
    simp
    omega
  · obtain ⟨b1, r2, enc1, lo1, hi1, read1⟩ :=
      readInt_wide 7 0x80 (ric - base - 1) (by decide) (by decide) (enc + base + ric) (by omega)
        .deltaBase []
    obtain ⟨b0, r0, enc0, lo0, hi0, read0⟩ :=
      readInt_wide 8 0 enc (by decide) (by decide) (enc + base + ric) (by omega)
        .requiredInsertCount (intEncode 7 0x80 (ric - base - 1))
    rw [List.append_nil] at read1
    simp only [sign, ite_false]
    rw [enc0, List.cons_append]
    refine ⟨wide (enc + base + ric), b0, r0 ++ intEncode 7 0x80 (ric - base - 1), enc, _, b1, r2,
      ric - base - 1, rfl, read0, henc.symm, by rw [enc1], read1, ?_⟩
    simp only [decodeBase, show b1.toNat ≥ 0x80 by omega, decide_true, ite_true]
    split
    · exfalso
      omega
    · congr 1
      omega

/-! ## The codec -/

/-- The specification's readers, and writers that encode every input. -/
def codec : Interface.Codec where
  readEncoder := parseEncoderInstr
  readDecoder := parseDecoderInstr
  readSection := Interface.readSection
  writeEncoder i := i.encode false false
  writeDecoder i := i.encode
  writeSection maximum ric base reps := encodePrefix maximum ric base ++ repsBytes reps

theorem codec_meets : Interface.CodecObligations codec where
  readEncoder _ _ := rfl
  readDecoder _ _ := rfl
  readSection _ _ := rfl
  writeEncoder i := ⟨wide (encoderSize i), by
    have h := encoder_reads i []
    rw [List.append_nil] at h
    exact h⟩
  writeDecoder i := ⟨wide (decoderSize i), by
    have h := decoder_reads i []
    rw [List.append_nil] at h
    exact h⟩
  writeSection maximum ric base reps :=
    ⟨encodePrefix maximum ric base, repsBytes reps, prefix_octets maximum ric base,
      reps_octets reps, rfl⟩

#print axioms codec_meets

end Satisfiable
end Qpack
