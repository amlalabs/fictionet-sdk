import Qpack.Facts.Wire.Encode

section

set_option autoImplicit false

namespace Qpack.Properties

/-! ## Acceptance, against the shared specs' grammars

QPACK's integers are RFC 7541 Section 5.1 integers (Section 4.1.1) and its
string literals RFC 7541 Section 5.2 strings with an N-bit prefix
(Section 4.1.2). The prefix-int spec states which octet strings represent an
integer (`PrefixInt.Represents`), and the Huffman spec which octets decode to
a string (`HuffmanDecodesTo`). The QPACK readers accept exactly those, within
the decoder's limits ("Integer encodings that exceed implementation limits --
in value or octet length -- MUST be treated as decoding errors"). -/

/-- Section 4.1.1: `readInt` accepts exactly one RFC 7541 integer
representation within the limits; the octet count includes the prefix
octet, as `Limits.forUse` says. -/
theorem readInt_iff (lim : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) (b : UInt8)
    (rest r : Bytes) (v : Nat) :
    readInt lim u N.n b rest = .ok (v, r) ↔
      ∃ rep, b :: rest = rep ++ r ∧ PrefixInt.Represents N rep v ∧
        v ≤ lim.maxValue u ∧ rep.length ≤ lim.maxOctets u + 1 := by
  have floor := lim.value_floor u
  have small : 2 ^ N.n ≤ 256 := by
    have := N.le_eight
    calc 2 ^ N.n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) this
      _ = 256 := rfl
  constructor
  · intro h
    unfold readInt at h
    simp only at h
    split at h
    · rename_i hp
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[b], rfl, ?_, by omega, by simp⟩
      exact PrefixInt.Represents.inPrefix b hp
    · rename_i hp
      unfold readIntCont at h
      split at h
      · rename_i v' r' hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨cs, rfl, hc, hv, ho, hm⟩ := PrefixInt.readCont_value _ _ _ _ _ _ _ hr
        refine ⟨b :: cs, rfl, ?_, hm, ?_⟩
        · have hmax : PrefixInt.prefixBits N b = N.maxPrefix := by
            have := PrefixInt.prefixBits_le N b
            unfold PrefixInt.prefixBits PrefixInt.PrefixSize.maxPrefix at *
            omega
          have e := PrefixInt.Represents.extended b cs hmax hc
          rwa [show N.maxPrefix + PrefixInt.contValue cs = v' by
            rw [hv]; simp [PrefixInt.PrefixSize.maxPrefix]] at e
        · simp only [Limits.forUse] at ho; simp only [List.length_cons]; omega
      · cases h
      · cases h
  · rintro ⟨rep, he, hr, hv, ho⟩
    cases hr with
    | inPrefix b' hp =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      unfold readInt
      simp only [PrefixInt.prefixBits, PrefixInt.PrefixSize.maxPrefix] at hp ⊢
      rw [ite_eq_left hp]
    | extended b' cs hp hc =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      unfold readInt
      simp only [PrefixInt.prefixBits, PrefixInt.PrefixSize.maxPrefix] at hp ⊢
      rw [ite_eq_right (by omega)]
      unfold readIntCont
      simp only [List.length_cons] at ho
      rw [PrefixInt.readCont_complete _ _ _ _ _ _ hc (by simp only [Limits.forUse]; omega)
        (by simp only [Limits.forUse, PrefixInt.PrefixSize.maxPrefix, Nat.pow_zero, Nat.mul_one] at hv ⊢; omega)]
      simp

/-- Section 4.1.2: `readStr` accepts exactly an RFC 7541 string literal with
an `N`-bit prefix: the H bit, a length that is an integer representation with
an `N-1`-bit prefix, then that many octets, which are the string itself or,
with H set, octets the Huffman spec decodes to it. -/
theorem readStr_iff (lim : Limits) (N : Nat) (M : PrefixInt.PrefixSize) (hM : M.n = N - 1)
    (b : UInt8) (rest : Bytes) (s r : Bytes) :
    readStr lim N b rest = .ok (s, r) ↔
      ∃ rep data, b :: rest = rep ++ data ++ r ∧ PrefixInt.Represents M rep data.length ∧
        data.length ≤ lim.maxValue .stringLength ∧ rep.length ≤ lim.maxOctets .stringLength + 1 ∧
        data.length ≤ lim.maxStringLength ∧
        (if (b.toNat / 2 ^ (N - 1)) % 2 == 1 then Fictionet.Spec.Huffman.HuffmanDecodesTo data s
          else data = s) := by
  constructor
  · intro h
    unfold readStr at h
    simp only at h
    rcases a : readInt lim .stringLength (N - 1) b rest with _ | ⟨len, rest'⟩ <;> rw [a] at h
    · cases h
    rw [← hM, readInt_iff] at a
    obtain ⟨rep, he, hr, hv, ho⟩ := a
    simp only at h
    split at h
    · cases h
    rename_i hlen
    split at h
    · cases h
    rename_i hlong
    have tl : (rest'.take len).length = len := List.length_take_of_le (by omega)
    have key : (if (b.toNat / 2 ^ (N - 1)) % 2 == 1 then
        Fictionet.Spec.Huffman.HuffmanDecodesTo (rest'.take len) s else rest'.take len = s) ∧
        r = rest'.drop len := by
      split at h <;> rename_i hh
      · split at h
        · rename_i d hd
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [hh, ↓reduceIte]
          exact ⟨(huffmanDecode_iff _ _).mp hd, trivial⟩
        · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [hh]
    refine ⟨rep, rest'.take len, ?_, by rw [tl]; exact hr, by rw [tl]; exact hv, ho,
      by rw [tl]; omega, key.1⟩
    rw [he, key.2, List.append_assoc, List.take_append_drop]
  · rintro ⟨rep, data, he, hr, hv, ho, hlen, hdata⟩
    have a : readInt lim .stringLength (N - 1) b rest = .ok (data.length, data ++ r) := by
      rw [← hM, readInt_iff]
      exact ⟨rep, by rw [he, List.append_assoc], hr, hv, ho⟩
    unfold readStr
    simp only
    rw [a]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by simp), List.take_left' rfl, List.drop_left' rfl]
    split <;> rename_i hh
    · simp only [hh, ↓reduceIte] at hdata
      rw [(huffmanDecode_iff _ _).mpr hdata]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hdata
      simp [hdata]

/-! ## Acceptance of decoder instructions (Section 4.4)

The layouts of Figures 8 to 10: the pattern bits of the first octet, then an
RFC 7541 integer with a 7- or 6-bit prefix. The reader accepts exactly these,
within its limits. -/

def P7 : PrefixInt.PrefixSize := ⟨7, by decide, by decide⟩
def P6 : PrefixInt.PrefixSize := ⟨6, by decide, by decide⟩

/-- An integer of use `u` with prefix `N` that a decoder with limits `lim`
accepts: an RFC 7541 representation within the limits. -/
def IntRep (lim : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) (rep : Bytes) (v : Nat) : Prop :=
  PrefixInt.Represents N rep v ∧ v ≤ lim.maxValue u ∧ rep.length ≤ lim.maxOctets u + 1

/-- Figures 8 to 10: the octets of a decoder instruction. -/
def DecoderInstrLayout (lim : Limits) : DecoderInstr → Bytes → Prop
  | .sectionAck s, bs => ∃ b r, bs = b :: r ∧ 0x80 ≤ b.toNat ∧ IntRep lim .streamId P7 bs s
  | .streamCancel s, bs => ∃ b r, bs = b :: r ∧ 0x40 ≤ b.toNat ∧ b.toNat < 0x80 ∧ IntRep lim .streamId P6 bs s
  | .insertCountIncrement k, bs => ∃ b r, bs = b :: r ∧ b.toNat < 0x40 ∧ IntRep lim .increment P6 bs k

theorem parseDecoderInstr_iff (lim : Limits) (bs rest : Bytes) (i : DecoderInstr) :
    parseDecoderInstr lim bs = .ok (i, rest) ↔
      ∃ consumed, bs = consumed ++ rest ∧ DecoderInstrLayout lim i consumed := by
  constructor
  · intro h
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [parseDecoderInstr] at h
      split at h <;> rename_i c1
      · rcases a : readInt lim .streamId 7 b bs with _ | ⟨s, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rep, he, hr, hv, ho⟩ := (readInt_iff lim .streamId P7 b bs _ s).mp a
        cases rep with
        | nil => cases hr
        | cons b' r' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨b :: r', rfl, b, r', rfl, c1, hr, hv, ho⟩
      split at h <;> rename_i c2
      · rcases a : readInt lim .streamId 6 b bs with _ | ⟨s, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rep, he, hr, hv, ho⟩ := (readInt_iff lim .streamId P6 b bs _ s).mp a
        cases rep with
        | nil => cases hr
        | cons b' r' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨b :: r', rfl, b, r', rfl, c2, by omega, hr, hv, ho⟩
      · rcases a : readInt lim .increment 6 b bs with _ | ⟨k, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rep, he, hr, hv, ho⟩ := (readInt_iff lim .increment P6 b bs _ k).mp a
        cases rep with
        | nil => cases hr
        | cons b' r' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨b :: r', rfl, b, r', rfl, by omega, hr, hv, ho⟩
  · rintro ⟨consumed, rfl, layout⟩
    cases i with
    | sectionAck s =>
      obtain ⟨b, r, rfl, c, hr, hv, ho⟩ := layout
      have a := (readInt_iff lim .streamId P7 b (r ++ rest) rest s).mpr ⟨b :: r, rfl, hr, hv, ho⟩
      simp only [List.cons_append, parseDecoderInstr]
      rw [ite_eq_left c]
      exact (show readInt lim .streamId 7 b (r ++ rest) = .ok (s, rest) from a) ▸ rfl
    | streamCancel s =>
      obtain ⟨b, r, rfl, c1, c2, hr, hv, ho⟩ := layout
      have a := (readInt_iff lim .streamId P6 b (r ++ rest) rest s).mpr ⟨b :: r, rfl, hr, hv, ho⟩
      simp only [List.cons_append, parseDecoderInstr]
      rw [ite_eq_right (by omega), ite_eq_left c1]
      exact (show readInt lim .streamId 6 b (r ++ rest) = .ok (s, rest) from a) ▸ rfl
    | insertCountIncrement k =>
      obtain ⟨b, r, rfl, c, hr, hv, ho⟩ := layout
      have a := (readInt_iff lim .increment P6 b (r ++ rest) rest k).mpr ⟨b :: r, rfl, hr, hv, ho⟩
      simp only [List.cons_append, parseDecoderInstr]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact (show readInt lim .increment 6 b (r ++ rest) = .ok (k, rest) from a) ▸ rfl

/-! ## Acceptance of encoder instructions (Section 4.3)

The layouts of Figures 6 to 9 of Section 4.3: the pattern bits of the first
octet, an RFC 7541 integer or an N-bit prefix string literal (Section 4.1.2),
and for the inserts an 8-bit prefix string literal for the value. -/

def P5 : PrefixInt.PrefixSize := ⟨5, by decide, by decide⟩

/-- Section 4.1.2: an `N`-bit prefix string literal whose length has prefix
size `M` (`N - 1`): the length's integer representation (whose first octet
also carries the H bit), then that many octets, the string or, with H set, its
Huffman encoding (RFC 7541 Section 5.2), within the limits. -/
def StrLayout (lim : Limits) (N : Nat) (M : PrefixInt.PrefixSize) (bs s : Bytes) : Prop :=
  ∃ b rep data, bs = rep ++ data ∧ rep.head? = some b ∧ PrefixInt.Represents M rep data.length ∧
    data.length ≤ lim.maxValue .stringLength ∧ rep.length ≤ lim.maxOctets .stringLength + 1 ∧
    data.length ≤ lim.maxStringLength ∧
    (if (b.toNat / 2 ^ (N - 1)) % 2 == 1 then Fictionet.Spec.Huffman.HuffmanDecodesTo data s else data = s)

theorem represents_ne_nil {M : PrefixInt.PrefixSize} {rep : Bytes} {v : Nat}
    (h : PrefixInt.Represents M rep v) : rep ≠ [] := by
  cases h <;> simp

theorem readStr_layout (lim : Limits) (N : Nat) (M : PrefixInt.PrefixSize) (hM : M.n = N - 1)
    (b : UInt8) (bs rest s : Bytes) :
    readStr lim N b bs = .ok (s, rest) ↔
      ∃ consumed, b :: bs = consumed ++ rest ∧ StrLayout lim N M consumed s := by
  rw [readStr_iff lim N M hM b bs s rest]
  constructor
  · rintro ⟨rep, data, he, hr, h1, h2, h3, h4⟩
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil hr)
    have hb : c = b := by simp only [List.cons_append, List.cons.injEq] at he; exact he.1.symm
    subst hb
    exact ⟨c :: cs ++ data, by rw [he, List.append_assoc], c, c :: cs, data, rfl, rfl, hr, h1, h2, h3, h4⟩
  · rintro ⟨consumed, he, c, rep, data, rfl, hh, hr, h1, h2, h3, h4⟩
    obtain ⟨c', cs, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil hr)
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hb : c' = b := by simp only [List.cons_append, List.cons.injEq] at he; exact he.1.symm
    subst hb
    exact ⟨c' :: cs, data, by rw [he, List.append_assoc], hr, h1, h2, h3, h4⟩

theorem readStr8_layout (lim : Limits) (bs rest s : Bytes) :
    readStr8 lim bs = .ok (s, rest) ↔ ∃ consumed, bs = consumed ++ rest ∧ StrLayout lim 8 P7 consumed s := by
  cases bs with
  | nil =>
    simp only [readStr8, reduceCtorEq, false_iff, not_exists, not_and]
    rintro consumed he ⟨b, rep, data, rfl, -, hr, -⟩
    have := represents_ne_nil hr
    simp only [List.nil_eq, List.append_eq_nil_iff] at he
    exact this he.1.1
  | cons b bs => exact readStr_layout lim 8 P7 rfl b bs rest s

/-- Figures 6 to 9: the octets of an encoder instruction. -/
def EncoderInstrLayout (lim : Limits) : EncoderInstr → Bytes → Prop
  | .insertNameRef ref v, bs => ∃ b r1 r2, bs = r1 ++ r2 ∧ r1.head? = some b ∧ 0x80 ≤ b.toNat ∧
      (match ref with
       | .static i => 0xC0 ≤ b.toNat ∧ IntRep lim .nameIndex P6 r1 i
       | .dynamic i => b.toNat < 0xC0 ∧ IntRep lim .nameIndex P6 r1 i) ∧
      StrLayout lim 8 P7 r2 v
  | .insertLiteral n v, bs => ∃ b r1 r2, bs = r1 ++ r2 ∧ r1.head? = some b ∧ 0x40 ≤ b.toNat ∧
      b.toNat < 0x80 ∧ StrLayout lim 6 P5 r1 n ∧ StrLayout lim 8 P7 r2 v
  | .setCapacity c, bs => ∃ b r, bs = b :: r ∧ 0x20 ≤ b.toNat ∧ b.toNat < 0x40 ∧ IntRep lim .capacity P5 bs c
  | .duplicate i, bs => ∃ b r, bs = b :: r ∧ b.toNat < 0x20 ∧ IntRep lim .duplicateIndex P5 bs i

theorem readInt_layout (lim : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) (b : UInt8) (bs rest : Bytes)
    (v : Nat) : readInt lim u N.n b bs = .ok (v, rest) ↔
      ∃ consumed, b :: bs = consumed ++ rest ∧ consumed.head? = some b ∧ IntRep lim u N consumed v := by
  rw [readInt_iff]
  constructor
  · rintro ⟨rep, he, hr, hv, ho⟩
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil hr)
    have hb : c = b := by simp only [List.cons_append, List.cons.injEq] at he; exact he.1.symm
    subst hb
    exact ⟨c :: cs, he, rfl, hr, hv, ho⟩
  · rintro ⟨consumed, he, -, hr, hv, ho⟩
    exact ⟨consumed, he, hr, hv, ho⟩

theorem parseEncoderInstr_iff (lim : Limits) (bs rest : Bytes) (i : EncoderInstr) :
    parseEncoderInstr lim bs = .ok (i, rest) ↔
      ∃ consumed, bs = consumed ++ rest ∧ EncoderInstrLayout lim i consumed := by
  constructor
  · intro h
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [parseEncoderInstr] at h
      split at h <;> rename_i c1
      · rcases a : readInt lim .nameIndex 6 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only at h
        rcases t : readStr8 lim r with _ | ⟨v, r'⟩ <;> rw [t] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c1', he1, hh1, ir⟩ := (readInt_layout lim .nameIndex P6 b bs r x).mp a
        obtain ⟨c2', he2, sl⟩ := (readStr8_layout lim r r' v).mp t
        have bound := UInt8.toNat_lt b
        refine ⟨c1' ++ c2', by rw [he1, he2, List.append_assoc], b, c1', c2', rfl, hh1, c1, ?_, sl⟩
        by_cases e : (b.toNat / 0x40 % 2 == 1) = true
        · simp only [e, ↓reduceIte]
          exact ⟨by simp at e; omega, ir⟩
        · simp only [e, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by simp at e; omega, ir⟩
      split at h <;> rename_i c2
      · rcases a : readStr lim 6 b bs with _ | ⟨n, r⟩ <;> rw [a] at h
        · cases h
        simp only at h
        rcases t : readStr8 lim r with _ | ⟨v, r'⟩ <;> rw [t] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c1', he1, sl1⟩ := (readStr_layout lim 6 P5 rfl b bs r n).mp a
        obtain ⟨c2', he2, sl2⟩ := (readStr8_layout lim r r' v).mp t
        have hh : c1'.head? = some b := by
          obtain ⟨_, rep, _, rfl, -, hr, -⟩ := sl1
          obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil hr)
          simp only [List.cons_append, List.cons.injEq] at he1
          simp [he1.1]
        exact ⟨c1' ++ c2', by rw [he1, he2, List.append_assoc], b, c1', c2', rfl, hh, c2, by omega, sl1, sl2⟩
      split at h <;> rename_i c3
      · rcases a : readInt lim .capacity 5 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c', he, hh, ir⟩ := (readInt_layout lim .capacity P5 b bs r x).mp a
        obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil ir.1)
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨d :: ds, he, d, ds, rfl, c3, by omega, ir⟩
      · rcases a : readInt lim .duplicateIndex 5 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c', he, hh, ir⟩ := (readInt_layout lim .duplicateIndex P5 b bs r x).mp a
        obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil ir.1)
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨d :: ds, he, d, ds, rfl, by omega, ir⟩
  · rintro ⟨consumed, rfl, layout⟩
    cases i with
    | insertNameRef ref v =>
      obtain ⟨b, r1, r2, rfl, hh, c1, refRule, sl⟩ := layout
      obtain ⟨d, ds, rfl⟩ : ∃ d ds, r1 = d :: ds := by
        cases r1 with
        | nil => cases hh
        | cons d ds => exact ⟨d, ds, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have str := (readStr8_layout lim (r2 ++ rest) rest v).mpr ⟨r2, rfl, sl⟩
      simp only [List.cons_append, List.append_assoc, parseEncoderInstr]
      rw [ite_eq_left c1]
      cases ref with
      | static x =>
        obtain ⟨c2, ir⟩ := refRule
        have a := (readInt_layout lim .nameIndex P6 d (ds ++ (r2 ++ rest)) (r2 ++ rest) x).mpr
          ⟨d :: ds, rfl, rfl, ir⟩
        rw [show readInt lim .nameIndex 6 d (ds ++ (r2 ++ rest)) = .ok (x, r2 ++ rest) from a]
        simp only [str]
        have := UInt8.toNat_lt d
        have : d.toNat / 0x40 % 2 = 1 := by omega
        simp [this]
      | dynamic x =>
        obtain ⟨c2, ir⟩ := refRule
        have a := (readInt_layout lim .nameIndex P6 d (ds ++ (r2 ++ rest)) (r2 ++ rest) x).mpr
          ⟨d :: ds, rfl, rfl, ir⟩
        rw [show readInt lim .nameIndex 6 d (ds ++ (r2 ++ rest)) = .ok (x, r2 ++ rest) from a]
        simp only [str]
        have : d.toNat / 0x40 % 2 = 0 := by omega
        simp [this]
    | insertLiteral n v =>
      obtain ⟨b, r1, r2, rfl, hh, c1, c2, sl1, sl2⟩ := layout
      obtain ⟨d, ds, rfl⟩ : ∃ d ds, r1 = d :: ds := by
        cases r1 with
        | nil => cases hh
        | cons d ds => exact ⟨d, ds, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have a := (readStr_layout lim 6 P5 rfl d (ds ++ (r2 ++ rest)) (r2 ++ rest) n).mpr ⟨d :: ds, rfl, sl1⟩
      have str := (readStr8_layout lim (r2 ++ rest) rest v).mpr ⟨r2, rfl, sl2⟩
      simp only [List.cons_append, List.append_assoc, parseEncoderInstr]
      rw [ite_eq_right (by omega), ite_eq_left c1, a]
      simp only [str]
    | setCapacity x =>
      obtain ⟨b, r, rfl, c1, c2, ir⟩ := layout
      have a := (readInt_layout lim .capacity P5 b (r ++ rest) rest x).mpr ⟨b :: r, rfl, rfl, ir⟩
      simp only [List.cons_append, parseEncoderInstr]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left c1]
      rw [show readInt lim .capacity 5 b (r ++ rest) = .ok (x, rest) from a]
    | duplicate x =>
      obtain ⟨b, r, rfl, c1, ir⟩ := layout
      have a := (readInt_layout lim .duplicateIndex P5 b (r ++ rest) rest x).mpr ⟨b :: r, rfl, rfl, ir⟩
      simp only [List.cons_append, parseEncoderInstr]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [show readInt lim .duplicateIndex 5 b (r ++ rest) = .ok (x, rest) from a]

/-! ## Acceptance of field line representations (Section 4.5)

The layouts of Figures 13 to 17: the pattern bits, the T and N bits, an RFC
7541 integer, and string literals. -/

def P4 : PrefixInt.PrefixSize := ⟨4, by decide, by decide⟩
def P3 : PrefixInt.PrefixSize := ⟨3, by decide, by decide⟩

/-- Figures 13 to 17: the octets of a field line representation. -/
def RepLayout (lim : Limits) : Rep → Bytes → Prop
  | .indexed (.static i), bs => ∃ b r, bs = b :: r ∧ 0xC0 ≤ b.toNat ∧ IntRep lim .fieldIndex P6 bs i
  | .indexed (.relative i), bs =>
    ∃ b r, bs = b :: r ∧ 0x80 ≤ b.toNat ∧ b.toNat < 0xC0 ∧ IntRep lim .fieldIndex P6 bs i
  | .indexed (.postBase i), bs =>
    ∃ b r, bs = b :: r ∧ 0x10 ≤ b.toNat ∧ b.toNat < 0x20 ∧ IntRep lim .fieldIndex P4 bs i
  | .literalRef n ref v, bs => ∃ b r1 r2, bs = r1 ++ r2 ∧ r1.head? = some b ∧
      (match ref with
       | .static i => 0x40 ≤ b.toNat ∧ b.toNat < 0x80 ∧ b.toNat / 0x10 % 2 = 1 ∧
           n = (b.toNat / 0x20 % 2 == 1) ∧ IntRep lim .fieldIndex P4 r1 i
       | .relative i => 0x40 ≤ b.toNat ∧ b.toNat < 0x80 ∧ b.toNat / 0x10 % 2 = 0 ∧
           n = (b.toNat / 0x20 % 2 == 1) ∧ IntRep lim .fieldIndex P4 r1 i
       | .postBase i => b.toNat < 0x10 ∧ n = (b.toNat / 0x08 % 2 == 1) ∧ IntRep lim .fieldIndex P3 r1 i) ∧
      StrLayout lim 8 P7 r2 v
  | .literal n name v, bs => ∃ b r1 r2, bs = r1 ++ r2 ∧ r1.head? = some b ∧ 0x20 ≤ b.toNat ∧
      b.toNat < 0x40 ∧ n = (b.toNat / 0x10 % 2 == 1) ∧ StrLayout lim 4 P3 r1 name ∧ StrLayout lim 8 P7 r2 v

theorem head_of_layout {lim : Limits} {N : Nat} {M : PrefixInt.PrefixSize} {b : UInt8} {bs c rest s : Bytes}
    (he : b :: bs = c ++ rest) (sl : StrLayout lim N M c s) : c.head? = some b := by
  obtain ⟨_, rep, _, rfl, -, hr, -⟩ := sl
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil hr)
  simp only [List.cons_append, List.append_assoc, List.cons.injEq] at he
  simp [he.1]

theorem parseRep_iff (lim : Limits) (bs rest : Bytes) (rep : Rep) :
    parseRep lim bs = .ok (rep, rest) ↔ ∃ consumed, bs = consumed ++ rest ∧ RepLayout lim rep consumed := by
  constructor
  · intro h
    cases bs with
    | nil => cases h
    | cons b bs =>
      have bound := UInt8.toNat_lt b
      simp only [parseRep] at h
      split at h <;> rename_i c1
      · rcases a : readInt lim .fieldIndex 6 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, he, hh, ir⟩ := (readInt_layout lim .fieldIndex P6 b bs r x).mp a
        obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil ir.1)
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        refine ⟨d :: ds, he, ?_⟩
        by_cases e : (d.toNat / 0x40 % 2 == 1) = true
        · simp only [e, ↓reduceIte]; exact ⟨d, ds, rfl, by simp at e; omega, ir⟩
        · simp only [e, Bool.false_eq_true, ↓reduceIte]; exact ⟨d, ds, rfl, c1, by simp at e; omega, ir⟩
      split at h <;> rename_i c2
      · rcases a : readInt lim .fieldIndex 4 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only at h
        rcases t : readStr8 lim r with _ | ⟨v, r'⟩ <;> rw [t] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, he1, hh1, ir⟩ := (readInt_layout lim .fieldIndex P4 b bs r x).mp a
        obtain ⟨c', he2, sl⟩ := (readStr8_layout lim r r' v).mp t
        refine ⟨c ++ c', by rw [he1, he2, List.append_assoc], b, c, c', rfl, hh1, ?_, sl⟩
        by_cases e : (b.toNat / 0x10 % 2 == 1) = true
        · simp only [e, ↓reduceIte]; exact ⟨by omega, by omega, by simpa using e, trivial, ir⟩
        · simp only [e, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, by omega, by simp at e; omega, trivial, ir⟩
      split at h <;> rename_i c3
      · rcases a : readStr lim 4 b bs with _ | ⟨n, r⟩ <;> rw [a] at h
        · cases h
        simp only at h
        rcases t : readStr8 lim r with _ | ⟨v, r'⟩ <;> rw [t] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, he1, sl1⟩ := (readStr_layout lim 4 P3 rfl b bs r n).mp a
        obtain ⟨c', he2, sl2⟩ := (readStr8_layout lim r r' v).mp t
        exact ⟨c ++ c', by rw [he1, he2, List.append_assoc], b, c, c', rfl, head_of_layout he1 sl1, c3,
          by omega, rfl, sl1, sl2⟩
      split at h <;> rename_i c4
      · rcases a : readInt lim .fieldIndex 4 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, he, hh, ir⟩ := (readInt_layout lim .fieldIndex P4 b bs r x).mp a
        obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil ir.1)
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨d :: ds, he, d, ds, rfl, c4, by omega, ir⟩
      · rcases a : readInt lim .fieldIndex 3 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only at h
        rcases t : readStr8 lim r with _ | ⟨v, r'⟩ <;> rw [t] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, he1, hh1, ir⟩ := (readInt_layout lim .fieldIndex P3 b bs r x).mp a
        obtain ⟨c', he2, sl⟩ := (readStr8_layout lim r r' v).mp t
        exact ⟨c ++ c', by rw [he1, he2, List.append_assoc], b, c, c', rfl, hh1, ⟨by omega, rfl, ir⟩, sl⟩
  · rintro ⟨consumed, rfl, layout⟩
    cases rep with
    | indexed ref =>
      cases ref with
      | static x =>
        obtain ⟨b, r, rfl, c1, ir⟩ := layout
        have := UInt8.toNat_lt b
        have a := (readInt_layout lim .fieldIndex P6 b (r ++ rest) rest x).mpr ⟨b :: r, rfl, rfl, ir⟩
        simp only [List.cons_append, parseRep]
        rw [ite_eq_left (by omega)]
        rw [show readInt lim .fieldIndex 6 b (r ++ rest) = .ok (x, rest) from a]
        have : b.toNat / 0x40 % 2 = 1 := by omega
        simp [this]
      | relative x =>
        obtain ⟨b, r, rfl, c1, c2, ir⟩ := layout
        have a := (readInt_layout lim .fieldIndex P6 b (r ++ rest) rest x).mpr ⟨b :: r, rfl, rfl, ir⟩
        simp only [List.cons_append, parseRep]
        rw [ite_eq_left (by omega)]
        rw [show readInt lim .fieldIndex 6 b (r ++ rest) = .ok (x, rest) from a]
        have : b.toNat / 0x40 % 2 = 0 := by omega
        simp [this]
      | postBase x =>
        obtain ⟨b, r, rfl, c1, c2, ir⟩ := layout
        have a := (readInt_layout lim .fieldIndex P4 b (r ++ rest) rest x).mpr ⟨b :: r, rfl, rfl, ir⟩
        simp only [List.cons_append, parseRep]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [show readInt lim .fieldIndex 4 b (r ++ rest) = .ok (x, rest) from a]
    | literalRef n ref v =>
      obtain ⟨b, r1, r2, rfl, hh, refRule, sl⟩ := layout
      obtain ⟨d, ds, rfl⟩ : ∃ d ds, r1 = d :: ds := by
        cases r1 with
        | nil => cases hh
        | cons d ds => exact ⟨d, ds, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have str := (readStr8_layout lim (r2 ++ rest) rest v).mpr ⟨r2, rfl, sl⟩
      simp only [List.cons_append, List.append_assoc, parseRep]
      cases ref with
      | static x =>
        obtain ⟨c1, c2, t, nb, ir⟩ := refRule
        have a := (readInt_layout lim .fieldIndex P4 d (ds ++ (r2 ++ rest)) (r2 ++ rest) x).mpr
          ⟨d :: ds, rfl, rfl, ir⟩
        rw [ite_eq_right (by omega), ite_eq_left c1]
        rw [show readInt lim .fieldIndex 4 d (ds ++ (r2 ++ rest)) = .ok (x, r2 ++ rest) from a]
        simp only [str]
        subst nb
        simp [t]
      | relative x =>
        obtain ⟨c1, c2, t, nb, ir⟩ := refRule
        have a := (readInt_layout lim .fieldIndex P4 d (ds ++ (r2 ++ rest)) (r2 ++ rest) x).mpr
          ⟨d :: ds, rfl, rfl, ir⟩
        rw [ite_eq_right (by omega), ite_eq_left c1]
        rw [show readInt lim .fieldIndex 4 d (ds ++ (r2 ++ rest)) = .ok (x, r2 ++ rest) from a]
        simp only [str]
        subst nb
        simp [t]
      | postBase x =>
        obtain ⟨c1, nb, ir⟩ := refRule
        have a := (readInt_layout lim .fieldIndex P3 d (ds ++ (r2 ++ rest)) (r2 ++ rest) x).mpr
          ⟨d :: ds, rfl, rfl, ir⟩
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [show readInt lim .fieldIndex 3 d (ds ++ (r2 ++ rest)) = .ok (x, r2 ++ rest) from a]
        simp only [str]
        subst nb
        rfl
    | literal n name v =>
      obtain ⟨b, r1, r2, rfl, hh, c1, c2, nb, sl1, sl2⟩ := layout
      obtain ⟨d, ds, rfl⟩ : ∃ d ds, r1 = d :: ds := by
        cases r1 with
        | nil => cases hh
        | cons d ds => exact ⟨d, ds, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have a := (readStr_layout lim 4 P3 rfl d (ds ++ (r2 ++ rest)) (r2 ++ rest) name).mpr ⟨d :: ds, rfl, sl1⟩
      have str := (readStr8_layout lim (r2 ++ rest) rest v).mpr ⟨r2, rfl, sl2⟩
      simp only [List.cons_append, List.append_assoc, parseRep]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left c1, a]
      simp only [str]
      subst nb
      rfl

/-! ## The Required Insert Count (Section 4.5.1.1)

The prefix carries the Required Insert Count modulo `2 * MaxEntries`. The
decoder's reconstruction gives back the encoder's value whenever the
decoder's insert count is in the window the RFC's algorithm assumes: fewer
than MaxEntries insertions after the Required Insert Count ("the encoder
cannot reference an entry that the decoder has evicted", so the decoder still
holds the referenced entry), and at most MaxEntries before it (the encoder
cannot have more unacknowledged insertions than its table holds). -/

theorem decodeRequiredInsertCount_zero (cap total : Nat) :
    decodeRequiredInsertCount cap total (encodeRequiredInsertCount cap 0) = some 0 := by
  simp [decodeRequiredInsertCount, encodeRequiredInsertCount]

theorem decodeRequiredInsertCount_encode (cap total ric : Nat) (hM : 0 < maxEntries cap)
    (hpos : 0 < ric) (lo : total < ric + maxEntries cap) (hi : ric ≤ total + maxEntries cap) :
    decodeRequiredInsertCount cap total (encodeRequiredInsertCount cap ric) = some ric := by
  unfold decodeRequiredInsertCount encodeRequiredInsertCount
  simp only [Nat.ne_of_gt hpos, ↓reduceIte]
  generalize hMe : maxEntries cap = M at hM lo hi ⊢
  have hF : 0 < 2 * M := by omega
  have big : M < 2 * M := by omega
  generalize hFv : 2 * M = F at hF big ⊢
  have hr : ric % F < F := Nat.mod_lt _ hF
  have hq := Nat.div_add_mod ric F
  have hw1 : (total + M) / F * F ≤ total + M := Nat.div_mul_le_self _ _
  have hw2 : total + M < (total + M) / F * F + F := Nat.lt_div_mul_add hF
  generalize hqv : ric / F = q at hq
  generalize hwv : (total + M) / F = w at hw1 hw2
  generalize hrv : ric % F = r at hr hq
  rw [Nat.mul_comm] at hq
  have qw : q ≤ w := by
    have : q * F < (w + 1) * F := by rw [Nat.succ_mul]; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
  have wq : w < q + 2 := by
    have : w * F < (q + 2) * F := by
      rw [show q + 2 = (q + 1) + 1 from rfl, Nat.succ_mul, Nat.succ_mul]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases Nat.lt_or_ge q w with lt | ge
  · have e : w = q + 1 := by omega
    subst e
    have : (q + 1) * F = q * F + F := Nat.succ_mul _ _
    rw [this, ite_eq_left (by omega), ite_eq_right (by omega)]
    simp only
    rw [ite_eq_right (by omega)]
    congr 1; omega
  · have e : w = q := by omega
    subst e
    rw [ite_eq_right (by omega)]
    simp only
    rw [ite_eq_right (by omega)]
    congr 1

end Qpack.Properties

end
