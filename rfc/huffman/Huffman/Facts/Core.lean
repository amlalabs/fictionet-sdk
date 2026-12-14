import Huffman.Facts.Core.Part1

section

set_option autoImplicit false

namespace Fictionet.Spec.Huffman.Properties

open Fictionet.Spec.Huffman

/-! ## The reference string-literal functions meet their contracts -/

theorem prefixSize7 : PrefixSize 7 := ⟨by decide, by decide⟩

/-- The String Length written with H flag `f`: one first octet carrying the
flag, and continuation octets. -/
theorem encodeInt7 (n f : Nat) (hf : f < 2) :
    ∃ first cont, encodeInt 7 n f = first :: cont ∧ IntRep 7 n first cont ∧
      hFlag first = decide (f = 1) := by
  have he : encodeInt 7 n f = PrefixInt.rfcEncode (PrefixInt.PrefixSize.ofValid prefixSize7) f n := rfl
  obtain ⟨⟨hr, b, rest, hout, hfl⟩, -⟩ :=
    PrefixInt.rfcEncode_allowed (PrefixInt.PrefixSize.ofValid prefixSize7) f n hf
  rw [hout] at hr
  refine ⟨b, rest, by rw [he, hout], (intRep_iff prefixSize7 n b rest).mpr hr, ?_⟩
  simp only [PrefixInt.flagBits, PrefixInt.PrefixSize.ofValid] at hfl
  have hb := b.toNat_lt
  simp only [hFlag]
  rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl <;> simp <;> omega

/-- Satisfiable, the string-literal encoder contract: the spec's reference
encoder meets it, for both choices of the H flag. -/
theorem encodeString_spec : StringEncoderCorrect encodeString := by
  intro huff v
  cases huff with
  | true =>
    obtain ⟨first, cont, he, hr, hf⟩ := encodeInt7 (encodeHuffman v).length 1 (by decide)
    have hs : encodeString true v = first :: (cont ++ encodeHuffman v) := by
      simp only [encodeString, ite_true, he, List.cons_append]
    refine ⟨⟨first, cont, encodeHuffman v, hs, hr, ?_⟩, first, _, hs, by simpa using hf⟩
    simp only [hf, decide_true, ite_true]
    exact (huffmanDecodesTo_iff_encodeHuffman _ _).mpr rfl
  | false =>
    obtain ⟨first, cont, he, hr, hf⟩ := encodeInt7 v.length 0 (by decide)
    have hs : encodeString false v = first :: (cont ++ v) := by
      simp only [encodeString, Bool.false_eq_true, ite_false, he, List.cons_append]
    refine ⟨⟨first, cont, v, hs, hr, ?_⟩, first, _, hs, by simpa using hf⟩
    simp only [hf]
    simp

/-- Satisfiable, the string-literal decoder contract: the spec's reference
decoder meets it for every limits. -/
theorem decodeString_spec (lim : IntLimits) : StringDecoderCorrect lim (decodeString lim) := by
  have IC := decodeInt_spec prefixSize7 lim
  intro bytes
  match bytes with
  | [] =>
    refine ⟨fun v rest => ⟨fun h => by simp [decodeString] at h, ?_⟩, fun e h => ?_⟩
    · rintro ⟨first, cont, data, he, -⟩
      simp at he
    · simp only [decodeString, Except.error.injEq] at h
      subst h
      rintro ⟨v, first, cont, rest, he, -⟩
      simp at he
  | first :: tl =>
    -- Whatever the literal looks like, its String Length is decoded first.
    have hlen : ∀ first' cont data rest, first :: tl = first' :: (cont ++ data ++ rest) →
        IntRep 7 data.length first' cont → PrefixInt.Within lim (first' :: cont) data.length →
        decodeInt lim 7 (first :: tl) = .ok (data.length, data ++ rest) := by
      intro first' cont data rest he hr hw
      exact ((IC.2 _).1 _ _).mpr ⟨first', cont, by rw [he]; simp, hr, hw⟩
    cases hi : decodeInt lim 7 (first :: tl) with
    | error e =>
      have hd : decodeString lim (first :: tl) = .error (.length e) := by
        simp only [decodeString, hi]
      refine ⟨fun v rest => ⟨fun h => (by rw [hd] at h; cases h), ?_⟩, fun e' h => ?_⟩
      · rintro ⟨first', cont, data, he, hr, hw⟩
        rw [hlen first' cont data rest he hr.1 hw] at hi
        cases hi
      · rw [hd] at h
        simp only [Except.error.injEq] at h
        subst h
        exact (IC.2 _).2 e hi
    | ok res =>
      obtain ⟨n, r⟩ := res
      obtain ⟨f, c, hfc, hrep, hwi⟩ := ((IC.2 _).1 n r).mp hi
      simp only [List.cons.injEq] at hfc
      obtain ⟨h1, htl⟩ := hfc
      have h1' : f = first := h1.symm
      subst h1'
      -- Any literal at the front has this length and these data octets.
      have hshape : ∀ first' cont data rest, f :: tl = first' :: (cont ++ data ++ rest) →
          IntRep 7 data.length first' cont → PrefixInt.Within lim (first' :: cont) data.length →
          first' = f ∧ n = data.length ∧ r = data ++ rest := by
        intro first' cont data rest he hr hw
        have := hlen first' cont data rest he hr hw
        rw [hi] at this
        simp only [Except.ok.injEq, Prod.mk.injEq] at this
        simp only [List.cons.injEq] at he
        exact ⟨he.1.symm, this.1, this.2⟩
      by_cases hl : r.length < n
      · have hd : decodeString lim (f :: tl) = .error .incomplete := by
          simp only [decodeString, hi, hl, ite_true]
        refine ⟨fun v rest => ⟨fun h => (by rw [hd] at h; cases h), ?_⟩, fun e h => ?_⟩
        · rintro ⟨first', cont, data, he, hr, hw⟩
          obtain ⟨-, rfl, rfl⟩ := hshape first' cont data rest he hr.1 hw
          simp only [List.length_append] at hl
          omega
        · rw [hd] at h
          simp only [Except.error.injEq] at h
          subst h
          exact ⟨n, f, c, r, by rw [htl], hrep, hwi, hl⟩
      · have htake : (r.take n).length = n := by rw [List.length_take]; omega
        have hsplit : f :: tl = f :: (c ++ r.take n ++ r.drop n) := by
          rw [htl, List.append_assoc, List.take_append_drop]
        have hrep' : IntRep 7 (r.take n).length f c := by rw [htake]; exact hrep
        have hwi' : PrefixInt.Within lim (f :: c) (r.take n).length := by rw [htake]; exact hwi
        -- The data octets of any literal at the front are `r.take n`.
        have hdata : ∀ first' cont data rest, f :: tl = first' :: (cont ++ data ++ rest) →
            IntRep 7 data.length first' cont → PrefixInt.Within lim (first' :: cont) data.length →
            first' = f ∧ data = r.take n ∧ rest = r.drop n := by
          intro first' cont data rest he hr hw
          obtain ⟨h1, h2, h3⟩ := hshape first' cont data rest he hr hw
          subst h3
          exact ⟨h1, by rw [h2]; simp, by rw [h2]; simp⟩
        by_cases hH : hFlag f = true
        · cases hh : decodeHuffman (r.take n) with
          | ok v =>
            have hd : decodeString lim (f :: tl) = .ok (v, r.drop n) := by
              simp only [decodeString, hi, hl, ite_false, hH, ite_true, hh]
            refine ⟨fun v' rest => ⟨fun h => ?_, ?_⟩, fun e h => (by rw [hd] at h; cases h)⟩
            · rw [hd] at h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨f, c, r.take n, hsplit, ⟨hrep', ?_⟩, hwi'⟩
              simp only [hH, ite_true]
              exact ((decodeHuffman_spec _).1 _).mp hh
            · rintro ⟨first', cont, data, he, hr, hw⟩
              obtain ⟨rfl, rfl, rfl⟩ := hdata first' cont data rest he hr.1 hw
              have hv := hr.2
              simp only [hH, ite_true] at hv
              rw [((decodeHuffman_spec _).1 _).mpr hv] at hh
              simp only [Except.ok.injEq] at hh
              rw [hd, hh]
          | error e =>
            have hd : decodeString lim (f :: tl) = .error (.huffman e) := by
              simp only [decodeString, hi, hl, ite_false, hH, ite_true, hh]
            refine ⟨fun v rest => ⟨fun h => (by rw [hd] at h; cases h), ?_⟩, fun e' h => ?_⟩
            · rintro ⟨first', cont, data, he, hr, hw⟩
              obtain ⟨rfl, rfl, rfl⟩ := hdata first' cont data rest he hr.1 hw
              have hv := hr.2
              simp only [hH, ite_true] at hv
              rw [((decodeHuffman_spec _).1 _).mpr hv] at hh
              cases hh
            · rw [hd] at h
              simp only [Except.error.injEq] at h
              subst h
              exact ⟨f, c, r.take n, r.drop n, hsplit, hrep', hwi', hH,
                (decodeHuffman_spec _).2 e hh⟩
        · have hd : decodeString lim (f :: tl) = .ok (r.take n, r.drop n) := by
            simp only [decodeString, hi, hl, hH, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun v rest => ⟨fun h => ?_, ?_⟩, fun e h => (by rw [hd] at h; cases h)⟩
          · rw [hd] at h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨f, c, r.take n, hsplit, ⟨hrep', ?_⟩, hwi'⟩
            simp [hH]
          · rintro ⟨first', cont, data, he, hr, hw⟩
            obtain ⟨rfl, rfl, rfl⟩ := hdata first' cont data rest he hr.1 hw
            have hv := hr.2
            simp only [hH, Bool.false_eq_true, ite_false] at hv
            rw [hd, hv]

/-! ## Wire format: string literals -/

/-- What an encoder may write decodes back, under limits its String Length
fits, whatever octets follow, for every decoder that meets the contract. -/
theorem stringEncodes_roundtrip {lim : IntLimits}
    {dec : List Byte → Except StringError (List Byte × List Byte)}
    (hdec : StringDecoderCorrect lim dec) {v : List Byte} {first : Byte} {cont data : List Byte}
    (hr : StringRep v first cont data) (hw : PrefixInt.Within lim (first :: cont) data.length)
    (rest : List Byte) : dec (first :: (cont ++ data) ++ rest) = .ok (v, rest) :=
  ((hdec _).1 v rest).mpr ⟨first, cont, data, by simp, hr, hw⟩

/-- The reference encoder's output, with either H flag, decodes back with the
reference decoder under any limits its String Length fits. -/
theorem encodeString_decodes (huff : Bool) (v : List Byte) :
    ∃ first cont data, encodeString huff v = first :: (cont ++ data) ∧
      ∀ lim, PrefixInt.Within lim (first :: cont) data.length → ∀ rest,
        decodeString lim (encodeString huff v ++ rest) = .ok (v, rest) := by
  obtain ⟨⟨first, cont, data, hs, hr⟩, -⟩ := encodeString_spec huff v
  refine ⟨first, cont, data, hs, fun lim hw rest => ?_⟩
  rw [hs]
  exact stringEncodes_roundtrip (decodeString_spec lim) hr hw rest

/-- Wire format, one meaning: the octets of a string literal fix its length,
its data and its value, and where it ends. -/
theorem stringRep_unique {first first' : Byte} {cont cont' data data' rest rest' v v' : List Byte}
    (he : first :: (cont ++ data ++ rest) = first' :: (cont' ++ data' ++ rest'))
    (h : StringRep v first cont data) (h' : StringRep v' first' cont' data') :
    v = v' ∧ data = data' ∧ rest = rest' := by
  have r1 := (intRep_iff prefixSize7 _ _ _).mp h.1
  have r2 := (intRep_iff prefixSize7 _ _ _).mp h'.1
  have he2 : (first :: cont) ++ (data ++ rest) = (first' :: cont') ++ (data' ++ rest') := by
    simpa using he
  obtain ⟨hfc, hlen⟩ := PrefixInt.represents_prefix_unique _ r1 r2 he2
  have hdr : data ++ rest = data' ++ rest' := by
    rw [hfc] at he2
    exact List.append_cancel_left he2
  obtain ⟨hd, hr⟩ := List.append_inj hdr hlen
  subst hd
  subst hr
  simp only [List.cons.injEq] at hfc
  obtain ⟨hf, -⟩ := hfc
  subst hf
  refine ⟨?_, rfl, rfl⟩
  have a := h.2
  have b := h'.2
  by_cases hH : hFlag first = true
  · simp only [hH, ite_true] at a b
    exact huffmanDecodesTo_unique a b
  · simp only [hH, Bool.false_eq_true, ite_false] at a b
    rw [← a, ← b]

/-! ## Satisfiable: every contract at once -/

/-- Satisfiable. The spec's reference functions meet every contract the spec
states, together: the Huffman decoder and encoder, the integer decoder and
encoder for every prefix size the RFC defines and every limits, the
string-literal decoder for every limits and encoder for both H flags. They do
real work: the spec's Appendix C
examples run through them (`decodeString` of C.4.1 gives
"www.example.com"). -/
theorem spec_satisfiable :
    HuffmanDecoderCorrect decodeHuffman ∧
    HuffmanEncoderCorrect encodeHuffman ∧
    (∀ N, PrefixSize N → ∀ lim, IntDecoderCorrect lim N (decodeInt lim N)) ∧
    (∀ N, PrefixSize N → IntEncoderCorrect N (encodeInt N)) ∧
    (∀ lim, StringDecoderCorrect lim (decodeString lim)) ∧
    StringEncoderCorrect encodeString :=
  ⟨decodeHuffman_spec, encodeHuffman_encodes, fun _ hN lim => decodeInt_spec hN lim,
    fun _ hN => encodeInt_spec hN, decodeString_spec, encodeString_spec⟩

/-! ## The do-nothing behaviours fail -/

theorem decodesTo_nil : HuffmanDecodesTo [] [] :=
  ⟨[], by simp [octetsBits, huffBits, symsBits], by simp, List.nil_prefix⟩

theorem eos_applies : HuffmanErrorApplies [0xff, 0xff, 0xff, 0xff] .eosSymbol :=
  ⟨[], [true, true], by decide +kernel⟩

/-- A Huffman decoder that rejects everything fails: empty data decodes to
the empty string. -/
theorem silentHuffmanDecoder_fails (e : HuffmanError) :
    ¬ HuffmanDecoderCorrect (fun _ => .error e) := by
  intro h
  have := ((h []).1 []).mpr decodesTo_nil
  cases this

/-- A Huffman decoder that accepts everything fails: Section 5.2 requires the
decoding error for data holding EOS. -/
theorem acceptAllHuffmanDecoder_fails (f : List Byte → List Byte) :
    ¬ HuffmanDecoderCorrect (fun d => .ok (f d)) := by
  intro h
  have hd := ((h [0xff, 0xff, 0xff, 0xff]).1 (f _)).mp rfl
  exact (huffman_decodes_iff_no_error _).mp ⟨_, hd⟩ .eosSymbol eos_applies

/-- A Huffman encoder that writes nothing fails. -/
theorem silentHuffmanEncoder_fails : ¬ HuffmanEncoderCorrect (fun _ => []) := by
  intro h
  exact absurd (h [0x30]) (by decide +kernel)

/-- An integer decoder that always reports `incomplete` fails, for every
prefix size and limits: 0x00 is a whole integer, so `incomplete` does not
apply to it. -/
theorem silentIntDecoder_fails (N : Nat) (lim : IntLimits) :
    ¬ IntDecoderCorrect lim N (fun _ => .error .incomplete) := by
  rintro ⟨hN, h⟩
  apply (h [0]).2 .incomplete rfl
  exact ⟨0, 0, [], [], rfl, (intRep_iff hN 0 0 []).mpr (PrefixInt.Properties.zero_represents _)⟩

/-- An integer decoder that ignores the limits fails: Section 5.1 requires the
decoding error for a value over the value limit. -/
theorem limitBlindIntDecoder_fails (dec : List Byte → Except IntError (Nat × List Byte))
    (hd : dec [0x01] = .ok (1, [])) : ¬ IntDecoderCorrect ⟨0, 8⟩ 8 dec := by
  rintro ⟨_, h⟩
  obtain ⟨_, _, _, _, hw⟩ := ((h [0x01]).1 1 []).mp hd
  have := hw.1
  simp at this

/-- An integer encoder that writes nothing fails. -/
theorem silentIntEncoder_fails (N : Nat) : ¬ IntEncoderCorrect N (fun _ _ => []) := by
  rintro ⟨_, h⟩
  obtain ⟨_, -, b, rest, he, -⟩ := h 0 0 (Nat.two_pow_pos _)
  cases he

/-- A string-literal decoder that always reports an incomplete String Length
fails, for every limits: 0x00 is a whole String Length. -/
theorem silentStringDecoder_fails (lim : IntLimits) :
    ¬ StringDecoderCorrect lim (fun _ => .error (.length .incomplete)) := by
  intro h
  apply (h [0]).2 (.length .incomplete) rfl
  exact ⟨0, 0, [], [], rfl,
    (intRep_iff prefixSize7 0 0 []).mpr (PrefixInt.Properties.zero_represents _)⟩

/-- A string-literal encoder that writes nothing fails. -/
theorem silentStringEncoder_fails : ¬ StringEncoderCorrect (fun _ _ => []) := by
  intro h
  obtain ⟨_, _, he, -⟩ := (h true []).2
  cases he

/-! ## Agreement with prefix-int

The String Length is a prefix-int integer (`IntRep` is
`PrefixInt.RepresentsAt`). The two specs state their decoders differently: the
string-literal decoder errors (`incomplete`, `exceedsLimit`) where the
prefix-int decoder rule asks for more octets or reports the decoding error.
They agree on what matters to the layer above: the values. -/

/-- A decoder that meets `IntDecoderCorrect` reports a value and the octets
after it exactly when the prefix-int decoder rule reports that value for the
octets before them. -/
theorem intDecoder_agrees_prefixInt {N : Nat} (hN : PrefixSize N) {lim : IntLimits}
    {dec : List Byte → Except IntError (Nat × List Byte)} (hdec : IntDecoderCorrect lim N dec)
    {bytes : List Byte} {o : PrefixInt.Outcome}
    (ho : PrefixInt.DecoderMust (PrefixInt.PrefixSize.ofValid hN) lim bytes o) (v : Nat)
    (rest : List Byte) :
    dec bytes = .ok (v, rest) ↔ ∃ rep, bytes = rep ++ rest ∧ o = .value v rep.length := by
  constructor
  · intro h
    obtain ⟨first, cont, he, hr, hw⟩ := ((hdec.2 bytes).1 v rest).mp h
    exact ⟨first :: cont, he, (PrefixInt.Properties.decoderMust_value_iff ho v _).mpr
      ⟨first :: cont, rest, he, (intRep_iff hN _ _ _).mp hr, hw, rfl⟩⟩
  · rintro ⟨rep, he, hov⟩
    obtain ⟨rep', rest', he', hr', hw', hlen⟩ :=
      (PrefixInt.Properties.decoderMust_value_iff ho v _).mp hov
    obtain ⟨h1, h2⟩ := List.append_inj (he.symm.trans he') hlen
    subst h1
    subst h2
    cases rep with
    | nil => exact absurd hr' PrefixInt.Properties.represents_ne_nil
    | cons first cont =>
      exact ((hdec.2 bytes).1 v rest).mpr ⟨first, cont, he, (intRep_iff hN _ _ _).mpr hr', hw'⟩

/-- And it reports an error exactly when the prefix-int rule reports no
value. -/
theorem intDecoder_error_iff_prefixInt {N : Nat} (hN : PrefixSize N) {lim : IntLimits}
    {dec : List Byte → Except IntError (Nat × List Byte)} (hdec : IntDecoderCorrect lim N dec)
    {bytes : List Byte} {o : PrefixInt.Outcome}
    (ho : PrefixInt.DecoderMust (PrefixInt.PrefixSize.ofValid hN) lim bytes o) :
    (∃ e, dec bytes = .error e) ↔ ∀ v u, o ≠ .value v u := by
  constructor
  · rintro ⟨e, he⟩ v u hov
    obtain ⟨rep, rest, hb, -, -, hu⟩ := (PrefixInt.Properties.decoderMust_value_iff ho v u).mp hov
    subst hu
    have := (intDecoder_agrees_prefixInt hN hdec ho v rest).mpr ⟨rep, hb, hov⟩
    rw [he] at this
    cases this
  · intro h
    cases hd : dec bytes with
    | error e => exact ⟨e, rfl⟩
    | ok res =>
      obtain ⟨v, rest⟩ := res
      obtain ⟨rep, -, hov⟩ := (intDecoder_agrees_prefixInt hN hdec ho v rest).mp hd
      exact absurd hov (h v _)

end Fictionet.Spec.Huffman.Properties

end
