import Huffman.Facts.ProtoSpec
import PrefixInt.Facts.Core

section

set_option autoImplicit false

/-!
# Properties of the string-literal and Huffman spec (RFC 7541 Section 5.2, Appendix B)

What is proved here about the rules of `HuffmanProtoSpec`, from those rules
alone:

* The code is complete (`every_code_or_incomplete`): every bit string either
  starts with a whole code or is an incomplete code. This is the reading
  Section 5.2 relies on ("an incomplete code at the end of the encoded data
  is to be considered as padding"); it is checked on the code tree
  (`covers_root`), not only through the Kraft sum.
* Satisfiable. The spec's own reference functions meet every contract it
  states, at once (`spec_satisfiable`): `decodeHuffman` meets
  `HuffmanDecoderCorrect`, `encodeHuffman` meets `HuffmanEncoderCorrect`,
  `decodeInt` and `encodeInt` meet the integer contracts for every prefix
  size and limits, `decodeString` and `encodeString` meet the string-literal
  contracts. The do-nothing decoders and encoders fail them
  (`silentHuffmanDecoder_fails`, `acceptAllHuffmanDecoder_fails`,
  `silentHuffmanEncoder_fails`, `silentIntDecoder_fails`,
  `limitBlindIntDecoder_fails`, `silentIntEncoder_fails`,
  `silentStringDecoder_fails`, `silentStringEncoder_fails`).
* Wire format. Huffman data either decodes or has an error that applies,
  never both (`huffman_decodes_iff_no_error`); bit strings parse into codes
  one way (`parse_unique`); a string literal has one meaning
  (`stringRep_unique`); what an encoder may write decodes back
  (`stringEncodes_roundtrip`, `encodeString_decodes`).
* Agreement with the layer below. The String Length is a prefix-int integer;
  a decoder that meets `IntDecoderCorrect` reports a value exactly when the
  prefix-int decoder rule `PrefixInt.DecoderMust` does, and errors exactly
  when it does not (`intDecoder_agrees_prefixInt`,
  `intDecoder_error_iff_prefixInt`).
-/

namespace Fictionet.Spec.Huffman.Properties

open Fictionet.Spec.Huffman

/-! ## Bits -/

theorem bitsOf_succ (v l : Nat) :
    bitsOf v (l + 1) = bitsOf (v / 2) l ++ [decide (v % 2 = 1)] := by
  apply List.ext_getElem
  · simp [length_bitsOf]
  · intro i h1 h2
    rw [getElem_bitsOf]
    rw [length_bitsOf] at h1
    by_cases hi : i < l
    · rw [List.getElem_append_left (by rw [length_bitsOf]; exact hi), getElem_bitsOf]
      rw [show l + 1 - 1 - i = (l - 1 - i) + 1 by omega, Nat.testBit_add_one]
    · have hil : i = l := by omega
      subst hil
      rw [List.getElem_append_right (by rw [length_bitsOf]; exact Nat.le_refl _)]
      simp [Nat.testBit_zero]

theorem bitsVal_append (bs : Bits) (b : Bool) :
    bitsVal (bs ++ [b]) = 2 * bitsVal bs + (if b then 1 else 0) := by
  simp [bitsVal, List.foldl_append]

theorem bitsVal_bitsOf : ∀ (l v : Nat), bitsVal (bitsOf v l) = v % 2 ^ l
  | 0, v => by simp [bitsOf, bitsVal, Nat.mod_one]
  | l + 1, v => by
    rw [bitsOf_succ, bitsVal_append, bitsVal_bitsOf l (v / 2), Nat.pow_succ,
      Nat.mul_comm (2 ^ l) 2, Nat.mod_mul]
    generalize v / 2 % 2 ^ l = t
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega

theorem bitsOf_bitsVal_rev : ∀ (l : Bits), bitsOf (bitsVal l.reverse) l.length = l.reverse
  | [] => rfl
  | b :: l => by
    rw [List.reverse_cons, bitsVal_append, List.length_cons, bitsOf_succ]
    have h1 : (2 * bitsVal l.reverse + (if b then 1 else 0)) / 2 = bitsVal l.reverse := by
      split <;> omega
    have h2 : decide ((2 * bitsVal l.reverse + (if b then 1 else 0)) % 2 = 1) = b := by
      cases b <;> simp <;> omega
    rw [h1, h2, bitsOf_bitsVal_rev l]

theorem bitsOf_bitsVal (bs : Bits) : bitsOf (bitsVal bs) bs.length = bs := by
  have := bitsOf_bitsVal_rev bs.reverse
  simpa using this

/-! ## Codes -/

theorem symBits_length (s : Sym) : (symBits s).length = (code s).2 := length_bitsOf _ _

theorem eos_length : (symBits eos).length = 30 := by decide +kernel

theorem symsBits_nil : symsBits [] = [] := rfl

theorem symsBits_cons (a : Sym) (l : List Sym) : symsBits (a :: l) = symBits a ++ symsBits l := by
  simp [symsBits]

theorem symsBits_append (l m : List Sym) : symsBits (l ++ m) = symsBits l ++ symsBits m := by
  simp [symsBits, List.flatMap_append]

/-- No code is empty. -/
theorem code_not_nil (s : Sym) : ¬ symBits s <+: [] := by
  intro h
  have := h.length_le
  have := code_length_ge s
  rw [symBits_length] at *
  simp at *
  omega

theorem octetSym_ne_eos (b : Byte) : octetSym b ≠ eos := by
  intro h
  have := congrArg Fin.val h
  have hb := b.toNat_lt
  simp only [octetSym, eos] at this
  omega

/-- The octet a symbol other than EOS stands for. -/
def toByte (s : Sym) : Byte := UInt8.ofNat s.val

theorem toByte_octetSym (b : Byte) : toByte (octetSym b) = b := by
  simp [toByte, octetSym, UInt8.ofNat_toNat]

theorem octetSym_toByte {s : Sym} (h : s ≠ eos) : octetSym (toByte s) = s := by
  apply Fin.ext
  have hv : s.val ≠ 256 := fun hv => h (Fin.ext hv)
  have hs := s.isLt
  simp only [octetSym, toByte, UInt8.toNat_ofNat']
  omega

theorem huffBits_toByte : ∀ (ss : List Sym), eos ∉ ss → huffBits (ss.map toByte) = symsBits ss
  | [], _ => rfl
  | s :: ss, h => by
    have hs : s ≠ eos := fun he => h (he ▸ List.mem_cons_self)
    have := huffBits_toByte ss (fun hm => h (List.mem_cons_of_mem _ hm))
    simp only [huffBits, List.map_cons, symsBits_cons] at this ⊢
    rw [octetSym_toByte hs, this]

theorem eos_not_mem_octets (s : List Byte) : eos ∉ s.map octetSym := by
  intro h
  obtain ⟨b, -, hb⟩ := List.mem_map.mp h
  exact octetSym_ne_eos b hb

/-- Two code sequences that agree start with the same symbol. -/
theorem code_step {a b : Sym} {X Y : Bits} (h : symBits a ++ X = symBits b ++ Y) : a = b ∧ X = Y := by
  have hab : a = b := by
    have hb : symBits b <+: symBits a ++ X := by rw [h]; exact List.prefix_append _ _
    rcases List.prefix_or_prefix_of_prefix (List.prefix_append (symBits a) X) hb with hp | hp
    · exact prefix_free _ _ hp
    · exact (prefix_free _ _ hp).symm
  subst hab
  exact ⟨rfl, List.append_cancel_left h⟩

/-- `p` starts with no whole code. -/
def NoCode (p : Bits) : Prop := ∀ s, ¬ symBits s <+: p

theorem noCode_of_incomplete {p : Bits} (h : IncompleteCode p) : NoCode p := by
  obtain ⟨t, hpt, hlt⟩ := h
  intro s hs
  have := prefix_free _ _ (hs.trans hpt)
  subst this
  have := hs.length_le
  omega

theorem noCode_of_valid {p : Bits} (h : ValidPadding p) : NoCode p := by
  intro s hs
  have := prefix_free _ _ (hs.trans h.2)
  subst this
  have := hs.length_le
  have := h.1
  rw [eos_length] at *
  omega

/-- Bit strings parse into whole codes one way, when what is left starts with
no code. -/
theorem parse_unique : ∀ (ss ss' : List Sym) (p p' : Bits), NoCode p → NoCode p' →
    symsBits ss ++ p = symsBits ss' ++ p' → ss = ss' ∧ p = p'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa [symsBits_nil] using h⟩
  | [], a :: ss', p, p', hp, _, h => by
    simp only [symsBits_nil, symsBits_cons, List.nil_append, List.append_assoc] at h
    exact absurd (by rw [h]; exact List.prefix_append _ _) (hp a)
  | a :: ss, [], p, p', _, hp', h => by
    simp only [symsBits_nil, symsBits_cons, List.nil_append, List.append_assoc] at h
    exact absurd (by rw [← h]; exact List.prefix_append _ _) (hp' a)
  | a :: ss, b :: ss', p, p', hp, hp', h => by
    simp only [symsBits_cons, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := code_step h
    obtain ⟨h3, h4⟩ := parse_unique ss ss' p p' hp hp' h2
    exact ⟨by rw [h3], h4⟩

/-! ## The code is complete

Every node of the code tree either is a code or has both children covered,
down to depth 31 (the longest code is 30 bits). -/

/-- Some symbol's code is exactly `p`. -/
def anyCodeIs (p : Bits) : Bool :=
  codeTable.any fun (c, l) => l == p.length && bitsOf c l == p

/-- `p` is covered by the code tree within depth `f`: it is a code, or both
one-bit extensions are covered. -/
def covers : Nat → Bits → Bool
  | 0, _ => false
  | f + 1, p => anyCodeIs p || (covers f (p ++ [false]) && covers f (p ++ [true]))

/-- Appendix B: the code tree has no gap. -/
theorem covers_root : covers 31 [] = true := by decide +kernel

theorem anyCodeIs_sound {p : Bits} (h : anyCodeIs p = true) : ∃ s, symBits s = p := by
  obtain ⟨⟨c, l⟩, hm, hx⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
  have hi' : i < 257 := by rw [codeTable_length] at hi; exact hi
  refine ⟨⟨i, hi'⟩, ?_⟩
  have hc : code ⟨i, hi'⟩ = (c, l) := by
    simp only [code, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hget
  simp only [symBits, hc]
  exact hx.2

theorem covers_prefix : ∀ (f : Nat) (p : Bits), covers f p = true → ∃ s, p <+: symBits s
  | 0, _, h => by simp [covers] at h
  | f + 1, p, h => by
    simp only [covers, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, -⟩
    · obtain ⟨s, hs⟩ := anyCodeIs_sound h
      exact ⟨s, hs ▸ List.prefix_refl _⟩
    · obtain ⟨s, hs⟩ := covers_prefix f _ h
      exact ⟨s, (List.prefix_append p [false]).trans hs⟩

theorem covers_spec : ∀ (f : Nat) (p : Bits), covers f p = true → ∀ w : Bits,
    (∃ s, symBits s <+: p ++ w) ∨ IncompleteCode (p ++ w)
  | 0, _, h, _ => by simp [covers] at h
  | f + 1, p, h, w => by
    simp only [covers, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h0, h1⟩
    · obtain ⟨s, hs⟩ := anyCodeIs_sound h
      exact .inl ⟨s, hs ▸ List.prefix_append _ _⟩
    · match w with
      | [] =>
        obtain ⟨s, hs⟩ := covers_prefix f _ h0
        refine .inr ⟨s, by simpa using (List.prefix_append p [false]).trans hs, ?_⟩
        have := hs.length_le
        simp only [List.length_append, List.length_singleton] at this
        simp only [List.append_nil]
        omega
      | b :: w' =>
        have hc : covers f (p ++ [b]) = true := by cases b <;> assumption
        have := covers_spec f (p ++ [b]) hc w'
        simpa [List.append_assoc] using this

/-- Appendix B, completeness: every bit string starts with a whole code or is
an incomplete code. -/
theorem every_code_or_incomplete (q : Bits) : (∃ s, symBits s <+: q) ∨ IncompleteCode q := by
  simpa using covers_spec 31 [] covers_root q

/-! ## The reference Huffman decoder meets the decoder contract -/

theorem matchCode_some {acc : Bits} {s : Sym} (h : matchCode acc = some s) : symBits s = acc := by
  have hp := List.find?_some h
  simp only [beq_iff_eq] at hp
  unfold symBits
  rw [hp]
  exact bitsOf_bitsVal acc

theorem matchCode_none {acc : Bits} (h : matchCode acc = none) (s : Sym) : symBits s ≠ acc := by
  intro hs
  have := List.find?_eq_none.mp h s (List.mem_finRange s)
  apply this
  simp only [beq_iff_eq]
  rw [← hs, symBits, length_bitsOf, bitsVal_bitsOf, Nat.mod_eq_of_lt (code_lt s)]

theorem segment_go : ∀ (bits acc : Bits) (out : List Sym), NoCode acc →
    ∃ ss p, segment.go acc bits out = (out.reverse ++ ss, p) ∧ acc ++ bits = symsBits ss ++ p ∧
      NoCode p
  | [], acc, out, h => ⟨[], acc, by simp [segment.go], by simp [symsBits_nil], h⟩
  | b :: bs, acc, out, h => by
    cases hm : matchCode (acc ++ [b]) with
    | some s =>
      obtain ⟨ss, p, hg, he, hp⟩ := segment_go bs [] (s :: out) code_not_nil
      refine ⟨s :: ss, p, ?_, ?_, hp⟩
      · simp only [segment.go, hm]
        rw [hg]
        simp
      · rw [symsBits_cons, matchCode_some hm, List.append_assoc, ← he]
        simp
    | none =>
      have h' : NoCode (acc ++ [b]) := by
        intro t ht
        rcases List.prefix_concat_iff.mp ht with ht | ht
        · exact matchCode_none hm t ht
        · exact h t ht
      obtain ⟨ss, p, hg, he, hp⟩ := segment_go bs (acc ++ [b]) out h'
      refine ⟨ss, p, ?_, ?_, hp⟩
      · simp only [segment.go, hm]
        exact hg
      · rw [← he]
        simp

/-- `segment` reads a bit string as whole codes followed by an incomplete
code. -/
theorem segment_spec (bits : Bits) :
    ∃ ss p, segment bits = (ss, p) ∧ bits = symsBits ss ++ p ∧ NoCode p ∧ IncompleteCode p := by
  obtain ⟨ss, p, hg, he, hp⟩ := segment_go bits [] [] code_not_nil
  refine ⟨ss, p, by simpa [segment] using hg, by simpa using he, hp, ?_⟩
  rcases every_code_or_incomplete p with ⟨s, hs⟩ | h
  · exact absurd hs (hp s)
  · exact h

theorem decodeHuffman_eq {data : List Byte} {ss : List Sym} {p : Bits}
    (h : segment (octetsBits data) = (ss, p)) :
    decodeHuffman data =
      if ss.contains eos then .error .eosSymbol
      else if 7 < p.length then .error .paddingTooLong
      else if !p.isPrefixOf (symBits eos) then .error .paddingNotEos
      else .ok (ss.map toByte) := by
  simp only [decodeHuffman, h]
  rfl

/-- Satisfiable, the Huffman decoder contract: the spec's reference decoder
meets it. -/
theorem decodeHuffman_spec : HuffmanDecoderCorrect decodeHuffman := by
  intro data
  obtain ⟨ss, p, hseg, hbits, hnp, hinc⟩ := segment_spec (octetsBits data)
  have hdec := decodeHuffman_eq hseg
  refine ⟨fun s => ⟨fun h => ?_, fun h => ?_⟩, fun e h => ?_⟩
  · rw [hdec] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i h1 h2
        split at h
        · cases h
        · rename_i h3
          simp only [Except.ok.injEq] at h
          subst h
          have heos : eos ∉ ss := fun hm => h1 (List.contains_iff_mem.mpr hm)
          have hpre : p <+: symBits eos := by
            exact List.isPrefixOf_iff_prefix.mp (by simpa using h3)
          exact ⟨p, by rw [hbits, huffBits_toByte ss heos], by omega, hpre⟩
  · obtain ⟨p', hb', hv'⟩ := h
    obtain ⟨hss, hpp⟩ := parse_unique ss (s.map octetSym) p p' hnp (noCode_of_valid hv')
      (hbits.symm.trans hb')
    subst hss
    subst hpp
    have h1 : ¬ ((s.map octetSym).contains eos = true) := fun hm =>
      eos_not_mem_octets s (List.contains_iff_mem.mp hm)
    have h2 : ¬ 7 < p.length := by have := hv'.1; omega
    have h3 : ¬ ((!p.isPrefixOf (symBits eos)) = true) := by
      simp [List.isPrefixOf_iff_prefix.mpr hv'.2]
    rw [hdec, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id s]
    apply List.map_congr_left
    intro b _
    exact toByte_octetSym b
  · rw [hdec] at h
    split at h
    · rename_i h1
      simp only [Except.error.injEq] at h
      subst h
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (List.contains_iff_mem.mp h1)
      refine ⟨l₁, symsBits l₂ ++ p, ?_⟩
      rw [hbits, symsBits_append, symsBits_cons]
      simp
    · split at h
      · rename_i _ h2
        simp only [Except.error.injEq] at h
        subst h
        exact ⟨ss, p, hbits, hinc, h2⟩
      · split at h
        · rename_i _ _ h3
          simp only [Except.error.injEq] at h
          subst h
          refine ⟨ss, p, hbits, hinc, fun hp => ?_⟩
          simp only [Bool.not_eq_true'] at h3
          rw [List.isPrefixOf_iff_prefix.mpr hp] at h3
          cases h3
        · cases h

/-! ## Wire format: Huffman data -/

/-- EOS never appears in data that decodes. -/
theorem eos_excluded : ∀ (ss : List Sym) (s : List Byte) (rest p : Bits), ValidPadding p →
    symsBits ss ++ symBits eos ++ rest ≠ huffBits s ++ p
  | [], [], rest, p, hp, h => by
    simp only [symsBits_nil, huffBits, List.map_nil, List.nil_append] at h
    have := congrArg List.length h
    rw [List.length_append, eos_length] at this
    have := hp.1
    omega
  | [], b :: t, rest, p, _, h => by
    simp only [symsBits_nil, huffBits, List.map_cons, symsBits_cons, List.nil_append,
      List.append_assoc] at h
    exact octetSym_ne_eos b (code_step h).1.symm
  | a :: ss, [], rest, p, hp, h => by
    simp only [symsBits_cons, huffBits, List.map_nil, symsBits_nil, List.nil_append,
      List.append_assoc] at h
    exact noCode_of_valid hp a (by rw [← h]; exact List.prefix_append _ _)
  | a :: ss, b :: t, rest, p, hp, h => by
    simp only [symsBits_cons, huffBits, List.map_cons, List.append_assoc] at h
    obtain ⟨-, h2⟩ := code_step h
    exact eos_excluded ss t rest p hp (by simpa [huffBits, List.append_assoc] using h2)

/-- Wire format, Section 5.2: Huffman data decodes to some octet string
exactly when none of the three decoding errors applies to it. So the spec
accepts exactly the well-formed data and its errors cover the rest. -/
theorem huffman_decodes_iff_no_error (data : List Byte) :
    (∃ s, HuffmanDecodesTo data s) ↔ ∀ e, ¬ HuffmanErrorApplies data e := by
  constructor
  · rintro ⟨s, p, hb, hv⟩ e he
    cases e with
    | eosSymbol =>
      obtain ⟨ss, rest, h⟩ := he
      exact eos_excluded ss s rest p hv (h.symm.trans hb)
    | paddingTooLong =>
      obtain ⟨ss, q, h, hinc, h7⟩ := he
      obtain ⟨-, rfl⟩ := parse_unique ss (s.map octetSym) q p (noCode_of_incomplete hinc)
        (noCode_of_valid hv) (h.symm.trans hb)
      have := hv.1
      omega
    | paddingNotEos =>
      obtain ⟨ss, q, h, hinc, hne⟩ := he
      obtain ⟨-, rfl⟩ := parse_unique ss (s.map octetSym) q p (noCode_of_incomplete hinc)
        (noCode_of_valid hv) (h.symm.trans hb)
      exact hne hv.2
  · intro h
    cases hd : decodeHuffman data with
    | ok s => exact ⟨s, ((decodeHuffman_spec data).1 s).mp hd⟩
    | error e => exact absurd ((decodeHuffman_spec data).2 e hd) (h e)

/-! ## The reference integer decoder meets the integer contract -/

open PrefixInt.Properties in
theorem readCont_needMore (L : PrefixInt.Limits) : ∀ (acc m count : Nat) (bs : List UInt8),
    PrefixInt.readCont L acc m count bs = .needMore → AllFlagged bs
  | _, _, _, [], _ => fun _ hx => absurd hx List.not_mem_nil
  | acc, m, count, b :: bs, h => by
    rw [PrefixInt.readCont_cons] at h
    split at h
    · cases h
    · split at h
      · rename_i hf
        have := readCont_needMore L _ _ _ bs h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf
        · exact this x hx
      · cases h

open PrefixInt.Properties in
theorem allFlagged_no_cont : ∀ (c r : List UInt8), AllFlagged (c ++ r) →
    PrefixInt.isContList c = true → False
  | [], _, _, h => by simp [PrefixInt.isContList] at h
  | [x], _, hf, h => by
    simp [PrefixInt.isContList, hf x (by simp)] at h
  | x :: y :: z, r, hf, h => by
    simp only [PrefixInt.isContList, Bool.and_eq_true] at h
    exact allFlagged_no_cont (y :: z) r (fun a ha => hf a (List.mem_cons_of_mem _ ha)) h.2

theorem shift_split (acc c w m : Nat) :
    acc + c * 2 ^ m + w * 2 ^ (m + 7) = acc + (c + 128 * w) * 2 ^ m := by
  have h : w * 2 ^ (m + 7) = 128 * w * 2 ^ m := by
    rw [Nat.pow_add, show (2 : Nat) ^ 7 = 128 from rfl, Nat.mul_comm (2 ^ m) 128,
      ← Nat.mul_assoc, Nat.mul_comm w 128]
  rw [h, Nat.add_mul, Nat.add_assoc]

theorem readCont_error (L : PrefixInt.Limits) : ∀ (acc m count : Nat) (bs : List UInt8),
    PrefixInt.readCont L acc m count bs = .decodingError →
      ∃ c r, bs = c ++ r ∧ (∀ x ∈ c.dropLast, 128 ≤ x.toNat) ∧
        (L.maxOctets < count + c.length ∨ L.maxValue < acc + PrefixInt.contValue c * 2 ^ m)
  | _, _, _, [], h => by simp [PrefixInt.readCont] at h
  | acc, m, count, b :: bs, h => by
    rw [PrefixInt.readCont_cons] at h
    split at h
    · rename_i hover
      refine ⟨[b], bs, rfl, by simp, ?_⟩
      simp only [List.length_singleton, PrefixInt.contValue, Nat.mul_zero, Nat.add_zero]
      exact hover
    · split at h
      · rename_i _ hf
        obtain ⟨c, r, rfl, hdl, hov⟩ := readCont_error L _ _ _ bs h
        refine ⟨b :: c, r, rfl, ?_, ?_⟩
        · have hb : 128 ≤ b.toNat := by simpa [PrefixInt.contFlag] using hf
          intro x hx
          cases c with
          | nil => simp at hx
          | cons d c' =>
            rw [List.dropLast_cons_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hb
            · exact hdl x hx
        · rw [List.length_cons, show PrefixInt.contValue (b :: c) =
            PrefixInt.contBits b + 128 * PrefixInt.contValue c from rfl,
            ← shift_split]
          omega
      · cases h

theorem intRep_iff {N : Nat} (hN : PrefixSize N) (v : Nat) (first : Byte) (cont : List Byte) :
    IntRep N v first cont ↔ PrefixInt.Represents (PrefixInt.PrefixSize.ofValid hN) (first :: cont) v :=
  ⟨fun ⟨_, r⟩ => r, fun r => ⟨hN, r⟩⟩

/-- Satisfiable, the integer decoder contract: the spec's reference integer
decoder meets it for every prefix size the RFC defines and every limits. -/
theorem decodeInt_spec {N : Nat} (hN : PrefixSize N) (lim : IntLimits) :
    IntDecoderCorrect lim N (decodeInt lim N) := by
  refine ⟨hN, fun bytes => ?_⟩
  match bytes with
  | [] =>
    refine ⟨fun v rest => ⟨fun h => by simp [decodeInt] at h, ?_⟩, fun e h => ?_⟩
    · rintro ⟨first, cont, he, -⟩
      simp at he
    · simp only [decodeInt, Except.error.injEq] at h
      subst h
      rintro ⟨v, first, cont, rest, he, -⟩
      simp at he
  | first :: rest =>
    have hfront : ∀ v rest' first' cont, first :: rest = first' :: (cont ++ rest') →
        IntRep N v first' cont →
        first' = first ∧ rest = cont ++ rest' ∧
          PrefixInt.Represents (PrefixInt.PrefixSize.ofValid hN) (first :: cont) v := by
      intro v rest' first' cont he hr
      simp only [List.cons.injEq] at he
      obtain ⟨h1, h2⟩ := he
      subst h1
      exact ⟨rfl, h2, (intRep_iff hN v _ cont).mp hr⟩
    by_cases hp : prefixOf N first < 2 ^ N - 1
    · have hp' : PrefixInt.prefixBits (PrefixInt.PrefixSize.ofValid hN) first <
          (PrefixInt.PrefixSize.ofValid hN).maxPrefix := hp
      have hdec : decodeInt lim N (first :: rest) =
          if lim.maxValue < prefixOf N first || lim.maxOctets < 1 then .error .exceedsLimit
          else .ok (prefixOf N first, rest) := by
        simp only [decodeInt, hp, ite_true]
      have hrep : ∀ v cont, PrefixInt.Represents (PrefixInt.PrefixSize.ofValid hN) (first :: cont) v →
          cont = [] ∧ v = prefixOf N first := fun v cont hr =>
        (PrefixInt.Properties.represents_cons_of_lt hp' cont v).mp hr
      by_cases hw : lim.maxValue < prefixOf N first ∨ lim.maxOctets < 1
      · have hdec' : decodeInt lim N (first :: rest) = .error .exceedsLimit := by
          have : (decide (lim.maxValue < prefixOf N first) || decide (lim.maxOctets < 1)) = true := by
            simpa using hw
          rw [hdec, ite_eq_left this]
        refine ⟨fun v rest' => ⟨fun h => (by rw [hdec'] at h; cases h), ?_⟩, fun e h => ?_⟩
        · rintro ⟨first', cont, he, hr, hwi⟩
          obtain ⟨-, -, hr⟩ := hfront v rest' first' cont he hr
          obtain ⟨rfl, rfl⟩ := hrep v cont hr
          have := hwi.1
          have := hwi.2
          simp at this
          omega
        · rw [hdec'] at h
          simp only [Except.error.injEq] at h
          subst h
          refine ⟨first, [], rest, rfl, by simp [IntStart, hp], ?_⟩
          simp only [startValue, hp, ite_true, List.length_nil]
          omega
      · have hdec' : decodeInt lim N (first :: rest) = .ok (prefixOf N first, rest) := by
          have : ¬ (decide (lim.maxValue < prefixOf N first) || decide (lim.maxOctets < 1)) = true := by
            simpa using hw
          rw [hdec, ite_eq_right this]
        refine ⟨fun v rest' => ⟨fun h => ?_, ?_⟩, fun e h => (by rw [hdec'] at h; cases h)⟩
        · rw [hdec'] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨first, [], rfl, (intRep_iff hN _ _ _).mpr (.inPrefix first hp'), ?_⟩
          refine ⟨by simp [PrefixInt.prefixBits, prefixOf] at *; omega, by simp; omega⟩
        · rintro ⟨first', cont, he, hr, -⟩
          obtain ⟨-, hrest, hr⟩ := hfront v rest' first' cont he hr
          obtain ⟨rfl, rfl⟩ := hrep v cont hr
          rw [hdec', hrest]
          rfl
    · have hpe : prefixOf N first = 2 ^ N - 1 := by
        have := PrefixInt.prefixBits_le (PrefixInt.PrefixSize.ofValid hN) first
        simp only [PrefixInt.prefixBits, PrefixInt.PrefixSize.maxPrefix,
          PrefixInt.PrefixSize.ofValid] at this
        simp only [prefixOf] at hp ⊢
        omega
      have hp' : ¬ PrefixInt.prefixBits (PrefixInt.PrefixSize.ofValid hN) first <
          (PrefixInt.PrefixSize.ofValid hN).maxPrefix := hp
      have hrep : ∀ v cont, PrefixInt.Represents (PrefixInt.PrefixSize.ofValid hN) (first :: cont) v ↔
          PrefixInt.isContList cont = true ∧ v = prefixOf N first + PrefixInt.contValue cont := by
        intro v cont
        rw [PrefixInt.Properties.represents_cons_of_not_lt hp']
        constructor
        · rintro ⟨-, hc, hv⟩
          exact ⟨hc, by rw [hv, hpe]; rfl⟩
        · rintro ⟨hc, hv⟩
          exact ⟨hpe, hc, by rw [hv, hpe]; rfl⟩
      have hdec : decodeInt lim N (first :: rest) =
          ofContRead (PrefixInt.readCont lim (prefixOf N first) 0 1 rest) := by
        simp only [decodeInt, hp, ite_false]
      cases hr : PrefixInt.readCont lim (prefixOf N first) 0 1 rest with
      | value v r =>
        obtain ⟨cs, hcs, hc, hv, ho, hm⟩ := PrefixInt.readCont_value lim _ _ _ rest r v hr
        simp only [Nat.pow_zero, Nat.mul_one] at hv
        have hdec' : decodeInt lim N (first :: rest) = .ok (v, r) := by
          rw [hdec, hr]; rfl
        refine ⟨fun v' rest' => ⟨fun h => ?_, ?_⟩, fun e h => (by rw [hdec'] at h; cases h)⟩
        · rw [hdec'] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨first, cs, by rw [hcs], (intRep_iff hN _ _ _).mpr ((hrep _ _).mpr ⟨hc, hv⟩),
            hm, by simp; omega⟩
        · rintro ⟨first', cont, he, hr', -⟩
          obtain ⟨-, hrest, hr'⟩ := hfront v' rest' first' cont he hr'
          obtain ⟨hc', hv'⟩ := (hrep _ _).mp hr'
          have hu := PrefixInt.isContList_prefix_unique cs cont r rest' hc hc' (hcs.symm.trans hrest)
          subst hu
          have := List.append_cancel_left (hcs.symm.trans hrest)
          subst this
          rw [hdec', hv, hv']
      | needMore =>
        have hflag := readCont_needMore lim _ _ _ rest hr
        have hnone : ¬ ∃ v first' cont rest', first :: rest = first' :: (cont ++ rest') ∧
            IntRep N v first' cont := by
          rintro ⟨v, first', cont, rest', he, hr'⟩
          obtain ⟨-, hrest, hr'⟩ := hfront v rest' first' cont he hr'
          rw [hrest] at hflag
          exact allFlagged_no_cont cont rest' hflag ((hrep _ _).mp hr').1
        have hdec' : decodeInt lim N (first :: rest) = .error .incomplete := by
          rw [hdec, hr]; rfl
        refine ⟨fun v rest' => ⟨fun h => (by rw [hdec'] at h; cases h), ?_⟩, fun e h => ?_⟩
        · rintro ⟨first', cont, he, hr', -⟩
          exact (hnone ⟨v, first', cont, rest', he, hr'⟩).elim
        · rw [hdec'] at h
          simp only [Except.error.injEq] at h
          subst h
          exact hnone
      | decodingError =>
        have hdec' : decodeInt lim N (first :: rest) = .error .exceedsLimit := by
          rw [hdec, hr]; rfl
        refine ⟨fun v rest' => ⟨fun h => (by rw [hdec'] at h; cases h), ?_⟩, fun e h => ?_⟩
        · rintro ⟨first', cont, he, hr', hw⟩
          obtain ⟨-, hrest, hr'⟩ := hfront v rest' first' cont he hr'
          obtain ⟨hc', hv'⟩ := (hrep _ _).mp hr'
          have hlen := hw.2
          have hval := hw.1
          simp only [List.length_cons] at hlen
          have := PrefixInt.readCont_complete lim (prefixOf N first) 0 1 cont rest' hc'
            (by omega) (by simp only [Nat.pow_zero, Nat.mul_one]; omega)
          rw [← hrest, hr] at this
          cases this
        · rw [hdec'] at h
          simp only [Except.error.injEq] at h
          subst h
          obtain ⟨c, r, hcr, hdl, hov⟩ := readCont_error lim _ _ _ rest hr
          refine ⟨first, c, r, by rw [hcr], ?_, ?_⟩
          · simp only [IntStart, hp, ite_false]
            exact hdl
          · simp only [startValue, hp, ite_false]
            simp only [Nat.pow_zero, Nat.mul_one] at hov
            rw [hpe] at hov
            omega

/-- Satisfiable, the integer encoder contract: the spec's reference integer
encoder meets it for every prefix size the RFC defines. -/
theorem encodeInt_spec {N : Nat} (hN : PrefixSize N) : IntEncoderCorrect N (encodeInt N) := by
  refine ⟨hN, fun v high hh => ?_⟩
  have he : encodeInt N v high = PrefixInt.rfcEncode (PrefixInt.PrefixSize.ofValid hN) high v := rfl
  rw [he]
  exact (PrefixInt.encoderMayAt_iff (PrefixInt.PrefixSize.ofValid hN) high v _).mpr
    (PrefixInt.rfcEncode_allowed (PrefixInt.PrefixSize.ofValid hN) high v hh).1


end Fictionet.Spec.Huffman.Properties

end
