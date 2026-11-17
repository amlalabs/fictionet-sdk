import Http2EngineSpec.HuffmanCode

/-! A codec for every Huffman input. Completeness of the code table supplies
a decomposition into whole symbols and an incomplete final code. An invalid
input therefore has one of the spec's errors; a valid input has a unique
decoding. The mathematical decoder chooses that decoding. -/

namespace Fictionet.Spec.Huffman.Satisfiable

theorem octet_ne_eos (b : Byte) : octetSym b ≠ eos := by
  intro h
  have he := congrArg Fin.val h
  have hb := b.toNat_lt
  simp [octetSym, eos] at he
  omega

theorem code_head_unique (a b : Sym) (as bs : Bits)
    (h : symBits a ++ as = symBits b ++ bs) : a = b := by
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append (symBits a) as)
      (h ▸ List.prefix_append (symBits b) bs) with hp | hp
  · exact prefix_free a b hp
  · exact (prefix_free b a hp).symm

theorem padding_no_octet (p : Bits) (hp : ValidPadding p) (b : Byte) :
    ¬ symBits (octetSym b) <+: p := by
  intro hb
  exact octet_ne_eos b (prefix_free _ _ (hb.trans hp.2))

theorem plain_unique (s t : List Byte) (p q : Bits)
    (hp : ValidPadding p) (hq : ValidPadding q)
    (he : huffBits s ++ p = huffBits t ++ q) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [huffBits, List.map_cons, List.map_nil, symsBits,
        List.flatMap_nil, List.flatMap_cons, List.nil_append, List.append_assoc] at he
      exact False.elim (padding_no_octet p hp b (he ▸ List.prefix_append _ _))
  | cons a s ih =>
    cases t with
    | nil =>
      simp only [huffBits, List.map_cons, List.map_nil, symsBits,
        List.flatMap_nil, List.flatMap_cons, List.nil_append, List.append_assoc] at he
      exact False.elim (padding_no_octet q hq a (he ▸ List.prefix_append _ _))
    | cons b t =>
      simp only [huffBits, List.map_cons, symsBits, List.flatMap_cons,
        List.append_assoc] at he
      change symBits (octetSym a) ++ (huffBits s ++ p) =
        symBits (octetSym b) ++ (huffBits t ++ q) at he
      have hab := code_head_unique _ _ _ _ he
      have heq : a = b := by
        have hn : a.toNat = b.toNat := congrArg (fun x : Sym => x.val) hab
        exact UInt8.toNat_inj.mp hn
      subst b
      have ht := ih t (List.append_cancel_left he)
      rw [ht]

theorem decode_unique {data s t : List Byte}
    (hs : HuffmanDecodesTo data s) (ht : HuffmanDecodesTo data t) : s = t := by
  obtain ⟨p, hp, hpad⟩ := hs
  obtain ⟨q, hq, hqad⟩ := ht
  exact plain_unique s t p q hpad hqad (hp.symm.trans hq)

#print axioms decode_unique

theorem segmentation_exists (bits : Bits) :
    ∃ ss p, bits = symsBits ss ++ p ∧ IncompleteCode p := by
  have all : ∀ rev : Bits, ∃ ss p, rev.reverse = symsBits ss ++ p ∧ IncompleteCode p := by
    intro rev
    induction rev with
    | nil => exact ⟨[], [], rfl, incomplete_nil⟩
    | cons b rev ih =>
      obtain ⟨ss, p, he, hp⟩ := ih
      obtain ⟨s, hs⟩ := incomplete_extend hp b
      simp only [List.reverse_cons]
      by_cases hsame : p ++ [b] = symBits s
      · refine ⟨ss ++ [s], [], ?_, incomplete_nil⟩
        simp only [symsBits, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rw [he, List.append_assoc, hsame]
        rfl
      · refine ⟨ss, p ++ [b], ?_, s, hs, ?_⟩
        · rw [he, List.append_assoc]
        · have hl := hs.length_le
          have hn : (p ++ [b]).length ≠ (symBits s).length := by
            intro hlen
            exact hsame (hs.eq_of_length hlen)
          omega
  simpa only [List.reverse_reverse] using all bits.reverse

theorem symbol_as_octet (s : Sym) (hne : s ≠ eos) :
    octetSym (UInt8.ofNat s.val) = s := by
  apply Fin.ext
  have hs := s.isLt
  have hnot : s.val ≠ 256 := by
    intro h
    apply hne
    exact Fin.ext h
  have hsmall : s.val < 256 := by omega
  simp [octetSym, Nat.mod_eq_of_lt hsmall]

theorem syms_as_octets (ss : List Sym) (hne : eos ∉ ss) :
    huffBits (ss.map (fun s => UInt8.ofNat s.val)) = symsBits ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hs : s ≠ eos := by intro h; exact hne (by simp [h])
    have ht : eos ∉ ss := by intro h; exact hne (by simp [h])
    simp only [List.map_cons, huffBits, symsBits, List.flatMap_cons] at ih ⊢
    rw [symbol_as_octet s hs, ih ht]

theorem invalid_has_error (data : List Byte)
    (hn : ¬ ∃ s, HuffmanDecodesTo data s) :
    ∃ e, HuffmanErrorApplies data e := by
  obtain ⟨ss, p, he, hp⟩ := segmentation_exists (octetsBits data)
  by_cases heos : eos ∈ ss
  · obtain ⟨before, after, hss⟩ := List.mem_iff_append.mp heos
    refine ⟨.eosSymbol, before, symsBits after ++ p, ?_⟩
    rw [he, hss]
    simp [symsBits, List.flatMap_append, List.append_assoc]
  · by_cases hlong : 7 < p.length
    · exact ⟨.paddingTooLong, ss, p, he, hp, hlong⟩
    · refine ⟨.paddingNotEos, ss, p, he, hp, ?_⟩
      intro hpre
      apply hn
      refine ⟨ss.map (fun s => UInt8.ofNat s.val), p, ?_, by omega, hpre⟩
      rw [syms_as_octets ss heos]
      exact he

theorem octet_roundtrip : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    byteBits (UInt8.ofNat (bitsVal [b0, b1, b2, b3, b4, b5, b6, b7])) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  decide +kernel

theorem bitsToOctets_roundtrip : ∀ bits : Bits, bits.length % 8 = 0 →
    octetsBits (bitsToOctets bits) = bits
  | [], _ => rfl
  | [a], h => by simp at h
  | [a, b], h => by simp at h
  | [a, b, c], h => by simp at h
  | [a, b, c, d], h => by simp at h
  | [a, b, c, d, e], h => by simp at h
  | [a, b, c, d, e, f], h => by simp at h
  | [a, b, c, d, e, f, g], h => by simp at h
  | a :: b :: c :: d :: e :: f :: g :: h :: rest, hl => by
    have hrest : rest.length % 8 = 0 := by
      simp only [List.length_cons] at hl
      omega
    simp only [bitsToOctets, octetsBits, List.flatMap_cons]
    rw [octet_roundtrip]
    change [a, b, c, d, e, f, g, h] ++ octetsBits (bitsToOctets rest) =
      a :: b :: c :: d :: e :: f :: g :: h :: rest
    rw [bitsToOctets_roundtrip rest hrest]
    rfl

theorem encoder_correct : HuffmanEncoderCorrect encodeHuffman := by
  intro s
  unfold HuffmanEncodes encodeHuffman
  apply bitsToOctets_roundtrip
  have hpad : padLen (huffBits s).length < 8 := by unfold padLen; omega
  rw [List.length_append, List.length_take, eos_length, Nat.min_eq_left (by omega)]
  unfold padLen
  omega

/-- Choose the unique valid decoding, or report an error that applies. -/
noncomputable def decoder (data : List Byte) : Except Interface.Error (List Byte) := by
  classical
  exact if h : ∃ s, HuffmanDecodesTo data s then .ok (Classical.choose h)
    else if HuffmanErrorApplies data .eosSymbol then .error .code else .error .padding

noncomputable def codec : Interface.Codec where
  decode := decoder
  encode := encodeHuffman
  encodedLen s := (encodeHuffman s).length

theorem codec_obligations (octetBound : Nat) : Interface.Obligations codec octetBound where
  decode data s := by
    classical
    simp only [codec, decoder]
    split
    · rename_i h
      constructor
      · intro he
        cases he
        exact Classical.choose_spec h
      · intro hs
        have he := decode_unique (Classical.choose_spec h) hs
        rw [he]
    · rename_i hn
      constructor
      · split <;> intro he <;> cases he
      · intro hs
        exact False.elim (hn ⟨s, hs⟩)
  decodeError data e := by
    classical
    simp only [codec, decoder]
    split
    · intro he; cases he
    · rename_i hn
      split
      · rename_i hc
        intro he
        cases he
        exact ⟨.eosSymbol, rfl, hc⟩
      · rename_i hc
        intro he
        cases he
        obtain ⟨err, herr⟩ := invalid_has_error data hn
        cases err with
        | eosSymbol => exact False.elim (hc herr)
        | paddingTooLong => exact ⟨.paddingTooLong, Or.inl rfl, herr⟩
        | paddingNotEos => exact ⟨.paddingNotEos, Or.inr rfl, herr⟩
  encode s _ := encoder_correct s
  encodedLen _ _ := rfl

theorem encodes_www : codec.encode (ascii "www.example.com") =
    [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] := by
  decide +kernel

theorem decodes_www : codec.decode
    [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] =
      .ok (ascii "www.example.com") := by
  apply ((codec_obligations 15).decode _ _).2
  exact (huffmanDecodesTo_iff_encodes _ _).2 (by decide +kernel)

#print axioms codec_obligations
#print axioms encodes_www
#print axioms decodes_www

end Fictionet.Spec.Huffman.Satisfiable
