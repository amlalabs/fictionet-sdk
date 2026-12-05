import RfcAcceptance
import HuffmanProofs.Top.Top
import HuffmanProofs.Lemmas.Stream

/-! # RFC acceptance of the Huffman codec

The top theorems of `HuffmanRefines/Top.lean` and `HuffmanRefines/Stream.lean`
against `HuffmanProtoSpec`
(RFC 7541 Section 5.2 and Appendix B).

`HuffmanDecoderCorrect` quantifies over octet strings of every length. The
streaming decoder `Decode` takes one octet at a time, so `decoder_rfc` states
the contract itself for it, over every length. `HuffmanEncoderCorrect` also
quantifies over every length, but the encoder reads its plain octets from one
slice, which holds at most `usize::MAX` octets, so no Rust function encodes
the longer strings; `encode_rfc` states `HuffmanEncodes` for every slice.
The integer and string literal rules of the spec (`PrefixSize`, `Int*`,
`String*`) are the HPACK and prefix-int codecs', not this crate's: it has no
code for the String Length integer or the H flag. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_huffman
open Fictionet.Spec.Huffman HuffmanRefines

/-- Empty data decodes to the empty string (no codes, no padding). -/
theorem empty_decodes : HuffmanDecodesTo [] [] :=
  ⟨[], by simp [octetsBits, huffBits, symsBits], by simp, List.nil_prefix⟩

/-- No error applies to empty data: EOS has 30 bits. -/
theorem empty_no_eos : ¬ HuffmanErrorApplies [] .eosSymbol := by
  rintro ⟨ss, rest, h⟩
  have hl := congrArg List.length h
  have : (symBits eos).length = 30 := by decide +kernel
  simp [octetsBits, this] at hl

/-- The octet 0 encodes to two octets (its code has 13 bits), never to none. -/
theorem zero_not_empty : ¬ HuffmanEncodes [0] [] := by decide +kernel

#rfc_acceptance decode_into_rfc
  (witness := ⟨Slice.from [] (by simp), Slice.from [] (by simp), trivial⟩)
  (mutant huffman.decode_into := fun _ room => ok (.Err (.Coding .Code), room))
  (refutes := fun claim => by
    obtain ⟨r, hr, -, hall⟩ := claim (Slice.from [] (by simp)) (Slice.from [] (by simp))
    simp only [ok.injEq] at hr
    subst hr
    obtain ⟨n, h1, -⟩ := hall [] (by simpa using empty_decodes) (by simp)
    cases h1)
  (pin := 11608631136315368644)

#rfc_acceptance decoded_len_rfc
  (witness := ⟨Slice.from [] (by simp), by simp, trivial⟩)
  (mutant huffman.decoded_len := fun _ => ok (.Err .Code))
  (refutes := fun claim => by
    obtain ⟨r, hr, h⟩ := claim (Slice.from [] (by simp)) (by simp)
    simp only [ok.injEq] at hr
    subst hr
    exact empty_no_eos (by simpa using h))
  (pin := 9458690581737595301)

#rfc_acceptance encode_rfc
  (witness := ⟨Slice.from [] (by simp), Slice.from [] (by simp), by simp, trivial⟩)
  (mutant huffman.Encode.Insts.Fictionet_codecEmitEmit.emit :=
    fun e out => ok ((0#usize, true), e, out))
  (refutes := fun claim => by
    obtain ⟨e, -, w, e', out', hem, henc⟩ :=
      claim (Slice.from [0#u8] (by scalar_tac)) (Slice.from [0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac))
        (by simp)
    simp only [ok.injEq, Prod.mk.injEq] at hem
    obtain ⟨⟨rfl, -⟩, -, rfl⟩ := hem
    exact zero_not_empty (by simpa using henc))
  (pin := 17297755680646721913)

#rfc_acceptance encoded_len_rfc
  (witness := ⟨Slice.from [] (by simp), by simp, trivial⟩)
  (mutant huffman.encoded_len := fun _ => ok 0#usize)
  (refutes := fun claim => by
    obtain ⟨n, hn, out, henc, hl⟩ := claim (Slice.from [0#u8] (by scalar_tac))
      (by have := length_usize_min; simp; omega)
    simp only [ok.injEq] at hn
    subst hn
    have : out = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    subst this
    exact zero_not_empty (by simpa using henc))
  (pin := 8571915084970114088)

#rfc_acceptance roundtrip_rfc
  (witness := ⟨Slice.from [] (by simp), Slice.from [] (by simp), Slice.from [] (by simp),
    by simp, by simp, trivial⟩)
  (mutant huffman.decode_into := fun _ room => ok (.Err (.Coding .Code), room))
  (refutes := fun claim => by
    obtain ⟨e, -, w, e', out', -, -, hall⟩ :=
      claim (Slice.from [] (by simp)) (Slice.from [] (by simp)) (Slice.from [] (by simp))
        (by simp) (by simp)
    obtain ⟨n, room', h, -⟩ :=
      hall (Slice.from (out'.val.take w.val) (by have := out'.property; simp only [List.length_take]; omega)) (by simp)
    simp at h)
  (pin := 6808246271420703395)

#rfc_acceptance decoder_rfc
  (witness := trivial)
  (mutant huffman.Decode.end := fun d => ok (.Err .Code, d))
  (refutes := fun claim => by
    obtain ⟨d0, hn, -⟩ := new_spec
    have h := ((claim.2 []).1 []).2 empty_decodes
    simp [hn, pure_tc_eq] at h)
  (pin := 9732436428872574230)

#rfc_coverage (spec := Huffman.Spec.ProtoSpec)
  Fictionet.Spec.Huffman.HuffmanDecodesTo => decode_into_rfc
  Fictionet.Spec.Huffman.ValidPadding => decode_into_rfc
  Fictionet.Spec.Huffman.HuffmanErrorApplies => decode_into_rfc
  Fictionet.Spec.Huffman.IncompleteCode => decode_into_rfc
  Fictionet.Spec.Huffman.HuffmanEncodes => encode_rfc
  Fictionet.Spec.Huffman.HuffmanDecoderCorrect => decoder_rfc
  Fictionet.Spec.Huffman.HuffmanEncoderCorrect => not covered
  Fictionet.Spec.Huffman.PrefixSize => not covered
  Fictionet.Spec.Huffman.IntRep => not covered
  Fictionet.Spec.Huffman.IntStart => not covered
  Fictionet.Spec.Huffman.IntErrorApplies => not covered
  Fictionet.Spec.Huffman.IntDecoderCorrect => not covered
  Fictionet.Spec.Huffman.IntEncodes => not covered
  Fictionet.Spec.Huffman.IntRepMinimal => not covered
  Fictionet.Spec.Huffman.IntEncoderCorrect => not covered
  Fictionet.Spec.Huffman.StringRep => not covered
  Fictionet.Spec.Huffman.StringErrorApplies => not covered
  Fictionet.Spec.Huffman.StringDecoderCorrect => not covered
  Fictionet.Spec.Huffman.StringEncodes => not covered
  Fictionet.Spec.Huffman.StringEncoderCorrect => not covered
