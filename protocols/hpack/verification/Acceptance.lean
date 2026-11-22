import RfcAcceptance
import HpackRefines.Top
import HpackRefines.Encode

/-! # RFC acceptance of the HPACK decoder

The top theorem of `HpackRefines/Top.lean` against `HpackProtoSpec` and
`HpackDecodeSpec` (RFC 7541 Sections 2 to 6). The refutation uses the first
representation of RFC 7541 Appendix C.4.1, `82` (indexed field 2,
`:method: GET`), which a decoder that always reports the decoding error
rejects although it decodes.

`encode_rfc`, `literal_encode_rfc` and `integer_octets_rfc` (in
`HpackRefines/Encode.lean`) are about the crate's encoder,
`Representation::emitter` and `Literal::emitter` with `Put::emit`: what one
call with room for the whole encoding writes is a representation, string
literal or integer RFC 7541 Sections 5 and 6 allow an encoder to send
(`Hpack.anyInt`). The crate has no header-list encoder: it emits the
representation its caller names, and keeps no encoder-side dynamic table,
so no theorem states `EncoderAllowed`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_hpack
open HpackRefines

/-- Integer limits of 2^20 in value and 8 octets for every use. -/
def exampleLimits : decoder.Limits :=
  ⟨⟨1048576#u64, 8#usize⟩, ⟨1048576#u64, 8#usize⟩, ⟨1048576#u64, 8#usize⟩,
    ⟨1048576#u64, 8#usize⟩⟩

/-- C.4.1: the block `82` decodes (strict) from the initial context. -/
theorem c41_decodes (L : Hpack.Limits) (n : Nat) (hv : 2 ≤ L.maxValue .fieldIndex)
    (hk : 1 ≤ L.maxOctets .fieldIndex) :
    ∃ hs c', Hpack.Decodes L true (Hpack.Ctx.initial n) [0x82] hs c' :=
  ⟨_, _, [.indexed 2], ⟨[0x82], [], rfl, ⟨by decide, by decide, hv, hk⟩, rfl⟩,
    fun _ => ⟨⟨[], [.indexed 2], rfl, by simp, by simp [Hpack.Rep.isSizeUpdate]⟩, trivial⟩,
    _, rfl, rfl⟩

#rfc_acceptance decoder_rfc
  (witness := ⟨4096#usize, 4096#usize, exampleLimits, by decide, by decide, trivial⟩)
  (mutant decoder.Decoder.decode := fun d _ out => ok (.Err .Compression, d, out))
  (refutes := fun claim => by
    obtain ⟨R, F, ⟨d, -, hR⟩, hwb, -, hdec⟩ :=
      claim 4096#usize 4096#usize exampleLimits (by decide) (by decide)
    obtain ⟨out, -, hF, -⟩ := hwb 1000#usize
    obtain ⟨r, d', out', h, -, -, hm⟩ :=
      hdec d _ hR (Slice.from [0x82#u8] (by scalar_tac)) out hF
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    apply hm
    have hb : ((Slice.from [0x82#u8] (by scalar_tac)).val.map fun b => UInt8.ofNat b.val) =
        [0x82] := by decide
    rw [hb]
    exact c41_decodes _ _ (by decide) (by decide))
  (pin := 6399397320306222559)

/-- The literal `a`: a one-octet raw string, as a span of the input `61`. -/
def exampleLiteral : hpack.Literal := ⟨⟨0#usize, 1#usize⟩, false⟩

def exampleInput : Slice U8 := Slice.from [0x61#u8] (by scalar_tac)

theorem exampleSpan :
    fictionet_codec.parse.Span.of exampleLiteral.value exampleInput = ok (some exampleInput) :=
  rfl

#rfc_acceptance encode_rfc
  (witness := ⟨.Indexed 2#u64, exampleInput, trivial⟩)
  (mutant hpack.Representation.emitter := fun _ _ => ok (.Err .Index))
  (refutes := fun claim => by
    obtain ⟨-, h2⟩ := claim (.Indexed 2#u64) exampleInput
    obtain ⟨p, W, he, -⟩ := h2 (by decide)
    simp at he)
  (pin := 13703786081570188031)

#rfc_acceptance literal_encode_rfc
  (witness := ⟨exampleLiteral, exampleInput, exampleInput, exampleSpan, trivial⟩)
  (mutant hpack.Literal.emitter := fun _ _ => ok (.Err .Text))
  (refutes := fun claim => by
    obtain ⟨s, W, he, -⟩ := claim exampleLiteral exampleInput exampleInput exampleSpan
    simp at he)
  (pin := 2816107218420372188)

#rfc_acceptance integer_octets_rfc
  (witness := ⟨exampleInput, trivial⟩)
  (mutant hpack.Representation.emitter := fun _ _ => ok (.Err .Index))
  (refutes := fun claim => by
    obtain ⟨-, h2⟩ := claim exampleInput
    obtain ⟨p, W, he, -⟩ := h2 0#u64
    simp at he)
  (pin := 10989804889852629844)

#rfc_coverage (spec := HpackProtoSpec, HpackDecodeSpec)
  Hpack.Decodes => decoder_rfc
  Hpack.DecoderAllowed => decoder_rfc
  Hpack.BlockWire => decoder_rfc
  Hpack.RepWire => decoder_rfc
  Hpack.StrWire => decoder_rfc
  Hpack.IntIn => decoder_rfc
  Hpack.IntWire => decoder_rfc
  Hpack.HuffDecodes => decoder_rfc
  Hpack.UpdatesFirst => decoder_rfc
  Hpack.PendingMet => decoder_rfc
  Hpack.Limits.policy => decoder_rfc
  Hpack.ContShape => integer_octets_rfc
  Hpack.EncoderAllowed => not covered
  Hpack.anyInt => encode_rfc
