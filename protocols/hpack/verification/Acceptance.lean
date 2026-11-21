import RfcAcceptance
import HpackRefines.Top

/-! # RFC acceptance of the HPACK decoder

The top theorem of `HpackRefines/Top.lean` against `HpackProtoSpec` and
`HpackDecodeSpec` (RFC 7541 Sections 2 to 6). The refutation uses the first
representation of RFC 7541 Appendix C.4.1, `82` (indexed field 2,
`:method: GET`), which a decoder that always reports the decoding error
rejects although it decodes.

The crate's top theorem is about its decoder; no theorem here states the
encoder rules (`EncoderAllowed`, with the encoder's policy `anyInt`). -/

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
  Hpack.ContShape => not covered
  Hpack.EncoderAllowed => not covered
  Hpack.anyInt => not covered
