import RfcAcceptance
import QpackRefines.Top
import QpackWitnesses
import QpackProtoSpec
import QpackDecodeSpec

/-! # RFC acceptance of the QPACK decoder

The top theorem of `QpackRefines/Top.lean` against `QpackProtoSpec` and
`QpackDecodeSpec` (RFC 9204). The refutation uses RFC 9204 Appendix B.1
(`:path: /index.html` as a literal with a static name reference), which a
decoder that fails every section rejects although it decodes.

The spec states the decoder's rules as functions: `processEncoderStream`,
`decodeSection`, `DecoderState.afterSection` and `DecoderState.onAbandon`,
which `decoder_rfc` states the decoder follows. `#rfc_coverage` lists the
spec's propositions: the wire relations of encoder output and instruction
octets, which no theorem here states. Not stated either: resuming a held
section (`resumeSection`) and reading the decoder stream
(`parseDecoderInstr`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_qpack
open QpackRefines QpackWitnesses

#rfc_acceptance decoder_rfc
  (witness := ⟨0#usize, 0#usize, 8#usize, lim, .Reject,
    by have := usize_big; simp; omega, by have := usize_big; simp; omega, lim_valid, trivial⟩)
  (mutant decoder.Decoder.decode_section := fun d _ _ out => ok (.Failed .Connection, d, out))
  (refutes := fun claim => by
    obtain ⟨R, F, ⟨d, -, hR⟩, hwb, -, hdec, -⟩ :=
      claim 0#usize 0#usize 8#usize lim .Reject (by have := usize_big; simp; omega)
        (by have := usize_big; simp; omega) lim_valid
    obtain ⟨out, -, hF, -⟩ := hwb 4096#usize
    obtain ⟨o, d', out', h, -, -, hm⟩ :=
      hdec d _ hR 0#u64 b1 (small_wire _ _ (by decide)) out hF
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    have := hm.1.symm.trans b1_spec
    simp at this)
  (pin := 10687882487219832081)

#rfc_coverage (spec := QpackProtoSpec, QpackDecodeSpec)
  Qpack.BlockedSectionHeld => not covered
  Qpack.DecoderInstrOctets => not covered
  Qpack.EncoderCreditSufficient => not covered
  Qpack.EncoderInstrOctets => not covered
  Qpack.HuffmanDecodes => not covered
  Qpack.PrefixOctets => not covered
  Qpack.RepOctets => not covered
  Qpack.SectionOctets => not covered
  Qpack.Limits.CoversField => not covered
  Qpack.QpackError.allows => not covered
