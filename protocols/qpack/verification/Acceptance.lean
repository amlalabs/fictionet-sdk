import RfcAcceptance
import QpackRefines.Top
import QpackWitnesses
import QpackProtoSpec
import QpackDecodeSpec
import QpackEmitters
import QpackProtoRefines.Prefix

/-! # RFC acceptance of the QPACK codec

Against `QpackProtoSpec` and `QpackDecodeSpec` (RFC 9204):

* `decoder_rfc` (`QpackRefines/Top.lean`): the decoder follows the spec's
  `processEncoderStream`, `decodeSection`, `DecoderState.afterSection` and
  `DecoderState.onAbandon`. The refutation uses RFC 9204 Appendix B.1
  (`:path: /index.html` as a literal with a static name reference), which a
  decoder that fails every section rejects although it decodes.
  `decoder_errors_rfc` (`QpackRefines/Errors.lean`): from every reachable
  decoder, the error a failed section's scope gives is one
  `QpackError.allows`.
* The readers (`QpackRefines/Readers.lean`): `read_representation`,
  `read_instruction` and `read_feedback` read as `parseRep`,
  `parseEncoderInstr` and `parseDecoderInstr` do, strings through
  `HuffmanDecodes`.
* The prefix arithmetic of `qpack.rs` (`QpackProtoRefines/Prefix.lean`):
  `required_insert_count` and `base_of` are `decodeRequiredInsertCount` and
  `decodeBase`.
* The writers (`QpackEmitters.lean`): what the emitters of `qpack.rs` write
  is the spec's `EncoderInstr.encode`, `DecoderInstr.encode`, `Rep.encode`
  and `encodePrefix`, which the RFC permits (`EncoderInstrOctets`,
  `DecoderInstrOctets`, `RepOctets`, `PrefixOctets`); a prefix and
  representations written in order are a `SectionOctets`.

Not covered, with no code in this crate for them: `BlockedSectionHeld` and
`EncoderCreditSufficient` are about QUIC flow-control credit, which the
HTTP/3 stream layer holds; `Limits.CoversField` is the caller's choice of
the limits it gives `Decoder::new`. Not stated either: resuming a held
section (`resumeSection`). -/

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

/-! ## The readers (Sections 4.1, 4.3, 4.4 and 4.5.2 to 4.5.6)

Each refutation reads one octet the RFC gives a meaning to, which a reader
that always reports truncation rejects. -/

theorem one_octet (x : U8) : [x].length ≤ 2 ^ 32 - 1 := by simp

theorem here_zero (x : U8) : (0#usize).val < (wire [x] (one_octet x)).val.length := by
  rw [wire_length]; simp

#rfc_acceptance read_representation_rfc
  (witness := ⟨lim, lim_valid, wire [0xC1#u8] (one_octet _), small_wire _ _ (by decide), 0#usize,
    here_zero _, trivial⟩)
  (mutant decoder.read_representation := fun _ _ _ => ok (.Err .Truncated))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim lim lim_valid (wire [0xC1#u8] (one_octet _))
      (small_wire _ _ (by decide)) 0#usize (here_zero _)
    simp only [ok.injEq] at hr
    subst hr
    revert hm
    decide +kernel)
  (pin := 11655429584952430738)

#rfc_acceptance read_instruction_rfc
  (witness := ⟨lim, lim_valid, wire [0x20#u8] (one_octet _), small_wire _ _ (by decide), 0#usize,
    here_zero _, trivial⟩)
  (mutant decoder.read_instruction := fun _ _ _ => ok (.Err .Truncated))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim lim lim_valid (wire [0x20#u8] (one_octet _))
      (small_wire _ _ (by decide)) 0#usize (here_zero _)
    simp only [ok.injEq] at hr
    subst hr
    revert hm
    decide +kernel)
  (pin := 16762457451249470209)

#rfc_acceptance read_feedback_rfc
  (witness := ⟨lim, lim_valid, wire [0x80#u8] (one_octet _), 0#usize, here_zero _, trivial⟩)
  (mutant decoder.read_feedback := fun _ _ _ => ok (.Err .Truncated))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim lim lim_valid (wire [0x80#u8] (one_octet _)) 0#usize (here_zero _)
    simp only [ok.injEq] at hr
    subst hr
    revert hm
    decide +kernel)
  (pin := 11443714402369513213)

/-! ## The prefix arithmetic of `qpack.rs` (Sections 4.5.1.1 and 4.5.1.2) -/

#rfc_acceptance QpackProtoRefines.required_insert_count_spec
  (witness := ⟨0#u64, 0#u64, 0#u64, 0, by decide, by scalar_tac, trivial⟩)
  (mutant qpack.required_insert_count := fun _ _ _ => ok (.Err .InsertCount))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim 0#u64 0#u64 0#u64 0 (by decide) (by scalar_tac)
    simp only [ok.injEq] at hr
    subst hr
    simp [Qpack.decodeRequiredInsertCount] at hm)
  (pin := 3763031769997066627)

#rfc_acceptance QpackProtoRefines.base_of_spec
  (witness := ⟨0#u64, 0#u64, false, by scalar_tac, trivial⟩)
  (mutant qpack.base_of := fun _ _ _ => ok (.Err .Base))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim 0#u64 0#u64 false (by scalar_tac)
    simp only [ok.injEq] at hr
    subst hr
    simp [Qpack.decodeBase] at hm)
  (pin := 11674205059900484582)

/-! ## The writers (Sections 4.3, 4.4 and 4.5)

Each refutation asks a writer that refuses everything for an element the
RFC lets it write. -/

theorem empty_wire : ([] : List U8).length ≤ 2 ^ 32 - 1 := by decide

theorem empty_room : 4 * (wire [] empty_wire).val.length ≤ Usize.max := by
  rw [wire_length]; simp

open QpackEmitters in
#rfc_acceptance decoder_instruction_emit_rfc
  (witness := ⟨.SectionAck 0#u64, trivial⟩)
  (mutant qpack.DecoderInstruction.emitter := fun _ => ok (.Err .ZeroIncrement))
  (refutes := fun claim => by
    obtain ⟨put, hput, -⟩ := (claim (.SectionAck 0#u64)).2 (fun k hk => by cases hk)
    simp at hput)
  (pin := 11264456313230982127)

open QpackEmitters in
#rfc_acceptance encoder_instruction_emit_rfc
  (witness := ⟨.SetCapacity 0#u64, wire [] empty_wire, false, empty_room, trivial, trivial⟩)
  (mutant qpack.EncoderInstruction.emitter := fun _ _ _ => ok (.Err .Text))
  (refutes := fun claim => by
    obtain ⟨put, hput, -⟩ := claim (.SetCapacity 0#u64) (wire [] empty_wire) false empty_room trivial
    simp at hput)
  (pin := 10281625338194146883)

open QpackEmitters in
#rfc_acceptance section_emit_rfc
  (witness := ⟨.Indexed true 1#u64, wire [] empty_wire, false, empty_room, trivial, trivial⟩)
  (mutant qpack.Section.emitter := fun _ _ _ => ok (.Err .Text))
  (refutes := fun claim => by
    obtain ⟨put, hput, -⟩ := claim (.Indexed true 1#u64) (wire [] empty_wire) false empty_room trivial
    simp at hput)
  (pin := 7316945365489647730)

open QpackEmitters in
#rfc_acceptance prefix_emit_rfc
  (witness := ⟨0, 0#u64, by decide, ⟨0#u64, 0#u64⟩, Or.inl rfl, wire [] empty_wire, false, trivial⟩)
  (mutant qpack.Prefix.of := fun _ _ => ok (.Err .InsertCount))
  (refutes := fun claim => by
    obtain ⟨p, hp, -⟩ := claim 0 0#u64 (by decide) ⟨0#u64, 0#u64⟩ (Or.inl rfl) (wire [] empty_wire) false
    simp at hp)
  (pin := 11635958860967322729)

open QpackEmitters in
#rfc_acceptance section_octets_rfc
  (witness := ⟨0, 0#u64, by decide, ⟨0#u64, 0#u64⟩, Or.inl rfl, wire [] empty_wire, false, empty_room,
    [], (fun _ h => by cases h), trivial⟩)
  (mutant qpack.Prefix.of := fun _ _ => ok (.Err .InsertCount))
  (refutes := fun claim => by
    obtain ⟨p, hp, -⟩ := claim 0 0#u64 (by decide) ⟨0#u64, 0#u64⟩ (Or.inl rfl) (wire [] empty_wire) false
      empty_room [] (fun _ h => by cases h)
    simp at hp)
  (pin := 1643689386454464398)

/-! ## The error a failed field section allows (Sections 6 and 7.4)

The refutation is the decoder that fails every section as a connection
error, on Appendix B.1, which decodes: no error is allowed for it. -/

#rfc_acceptance decoder_errors_rfc
  (witness := ⟨0#usize, 0#usize, 8#usize, lim, .Reject,
    by have := usize_big; simp; omega, by have := usize_big; simp; omega, lim_valid, trivial⟩)
  (mutant decoder.Decoder.decode_section := fun d _ _ out => ok (.Failed .Connection, d, out))
  (refutes := fun claim => by
    obtain ⟨R, F, ⟨d, -, hR⟩, hwb, -, hdec, -⟩ :=
      claim 0#usize 0#usize 8#usize lim .Reject (by have := usize_big; simp; omega)
        (by have := usize_big; simp; omega) lim_valid
    obtain ⟨out, -, hF⟩ := hwb 4096#usize
    obtain ⟨o, d', out', h, -, -, hall⟩ :=
      hdec d _ hR 0#u64 b1 (small_wire _ _ (by decide)) out hF
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    obtain ⟨e, he, -⟩ := hall .Connection rfl ⟨.decompressionFailed, .connection⟩ rfl
      (by decide) (fun _ => rfl)
    have := he.symm.trans b1_spec
    simp at this)
  (pin := 1696812235140356145)

#rfc_coverage (spec := QpackProtoSpec, QpackDecodeSpec)
  Qpack.BlockedSectionHeld => not covered
  Qpack.DecoderInstrOctets => QpackEmitters.decoder_instruction_emit_rfc
  Qpack.EncoderCreditSufficient => not covered
  Qpack.EncoderInstrOctets => QpackEmitters.encoder_instruction_emit_rfc
  Qpack.HuffmanDecodes => QpackRefines.read_representation_rfc
  Qpack.PrefixOctets => QpackEmitters.prefix_emit_rfc
  Qpack.RepOctets => QpackEmitters.section_emit_rfc
  Qpack.SectionOctets => QpackEmitters.section_octets_rfc
  Qpack.Limits.CoversField => not covered
  Qpack.QpackError.allows => QpackRefines.decoder_errors_rfc
  Qpack.parseRep => QpackRefines.read_representation_rfc
  Qpack.parseEncoderInstr => QpackRefines.read_instruction_rfc
  Qpack.parseDecoderInstr => QpackRefines.read_feedback_rfc
  Qpack.decodeRequiredInsertCount => QpackProtoRefines.required_insert_count_spec
  Qpack.decodeBase => QpackProtoRefines.base_of_spec
  Qpack.EncoderInstr.encode => QpackEmitters.encoder_instruction_emit_rfc
  Qpack.DecoderInstr.encode => QpackEmitters.decoder_instruction_emit_rfc
  Qpack.Rep.encode => QpackEmitters.section_emit_rfc
  Qpack.encodePrefix => QpackEmitters.prefix_emit_rfc
  Qpack.processEncoderStream => QpackRefines.decoder_rfc
  Qpack.decodeSection => QpackRefines.decoder_rfc
