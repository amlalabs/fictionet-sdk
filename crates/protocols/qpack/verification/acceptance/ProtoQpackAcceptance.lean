import RfcAcceptance
import QpackProofs.Lemmas.Top
import QpackProofs.Top.Witnesses
import Qpack.Facts.ProtoSpec
import Qpack.Spec.Decode
import Qpack.Facts.DecodeTable
import QpackProofs.Top.Emitters
import QpackProofs.Lemmas.ProtoPrefix

/-! # RFC acceptance of the QPACK codec

Against `Qpack.Spec.ProtoSpec` and `Qpack.Spec.Decode` (RFC 9204):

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

/-! ## The decoder's memory in the witnesses: arrays

No table (a maximum capacity of 0): no octets, the one row `layout` gives
for them, no scratch octets, eight held rows; an arena of 4096 octets and
its 128 rows. -/

def exOctets : Array U8 0#usize := Array.repeat 0#usize 0#u8
def exRing : Array fictionet_proto_hpack.table.Row 1#usize :=
  Array.repeat 1#usize (fictionet_proto_hpack.table.Row.mk 0#usize 0#usize 0#usize)
def exScratch : Array U8 0#usize := Array.repeat 0#usize 0#u8
def exHeld : Array decoder.Held 8#usize :=
  Array.repeat 8#usize (decoder.Held.mk 0#u64 0#u64 0#u64)
def exLines : Array U8 4096#usize := Array.repeat 4096#usize 0#u8
def exRows : Array decoder.Line 128#usize :=
  Array.repeat 128#usize (decoder.Line.mk 0#usize 0#usize 0#usize false)

abbrev aO := HpackRefines.Store.array U8 0#usize
abbrev aR := HpackRefines.Store.array fictionet_proto_hpack.table.Row 1#usize
abbrev aS := HpackRefines.Store.array U8 0#usize
abbrev aH := HpackRefines.Store.array decoder.Held 8#usize
abbrev aLO := HpackRefines.Store.array U8 4096#usize
abbrev aLL := HpackRefines.Store.array decoder.Line 128#usize

theorem exOctets_length : (aO.view exOctets).length = 0 := HpackRefines.Store.array_length _
theorem exRing_length : (aR.view exRing).length = (aO.view exOctets).length / 32 + 1 := by
  rw [HpackRefines.Store.array_length, HpackRefines.Store.array_length]; rfl
theorem exScratch_length : (aS.view exScratch).length = (aO.view exOctets).length := by
  rw [HpackRefines.Store.array_length, HpackRefines.Store.array_length]
theorem exHeld_length : (aH.view exHeld).length < Usize.max := by
  rw [HpackRefines.Store.array_length]; have := usize_big; show 8 < Usize.max; omega
theorem exRows_length : (aLL.view exRows).length = (aLO.view exLines).length / 32 := by
  rw [HpackRefines.Store.array_length, HpackRefines.Store.array_length]; rfl

theorem exL : 9 ≤ lim.octets_max.val ∧ lim.octets_max.val + 2 ≤ Usize.max := by
  have := usize_big; simp [lim]; omega

#rfc_acceptance decoder_rfc
  (witness := by
    exists Array U8 0#usize, Array fictionet_proto_hpack.table.Row 1#usize, Array U8 0#usize,
      Array decoder.Held 8#usize, Array U8 4096#usize, Array decoder.Line 128#usize,
      aO.r, aO.m, aO.view, aO.as_ref, aO.as_mut, aR.r, aR.m, aR.view, aR.as_ref, aR.as_mut,
      aS.r, aS.m, aS.view, aS.as_ref, aS.as_mut, aH.r, aH.m, aH.view, aH.as_ref, aH.as_mut,
      aLO.r, aLO.m, aLO.view, aLO.as_ref, aLO.as_mut, aLL.r, aLL.m, aLL.view, aLL.as_ref, aLL.as_mut,
      exOctets, exRing, exScratch, exHeld, 0#usize, lim, .Reject, exRing_length, exScratch_length,
      exHeld_length, exL)
  (mutant decoder.Decoder.decode_section :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ d _ _ out => ok (.Failed .Connection, d, out))
  (refutes := fun claim => by
    obtain ⟨_, _, hrest⟩ :=
      claim aO.r aO.m aO.view aO.as_ref aO.as_mut aR.r aR.m aR.view aR.as_ref aR.as_mut
        aS.r aS.m aS.view aS.as_ref aS.as_mut aH.r aH.m aH.view aH.as_ref aH.as_mut
        aLO.r aLO.m aLO.view aLO.as_ref aLO.as_mut aLL.r aLL.m aLL.view aLL.as_ref aLL.as_mut
        exOctets exRing exScratch exHeld 0#usize lim .Reject exRing_length exScratch_length
        exHeld_length exL
    have hwb := hrest.2.1
    have htail := hrest.2.2
    have hdec := htail.2.1
    obtain ⟨d, -, hR⟩ := hrest.1
    obtain ⟨out, -, hF, -⟩ := hwb exLines exRows exRows_length
    obtain ⟨o, d', out', hds⟩ := hdec d _ hR 0#u64 b1 (small_wire _ _ (by decide)) out hF
    have h := hds.1
    have hm := hds.2.2.2
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    rw [exOctets_length] at hm
    have := hm.1.symm.trans b1_spec
    simp at this)
  (pin := 8358567550075452466)

/-! ## The readers (Sections 4.1, 4.3, 4.4 and 4.5.2 to 4.5.6)

Each refutation reads one octet the RFC gives a meaning to, which a reader
that always reports truncation rejects. -/

theorem one_octet (x : U8) : [x].length ≤ 2 ^ 32 - 1 := by simp

theorem here_zero (x : U8) : (0#usize).val < (wire [x] (one_octet x)).val.length := by
  rw [wire_length]; simp

#rfc_acceptance read_representation_rfc
  (witness := by
    exists lim, lim_valid, wire [0xC1#u8] (one_octet _), small_wire _ _ (by decide), 0#usize,
      here_zero _)
  (mutant decoder.read_representation := fun _ _ _ => ok (.Err .Truncated))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim lim lim_valid (wire [0xC1#u8] (one_octet _))
      (small_wire _ _ (by decide)) 0#usize (here_zero _)
    simp only [ok.injEq] at hr
    subst hr
    revert hm
    decide +kernel)
  (pin := 17578962281387019667)

#rfc_acceptance read_instruction_rfc
  (witness := by
    exists lim, lim_valid, wire [0x20#u8] (one_octet _), small_wire _ _ (by decide), 0#usize,
      here_zero _)
  (mutant decoder.read_instruction := fun _ _ _ => ok (.Err .Truncated))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim lim lim_valid (wire [0x20#u8] (one_octet _))
      (small_wire _ _ (by decide)) 0#usize (here_zero _)
    simp only [ok.injEq] at hr
    subst hr
    revert hm
    decide +kernel)
  (pin := 8815892192939043696)

#rfc_acceptance read_feedback_rfc
  (witness := by
    exists lim, lim_valid, wire [0x80#u8] (one_octet _), 0#usize, here_zero _)
  (mutant decoder.read_feedback := fun _ _ _ => ok (.Err .Truncated))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim lim lim_valid (wire [0x80#u8] (one_octet _)) 0#usize (here_zero _)
    simp only [ok.injEq] at hr
    subst hr
    revert hm
    decide +kernel)
  (pin := 14370075004406484701)

/-! ## The prefix arithmetic of `qpack.rs` (Sections 4.5.1.1 and 4.5.1.2) -/

#rfc_acceptance QpackProtoRefines.required_insert_count_spec
  (witness := by
    exists 0#u64, 0#u64, 0#u64, 0, (by decide), (by scalar_tac))
  (mutant qpack.required_insert_count := fun _ _ _ => ok (.Err .InsertCount))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim 0#u64 0#u64 0#u64 0 (by decide) (by scalar_tac)
    simp only [ok.injEq] at hr
    subst hr
    simp [Qpack.decodeRequiredInsertCount] at hm)
  (pin := 18248706250735866130)

#rfc_acceptance QpackProtoRefines.base_of_spec
  (witness := by
    exists 0#u64, 0#u64, false, (by scalar_tac))
  (mutant qpack.base_of := fun _ _ _ => ok (.Err .Base))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim 0#u64 0#u64 false (by scalar_tac)
    simp only [ok.injEq] at hr
    subst hr
    simp [Qpack.decodeBase] at hm)
  (pin := 18371529538272548420)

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
  (pin := 15870991186300316822)

open QpackEmitters in
#rfc_acceptance encoder_instruction_emit_rfc
  (witness := by
    exists .SetCapacity 0#u64, wire [] empty_wire, false, empty_room, trivial)
  (mutant qpack.EncoderInstruction.emitter := fun _ _ _ => ok (.Err .Text))
  (refutes := fun claim => by
    obtain ⟨put, hput, -⟩ := claim (.SetCapacity 0#u64) (wire [] empty_wire) false empty_room trivial
    simp at hput)
  (pin := 3563574194063600281)

open QpackEmitters in
#rfc_acceptance section_emit_rfc
  (witness := by
    exists .Indexed true 1#u64, wire [] empty_wire, false, empty_room, trivial)
  (mutant qpack.Section.emitter := fun _ _ _ => ok (.Err .Text))
  (refutes := fun claim => by
    obtain ⟨put, hput, -⟩ := claim (.Indexed true 1#u64) (wire [] empty_wire) false empty_room trivial
    simp at hput)
  (pin := 14027675915858443666)

open QpackEmitters in
#rfc_acceptance prefix_emit_rfc
  (witness := by
    exists 0, 0#u64, (by decide), qpack.Base.mk 0#u64 0#u64, Or.inl rfl, wire [] empty_wire, false)
  (mutant qpack.Prefix.of := fun _ _ => ok (.Err .InsertCount))
  (refutes := fun claim => by
    obtain ⟨p, hp, -⟩ := claim 0 0#u64 (by decide) (qpack.Base.mk 0#u64 0#u64) (Or.inl rfl)
      (wire [] empty_wire) false
    simp at hp)
  (pin := 13751039681110608228)

open QpackEmitters in
#rfc_acceptance section_octets_rfc
  (witness := by
    exists 0, 0#u64, (by decide), qpack.Base.mk 0#u64 0#u64, Or.inl rfl, wire [] empty_wire, false,
      empty_room, [], (fun _ h => by cases h))
  (mutant qpack.Prefix.of := fun _ _ => ok (.Err .InsertCount))
  (refutes := fun claim => by
    obtain ⟨p, hp, -⟩ := claim 0 0#u64 (by decide) (qpack.Base.mk 0#u64 0#u64) (Or.inl rfl)
      (wire [] empty_wire) false empty_room [] (fun _ h => by cases h)
    simp at hp)
  (pin := 11462117384571780185)

/-! ## The error a failed field section allows (Sections 6 and 7.4)

The refutation is the decoder that fails every section as a connection
error, on Appendix B.1, which decodes: no error is allowed for it. -/

#rfc_acceptance decoder_errors_rfc
  (witness := by
    exists Array U8 0#usize, Array fictionet_proto_hpack.table.Row 1#usize, Array U8 0#usize,
      Array decoder.Held 8#usize, Array U8 4096#usize, Array decoder.Line 128#usize,
      aO.r, aO.m, aO.view, aO.as_ref, aO.as_mut, aR.r, aR.m, aR.view, aR.as_ref, aR.as_mut,
      aS.r, aS.m, aS.view, aS.as_ref, aS.as_mut, aH.r, aH.m, aH.view, aH.as_ref, aH.as_mut,
      aLO.r, aLO.m, aLO.view, aLO.as_ref, aLO.as_mut, aLL.r, aLL.m, aLL.view, aLL.as_ref, aLL.as_mut,
      exOctets, exRing, exScratch, exHeld, 0#usize, lim, .Reject, exRing_length, exScratch_length,
      exHeld_length, exL)
  (mutant decoder.Decoder.decode_section :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ d _ _ out => ok (.Failed .Connection, d, out))
  (refutes := fun claim => by
    obtain ⟨_, _, hrest⟩ :=
      claim aO.r aO.m aO.view aO.as_ref aO.as_mut aR.r aR.m aR.view aR.as_ref aR.as_mut
        aS.r aS.m aS.view aS.as_ref aS.as_mut aH.r aH.m aH.view aH.as_ref aH.as_mut
        aLO.r aLO.m aLO.view aLO.as_ref aLO.as_mut aLL.r aLL.m aLL.view aLL.as_ref aLL.as_mut
        exOctets exRing exScratch exHeld 0#usize lim .Reject exRing_length exScratch_length
        exHeld_length exL
    have hwb := hrest.2.1
    have htail := hrest.2.2
    have hdec := htail.2.1
    obtain ⟨d, -, hR⟩ := hrest.1
    obtain ⟨out, -, hF⟩ := hwb exLines exRows exRows_length
    obtain ⟨o, d', out', hds⟩ := hdec d _ hR 0#u64 b1 (small_wire _ _ (by decide)) out hF
    have h := hds.1
    have hall := hds.2.2.2
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    rw [exOctets_length] at hall
    obtain ⟨e, he, -⟩ := hall .Connection rfl ⟨.decompressionFailed, .connection⟩ rfl
      (by decide) (fun _ => rfl)
    have := he.symm.trans b1_spec
    simp at this)
  (pin := 15314144482936936266)

#rfc_coverage (spec := Qpack.Spec.ProtoSpec, Qpack.Spec.Decode)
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
