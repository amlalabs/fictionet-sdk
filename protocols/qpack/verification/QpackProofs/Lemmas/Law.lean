module

public import QpackProofs.Lemmas.Resume
public import QpackProofs.Lemmas.EncoderStream

@[expose] public section

set_option autoImplicit false

/-! # The QPACK decode law and the bounds

What the HTTP/3 engine cites for QPACK (RFC 9204) on the translated decoder.
For a decoder `d` that is the spec's decoder state `st` (`DecoderHolds d st`):

* the peer's encoder stream is `Qpack.processEncoderStream`
  (`encoder_stream_spec`, sections 3.2 and 4.3);
* an encoded field section is `Qpack.decodeSection`, the decoded lines are
  the spec's in order, and the decoder ends in `DecoderState.afterSection`
  (`decode_section_spec`, sections 2.1.2, 2.2.1 and 4.5); the only other
  outcomes are the resource refusals `TooLarge` (exactly `Exceeds`) and
  `Full` (the spec holds the section and the decoder holds `held_max`);
* a held section, once its stream is unblocked, is `Qpack.resumeSection`
  (`resume_spec`), and abandoning a stream is `DecoderState.onAbandon`
  (`abandon_holds`);
* the representations of a section whose prefix the engine read itself are
  `Qpack.decodeLines` (`decode_lines_spec`);
* a decoder instruction on the peer's decoder stream is
  `Qpack.parseDecoderInstr` (`read_feedback_spec`, section 4.4).

`decode_law` is the section law HTTP/3's step theorems cite. The bounds:
`table_bounded` (the table never exceeds its capacity, which never exceeds
the SETTINGS_QPACK_MAX_TABLE_CAPACITY the decoder sent) and
`decoded_bounded` (decoded lines never exceed the arena's budget). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]
set_option linter.unusedSectionVars false

/-- RFC 9204 sections 2.1.2, 2.2.1, 3.2 and 4.5, on the translated decoder:
every encoded field section decodes as `Qpack.decodeSection` says, into the
spec's lines in order, and leaves the decoder in the spec's next state; or
is refused for the decoder's own resources, exactly when they run out. -/
theorem decode_law (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (stream : U64) (sec : Slice U8) (hb : 2 * sec.val.length ≤ Usize.max)
    (out : decoder.Lines LO LL) (hs : Storage out) :
    ∃ o d' out', decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d stream sec out = ok (o, d', out') ∧
      (d'.limits = d.limits ∧ d'.excess = d.excess) ∧ out'.budget = out.budget ∧
      ∃ ls, LinesHolds out' ls ∧
      SectionOutcome (limitsOf d.limits) (policyOf d.excess) st stream.val (octs sec.val)
        out.budget.val (sh.view d.held).length ls o ∧
      SectionState d st stream.val (octs sec.val) ls o d' :=
  decode_section_spec d st hd stream sec out hb hs

/-- The table never exceeds its capacity, and its capacity never exceeds the
maximum the decoder advertised (RFC 9204 sections 3.2.1 to 3.2.3). -/
theorem table_bounded (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st) :
    d.table.size.val ≤ d.capacity.val ∧ d.capacity.val ≤ d.max_capacity.val ∧
      d.max_capacity.val = st.maxTableCapacity := by
  refine ⟨?_, ?_, hd.max⟩
  · rw [hd.table.size_eq, ← size_ring, hd.capacity]; exact hd.size_le
  · rw [hd.capacity, hd.max]; exact hd.capacity_le

/-- Decoded lines never exceed the arena's budget (RFC 9114 section 4.2.2's
size: octets plus 32 per line). -/
theorem decoded_bounded (o : decoder.Lines LO LL) (ls : List Qpack.FieldLine) (h : LinesHolds o ls) :
    linesSize ls ≤ o.budget.val ∧ o.charged.val = linesSize ls := by
  refine ⟨?_, h.charged⟩
  rw [← h.charged]; exact h.fits

end QpackRefines
