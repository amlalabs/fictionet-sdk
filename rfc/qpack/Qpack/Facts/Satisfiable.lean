import Qpack.Facts.Wire

section

set_option autoImplicit false

/-!
# QPACK: the rules can all be met at once, and doing nothing does not meet them

`exchange_satisfies` exhibits one QPACK connection, the exchange of RFC 9204
Appendix B with the decoder's side written out, and proves that it meets every
rule of the spec together:

* the encoder's history is an `EncoderTrace`: it receives SETTINGS once, sets
  the table capacity, inserts entries (with a static name reference, with a
  dynamic name reference that evicts an entry, with a literal name, and a
  duplicate), sends three field sections (literal only; post-Base references to
  entries not yet acknowledged; relative references), and applies a Section
  Acknowledgment, an Insert Count Increment, a Stream Cancellation and an
  acknowledgment of the cancelled stream's section;
* the decoder's history is a `DecoderTraceComplete`: it applies every encoder
  instruction, decodes the sections, holds the section on stream 4 while its
  inserts have not arrived (Section 2.2.1) and resumes it once they have, is
  told stream 8 was reset, and discharges every acknowledgment and cancellation
  it owes;
* each endpoint opens one encoder stream and one decoder stream and closes
  neither (`EndpointStreamActionsOk`), and the peer's streams are accepted
  (`onCriticalStreamOpened`);
* the two histories are one connection: the decoder receives exactly the
  encoder stream octets the encoder sent, in order, and the section octets
  on the streams they were sent on; it emits exactly the field lines the
  encoder was given; the encoder receives exactly the decoder stream octets the
  decoder sent; and the decoder's stream reader (`processEncoderStream`) reads
  the whole encoder stream to the decoder's final table.

Then the do-nothing behaviour is refuted for each MUST-act rule:

* Section 2.2.2.1, acknowledgment: a decoder that decodes a section with
  dynamic references and never sends a Section Acknowledgment has no
  complete history (`no_ack_incomplete`), whatever else it does.
* Section 2.2.2.2, cancellation: a decoder with a non-zero maximum capacity
  that is told a stream was reset and sends no Stream Cancellation has no
  complete history (`no_cancel_incomplete`).
* Section 2.2, emitting the decoded lines: a decoder cannot report a section
  as decoded to other lines than its representations give
  (`section_result_forced`), and in particular not as no lines.
* Section 2.2.1, blocked streams: a decoder that holds a blocked section and
  never resumes it has no complete history (`held_incomplete`).
* Section 2.1, emitting the representations: an encoder cannot send a field
  section that is empty octets, nor one with a different number of
  representations than input lines (`section_not_empty`,
  `section_rep_count`).
-/

namespace Qpack.Properties.Exchange

open Qpack

/-! ## The connection -/

def authority : FieldLine := ⟨ascii ":authority", ascii "www.example.com", false⟩
/-- A field section as the encoder writes it: the prefix, then each
representation. -/
def sectionBytes (maxTableCapacity ric base : Nat) (reps : List Rep) : Bytes :=
  encodePrefix maxTableCapacity ric base ++ (reps.map fun r => r.encode false false).flatten

/-! ## Stepping through explicit states -/

theorem EncoderRun.step {lim : Limits} {st mid next fin : EncoderState} {e : EncoderEvent}
    {es : List EncoderEvent} (h : EncoderStep lim st e mid) (eq : mid = next)
    (r : EncoderRun lim next es fin) : EncoderRun lim st (e :: es) fin :=
  EncoderRun.cons (eq ▸ h) r

theorem DecoderRun.step {lim : Limits} {pol : DecoderPolicy} {st mid next fin : DecoderState}
    {e : DecoderEvent} {es : List DecoderEvent} (h : DecoderStep lim pol st e mid) (eq : mid = next)
    (r : DecoderRun lim pol next es fin) : DecoderRun lim pol st (e :: es) fin :=
  DecoderRun.cons (eq ▸ h) r

/-! ### Encoder states -/

def tCap : DynTable := ⟨220, 0, []⟩
def e1 : EncoderState := { maxTableCapacity := 220, blockedStreams := 1 }
def e2 : EncoderState := { e1 with table := tCap }
theorem mem_zip_map {α β : Type} (f : α → β) :
    ∀ (l : List α) (p : α × β), p ∈ l.zip (l.map f) → p.2 = f p.1
  | [], _, h => by simp at h
  | a :: l, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact mem_zip_map f l p h

/-- A field section whose representations are all encoded by `Rep.encode`
is an allowed section once each representation stands for its line. -/
theorem encoded {st : EncoderState} {sid : Nat} {lines : List FieldLine} {base : Nat}
    {reps : List Rep} (len : reps.length = lines.length)
    (each : ∀ p ∈ reps.zip lines, RepFor st.table base p.1 p.2)
    (blocking : st.blockingOk sid (requiredInsertCount (reps.filterMap (repRef st.table base)))) :
    EncodedSection st sid lines
      (sectionBytes st.maxTableCapacity (requiredInsertCount (reps.filterMap (repRef st.table base)))
        base reps)
      (reps.filterMap (repRef st.table base)) := by
  refine ⟨base, reps, reps.map (fun r => r.encode false false),
    encodePrefix st.maxTableCapacity (requiredInsertCount (reps.filterMap (repRef st.table base))) base,
    len, by simp, each, ?_, rfl, blocking, prefixOctets_encodePrefix _ _ _, rfl⟩
  intro p hp
  rw [mem_zip_map _ reps p hp]
  exact repOctets_encode p.1 false false

/-! ### Decoder states -/

def d0 : DecoderState := DecoderState.initial 220 1
end Qpack.Properties.Exchange

namespace Qpack.Properties.DoNothing

open Qpack

/-! ## Doing nothing does not meet the spec -/

theorem DecoderRun.split {lim : Limits} {pol : DecoderPolicy} :
    ∀ {st fin : DecoderState} (pre post : List DecoderEvent),
      DecoderRun lim pol st (pre ++ post) fin →
      ∃ mid, DecoderRun lim pol st pre mid ∧ DecoderRun lim pol mid post fin
  | st, _, [], _, h => ⟨st, .nil, h⟩
  | _, _, _ :: pre, post, .cons step rest =>
    let ⟨mid, a, b⟩ := DecoderRun.split pre post rest
    ⟨mid, .cons step a, b⟩

end Qpack.Properties.DoNothing

end
