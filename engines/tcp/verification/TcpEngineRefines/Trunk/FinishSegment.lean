import TcpEngineRefines.Receive.DecorateSack
import TcpEngineRefines.Send.Record
import TcpEngineRefines.Send.Lookup
import TcpEngineRefines.Trunk
import TcpEngineRefines.TimerReads

/-! # One segment of `finishEffects`: `finish_segment`

One step of `TcpSpec.finishEffects`'s fold (`TcpSpec.finishStep`) takes a
segment, picks the timestamp state RFC 7323 section 5.2 gives it (the state
before the event for a reset sent outside the synchronized states, else the
current one), decorates it (`TcpSpec.decorate`: RFC 7323, RFC 2018,
RFC 3168, RFC 9293 section 3.8.5) and records what the decorated segment
announces (`TcpSpec.recordSegment`).

The engine does the same in `rules::finish_segment`: `decorate` is
`decorate_ack`, `decorate_sack` and `decorate_flags` in order
(`TcpSpec.decorate_split`), then `record_segment`. This file joins the four
proofs (`decorate_ack_spec`, `decorate_sack_spec`, `decorate_flags_spec`,
`record_segment_spec`):

- `decorate_spec`: the translated `decorate` with the timestamp state
  `finish_segment` passes is `TcpSpec.decorate` of `finishStep`'s
  `wireState`, on a raw segment;
- `finish_segment_spec`: the translated `finish_segment` is `finishStep`,
  both sides: the segment it returns is the spec's decorated segment, and
  the engine after it is related to the spec TCB after it.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpSpec

/-- `decorate` keeps the text and the SYN, FIN and RST flags. -/
theorem decorate_data (before t : Tcb) (p : Segment) : (decorate before t p).data = p.data := by
  unfold decorate
  by_cases h : (p.ack.isSome && !p.rst) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]

theorem decorate_syn (before t : Tcb) (p : Segment) : (decorate before t p).syn = p.syn := by
  unfold decorate
  by_cases h : (p.ack.isSome && !p.rst) = true <;> simp only [h, ↓reduceIte] <;> rfl

theorem decorate_fin (before t : Tcb) (p : Segment) : (decorate before t p).fin = p.fin := by
  unfold decorate
  by_cases h : (p.ack.isSome && !p.rst) = true <;> simp only [h, ↓reduceIte] <;> rfl

theorem decorate_rst (before t : Tcb) (p : Segment) : (decorate before t p).rst = p.rst := by
  unfold decorate
  by_cases h : (p.ack.isSome && !p.rst) = true <;> simp only [h, ↓reduceIte] <;> rfl

theorem decorate_length (before t : Tcb) (p : Segment) :
    segmentLength (decorate before t p) = segmentLength p := by
  unfold segmentLength
  rw [decorate_data, decorate_syn, decorate_fin]

end TcpSpec

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The flags step reads no timestamp state. -/
theorem decorateFlags_wire (before t : TcpSpec.Tcb) (st : Bool) (rc : Option (U32 × U64))
    (q : TcpSpec.Segment) :
    TcpSpec.decorateFlags before (wireTcb t st rc) q = TcpSpec.decorateFlags before t q := rfl

/-- `wireTcb` with the TCB's own timestamp state is the TCB. -/
theorem wireTcb_self {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) :
    wireTcb t tc.timestamps_active tc.ts_recent = t := by
  unfold wireTcb
  rw [r.timestampsActive, r.tsRecent]

/-- `wireTcb` with the timestamp state from before the event is
`finishStep`'s `wireState` for a reset outside the synchronized states. -/
theorem wireTcb_before {base : Int} {text : List UInt8} {b : rules.Before} {before : TcpSpec.Tcb}
    (br : BeforeRel base text b before) (t : TcpSpec.Tcb) :
    wireTcb t b.timestamps_active b.ts_recent =
      { t with timestampsActive := before.timestampsActive, tsRecent := before.tsRecent } := by
  unfold wireTcb
  rw [br.timestampsActive, br.tsRecent]

theorem segment_data (view : B → Slice U8) (p : types.Segment B) :
    (segment view p).data = payload view p.payload := rfl

/-- RFC 7323 sections 3.2 and 4.3, RFC 2018 sections 2 to 4, RFC 3168
section 6.1 and RFC 9293 section 3.8.5: on a raw segment, the translated
`decorate` with the timestamp state `stamps` and `recent` is
`TcpSpec.decorate` of the spec TCB with that timestamp state, when the
segment is a reset or the state is the TCB's own. It keeps the text. -/
theorem decorate_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t before : TcpSpec.Tcb}
    (body : Body W s t) (serves : W.Serves s.services) (pos : Positions t)
    (above : ∀ e ∈ t.held, t.rcvNext < e.1) (hist : ∀ h ∈ t.sackHistory, h.1 < h.2)
    {lo hi : Int} (chain : TcpSpec.SendReach.Chain lo hi t.outstanding)
    {base0 : Int} {text0 : List UInt8} {b : rules.Before} (br : BeforeRel base0 text0 b before)
    (stamps : Bool) (recent : Option (U32 × U64))
    (p : types.Segment B) (raw : Raw p) (exact : PayloadExact W.view p.payload)
    (wire : (segment W.view p).rst = true ∨ stamps = t.timestampsActive) :
    ∃ p', rules.TcpConnection.decorate W.asRef W.asMut W.clone W.services s b stamps recent p = ok p' ∧
      segment W.view p' = TcpSpec.decorate before (wireTcb t stamps recent) (segment W.view p) ∧
      p'.payload = p.payload := by
  have r := body.tcb
  obtain ⟨base, text, -, sv, -⟩ := body.send
  have rise := (chain_rise _ _ _ chain).1
  obtain ⟨p1, h1, v1, -, f1, -, d1, sp1, sl1, -⟩ :=
    decorate_ack_spec W s r pos.scale body.clock stamps recent p raw
  have raw1 : Raw p1 := by
    unfold Raw at raw ⊢
    rw [sp1, sl1]
    exact raw
  have exact1 : PayloadExact W.view p1.payload := by rw [d1]; exact exact
  obtain ⟨o, h2, v2⟩ := decorate_sack_spec W body serves above hist p1 raw1 exact1
  have exact2 : PayloadExact W.view { p1 with options := o }.payload := exact1
  obtain ⟨p3, h3, v3, -, -, -, -, d3⟩ :=
    decorate_flags_spec W s r br sv rise { p1 with options := o } exact2
  refine ⟨p3, ?_, ?_, ?_⟩
  · unfold rules.TcpConnection.decorate
    rw [h1, bind_ok, h2, bind_ok, h3]
  · rw [v3, v2, v1, TcpSpec.decorate_split, decorateFlags_wire]
    congr 1
    refine (decorateSack_wire t stamps recent _ ?_).symm
    rcases wire with w | w
    · left
      rw [← v1, segment_rst, f1]
      exact w
    · right
      exact w
  · rw [d3]
    exact d1

/-- RFC 7323 sections 2.4, 3.2, 4.3, 5.2 and 5.4, RFC 2018 sections 2 to 4,
RFC 3168 sections 6.1 and 6.1.2, RFC 9293 sections 3.8.5 and 3.10.7.4, both
sides: on a raw segment `p`, the translated `finish_segment` is one step of
`TcpSpec.finishEffects`'s fold (`TcpSpec.finishStep`). It returns the
decorated segment the spec appends, with `p`'s text, changes only the TCB
and the retransmission queue, and the engine after it is related to the
spec TCB after the step.

Premises beyond `Body`: those of the decorate steps (the held ranges above
RCV.NXT and the SACK history's blocks nonempty, read by `reportBlocks`),
and those of `record_segment_spec` (`Positions`, the queue's chain from
SND.UNA, SND.NXT below `2^63` and, for a segment with sequence space that is
not a reset, at least `2^32`; the text exact and below `2^33` octets). The
before-event snapshot `b` is related to the spec's `before` (`BeforeRel`). -/
theorem finish_segment_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t before : TcpSpec.Tcb}
    (body : Body W s t) (serves : W.Serves s.services) (pos : Positions t)
    (above : ∀ e ∈ t.held, t.rcvNext < e.1) (hist : ∀ h ∈ t.sackHistory, h.1 < h.2)
    {lo hi : Int} (chain : TcpSpec.SendReach.Chain lo hi t.outstanding) (hlo : t.sndUna ≤ lo)
    (hhi : hi < 2 ^ 64) (high : t.sndNext < 2 ^ 63)
    {base0 : Int} {text0 : List UInt8} {b : rules.Before} (br : BeforeRel base0 text0 b before)
    (p : types.Segment B) (raw : Raw p) (exact : PayloadExact W.view p.payload)
    (short : (segment W.view p).data.length < 2 ^ 33)
    (sent : (segment W.view p).rst = false → 0 < TcpSpec.segmentLength (segment W.view p) →
      2 ^ 32 ≤ t.sndNext) :
    ∃ tc sr p', rules.TcpConnection.finish_segment W.asRef W.asMut W.clone W.services s b p =
        ok ({ s with tcb := tc, sent := sr }, p') ∧
      p'.payload = p.payload ∧
      (∀ fx, TcpSpec.finishStep before (t, fx) (.segment (segment W.view p)) =
        (TcpSpec.recordSegment t (segment W.view p'), fx ++ [.segment (segment W.view p')])) ∧
      Body W { s with tcb := tc, sent := sr } (TcpSpec.recordSegment t (segment W.view p')) := by
  have r := body.tcb
  -- The timestamp state `finish_segment` passes, and `finishStep`'s `wireState`.
  have pick : ∃ (st : Bool) (rc : Option (U32 × U64)),
      ((if p.flags.val.testBit 2 && decide ¬ (TcpSpec.holdsSequence (state s.tcb.state) = true)
        then ok (b, b.timestamps_active, b.ts_recent)
        else ok (b, s.tcb.timestamps_active, s.tcb.ts_recent)) :
          Result (rules.Before × Bool × Option (U32 × U64))) = ok (b, st, rc) ∧
      ((segment W.view p).rst = true ∨ st = t.timestampsActive) ∧
      wireTcb t st rc = (if (segment W.view p).rst && !TcpSpec.holdsSequence t.state then
        { t with timestampsActive := before.timestampsActive, tsRecent := before.tsRecent }
        else t) := by
    rw [r.state, segment_rst]
    cases hr : p.flags.val.testBit 2 <;> cases hh : TcpSpec.holdsSequence t.state
    · exact ⟨_, _, rfl, Or.inr r.timestampsActive, wireTcb_self r⟩
    · exact ⟨_, _, rfl, Or.inr r.timestampsActive, wireTcb_self r⟩
    · exact ⟨_, _, rfl, Or.inl rfl, wireTcb_before br t⟩
    · exact ⟨_, _, rfl, Or.inr r.timestampsActive, wireTcb_self r⟩
  obtain ⟨st, rc, hpick, wire, hwire⟩ := pick
  obtain ⟨p', hd, hv, hpl⟩ :=
    decorate_spec W body serves pos above hist chain br st rc p raw exact wire
  have exact' : PayloadExact W.view p'.payload := by rw [hpl]; exact exact
  have hdata : (segment W.view p').data = (segment W.view p).data := by
    rw [segment_data, segment_data, hpl]
  have short' : (segment W.view p').data.length < 2 ^ 33 := by rw [hdata]; exact short
  have sent' : (segment W.view p').rst = false → 0 < TcpSpec.segmentLength (segment W.view p') →
      2 ^ 32 ≤ t.sndNext := by
    rw [hv, TcpSpec.decorate_rst, TcpSpec.decorate_length]
    exact sent
  obtain ⟨tc, sr, hrec, body'⟩ :=
    record_segment_spec W body pos chain hlo hhi p' exact' short' sent' high
  refine ⟨tc, sr, p', ?_, hpl, ?_, body'⟩
  · unfold rules.TcpConnection.finish_segment
    simp only [has_rst, bind_ok, holds_sequence_spec]
    rw [hpick, bind_ok]
    show (do
      let p1 ← rules.TcpConnection.decorate W.asRef W.asMut W.clone W.services s b st rc p
      let self1 ← rules.TcpConnection.record_segment W.asRef W.asMut W.clone W.services s p1
      ok (self1, p1)) = _
    rw [hd, bind_tc_ok, hrec, bind_tc_ok]
  · intro fx
    rw [hv, hwire]
    rfl

#print axioms decorateFlags_wire
#print axioms decorate_spec
#print axioms finish_segment_spec

end TcpEngineRefines
