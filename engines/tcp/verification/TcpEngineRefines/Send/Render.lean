import TcpEngineRefines.Send.RingFind
import TcpEngineRefines.DecorateFlags
import TcpEngineRefines.Events.Keeps

/-! # Rendering a queue entry (RFC 9293 sections 3.8 and 3.10.7.4)

The Send fork's `TcpConnection::render` against `TcpSpec.render`.

- `render_of_span`: given the text `Ranges::span` reads for an entry (the
  entry's own text, `SentRel.data`), the translated `render` builds the
  spec's `render t sp` of the related spec entry, and changes nothing but
  the world's services that `span` used.
- `render_syn_spec`: a SYN entry carries no text, so `span` reads nothing
  and the world is untouched: the SYN that `start_syn` (`.activeOpen`,
  `.passiveOpen`'s reply) and `retransmit_head` send is the spec's.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The flags of an OR are the OR of the flags. -/
theorem flags_or (a b : U8) :
    flags (a ||| b) =
      { fin := (flags a).fin || (flags b).fin, syn := (flags a).syn || (flags b).syn,
        rst := (flags a).rst || (flags b).rst, psh := (flags a).psh || (flags b).psh,
        ack := (flags a).ack || (flags b).ack, urg := (flags a).urg || (flags b).urg,
        ece := (flags a).ece || (flags b).ece, cwr := (flags a).cwr || (flags b).cwr } := by
  simp only [flags, UScalar.val_or, Nat.testBit_or]

theorem flags_zero : flags 0#u8 =
    { fin := false, syn := false, rst := false, psh := false, ack := false, urg := false,
      ece := false, cwr := false } := by decide

theorem flags_syn : flags fictionet_proto_tcp.tcp.flags.SYN =
    { fin := false, syn := true, rst := false, psh := false, ack := false, urg := false,
      ece := false, cwr := false } := by
  unfold fictionet_proto_tcp.tcp.flags.SYN; decide

theorem flags_fin : flags fictionet_proto_tcp.tcp.flags.FIN =
    { fin := true, syn := false, rst := false, psh := false, ack := false, urg := false,
      ece := false, cwr := false } := by
  unfold fictionet_proto_tcp.tcp.flags.FIN; decide

theorem flags_psh : flags fictionet_proto_tcp.tcp.flags.PSH =
    { fin := false, syn := false, rst := false, psh := true, ack := false, urg := false,
      ece := false, cwr := false } := by
  unfold fictionet_proto_tcp.tcp.flags.PSH; decide

theorem flags_ack' : flags fictionet_proto_tcp.tcp.flags.ACK =
    { fin := false, syn := false, rst := false, psh := false, ack := true, urg := false,
      ece := false, cwr := false } := by
  unfold fictionet_proto_tcp.tcp.flags.ACK; decide

theorem flags_urg : flags fictionet_proto_tcp.tcp.flags.URG =
    { fin := false, syn := false, rst := false, psh := false, ack := false, urg := true,
      ece := false, cwr := false } := by
  unfold fictionet_proto_tcp.tcp.flags.URG; decide

/-- A 16-bit field cut from a 64-bit word by the mask and the cast is the
word modulo 2^16, as `UInt16.ofNat` cuts it. -/
theorem half_mask (v : U64) : half (UScalar.cast .U16 (v &&& 65535#u64)) = UInt16.ofNat v.val := by
  unfold half
  rw [UScalar.cast_val_eq, UScalar.val_and]
  simp only [UScalarTy.numBits]
  have : (65535#u64 : U64).val = 2 ^ 16 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  apply UInt16.toNat.inj
  simp

/-- RFC 9293 sections 3.8 and 3.10.7.4: rendering a queue entry `e`, the
spec entry `sp`, given the text `span` reads for it, is `TcpSpec.render`.
The engine reads the state before nothing else changes: only the
services `span` used move. -/
theorem render_of_span (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (scale : t.receiveScale ≤ 14)
    {base : Int} {text : List UInt8} {e : send.Sent} {sp : TcpSpec.Sent}
    (rel : SentRel base text e sp) {i : U64} (hi : send.Sent.text_start e = ok i)
    {pl : types.Payload B} {svc : S}
    (span : send.Ranges.span W.asRef W.asMut W.clone W.services s.ranges i e.len s.services =
      ok (pl, svc))
    (data : payload W.view pl = sp.data) :
    ∃ seg, rules.TcpConnection.render W.asRef W.asMut W.clone W.services s e =
        ok (seg, { s with services := svc }) ∧
      segment W.view seg = TcpSpec.render t sp := by
  obtain ⟨sq, hsq, hsqv⟩ := wire_spos _ _ rel.start
  obtain ⟨rn, hrn, hrnv⟩ := wire_rpos _ _ r.rcvNext
  have hb := state_is (y := types.State.SynSent) r.state
  obtain ⟨w, hw, hwv⟩ := advertised_spec r scale
  obtain ⟨o, ho, hov⟩ := urgent_field_spec s.tcb r e.start
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (min64_spec 65535#u64 s.tcb.rcv_window)
  have hsyn := rel.syn
  have hfin := rel.fin
  have hpsh := rel.psh
  have hstart : (e.start.val : Int) = sp.start := rel.start
  have hmss : half (UScalar.cast .U16 s.tcb.local_mss) = UInt16.ofNat t.localMss := by
    unfold half
    rw [UScalar.cast_val_eq, ← r.localMss]
    apply UInt16.toNat.inj
    simp [UScalarTy.numBits]
  have hscale : byte s.tcb.offered_scale = UInt8.ofNat t.offeredScale := by
    unfold byte; rw [r.offeredScale]
  have hA : decide (t.state = state types.State.SynSent) = decide (t.state = .synSent) := rfl
  unfold rules.TcpConnection.render
  simp only [hb, hsq, hi, span, bind_ok, hA, types.Options.absent, r.scaleEnabled, r.scaling]
  have z : seq 0#u32 = 0 := rfl
  have h0 : half 0#u16 = 0 := rfl
  have hurg : TcpSpec.urgentField t sp.start = o.map (·.val) := by rw [hov, hstart]
  cases hs : e.syn <;> cases hf : e.fin <;> cases hp : e.psh <;>
    cases hst : decide (t.state = .synSent) <;>
    simp only [hrn, hw, ho, hm, bind_ok, Bool.false_eq_true, ↓reduceIte,
      lift, Bool.and_true, Bool.true_or, Bool.false_or] <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hst
  -- Every case: SYN or not, FIN, PSH, SYN-SENT or not, Window Scale offered
  -- or not, an urgent pointer or not.
  all_goals
    cases hse : t.scaleEnabled <;> cases hsc : t.scaling <;> cases o <;>
    simp [rules.message, lift, segment, TcpSpec.render, TcpSpec.message, flags_or, flags_zero,
      flags_syn, flags_fin, flags_psh, flags_ack', hsqv, hrnv, data, options, hmss, hscale,
      half_mask, hmv, r.rcvWindow, ← hsyn, ← hfin, ← hpsh, hs, hf, hp, hst, z, flags_urg, hwv,
      hurg, h0, hse, hsc]

/-- RFC 9293 sections 3.8 and 3.10.7.4: an entry with no text (a SYN, or
a FIN sent after the text) reads nothing from `span`, so the engine is
unchanged; the segment is the spec's `render t sp`. -/
theorem render_empty_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (scale : t.receiveScale ≤ 14)
    {base : Int} {text : List UInt8} {e : send.Sent} {sp : TcpSpec.Sent}
    (rel : SentRel base text e sp) (empty : e.len.val = 0)
    (fits : e.syn = true → e.start.val + 1 < 2 ^ 64) :
    ∃ seg, rules.TcpConnection.render W.asRef W.asMut W.clone W.services s e = ok (seg, s) ∧
      segment W.view seg = TcpSpec.render t sp := by
  have hts : ∃ i, send.Sent.text_start e = ok i := by
    unfold send.Sent.text_start
    cases hs : e.syn
    · exact ⟨_, rfl⟩
    · obtain ⟨i, hi, -⟩ := TableProofs.ok_of_spec (U64.add_spec (x := e.start) (y := 1#u64)
        (by have := fits hs; scalar_tac))
      exact ⟨i, by simp only [↓reduceIte]; exact hi⟩
  obtain ⟨i, ts⟩ := hts
  have zero : e.len = 0#u64 := by scalar_tac
  have hpl : ∃ pl, types.Payload.empty W.asRef = ok pl ∧ payload W.view pl = [] := by
    refine ⟨⟨none⟩, rfl, ?_⟩
    simp [payload, payloadOctets, octets, emptyShort]
  obtain ⟨pl, hpl, hplv⟩ := hpl
  have span : send.Ranges.span W.asRef W.asMut W.clone W.services s.ranges i e.len s.services =
      ok (pl, s.services) := by
    unfold send.Ranges.span
    simp [zero, hpl]
  have data : payload W.view pl = sp.data := by
    rw [hplv, eq_comm, ← List.length_eq_zero_iff, ← rel.len, empty]
  exact render_of_span W s r scale rel ts span data

/-- Rendering an empty entry builds an exact payload without SACK options. -/
theorem render_empty_built (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (scale : t.receiveScale ≤ 14)
    {base : Int} {text : List UInt8} {e : send.Sent} {sp : TcpSpec.Sent}
    (rel : SentRel base text e sp) (empty : e.len.val = 0)
    (fits : e.syn = true → e.start.val + 1 < 2 ^ 64)
    {seg : types.Segment B}
    (rendered : rules.TcpConnection.render W.asRef W.asMut W.clone W.services s e = ok (seg, s)) :
    Built W.view seg := by
  obtain ⟨sq, hsq, -⟩ := wire_spos _ _ rel.start
  obtain ⟨rn, hrn, -⟩ := wire_rpos _ _ r.rcvNext
  obtain ⟨w, hw, -⟩ := advertised_spec r scale
  obtain ⟨o, ho, -⟩ := urgent_field_spec s.tcb r e.start
  obtain ⟨m, hm, -⟩ := TableProofs.ok_of_spec (min64_spec 65535#u64 s.tcb.rcv_window)
  have hb := state_is (y := types.State.SynSent) r.state
  have hts : ∃ i, send.Sent.text_start e = ok i := by
    unfold send.Sent.text_start
    cases hs : e.syn
    · exact ⟨_, rfl⟩
    · obtain ⟨i, hi, -⟩ := TableProofs.ok_of_spec (U64.add_spec (x := e.start) (y := 1#u64)
        (by have := fits hs; scalar_tac))
      exact ⟨i, by simp only [↓reduceIte]; exact hi⟩
  obtain ⟨i, hi⟩ := hts
  have zero : e.len = 0#u64 := by scalar_tac
  have ite_ok {α : Type} (b : Bool) (x y : α) :
      (if b then ok x else ok y : Result α) = ok (if b then x else y) := by
    cases b <;> rfl
  unfold rules.TcpConnection.render at rendered
  simp only [hb, hsq, hi, zero, send.Ranges.span, types.Payload.empty,
    bind_ok, types.Options.absent, ite_ok] at rendered
  cases hs : e.syn <;>
    cases hst : decide (t.state = state types.State.SynSent) <;>
    cases o <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hst <;>
    simp [hs, hst, hrn, hw, ho, hm, rules.message, lift, bind_ok,
      ok.injEq, Prod.mk.injEq] at rendered <;>
    obtain ⟨rfl, _⟩ := rendered <;>
    simp [Built, Raw, PayloadExact, payloadOctets, payload, emptyShort, octets,
      OctetsProofs.length]

/-- RFC 9293 sections 3.8 and 3.10.7.4: a SYN entry carries no text
(`start_syn` makes it with `len = 0`): the segment is the spec's
`render t sp`, with MSS (MUST-14) and Window Scale when offered (RFC 7323
sections 2.2 and 2.3), and the engine is unchanged. -/
theorem render_syn_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (scale : t.receiveScale ≤ 14)
    {base : Int} {text : List UInt8} {e : send.Sent} {sp : TcpSpec.Sent}
    (rel : SentRel base text e sp) (empty : e.len.val = 0)
    (fits : e.start.val + 1 < 2 ^ 64) :
    ∃ seg, rules.TcpConnection.render W.asRef W.asMut W.clone W.services s e = ok (seg, s) ∧
      segment W.view seg = TcpSpec.render t sp :=
  render_empty_spec W s r scale rel empty fun _ => fits

#print axioms render_of_span
#print axioms render_empty_spec
#print axioms render_syn_spec

end TcpEngineRefines
