import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith

/-! # The general path on a header-predicted segment, by the functions it calls

`arrive_open_general_with`'s own spec (section 3.10.7.4) with no SACK
blocks and no CE mark, for a segment with only ACK set among SYN, RST, FIN,
URG, ECE, CWR and ACK, Timestamps present when agreed, PAWS keeping it, and
acceptable: the eight checks reduce to the ACK check answering `Go`, `heard`,
TS.Recent (`tsAfter`), the text, and then either the row the text step closed
(past the sequence-space limit) or the row owing a segment as `Owing` says.

* `general_go_closed_on`, `general_go_closed_off`: the text step closed the row.
* `general_go_open_on`, `general_go_open_off`: the row stays ESTABLISHED with
  no FIN queued or sent.

(`_on`: Timestamps agreed; `_off`: not.) Each builds the run through
`TcpEffect.arrive_open_general_with_effect`; `arrive_open_general_eq` unfolds
only `arrive_open_general`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralPredictedGeneral

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataGeneralPredictedSpec

/-- `arrive_open_general` is `arrive_open_general_with` with no SACK blocks and no CE mark. -/
theorem arrive_open_general_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) :
    arrive.Conn.arrive_open_general iR iM eR eM c seg bytes =
      arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false := by
  unfold arrive.Conn.arrive_open_general
  rfl

theorem state_eta {B E : Type} (x : conn.Conn B E) (s : conn.State) (h : x.state = s) :
    ({ x with incarnation := { x.incarnation with state := s } } : conn.Conn B E) = x := by
  subst h; rfl

theorem tail_eta {B E : Type} (x : conn.Conn B E) (s : conn.State) (r : conn.Resend)
    (k : conn.KeepAlive) (f : conn.Fin) (hs : x.state = s) (hr : x.resend = r)
    (hk : x.keep_alive_owed = k) (hf : x.send.fin = f) :
    ({ x with incarnation := { x.incarnation with
        state := s, resend := r, keep_alive_owed := k,
        send := { x.incarnation.send with fin := f } } } : conn.Conn B E) = x := by
  subst hs hr hk hf; rfl

theorem tail_eta_owes {B E : Type} (x : conn.Conn B E) (s : conn.State) (r : conn.Resend)
    (k : conn.KeepAlive) (f : conn.Fin) (hs : x.state = s) (hr : x.resend = r)
    (hk : x.keep_alive_owed = k) (hf : x.send.fin = f) :
    ({ x with incarnation := { x.incarnation with
        state := s, resend := r, keep_alive_owed := k,
        send := { x.incarnation.send with fin := f } }, owes := true } : conn.Conn B E) =
      { x with owes := true } := by
  subst hs hr hk hf; rfl

theorem agreed_stamps_ecn_eta {B E : Type} (x : conn.Conn B E) (s : conn.Stamps) (e : conn.Ecn)
    (hs : x.agreed.stamps = s) (he : x.agreed.ecn = e) :
    ({ x with incarnation := { x.incarnation with
        agreed := { x.incarnation.agreed with stamps := s, ecn := e }, ecn := x.incarnation.ecn } } :
      conn.Conn B E) = x := by
  subst hs he; rfl

theorem none_of_some (s : Option (U32 × U32)) (h : s.isSome = true) :
    core.option.Option.is_none s = false := by
  cases s with
  | none => cases h
  | some _ => rfl

/-- The checks of a header-predicted segment pass: it carries only ACK, PAWS
keeps it and it is acceptable. -/
private theorem predicted_checks {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (L w p : U64)
    (hns : c.state ≠ .SynReceived)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (kept : ¬ (c.incarnation.agreed.stamps = .On ∧ seg.stamps = none))
    (hlen : arrive.segment_length seg = ok L)
    (hpaws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false)
    (hw : conn.Conn.receive_window iR iM eR eM c = ok w)
    (hacc : arrive.acceptable c.recv.next w seg.seq L = ok true)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok p) :
    ∃ r : TcpEffect.OpenReads, TcpEffect.OpenChecks iR iM eR eM c seg r ∧
      r.rejected c.incarnation.recv.next = false ∧ r.syn = false ∧ r.ack = true ∧
      r.unsent = false ∧ r.acceptable = true := by
  obtain ⟨hsyn, hrst, -, hurg, -, -, hackb⟩ := pred_has seg.flags hflg
  refine ⟨⟨false, L, false, w, true, p, false, true, false⟩,
    ⟨hrst, TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns),
      fun ⟨on, missing, _⟩ => kept ⟨on, missing⟩, hlen,
      (TcpLayerArrive.paws_rejects_eq iR iM eR eM c seg).trans
        ((TcpLayerArrive.paws_rejects_fields_eq iR iM eR eM c seg.flags seg.stamps).symm.trans hpaws),
      hw, hacc, hpos, hsyn, hackb, hurg⟩, ?_, rfl, rfl, rfl, rfl⟩
  rfl

/-- The `Go` tail's text runs on the row the ECN step left, which is the
row itself on a segment without CWR and without a CE mark. -/
private theorem unmarked_text {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {x x6 : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (htext : arrive.Conn.arrive_text iR iM eR eM x seg bytes = ok x6) :
    arrive.Conn.arrive_text iR iM eR eM
      { x with incarnation.ecn := TcpEffect.ecnCleared x false } seg bytes = ok x6 := by
  rw [TcpEffect.ecnCleared_no_cwr]
  exact htext

/-- On a row that stays ESTABLISHED with no FIN queued or sent, the last step
of the `Go` tail is `Owing`. -/
private theorem owing_of_live {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {x6 : conn.Conn B E} {u : U64}
    (hst6 : x6.state = .Established) (hfin6 : x6.send.fin = .None)
    (hu : conn.Conn.unsent iR iM eR eM x6 = ok u) :
    TcpEffect.GoOwes iR iM eR eM x6 (Owing x6 u) := by
  have live : x6.incarnation.state ≠ .Closed := by
    intro closed
    have both : conn.State.Established = conn.State.Closed := hst6.symm.trans closed
    cases both
  have same : TcpEffect.moreOwed x6 u =
      (x6.incarnation.ack_owed || decide (u > 0#u64) || resendPending x6.incarnation.resend ||
        keepAliveDue x6.incarnation.keep_alive_owed ||
        decide (x6.incarnation.send.next = x6.incarnation.send.iss)) := by
    have noFin : TcpEffect.finPending x6 = false := by
      unfold TcpEffect.finPending
      rw [show x6.incarnation.send.fin = .None from hfin6]
    unfold TcpEffect.moreOwed TcpEffect.resendOwed TcpEffect.keepAliveOwed
    rw [noFin, Bool.or_false]
    cases x6.incarnation.resend <;> cases x6.incarnation.keep_alive_owed <;> rfl
  have run := TcpEffect.GoOwes.live (iR := iR) (iM := iM) (eR := eR) (eM := eM) live hu
  rw [same] at run
  exact run

/-- The general path with Timestamps agreed, when the text step closed the row. -/
theorem general_go_closed_on {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c x2 x6 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (L w p : U64)
    (hns : c.state ≠ .SynReceived)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hon : c.agreed.stamps = .On) (hsome : seg.stamps.isSome = true)
    (hlen : arrive.segment_length seg = ok L)
    (hpaws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false)
    (hw : conn.Conn.receive_window iR iM eR eM c = ok w)
    (hacc : arrive.acceptable c.recv.next w seg.seq L = ok true)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok p)
    (hack : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack 0#u8 = ok (.Go, x2))
    (hidle : x2.idle = .Off) (hk2 : x2.incarnation.last_keep_alive = seq.FAR) (hag2 : x2.agreed = c.agreed)
    (hnote : arrive.Conn.note_timestamp iR iM eR eM x2 seg = ok (tsAfter x2 seg.stamps))
    (htext : arrive.Conn.arrive_text iR iM eR eM (tsAfter x2 seg.stamps) seg bytes = ok x6)
    (hcl : x6.state = .Closed) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack 0#u8 false = ok (.None, x6) := by
  obtain ⟨-, -, -, -, -, hcwr, -⟩ := pred_has seg.flags hflg
  obtain ⟨r, checks, accepted, noSyn, ack, sent, accepts⟩ :=
    predicted_checks iR iM eR eM c seg L w p hns hflg
      (fun held => by rw [held.2] at hsome; exact Bool.false_ne_true hsome) hlen hpaws hw hacc hpos
  have hs2 : x2.incarnation.agreed.stamps = .On := by rw [show x2.incarnation.agreed = c.agreed from hag2]; exact hon
  have owes : TcpEffect.GoOwes iR iM eR eM (TcpEffect.answerOutside r.acceptable x6) x6 := by
    rw [accepts]
    exact .closed hcl
  exact (TcpEffect.arrive_open_general_with_effect iR iM eR eM c seg bytes sack 0#u8 false .None x6).mpr
    (.go checks accepted noSyn ack sent hack
      (.run (heard_off iR iM eR eM x2 _ hidle hk2) (.noted accepts hs2 hnote) hcwr
        (.unmarked (Or.inl rfl)) (unmarked_text iR iM eR eM htext) owes))

/-- The general path with Timestamps not agreed, when the text step closed the row. -/
theorem general_go_closed_off {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c x2 x6 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (L w p : U64)
    (hns : c.state ≠ .SynReceived)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hoff : c.agreed.stamps = .Off)
    (hlen : arrive.segment_length seg = ok L)
    (hpaws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false)
    (hw : conn.Conn.receive_window iR iM eR eM c = ok w)
    (hacc : arrive.acceptable c.recv.next w seg.seq L = ok true)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok p)
    (hack : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack 0#u8 = ok (.Go, x2))
    (hidle : x2.idle = .Off) (hk2 : x2.incarnation.last_keep_alive = seq.FAR) (hag2 : x2.agreed = c.agreed)
    (htext : arrive.Conn.arrive_text iR iM eR eM x2 seg bytes = ok x6)
    (hcl : x6.state = .Closed) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack 0#u8 false = ok (.None, x6) := by
  obtain ⟨-, -, -, -, -, hcwr, -⟩ := pred_has seg.flags hflg
  obtain ⟨r, checks, accepted, noSyn, ack, sent, accepts⟩ :=
    predicted_checks iR iM eR eM c seg L w p hns hflg
      (fun held => by
        have both : conn.Stamps.Off = conn.Stamps.On := hoff.symm.trans held.1
        cases both) hlen hpaws hw hacc hpos
  have hs2 : x2.incarnation.agreed.stamps = .Off := by rw [show x2.incarnation.agreed = c.agreed from hag2]; exact hoff
  have owes : TcpEffect.GoOwes iR iM eR eM (TcpEffect.answerOutside r.acceptable x6) x6 := by
    rw [accepts]
    exact .closed hcl
  exact (TcpEffect.arrive_open_general_with_effect iR iM eR eM c seg bytes sack 0#u8 false .None x6).mpr
    (.go checks accepted noSyn ack sent hack
      (.run (heard_off iR iM eR eM x2 _ hidle hk2) (.kept (Or.inr hs2)) hcwr
        (.unmarked (Or.inl rfl)) (unmarked_text iR iM eR eM htext) owes))

/-- The general path with Timestamps agreed, when the row stays ESTABLISHED
with no FIN queued or sent. -/
theorem general_go_open_on {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c x2 x6 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (L w p u : U64)
    (hns : c.state ≠ .SynReceived)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hon : c.agreed.stamps = .On) (hsome : seg.stamps.isSome = true)
    (hlen : arrive.segment_length seg = ok L)
    (hpaws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false)
    (hw : conn.Conn.receive_window iR iM eR eM c = ok w)
    (hacc : arrive.acceptable c.recv.next w seg.seq L = ok true)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok p)
    (hack : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack 0#u8 = ok (.Go, x2))
    (hidle : x2.idle = .Off) (hk2 : x2.incarnation.last_keep_alive = seq.FAR) (hag2 : x2.agreed = c.agreed)
    (hnote : arrive.Conn.note_timestamp iR iM eR eM x2 seg = ok (tsAfter x2 seg.stamps))
    (htext : arrive.Conn.arrive_text iR iM eR eM (tsAfter x2 seg.stamps) seg bytes = ok x6)
    (hst6 : x6.state = .Established) (hfin6 : x6.send.fin = .None)
    (hu : conn.Conn.unsent iR iM eR eM x6 = ok u) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack 0#u8 false =
      ok (.None, Owing x6 u) := by
  obtain ⟨-, -, -, -, -, hcwr, -⟩ := pred_has seg.flags hflg
  obtain ⟨r, checks, accepted, noSyn, ack, sent, accepts⟩ :=
    predicted_checks iR iM eR eM c seg L w p hns hflg
      (fun held => by rw [held.2] at hsome; exact Bool.false_ne_true hsome) hlen hpaws hw hacc hpos
  have hs2 : x2.incarnation.agreed.stamps = .On := by rw [show x2.incarnation.agreed = c.agreed from hag2]; exact hon
  have owes : TcpEffect.GoOwes iR iM eR eM (TcpEffect.answerOutside r.acceptable x6) (Owing x6 u) := by
    rw [accepts]
    exact owing_of_live iR iM eR eM hst6 hfin6 hu
  exact (TcpEffect.arrive_open_general_with_effect iR iM eR eM c seg bytes sack 0#u8 false .None
    (Owing x6 u)).mpr
    (.go checks accepted noSyn ack sent hack
      (.run (heard_off iR iM eR eM x2 _ hidle hk2) (.noted accepts hs2 hnote) hcwr
        (.unmarked (Or.inl rfl)) (unmarked_text iR iM eR eM htext) owes))

/-- The general path with Timestamps not agreed, when the row stays ESTABLISHED
with no FIN queued or sent. -/
theorem general_go_open_off {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c x2 x6 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (L w p u : U64)
    (hns : c.state ≠ .SynReceived)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hoff : c.agreed.stamps = .Off)
    (hlen : arrive.segment_length seg = ok L)
    (hpaws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false)
    (hw : conn.Conn.receive_window iR iM eR eM c = ok w)
    (hacc : arrive.acceptable c.recv.next w seg.seq L = ok true)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok p)
    (hack : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack 0#u8 = ok (.Go, x2))
    (hidle : x2.idle = .Off) (hk2 : x2.incarnation.last_keep_alive = seq.FAR) (hag2 : x2.agreed = c.agreed)
    (htext : arrive.Conn.arrive_text iR iM eR eM x2 seg bytes = ok x6)
    (hst6 : x6.state = .Established) (hfin6 : x6.send.fin = .None)
    (hu : conn.Conn.unsent iR iM eR eM x6 = ok u) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack 0#u8 false =
      ok (.None, Owing x6 u) := by
  obtain ⟨-, -, -, -, -, hcwr, -⟩ := pred_has seg.flags hflg
  obtain ⟨r, checks, accepted, noSyn, ack, sent, accepts⟩ :=
    predicted_checks iR iM eR eM c seg L w p hns hflg
      (fun held => by
        have both : conn.Stamps.Off = conn.Stamps.On := hoff.symm.trans held.1
        cases both) hlen hpaws hw hacc hpos
  have hs2 : x2.incarnation.agreed.stamps = .Off := by rw [show x2.incarnation.agreed = c.agreed from hag2]; exact hoff
  have owes : TcpEffect.GoOwes iR iM eR eM (TcpEffect.answerOutside r.acceptable x6) (Owing x6 u) := by
    rw [accepts]
    exact owing_of_live iR iM eR eM hst6 hfin6 hu
  exact (TcpEffect.arrive_open_general_with_effect iR iM eR eM c seg bytes sack 0#u8 false .None
    (Owing x6 u)).mpr
    (.go checks accepted noSyn ack sent hack
      (.run (heard_off iR iM eR eM x2 _ hidle hk2) (.kept (Or.inr hs2)) hcwr
        (.unmarked (Or.inl rfl)) (unmarked_text iR iM eR eM htext) owes))

end TcpLayerTopDataGeneralPredictedGeneral
