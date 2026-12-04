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

(`_on`: Timestamps agreed; `_off`: not.) Each unfolds only
`arrive_open_general_with`; `arrive_open_general_eq` only `arrive_open_general`.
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
  obtain ⟨hsyn, hrst, -, hurg, -, hcwr, hackb⟩ := pred_has seg.flags hflg
  have hnone := none_of_some seg.stamps hsome
  have hta : (tsAfter x2 seg.stamps).agreed = x2.agreed := by rw [tsAfter_frame x2 seg.stamps]
  have hs2 : x2.agreed.stamps = .On := by rw [hag2, hon]
  have he4 : (tsAfter x2 seg.stamps).agreed.ecn = c.agreed.ecn := by rw [hta, hag2]
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  rcases c with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _⟩⟩⟩
  simp only [conn.Conn.agreed, conn.Conn.recv] at hon hpaws hw hacc hpos hack he4 ⊢
  subst hon
  unfold arrive.Conn.arrive_open_general_with
  simp only [hrst, hunsent, bind_ok, Bool.and_true, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, lift, hnone,
    Bool.true_and, Bool.false_and, Bool.and_false, hlen, paws_rejects_eq, hpaws, hw, hacc, hpos,
    hsyn, hackb, hurg, Bool.false_or, Bool.not_true, Bool.or_false, hack,
    heard_off iR iM eR eM x2 _ hidle hk2, hs2, agreed_stamps_eta x2 _ hs2, hnote, hcwr,
    eq_self_iff_true, not_true_eq_false, decide_false, decide_true, Bool.not_false]
  cases ‹conn.Ecn› <;>
    simp only [he4, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.and_false, agreed_ecn_eta (tsAfter x2 seg.stamps) _ he4, htext, hcl, state_eta x6 _ hcl]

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
  obtain ⟨hsyn, hrst, -, hurg, -, hcwr, hackb⟩ := pred_has seg.flags hflg
  have hs2 : x2.agreed.stamps = .Off := by rw [hag2, hoff]
  have he2 : x2.agreed.ecn = c.agreed.ecn := by rw [hag2]
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  rcases c with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _⟩⟩⟩
  simp only [conn.Conn.agreed, conn.Conn.recv] at hoff hpaws hw hacc hpos hack he2 ⊢
  subst hoff
  unfold arrive.Conn.arrive_open_general_with
  simp only [hrst, hunsent, bind_ok, Bool.and_true, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, lift,
    Bool.true_and, Bool.false_and, Bool.and_false, hlen, paws_rejects_eq, hpaws, hw, hacc, hpos,
    hsyn, hackb, hurg, Bool.false_or, Bool.not_true, Bool.or_false, hack,
    heard_off iR iM eR eM x2 _ hidle hk2, hs2, agreed_stamps_eta x2 _ hs2, hcwr,
    eq_self_iff_true, not_true_eq_false, decide_false, decide_true, Bool.not_false]
  cases ‹conn.Ecn› <;>
    simp only [he2, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.and_false, agreed_ecn_eta x2 _ he2, agreed_stamps_ecn_eta x2 _ _ hs2 he2, htext, hcl,
      state_eta x6 _ hcl]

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
  obtain ⟨hsyn, hrst, -, hurg, -, hcwr, hackb⟩ := pred_has seg.flags hflg
  have hnone := none_of_some seg.stamps hsome
  have hta : (tsAfter x2 seg.stamps).agreed = x2.agreed := by rw [tsAfter_frame x2 seg.stamps]
  have hs2 : x2.agreed.stamps = .On := by rw [hag2, hon]
  have he4 : (tsAfter x2 seg.stamps).agreed.ecn = c.agreed.ecn := by rw [hta, hag2]
  have hu' : conn.Conn.unsent iR iM eR eM { x6 with incarnation := { x6.incarnation with state := .Established } } = ok u := by
    rw [state_eta x6 _ hst6]; exact hu
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  rcases c with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _⟩⟩⟩
  simp only [conn.Conn.agreed, conn.Conn.recv] at hon hpaws hw hacc hpos hack he4 ⊢
  subst hon
  unfold arrive.Conn.arrive_open_general_with
  simp only [hrst, hunsent, bind_ok, Bool.and_true, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, lift, hnone,
    Bool.true_and, Bool.false_and, Bool.and_false, hlen, paws_rejects_eq, hpaws, hw, hacc, hpos,
    hsyn, hackb, hurg, Bool.false_or, Bool.not_true, Bool.or_false, hack,
    heard_off iR iM eR eM x2 _ hidle hk2, hs2, agreed_stamps_eta x2 _ hs2, hnote, hcwr,
    eq_self_iff_true, not_true_eq_false, decide_false, decide_true, Bool.not_false]
  cases ‹conn.Ecn› <;>
    simp only [he4, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.and_false, agreed_ecn_eta (tsAfter x2 seg.stamps) _ he4, htext, hst6, hu', hfin6] <;>
    unfold Owing <;>
    cases hrs : x6.resend <;> cases hka : x6.keep_alive_owed <;>
    simp only [hrs, hka, bind_ok, uncurry_apply_pair, resendPending, keepAliveDue, Bool.not_true,
      Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or, ↓reduceIte, Bool.false_eq_true,
      not_true_eq_false, not_false_eq_true, decide_false, decide_true, eq_self_iff_true,
      tail_eta x6 _ _ _ _ hst6 hrs hka hfin6, tail_eta_owes x6 _ _ _ _ hst6 hrs hka hfin6] <;>
    split_ifs <;> rfl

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
  obtain ⟨hsyn, hrst, -, hurg, -, hcwr, hackb⟩ := pred_has seg.flags hflg
  have hs2 : x2.agreed.stamps = .Off := by rw [hag2, hoff]
  have he2 : x2.agreed.ecn = c.agreed.ecn := by rw [hag2]
  have hu' : conn.Conn.unsent iR iM eR eM { x6 with incarnation := { x6.incarnation with state := .Established } } = ok u := by
    rw [state_eta x6 _ hst6]; exact hu
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  rcases c with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _⟩⟩⟩
  simp only [conn.Conn.agreed, conn.Conn.recv] at hoff hpaws hw hacc hpos hack he2 ⊢
  subst hoff
  unfold arrive.Conn.arrive_open_general_with
  simp only [hrst, hunsent, bind_ok, Bool.and_true, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, lift,
    Bool.true_and, Bool.false_and, Bool.and_false, hlen, paws_rejects_eq, hpaws, hw, hacc, hpos,
    hsyn, hackb, hurg, Bool.false_or, Bool.not_true, Bool.or_false, hack,
    heard_off iR iM eR eM x2 _ hidle hk2, hs2, agreed_stamps_eta x2 _ hs2, hcwr,
    eq_self_iff_true, not_true_eq_false, decide_false, decide_true, Bool.not_false]
  cases ‹conn.Ecn› <;>
    simp only [he2, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.and_false, agreed_ecn_eta x2 _ he2, agreed_stamps_ecn_eta x2 _ _ hs2 he2, htext, hst6, hu',
      hfin6] <;>
    unfold Owing <;>
    cases hrs : x6.resend <;> cases hka : x6.keep_alive_owed <;>
    simp only [hrs, hka, bind_ok, uncurry_apply_pair, resendPending, keepAliveDue, Bool.not_true,
      Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or, ↓reduceIte, Bool.false_eq_true,
      not_true_eq_false, not_false_eq_true, decide_false, decide_true, eq_self_iff_true,
      tail_eta x6 _ _ _ _ hst6 hrs hka hfin6, tail_eta_owes x6 _ _ _ _ hst6 hrs hka hfin6] <;>
    split_ifs <;> rfl

end TcpLayerTopDataGeneralPredictedGeneral
