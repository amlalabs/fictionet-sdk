import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Effect.Arrive.AfterAck
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.ArriveOpenNotEstablished
import TcpLayer.Effect.Arrive.ArriveOpenWith
import TcpLayer.Effect.Arrive.RetryPassiveSyn

/-! # An ACK of our SYN gets no reset

A row in SYN-RECEIVED whose SYN,ACK has gone answers an ACK past SND.UNA with no reply. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row next : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8} {reply : arrive.Reply}

private theorem general_no_reply {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {ce : Bool}
    (sent : user.Conn.syn_ack_unsent iR iM eR eM row = ok false) (acks : arrive.has seg.flags arrive.ACK = ok true)
    (past : ∀ ack, seq.lift_seq row.incarnation.send.una seg.ack = ok ack → row.incarnation.send.una.val < ack.val)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack len ce = ok (reply, next)) : reply = .None := by
  cases (arrive_open_general_with_effect iR iM eR eM row seg bytes sack len ce reply next).mp run with
  | passiveRetry _ retry => cases (Library.ok_inj (retry.symm.trans (retry_passive_syn_of_ack iR iM eR eM row seg _ _ _ acks)))
  | beforeSynAck checks _ _ _ unsent => cases (Library.ok_inj (checks.synAckUnsent.symm.trans sent)).symm.trans unsent
  | stopped _ _ _ _ _ ack notGo =>
    generalize answered : (_, _) = out at ack
    cases (arrive_ack_with_effect iR iM eR eM row seg sack len _).mp ack with
    | drop => cases answered; rfl
    | reset lift _ _ old => exact absurd (past _ lift) (Nat.not_lt.mpr old)
    | accept _ _ _ _ accept =>
      subst answered
      cases (accept_ack_effect iR iM eR eM _ seg sack len _ _).mp accept with
      | time_wait => rfl
      | active _ _ _ _ _ _ _ _ _ after => cases (after_ack_effect iR iM eR eM _ _).mp after <;> rfl
  | _ => rfl

/-- **An ACK of our SYN, once the SYN,ACK has gone, gets no reply.** -/
theorem arrive_open_with_no_reply {decoded : fictionet_proto_tcp.segment.Decoded} {ce offers : Bool}
    (state : row.incarnation.state = .SynReceived) (sent : user.Conn.syn_ack_unsent iR iM eR eM row = ok false)
    (acks : arrive.has seg.flags arrive.ACK = ok true)
    (past : ∀ ack, seq.lift_seq row.incarnation.send.una seg.ack = ok ack → row.incarnation.send.una.val < ack.val)
    (run : arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce offers = ok (reply, next)) : reply = .None := by
  have path {out} (path : ArriveOpenWithPath iR iM eR eM row decoded seg bytes ce reply out) : reply = .None := by
    cases path with
    | options _ general => exact general_no_reply sent acks past general
    | plain _ open_ =>
      rw [arrive_open_eq_general_of_not_established iR iM eR eM row seg bytes (by rw [state]; nofun),
          arrive_open_general_eq] at open_
      exact general_no_reply sent acks past open_
  cases (arrive_open_with_effect iR iM eR eM row decoded seg bytes ce offers reply next).mp run with
  | crossed _ _ _ taken | opened _ _ _ taken => exact path taken
  | discarded => rfl

end TcpEffect
