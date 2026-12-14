import TcpLayer.Effect.Arrive.AcceptAckWaiter
import TcpLayer.Effect.Arrive.SynSentWaiter
import TcpLayer.Effect.Arrive.TextWaiter
import TcpLayer.Effect.Arrive.AckBeforeSynAck
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.ArriveOpenSyn
import TcpLayer.Effect.Arrive.ArriveReset
import TcpLayer.Effect.Arrive.CrossingSynAckArrived
import TcpLayer.Effect.Arrive.NoteTimestamp
import TcpLayer.Effect.Arrive.TimeWaitAgain

/-! General receive keeps the waiter on the connection through the
sequence checks, challenge ACKs, ACK processing and text. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem owe_challenge_ack_waiter {row next : conn.Conn B E}
    (run : conn.Conn.owe_challenge_ack iR iM eR eM row = ok next) : waiter next = waiter row := by
  rw [owe_challenge_ack_eq] at run
  obtain rfl := Library.ok_inj run
  unfold oweChallengeAckRow
  split
  · rfl
  · dsimp only
    split <;> rfl

private theorem arrive_reset_waiter {row next : conn.Conn B E} {seq : U32}
    (run : arrive.Conn.arrive_reset iR iM eR eM row seq = ok next) : waiter next = waiter row := by
  cases (arrive_reset_effect iR iM eR eM row seq next).mp run with
  | reset _ reset => exact reset_waiter reset
  | challenge_not_owed _ _ _ _ owe _ => exact owe_challenge_ack_waiter owe
  | challenge_owed _ _ _ _ owe _ =>
    have kept := owe_challenge_ack_waiter owe
    exact kept
  | out_of_window => rfl

private theorem crossing_arrived_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM row seg = ok next) :
    waiter next = waiter row := by
  cases (crossing_syn_ack_arrived_effect iR iM eR eM row seg next).mp run <;> rfl

private theorem arrive_open_syn_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.arrive_open_syn iR iM eR eM row seg = ok next) : waiter next = waiter row := by
  have challenge {out : conn.Conn B E} (step : TcpLayerArriveOpenSyn.Challenge iR iM eR eM row seg out) :
      waiter out = waiter row := by
    cases step with
    | withheld owe _ => exact owe_challenge_ack_waiter owe
    | bare owe _ _ =>
      have kept := owe_challenge_ack_waiter owe
      exact kept
    | acked owe _ _ cross =>
      have crossed := crossing_arrived_waiter cross
      exact crossed.trans (owe_challenge_ack_waiter owe)
  cases (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM row seg next).mp run with
  | listen _ _ listen => exact passive_back_to_listen_waiter listen
  | synRcvdChallenge _ _ step => exact challenge step
  | openChallenge _ step => exact challenge step

private theorem time_wait_again_waiter {row next : conn.Conn B E} {flags : U8} {seq : U32} {len : Usize}
    (run : arrive.Conn.time_wait_again iR iM eR eM row flags seq len = ok next) :
    waiter next = waiter row := by
  cases (time_wait_again_effect iR iM eR eM row flags seq len next).mp run with
  | skip | not_at_next => rfl
  | restarted _ _ _ _ _ _ _ enter => exact enter_time_wait_waiter enter

private theorem arrive_ack_with_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {out : arrive.Step}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM row seg sack len = ok (out, next)) :
    waiter next = waiter row := by
  cases (arrive_ack_with_effect iR iM eR eM row seg sack len _).mp run with
  | drop =>
    rw [dropBadAckRow_frame]
    rfl
  | reset => rfl
  | accept _ _ _ opening accept =>
    have kept := accept_ack_waiter accept
    cases opening with
    | ackOfSyn _ syn => exact kept.trans (ack_of_syn_waiter syn)
    | kept => exact kept

set_option maxHeartbeats 600000 in
private theorem go_tail_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {ce acc : Bool}
    (run : GoTail iR iM eR eM row seg bytes ce acc next) : waiter next = waiter row := by
  cases run with
  | @run _ heardRow stamped marked textRow _ heard stamp _ mark text owes =>
    have stampedKept : waiter stamped = waiter heardRow := by
      cases stamp with
      | kept => rfl
      | noted _ _ note =>
        cases (note_timestamp_effect iR iM eR eM heardRow seg _).mp note <;> rfl
    have markedKept : waiter marked = waiter stamped := by
      cases mark with
      | unmarked => rfl
      | marked _ _ _ refresh =>
        have kept := refresh_cold_mask_waiter refresh
        exact kept
    have outsideKept : waiter (answerOutside acc textRow) = waiter textRow := by
      unfold answerOutside
      split
      · rfl
      · split <;> rfl
    have heardKept := heard_waiter heard
    have textKept := arrive_text_waiter text
    have kept := outsideKept.trans (textKept.trans (markedKept.trans (stampedKept.trans heardKept)))
    cases owes with
    | closed => exact kept
    | live _ _ => split <;> exact kept

private theorem retry_passive_syn_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {lifted : U64} {paws unsent : Bool} {reply : Option arrive.Reply}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent =
      ok (reply, next)) : waiter next = waiter row := by
  cases (retry_passive_syn_effect iR iM eR eM row seg lifted paws unsent _).mp run <;> rfl

theorem arrive_open_general_with_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {len : U8} {ce : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack len ce =
      ok (reply, next)) : waiter next = waiter row := by
  cases (arrive_open_general_with_effect iR iM eR eM row seg bytes sack len ce reply next).mp run with
  | reset _ reset => exact arrive_reset_waiter reset
  | passiveRetry _ _ retry => exact retry_passive_syn_waiter retry
  | @unacceptable reads _ pacedOut answeredOut _ _ _ _ paced shape after =>
    have pacedKept := congrArg Prod.snd (Library.ok_inj
      ((invalid_ack_paced_eq iR iM eR eM _ _).symm.trans paced))
    have pacedRow : waiter (invalidAckPacedRow row (reads.pacedLength row.incarnation.state)).2 =
        waiter row := by
      unfold invalidAckPacedRow
      split
      · rfl
      · split <;> rfl
    have first : waiter pacedOut = waiter row := (congrArg waiter pacedKept).symm.trans pacedRow
    have answered : waiter answeredOut = waiter row := by
      rw [shape]
      split <;> exact first
    cases after with
    | paws => exact answered
    | crossing _ _ cross renew =>
      have crossed := crossing_arrived_waiter cross
      exact (time_wait_again_waiter renew).trans (crossed.trans answered)
    | outside _ _ renew => exact (time_wait_again_waiter renew).trans answered
  | syn _ _ _ syn => exact arrive_open_syn_waiter syn
  | noAck => rfl
  | beforeSynAck _ _ _ _ _ answer =>
    cases (ack_before_syn_ack_effect iR iM eR eM row _ _).mp answer <;> rfl
  | stopped _ _ _ _ _ ack _ =>
    have kept := arrive_ack_with_waiter ack
    exact kept
  | go _ _ _ _ _ ack tail => exact (go_tail_waiter tail).trans (arrive_ack_with_waiter ack)

#print axioms arrive_open_general_with_waiter

end TcpEffect
