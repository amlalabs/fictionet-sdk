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
    (run : conn.Conn.owe_challenge_ack iR iM eR eM row = ok next) : Keeps next row := by
  rw [owe_challenge_ack_eq] at run
  obtain rfl := Library.ok_inj run
  unfold oweChallengeAckRow
  split
  · keeps_row
  · dsimp only
    split <;> keeps_row

private theorem arrive_reset_waiter {row next : conn.Conn B E} {seq : U32}
    (run : arrive.Conn.arrive_reset iR iM eR eM row seq = ok next) : Keeps next row := by
  cases (arrive_reset_effect iR iM eR eM row seq next).mp run with
  | reset _ reset => exact reset_waiter reset
  | challenge_not_owed _ _ _ _ owe _ => exact owe_challenge_ack_waiter owe
  | challenge_owed _ _ _ _ owe _ =>
    have kept := owe_challenge_ack_waiter owe
    exact kept
  | out_of_window => keeps_row

private theorem crossing_arrived_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM row seg = ok next) :
    Keeps next row := by
  cases (crossing_syn_ack_arrived_effect iR iM eR eM row seg next).mp run <;> keeps_row

private theorem arrive_open_syn_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.arrive_open_syn iR iM eR eM row seg = ok next) : Keeps next row := by
  have challenge {out : conn.Conn B E} (step : TcpLayerArriveOpenSyn.Challenge iR iM eR eM row seg out) :
      Keeps out row := by
    cases step with
    | withheld owe _ => exact owe_challenge_ack_waiter owe
    | bare owe _ _ =>
      have kept := owe_challenge_ack_waiter owe
      exact kept
    | acked owe _ _ cross =>
      have crossed := crossing_arrived_waiter cross
      exact crossed.trans (owe_challenge_ack_waiter owe)
  cases (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM row seg next).mp run with
  | listen state back listen => exact passive_back_to_listen_waiter listen back (.inr state)
  | synRcvdChallenge _ _ step => exact challenge step
  | openChallenge _ step => exact challenge step

private theorem time_wait_again_waiter {row next : conn.Conn B E} {flags : U8} {seq : U32} {len : Usize}
    (run : arrive.Conn.time_wait_again iR iM eR eM row flags seq len = ok next) :
    Keeps next row := by
  cases (time_wait_again_effect iR iM eR eM row flags seq len next).mp run with
  | skip | not_at_next => keeps_row
  | restarted state _ _ _ _ _ _ enter => exact enter_time_wait_waiter enter (by rw [state]; nofun)

private theorem arrive_ack_with_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {out : arrive.Step}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM row seg sack len = ok (out, next)) :
    Keeps next row := by
  cases (arrive_ack_with_effect iR iM eR eM row seg sack len _).mp run with
  | drop =>
    rw [dropBadAckRow_frame]
    keeps_row
  | reset => keeps_row
  | accept _ _ _ opening accept =>
    have kept := accept_ack_waiter accept
    cases opening with
    | ackOfSyn _ _ syn => exact kept.trans (ack_of_syn_waiter syn)
    | kept => exact kept

private theorem go_tail_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {ce acc : Bool} {length : U64}
    (run : GoTail iR iM eR eM row seg bytes ce acc length next) : Keeps next row := by
  cases run with
  | @run _ syn heardRow stamped marked entered textRow _ heard stamp _ mark _ synAck text owes =>
    have stampedKept : Keeps stamped heardRow := by
      cases stamp with
      | kept => keeps_row
      | noted _ _ note =>
        cases (note_timestamp_effect iR iM eR eM heardRow seg _).mp note <;> keeps_row
    have markedKept : Keeps marked stamped := by
      cases mark with
      | unmarked => keeps_row
      | marked _ _ _ refresh =>
        have kept := refresh_cold_mask_waiter refresh
        exact kept
    have enteredKept : Keeps entered marked := by
      match syn, synAck with
      | true, ⟨_, settle, refresh⟩ =>
        obtain ⟨_, _, -, -, rfl⟩ := (syn_ack_ecn_effect iR iM eR eM marked seg _).mp settle
        exact (refresh_cold_mask_waiter refresh).trans (Keeps.of_same rfl rfl rfl id (fun _ => id)
          (received_of_recv rfl rfl))
      | false, same =>
        obtain rfl : entered = marked := same
        keeps_row
    have outsideKept : Keeps (answerOutside acc length textRow) textRow := by
      obtain ⟨_, _, answered⟩ := answerOutside_frame acc length textRow
      rw [answered]
      keeps_row
    have heardKept := heard_waiter heard
    have textKept := arrive_text_waiter text
    have kept := outsideKept.trans (textKept.trans (enteredKept.trans
      (markedKept.trans (stampedKept.trans heardKept))))
    cases owes with
    | closed => exact kept
    | live _ _ => split <;> exact kept

private theorem retry_passive_syn_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {lifted : U64} {paws unsent : Bool} {reply : Option arrive.Reply}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent =
      ok (reply, next)) : Keeps next row := by
  cases (retry_passive_syn_effect iR iM eR eM row seg lifted paws unsent _).mp run with
  | declined => keeps_row
  | unsent _ ecn | paced _ ecn _ | rewound _ ecn _ =>
    obtain ⟨_, rfl⟩ := repeatedSynEcn_row iR iM eR eM ecn
    keeps_row

theorem arrive_open_general_with_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {len : U8} {ce : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack len ce =
      ok (reply, next)) : Keeps next row := by
  cases (arrive_open_general_with_effect iR iM eR eM row seg bytes sack len ce reply next).mp run with
  | reset _ reset => exact arrive_reset_waiter reset
  | passiveRetry _ retry => exact retry_passive_syn_waiter retry
  | @unacceptable reads _ pacedOut answeredOut _ _ _ _ paced shape after =>
    have pacedKept := congrArg Prod.snd (Library.ok_inj
      ((invalid_ack_paced_eq iR iM eR eM _ _).symm.trans paced))
    have pacedRow : Keeps (invalidAckPacedRow row (reads.pacedLength row.incarnation.state)).2 row := by
      unfold invalidAckPacedRow
      split
      · keeps_row
      · split <;> keeps_row
    have first : Keeps pacedOut row := by
      rw [show (invalidAckPacedRow row (reads.pacedLength row.incarnation.state)).2 = pacedOut from
        pacedKept] at pacedRow
      exact pacedRow
    have answered : Keeps answeredOut row := by
      rw [shape]
      split <;> exact first
    cases after with
    | paws => exact answered
    | crossing _ _ cross renew =>
      have crossed := crossing_arrived_waiter cross
      exact (time_wait_again_waiter renew).trans (crossed.trans answered)
    | outside _ _ renew => exact (time_wait_again_waiter renew).trans answered
  | syn _ _ _ _ syn => exact arrive_open_syn_waiter syn
  | noAck => keeps_row
  | beforeSynAck _ _ _ _ _ answer =>
    cases (ack_before_syn_ack_effect iR iM eR eM row _ _).mp answer <;> keeps_row
  | stopped _ _ _ _ _ ack _ =>
    have kept := arrive_ack_with_waiter ack
    exact kept
  | go _ _ _ _ _ ack tail => exact (go_tail_waiter tail).trans (arrive_ack_with_waiter ack)

#print axioms arrive_open_general_with_waiter

end TcpEffect
