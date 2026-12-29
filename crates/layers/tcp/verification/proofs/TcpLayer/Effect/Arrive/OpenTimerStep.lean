import TcpLayer.Effect.Arrive.AckBeforeSynAck
import TcpLayer.Effect.Arrive.AckTimerStep
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.ArriveOpenSyn
import TcpLayer.Effect.Arrive.ArriveReset
import TcpLayer.Effect.Arrive.CrossingSynAckArrived
import TcpLayer.Effect.Arrive.NoteTimestamp
import TcpLayer.Effect.Arrive.TextTimerStep
import TcpLayer.Effect.User.SynAckUnsent
import TcpLayer.Effect.Arrive.TimeWaitAgain

/-! # `TimerStep` through the receipt of a segment past SYN-SENT -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem owe_challenge_ack_timer {row next : conn.Conn B E}
    (run : conn.Conn.owe_challenge_ack iR iM eR eM row = ok next) : TimerKept next row := by
  rw [owe_challenge_ack_eq] at run
  obtain rfl := Library.ok_inj run
  unfold oweChallengeAckRow
  split
  · timer_row
  · dsimp only
    split <;> timer_row

private theorem arrive_reset_timer {row next : conn.Conn B E} {seq : U32}
    (run : arrive.Conn.arrive_reset iR iM eR eM row seq = ok next) : TimerKept next row := by
  cases (arrive_reset_effect iR iM eR eM row seq next).mp run with
  | reset _ reset => exact reset_timer reset
  | challenge_not_owed _ _ _ _ owe _ => exact owe_challenge_ack_timer owe
  | challenge_owed _ _ _ _ owe _ =>
    exact (owes_timer _ true).trans (owe_challenge_ack_timer owe)
  | out_of_window => timer_row

private theorem crossing_arrived_timer {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM row seg = ok next) : TimerKept next row := by
  cases (crossing_syn_ack_arrived_effect iR iM eR eM row seg next).mp run <;> timer_row

private theorem arrive_open_syn_timer {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.arrive_open_syn iR iM eR eM row seg = ok next) : TimerKept next row := by
  have challenge {out : conn.Conn B E} (step : TcpLayerArriveOpenSyn.Challenge iR iM eR eM row seg out) :
      TimerKept out row := by
    cases step with
    | withheld owe _ => exact owe_challenge_ack_timer owe
    | bare owe _ _ => exact (owes_timer _ true).trans (owe_challenge_ack_timer owe)
    | acked owe _ _ cross =>
      exact (owes_timer _ true).trans ((crossing_arrived_timer cross).trans (owe_challenge_ack_timer owe))
  cases (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM row seg next).mp run with
  | listen _ _ listen => exact passive_back_to_listen_timer listen
  | synRcvdChallenge _ _ step => exact challenge step
  | openChallenge _ step => exact challenge step

private theorem time_wait_again_timer {row next : conn.Conn B E} {flags : U8} {seq : U32} {len : Usize}
    (run : arrive.Conn.time_wait_again iR iM eR eM row flags seq len = ok next) : TimerKept next row := by
  cases (time_wait_again_effect iR iM eR eM row flags seq len next).mp run with
  | skip | not_at_next => timer_row
  | restarted _ _ _ _ _ _ _ enter => exact enter_time_wait_timer enter

/-- After the processing of an acknowledgment the row owes what waits. -/
private theorem go_tail_timer {row next : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8} {ce acc : Bool}
    {length : U64} (run : GoTail iR iM eR eM row seg bytes ce acc length next) :
    TimerKept next row ∧ (Live next.state → (timerView next).waits → next.owes = true) := by
  cases run with
  | @run _ syn heardRow stamped marked entered textRow _ heard stamp _ mark _ synAck text owes =>
    have stampedKept : TimerKept stamped heardRow := by
      cases stamp with
      | kept => timer_row
      | noted _ _ note => cases (note_timestamp_effect iR iM eR eM heardRow seg _).mp note <;> timer_row
    have markedKept : TimerKept marked stamped := by
      cases mark with
      | unmarked =>
        refine ecn_timer _ _ ?_
        unfold ecnCleared
        split
        · split <;> rfl
        · rfl
      | marked _ _ _ refresh =>
        have kept := refresh_cold_mask_timer refresh
        exact kept
    have enteredKept : TimerKept entered marked := by
      match syn, synAck with
      | true, ⟨_, settle, refresh⟩ =>
        obtain ⟨ece, cwr, -, -, rfl⟩ := (syn_ack_ecn_effect iR iM eR eM marked seg _).mp settle
        have settled := ecn_timer marked _ rfl
        exact (refresh_cold_mask_timer refresh).trans settled
      | false, same =>
        obtain rfl : entered = marked := same
        timer_row
    have outsideKept : TimerKept (answerOutside acc length textRow) textRow := by
      obtain ⟨_, _, answered⟩ := answerOutside_frame acc length textRow
      rw [answered]
      timer_row
    have kept := outsideKept.trans ((arrive_text_timer text).trans (enteredKept.trans
      (markedKept.trans (stampedKept.trans (heard_timer heard)))))
    cases owes with
    | closed ended => exact ⟨kept, fun live => absurd ended live.1⟩
    | live _ unsent =>
      rw [conn.Conn.unsent_eq] at unsent
      obtain rfl := Library.ok_inj unsent
      split
      · exact ⟨.trans (by timer_row) kept, fun _ _ => rfl⟩
      · rename_i nothing
        refine ⟨kept, fun _ waits => absurd ?_ nothing⟩
        change waitsWith _ _ = true at waits
        unfold waitsWith finUnsent at waits
        unfold moreOwed finPending
        cases fin : (answerOutside acc length textRow).incarnation.send.fin <;> simp_all

private theorem invalid_ack_paced_timer (row : conn.Conn B E) (length : U64) :
    TimerKept (invalidAckPacedRow row length).2 row := by
  unfold invalidAckPacedRow
  split
  · timer_row
  · split <;> timer_row

private theorem repeated_syn_timer {row heard : conn.Conn B E} {seg : arrive.Seg}
    (run : repeatedSynEcn iR iM eR eM row seg = ok heard) : TimerKept heard row := by
  unfold repeatedSynEcn at run
  split at run
  · obtain rfl := Library.ok_inj run
    timer_row
  · exact (refresh_cold_mask_timer run).trans (by timer_row)

private theorem retry_passive_syn_timer {row next : conn.Conn B E} {seg : arrive.Seg} {lifted : U64}
    {paws unsent : Bool} {reply : Option arrive.Reply}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent = ok (reply, next))
    (first : unsent = synAckUnsent row) (unacked : row.state = .SynReceived → row.send.una = row.send.iss) :
    TimerStep next row := by
  cases (retry_passive_syn_effect iR iM eR eM row seg lifted paws unsent _).mp run with
  | declined => exact TimerView.Kept.toStep (show TimerKept _ row by timer_row)
  | unsent _ ecn | paced _ ecn _ => exact (repeated_syn_timer ecn).toStep
  | rewound matched ecn _ =>
    obtain ⟨_, rfl⟩ := repeatedSynEcn_row iR iM eR eM ecn
    have syn := unacked matched.state
    refine .of_syn ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inr ⟨rfl, rfl⟩, .inl rfl, fun settled finite =>
      .inr ((settled finite).resolve_left fun rest => ?_), fun _ _ opens => ⟨opens, .inl rfl⟩⟩ syn rfl fun old => ⟨syn.symm, old.2⟩
    have sent : row.send.max ≠ row.send.iss := fun same => by simp_all [synAckUnsent, matched.state]
    exact sent (rest.1.trans syn)

/-- In SYN-RECEIVED our SYN is not acknowledged (`unacked`): a SYN that comes again takes SND.NXT back to it. -/
theorem arrive_open_general_with_timer {lw : PoolProofs.Lawful eR eM} {row next : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {ce : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack len ce = ok (reply, next))
    (unacked : row.state = .SynReceived → row.send.una = row.send.iss) (board : TcpLayerSackInv.SackBoardInv lw row) :
    TimerStep next row := by
  cases (arrive_open_general_with_effect iR iM eR eM row seg bytes sack len ce reply next).mp run with
  | reset _ reset => exact (arrive_reset_timer reset).toStep
  | passiveRetry checks retry =>
    exact retry_passive_syn_timer retry
      (Library.ok_inj (checks.synAckUnsent.symm.trans (syn_ack_unsent_eq iR iM eR eM row))) unacked
  | @unacceptable reads _ pacedOut answeredOut _ _ _ _ paced shape after =>
    have first := invalid_ack_paced_timer row (reads.pacedLength row.incarnation.state)
    rw [show (invalidAckPacedRow row (reads.pacedLength row.incarnation.state)).2 = pacedOut from
      congrArg Prod.snd (Library.ok_inj ((invalid_ack_paced_eq iR iM eR eM _ _).symm.trans paced))] at first
    have answered : TimerKept answeredOut row := by
      rw [shape]
      split
      · exact first
      · exact .trans (by unfold ackOwed; timer_row) first
    cases after with
    | paws => exact answered.toStep
    | crossing _ _ cross renew =>
      exact ((time_wait_again_timer renew).trans ((crossing_arrived_timer cross).trans answered)).toStep
    | outside _ _ renew => exact ((time_wait_again_timer renew).trans answered).toStep
  | syn _ _ _ _ syn => exact (arrive_open_syn_timer syn).toStep
  | noAck => exact TimerView.Kept.toStep (show TimerKept row row by timer_row)
  | beforeSynAck _ _ _ _ _ answer =>
    refine TimerView.Kept.toStep (show TimerKept next row from ?_)
    cases (ack_before_syn_ack_effect iR iM eR eM row _ _).mp answer <;> timer_row
  | stopped _ _ _ _ _ ack stops =>
    have kept := (arrive_ack_with_timer ack board).2.resolve_left stops
    exact TimerView.Kept.step (owes_timer _ _ fun owes => Bool.or_eq_true_iff.mpr (.inr owes)) kept
  | go _ _ _ _ _ ack tail =>
    obtain ⟨kept, owes⟩ := go_tail_timer tail
    exact ⟨kept.acked (arrive_ack_with_timer ack board).1, fun _ _ live => .inr (owes live)⟩

end TcpEffect
