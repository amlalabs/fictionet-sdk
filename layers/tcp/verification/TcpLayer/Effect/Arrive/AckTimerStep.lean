import TcpLayer.Effect.Arrive.AckWaiter
import TcpLayer.Effect.Arrive.AcceptAckTail
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Arrive.CapSuccessiveLoss
import TcpLayer.Effect.Arrive.InitRecoveryBudget
import TcpLayer.Effect.Arrive.DuplicateSteps
import TcpLayer.Effect.Arrive.EnterSackRecovery
import TcpLayer.Effect.Arrive.HandleEce
import TcpLayer.Effect.Arrive.IngestSackBlocks
import TcpLayer.Effect.Arrive.TimerStep

/-! # `TimerStep` through the processing of an acknowledgment -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerArrive

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `set_retransmit` to one RTO from now, or later. -/
theorem set_retransmit_timer {row next : conn.Conn B E} {due : U64}
    (run : conn.Conn.set_retransmit iR iM eR eM row due = ok next) (later : (rtoFromNow row).val ≤ due.val) :
    TimerStep next row := by
  rw [conn.Conn.set_retransmit_eq] at run
  obtain rfl := Library.ok_inj run
  exact ⟨⟨rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inl later⟩, fun _ => id⟩

/-- An acknowledgment of new data stops the timer, or starts it again for the octets still in flight (RFC 6298
section 5). -/
theorem advance_una_inner_timer {row next : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)} {eceBlock : Bool}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps eceBlock = ok next)
    (new : row.send.una.val < ack.val) : TimerStep next row ∧ next.send.una = ack := by
  have storage := advance_una_inner_ack_storage iR iM eR eM true row next ack stamps eceBlock run nofun
  have una : next.send.una = ack := (advance_una_inner_frame iR iM eR eM _ _ _ _ _ run).2.2
  have max : next.send.max = row.send.max := congrArg (·.2.2.2.2.2.2.1) storage
  have moved : row.send.una.val < next.send.una.val := una ▸ new
  refine ⟨.of_moved ⟨congrArg (·.2.2.2.1.2.2.2.2) storage, congrArg (·.2.2.2.1.2.2.2.1) storage, max, moved.le,
    (congrArg (·.2.2.2.1.1) storage).symm.trans, fun runs => .inl ?_⟩ moved, una⟩
  have flight : ack.val < next.send.max.val := by
    have flight : next.send.una.val < next.send.max.val :=
      runs.resolve_right fun same => absurd (congrArg UScalar.val same).symm moved.ne
    rwa [una] at flight
  cases advance_una_inner_to_run iR iM eR eM run with
  | all_acked _ _ _ _ _ _ _ _ reached timer =>
    obtain ⟨set⟩ := timer
    rw [conn.Conn.set_retransmit_eq] at set
    obtain rfl := Library.ok_inj set
    exact absurd flight (Nat.not_lt.mpr reached)
  | in_flight _ _ _ _ _ _ _ _ _ rto timer idle =>
    obtain ⟨set⟩ := timer
    rw [conn.Conn.set_retransmit_eq] at set
    rw [rto_ms_eq] at rto
    obtain rfl := Library.ok_inj set
    obtain rfl := Library.ok_inj rto
    cases idle <;> exact le_inFlightDue _ _

theorem duplicate_timer {row next : conn.Conn B E} {window : U16} {eceBlock newSack : Bool}
    (run : arrive.Conn.duplicate iR iM eR eM row window eceBlock newSack = ok next) : TimerStep next row := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, first, rxt, rfl⟩ := duplicate_writes iR iM eR eM run
  exact ⟨by timer_runs, fun _ old => ⟨old.1, old.2.1,
    rxt.elim (fun kept => (congrArg UScalar.val kept).trans_le old.2.2.1) fun atUna => (congrArg UScalar.val atUna).le,
    fun past closed => (old.2.2.2 past closed).imp_left first⟩⟩

/-- The acknowledgment of our SYN takes the window it offers. -/
theorem ack_of_syn_timer {row next : conn.Conn B E} {seq : U32} {offered : U64} {ack : U64}
    (run : arrive.Conn.ack_of_syn iR iM eR eM row seq offered ack = ok next) :
    TimerRuns next row ∧ next.send.iss = row.send.iss ∧ next.send.next = row.send.next ∧
      next.send.una = row.send.una ∧ next.send.max = row.send.max ∧ next.send_cold.rxt = row.send_cold.rxt ∧
      (row.state = .SynReceived → next.state ≠ .TimeWait) := by
  have masked {shown : conn.Conn B E} (refresh : conn.Conn.refresh_cold_mask iR iM eR eM shown = ok next) :
      ∃ mask, next = { shown with incarnation.cold_mask := mask } := by
    obtain ⟨mask, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM shown
    exact ⟨mask, Library.ok_inj (refresh.symm.trans shaped)⟩
  cases (ack_of_syn_effect iR iM eR eM row seq offered ack next).mp run with
  | established _ _ _ refresh | finWait1 _ _ _ refresh =>
    obtain ⟨_, rfl⟩ := masked refresh
    exact ⟨by timer_runs, rfl, rfl, rfl, rfl, rfl, fun _ => nofun⟩
  | other other _ refresh =>
    obtain ⟨_, rfl⟩ := masked refresh
    exact ⟨by timer_runs, rfl, rfl, rfl, rfl, rfl, fun received => absurd received other⟩

/-- The steps between the entry into recovery and `after_ack` leave the timer. -/
theorem TimerRuns.of_tail {row later : conn.Conn B E} (tail : TailStep row later) : TimerRuns later row := by
  obtain ⟨writes, timer⟩ := tail
  have same := congrArg timerView writes
  exact ⟨(congrArg TimerView.now same :), (congrArg TimerView.stamps same :), (congrArg TimerView.max same :),
    (congrArg (·.una.val) same :).ge, (congrArg TimerView.handoff same :).symm.trans,
    fun _ => .inr ⟨timer, (congrArg TimerView.due same :)⟩⟩

/-- With nothing new acknowledged, the window step leaves the resend, and starts the count of timeouts anew only when
the window was closed. -/
private theorem window_step_kept {before entered windowed : conn.Conn B E} {seg : arrive.Seg} {ack offered : U64}
    (window : AcceptAckWindow iR iM eR eM before entered seg ack offered windowed)
    (still : ack.val ≤ before.send.una.val ∨ entered.send.max.val < ack.val) :
    windowed.resend = entered.resend ∧
      (windowed.retrans.retransmissions = entered.retrans.retransmissions ∨ entered.send.window = 0#u64) := by
  cases window with
  | keep => exact ⟨rfl, .inl rfl⟩
  | take newest inside _ take =>
    have recorded {next : conn.Conn B E} {position : U64}
        (run : arrive.Conn.record_window iR iM eR eM (acceptAckRxWindow entered seg.window) position ack offered =
          ok next) : next.resend = entered.resend ∧
        next.retrans.retransmissions = entered.retrans.retransmissions := by
      rw [record_window_eq] at run
      obtain rfl := Library.ok_inj run
      rw [recordWindow_frame]
      exact ⟨rfl, rfl⟩
    obtain ⟨taken, rfl⟩ := (take_window_effect iR iM eR eM _ _ _ _ _ _).mp take
    cases taken with
    | matched advance => exact (recorded advance).imp_right .inl
    | shrunk_nonzero advance => exact (recorded advance).imp_right .inl
    | @shrunk_zero _ passed _ advance _ gap left zwp =>
      refine ⟨?_, .inr ?_⟩
      · refine .trans ?_ (recorded advance).1
        cases (zwp_acked_effect iR iM eR eM _ _).mp zwp with
        | beforeSyn _ refresh | afterSyn _ refresh =>
          obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
          obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
          rfl
      · obtain ⟨_, _, -⟩ := UScalar.sub_equiv ack before.send.una |> fun spec => by
          rw [gap] at spec
          exact spec
        obtain ⟨rest, run, value⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.sub0_spec entered.send.window passed)
        obtain rfl := Library.ok_inj (run.symm.trans left)
        refine UScalar.eq_of_val_eq ?_
        have : (0#u64 : U64).val = 0 := rfl
        have newest : before.send.una.val ≤ ack.val := newest
        have inside : ack.val ≤ entered.send.max.val := inside
        omega

/-- A row that a timeout took back stays so through the window step and the answer of a window probe, when the segment
acknowledges nothing new. -/
private theorem rewound_tail {before entered windowed probed last : conn.Conn B E} {seg : arrive.Seg}
    {ack offered : U64} (window : AcceptAckWindow iR iM eR eM before entered seg ack offered windowed)
    (probe : AcceptAckZwp iR iM eR eM entered (resendIntoClosed windowed) probed)
    (idle : AcceptAckIdle iR iM eR eM probed last)
    (still : ack.val ≤ before.send.una.val ∨ entered.send.max.val < ack.val) (old : (timerView entered).Rewound) :
    (timerView last).Rewound := by
  obtain ⟨resend, counted⟩ := window_step_kept window still
  have early := congrArg timerView (TailStep.of_window window).1
  have whole := congrArg timerView (TailStep.of_steps window probe idle).1
  obtain ⟨back, out, rxt, owed⟩ := old
  have idleKept : last.send.window = probed.send.window ∧ last.resend = probed.resend ∧
      last.retrans.retransmissions = probed.retrans.retransmissions := by
    cases idle with
    | off => exact ⟨rfl, rfl, rfl⟩
    | on _ arm =>
      rw [arm_idle_eq] at arm
      obtain rfl := Library.ok_inj arm
      exact ⟨rfl, rfl, rfl⟩
  have probeKept : probed.send.window = windowed.send.window ∧ probed.resend = closedResend windowed ∧
      (probed.retrans.retransmissions = windowed.retrans.retransmissions ∨ entered.send.window = 0#u64 ∨
        windowed.send.window = 0#u64) := by
    cases probe with
    | keep => exact ⟨rfl, rfl, .inl rfl⟩
    | acked zero zwp =>
      cases (zwp_acked_effect iR iM eR eM _ _).mp zwp with
      | beforeSyn _ refresh | afterSyn _ refresh =>
        obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
        obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
        exact ⟨rfl, rfl, .inr zero⟩
  have sndNxt : last.send.next = entered.send.next := congrArg TimerView.sndNxt whole
  have una : last.send.una = entered.send.una := congrArg TimerView.una whole
  have max : last.send.max = entered.send.max := congrArg TimerView.max whole
  have iss : last.send.iss = entered.send.iss := congrArg TimerView.iss whole
  have len : last.send_buffer.len = entered.send_buffer.len := congrArg TimerView.len whole
  have rxtKept : last.send_cold.rxt = entered.send_cold.rxt := congrArg TimerView.rxt whole
  refine ⟨sndNxt.trans (back.trans una.symm), ?_, ?_, fun past closed => ?_⟩
  · change last.send.una.val < last.send.max.val
    rwa [una, max]
  · change last.send_cold.rxt.val ≤ last.send.una.val
    rwa [rxtKept, una]
  have past : entered.send.una ≠ entered.send.iss := una ▸ iss ▸ past
  change last.resend = .First ∨ last.send_buffer.len = 0#usize
  rw [idleKept.2.1, probeKept.2.1, len]
  by_cases before : entered.send.window = 0#u64 ∨ entered.retrans.retransmissions = 0#u8
  · exact (owed past before).imp_left fun first => (closedResend_cases windowed).elim
      (·.trans (resend.trans first)) (·.1)
  obtain ⟨opened, timeouts⟩ := not_or.mp before
  have counted := counted.resolve_right opened
  by_cases empty : entered.send_buffer.len = 0#usize
  · exact .inr empty
  refine .inl ?_
  have shut : windowed.send.window = 0#u64 := by
    by_contra open_
    refine closed.elim (fun shut => open_ (probeKept.1.symm.trans (idleKept.1.symm.trans shut))) fun none_ => ?_
    exact timeouts (counted.symm.trans ((probeKept.2.2.resolve_right (not_or.mpr ⟨opened, open_⟩)).symm.trans
      (idleKept.2.2.symm.trans none_)))
  unfold closedResend
  refine ite_eq_left ⟨shut, ?_, ?_, ?_, ?_⟩
  · rw [show windowed.incarnation.retrans.retransmissions = entered.retrans.retransmissions from counted]
    exact Nat.pos_of_ne_zero fun zero => timeouts (UScalar.eq_of_val_eq zero)
  · exact (congrArg TimerView.sndNxt early).trans (back.trans (congrArg TimerView.una early).symm)
  · have una : windowed.send.una = entered.send.una := congrArg TimerView.una early
    have max : windowed.send.max = entered.send.max := congrArg TimerView.max early
    change windowed.send.una.val < windowed.send.max.val
    rwa [una, max]
  · have len : windowed.send_buffer.len = entered.send_buffer.len := congrArg TimerView.len early
    rw [len]
    exact Nat.pos_of_ne_zero fun zero => empty (UScalar.eq_of_val_eq zero)

private theorem arm_fin_wait_2_timer {row next : conn.Conn B E}
    (run : alive.Conn.arm_fin_wait_2 iR iM eR eM row = ok next) : TimerStep next row := by
  rw [arm_fin_wait_2_eq] at run
  obtain rfl := Library.ok_inj run
  unfold armedFinWait2
  split <;> timer_row

theorem after_ack_timer {row next : conn.Conn B E} {step : arrive.Step}
    (run : arrive.Conn.after_ack iR iM eR eM row = ok (step, next)) : TimerStep next row := by
  cases (after_ack_effect iR iM eR eM row _).mp run with
  | unchanged => timer_row
  | fin_wait_1_idle_on _ _ arm _ idle =>
    have kept := arm_fin_wait_2_timer arm
    exact (arm_idle_timer idle).trans kept
  | fin_wait_1_idle_off _ _ arm _ =>
    have kept := arm_fin_wait_2_timer arm
    exact kept
  | closing _ _ enter => exact enter_time_wait_timer enter
  | last_ack _ _ close =>
    have kept := close_row_timer close
    exact kept

private theorem ingest_sack_timer {row next : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {inspect learned : Bool} {newUna : U64}
    (run : arrive.Conn.ingest_sack_blocks iR iM eR eM row sack len inspect newUna = ok (learned, next)) :
    TimerStep next row := by
  cases (ingest_sack_blocks_effect iR iM eR eM row sack len inspect newUna _).mp run with
  | @run blocks covered _ _ _ refresh =>
    have shaped : TimerStep (ingestSackPreRefresh row blocks covered) row := by
      unfold ingestSackPreRefresh
      split
      · unfold epRoundCheck
        split <;> timer_row
      · timer_row
      · timer_row
    exact (refresh_cold_mask_timer refresh).trans shaped

private theorem handle_ece_timer {row next : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM row = ok next) : TimerStep next row := by
  cases (handle_ece_effect iR iM eR eM row next).mp run with
  | guarded => timer_row
  | minCwnd _ _ _ _ _ _ timer _ refresh =>
    have kept := refresh_cold_mask_timer refresh
    cases timer with
    | keep => exact kept
    | rearm _ set =>
      have armed := set_retransmit_timer set (Nat.le_refl _)
      exact kept.trans armed
  | aboveMss _ _ _ _ _ _ _ refresh =>
    have kept := refresh_cold_mask_timer refresh
    exact kept

private theorem enter_sack_recovery_timer {row next : conn.Conn B E} {eceBlock advancing newSack : Bool}
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row eceBlock advancing newSack = ok next) :
    TimerStep next row := by
  have counted {out : conn.Conn B E} (step : EnterSackDupStep iR iM eR eM row newSack out) : TimerStep out row := by
    obtain ⟨_, _, rfl⟩ := step.exists_shape
    timer_row
  cases (enter_sack_recovery_effect iR iM eR eM row eceBlock advancing newSack next).mp run with
  | inRecovery | noFlight => timer_row
  | beforeRecover _ dup _ _ => exact counted dup
  | noLostEdge _ dup _ _ _ _ _ _ => exact counted dup
  | @entered _ _ _ _ _ _ _ row1 capped _ _ _ _ dup _ _ _ _ _ _ _ _ cap clear _ budget refresh =>
    obtain ⟨_, _, rfl⟩ := cap_successive_loss_writes iR iM eR eM cap
    rw [conn.Conn.clear_limited_transmit_eq] at clear
    obtain rfl := Library.ok_inj clear
    rw [init_recovery_budget_eq] at budget
    obtain rfl := Library.ok_inj budget
    refine (refresh_cold_mask_timer refresh).trans (.trans ?_ (counted dup))
    cases eceBlock <;>
      exact ⟨by timer_runs, fun _ old => ⟨old.1, old.2.1, (counted dup).una, fun _ _ => .inl rfl⟩⟩

/-- `accept_ack` is a step of the receive path, and takes SND.UNA to an acknowledgment of new data. -/
theorem accept_ack_timer {row next : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {ack : U64} {out : arrive.Step}
    (run : arrive.Conn.accept_ack iR iM eR eM row seg sack len ack = ok (out, next)) :
    TimerStep next row ∧ (row.state ≠ .TimeWait → row.send.una.val < ack.val → ack.val ≤ row.send.max.val →
      row.send.una.val < next.send.una.val) := by
  cases (accept_ack_effect iR iM eR eM row seg sack len ack _).mp run with
  | time_wait _ waits => exact ⟨by timer_row, fun live => absurd waits live⟩
  | @active _ _ eceBlock sackRow eceRow ackRow recoveryRow windowRow zwpRow idleRow _ _ _
      sackStep eceStep ackStep recoveryStep windowStep zwpStep idleStep after =>
    have sackKept : TimerStep sackRow row := by
      cases sackStep with
      | ingest _ _ ingest =>
        have kept := ingest_sack_timer ingest
        exact kept
      | skip => timer_row
    have eceKept : TimerStep eceRow sackRow := by
      cases eceStep with
      | ece _ _ mark => exact handle_ece_timer mark
      | plain => timer_row
    have recoveryKept : TimerStep recoveryRow ackRow := by
      cases recoveryStep with
      | enter _ _ _ _ enter => exact enter_sack_recovery_timer enter
      | keep => timer_row
    have tail : TimerRuns idleRow recoveryRow := .of_tail (.of_steps windowStep zwpStep idleStep)
    have first : TimerStep eceRow row := eceKept.trans sackKept
    have last := after_ack_timer after
    have unaFirst := first.una
    have unaRest := ((last.toRuns.trans tail).trans recoveryKept.toRuns).una
    have max := congrArg UScalar.val first.max
    have still (kept : TimerStep ackRow eceRow)
        (still : ack.val ≤ eceRow.send.una.val ∨ eceRow.send.max.val < ack.val) :
        TimerStep next row ∧ (row.state ≠ .TimeWait → row.send.una.val < ack.val → ack.val ≤ row.send.max.val →
          row.send.una.val < next.send.una.val) := by
      have entered := recoveryKept.trans (kept.trans first)
      have rest := congrArg UScalar.val (recoveryKept.trans kept).max
      have whole : TimerStep idleRow row := by
        refine ⟨tail.trans entered.toRuns, fun same old => rewound_tail windowStep zwpStep idleStep
          (still.imp_right rest.trans_lt) (entered.back ?_ old)⟩
        have := entered.una
        have := tail.una
        exact UScalar.eq_of_val_eq (by have := congrArg UScalar.val same; omega)
      refine ⟨last.trans whole, fun _ new inside => new.trans_le (.trans ?_
        ((last.toRuns.trans tail).trans (recoveryKept.trans kept).toRuns).una)⟩
      exact still.resolve_right fun past => absurd (max ▸ inside) past.not_ge
    cases ackStep with
    | @advance advanced new _ advance =>
      obtain ⟨kept, una⟩ := advance_una_inner_timer advance new
      have held : TimerStep (startEceHold sackRow.incarnation.ecn eceBlock advanced) advanced := by
        unfold startEceHold eceHoldTimers
        split
        · exact ⟨⟨rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inl (le_holdEndFrom _ _)⟩, fun _ => id⟩
        · timer_row
      have una := congrArg UScalar.val una
      have heldUna := held.una
      have new : eceRow.send.una.val < ack.val := new
      have moved : row.send.una.val < next.send.una.val := by
        change row.send.una.val ≤ eceRow.send.una.val at unaFirst
        change (startEceHold sackRow.incarnation.ecn eceBlock advanced).send.una.val ≤ next.send.una.val at unaRest
        change advanced.send.una.val ≤ (startEceHold sackRow.incarnation.ecn eceBlock advanced).send.una.val at heldUna
        omega
      exact ⟨.of_moved (last.toRuns.trans (tail.trans (recoveryKept.trans (held.trans (kept.trans first))).toRuns))
        moved, fun _ _ _ => moved⟩
    | duplicate at_ _ _ _ _ duplicate => exact still (duplicate_timer duplicate) (.inl (congrArg UScalar.val at_).le)
    | keep not_ => exact still (by timer_row) not_

theorem arrive_ack_with_timer {row next : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {out : arrive.Step}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM row seg sack len = ok (out, next)) : TimerStep next row := by
  cases (arrive_ack_with_effect iR iM eR eM row seg sack len _).mp run with
  | drop =>
    rw [dropBadAckRow_frame]
    timer_row
  | reset => timer_row
  | @accept _ opened _ _ inside _ opening accept =>
    obtain ⟨kept, moves⟩ := accept_ack_timer accept
    cases opening with
    | kept => exact kept
    | ackOfSyn due _ syn =>
      obtain ⟨runs, iss, sndNxt, una, max, rxt, live⟩ := ack_of_syn_timer syn
      obtain ⟨received | unacked, new⟩ := due
      · refine .of_moved (kept.toRuns.trans runs) ?_
        have moved := moves (live received) (una ▸ new) (max ▸ inside.high)
        have una := congrArg UScalar.val una
        exact una.symm.trans_lt moved
      · refine kept.trans ⟨runs, fun _ old => ⟨sndNxt.trans (old.1.trans una.symm), ?_, ?_, fun past => ?_⟩⟩
        · change opened.send.una.val < opened.send.max.val
          rw [una, max]
          exact old.2.1
        · change opened.send_cold.rxt.val ≤ opened.send.una.val
          rw [rxt, una]
          exact old.2.2.1
        · exact absurd (una.trans (unacked.trans iss.symm)) past

end TcpEffect
