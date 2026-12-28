import TcpLayer.Effect.Output.ProbeTimeout
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Alive.OweKeepAlive
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Conn.SendShut
import TcpLayer.Effect.Output.BackoffWaitingFirst
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.User.QueueActiveReset
import TcpLayer.Effect.Output.RetransmitTimeout

/-! The row's generation, resolution marker and release survive a timer tick,
including ticks that return the connection to LISTEN; a tick that closes it ends its wait. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Closing `mid`, which has the name and the receive ring of `row`, whatever it has to send. -/
theorem close_row_of {row mid out : conn.Conn B E}
    (run : arrive.Conn.close_row iR iM eR eM mid = ok out) (generation : mid.generation = row.generation)
    (orphaned : mid.orphaned = row.orphaned) (received : mid.recv_buffer = row.recv_buffer) :
    Keeps out row := by
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  exact .of_closed (congrArg UScalar.val generation) orphaned rfl rfl (congrArg (·.len) received).trans
    (congrArg (·.start.val) received).le

theorem close_row_waiter {row out : conn.Conn B E}
    (run : arrive.Conn.close_row iR iM eR eM row = ok out) : Keeps out row :=
  close_row_of run rfl rfl rfl

private theorem activeResetStamps_same {stamps next : conn.Stamps} {present : Bool}
    (run : activeResetStamps stamps = ok (next, present)) : stamps = next := by
  cases stamps <;> exact (Prod.mk.inj (Library.ok_inj run)).1

private theorem queue_active_reset_waiter {row out : conn.Conn B E}
    (run : user.Conn.queue_active_reset iR iM eR eM row = ok out) : Keeps out row := by
  rw [queue_active_reset_eq] at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, _⟩, same, run⟩ := Library.bind_ok_inv run
  obtain rfl := activeResetStamps_same same
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    keeps_row
  · obtain rfl := Library.ok_inj run
    keeps_row

theorem arm_idle_waiter {row out : conn.Conn B E}
    (run : alive.Conn.arm_idle iR iM eR eM row = ok out) : Keeps out row := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  keeps_row

private theorem keep_alive_due_waiter {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (run : alive.Conn.keep_alive_due iR iM eR eM row now = ok out) :
    Keeps out.2 row := by
  cases (keep_alive_due_effect iR iM eR eM row now out).mp run with
  | abort _ _ queue delete =>
    obtain ⟨_, _, _, _, _, _, close⟩ := (delete_timed_out_effect iR iM eR eM _ _ _).mp delete
    have prior := queue_active_reset_waiter queue
    refine HolderKept.trans ?_ prior
    exact close_row_of close rfl rfl rfl
  | owed | owedAck | restart => keeps_row

private theorem IdleDueRearm.waiter_eq {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (run : IdleDueRearm iR iM eR eM row now out) : Keeps out.2 row := by
  cases run with
  | keepAlive _ keep arm => exact (arm_idle_waiter arm).trans (keep_alive_due_waiter keep)
  | keepAliveClosed _ keep => exact keep_alive_due_waiter keep
  | noKeepAlive _ arm => exact arm_idle_waiter arm

private theorem idle_due_waiter {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (run : alive.Conn.idle_due iR iM eR eM row now = ok out) : Keeps out.2 row := by
  cases (idle_due_effect iR iM eR eM row now out).mp run with
  | quiet => keeps_row
  | rearm _ _ _ _ arm | answered _ _ _ _ arm => exact arm.waiter_eq
  | close _ _ _ _ _ _ _ _ close => exact close_row_of close rfl rfl rfl

theorem refresh_cold_mask_same_waiter {row out : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : waiter out = waiter row := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  rfl

theorem refresh_cold_mask_waiter {row out : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : Keeps out row := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  keeps_row

private theorem clear_limited_transmit_waiter {row out : conn.Conn B E}
    (run : conn.Conn.clear_limited_transmit iR iM eR eM row = ok out) : Keeps out row := by
  rw [conn.Conn.clear_limited_transmit_eq] at run
  obtain rfl := Library.ok_inj run
  keeps_row

theorem passive_back_to_listen_waiter {row out : conn.Conn B E}
    (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok out)
    (back : arrive.Conn.returns_to_listen iR iM eR eM row = ok true)
    (opening : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) : Keeps out row := by
  have noFin : row.incarnation.send.fin = .None := by
    rw [TcpLayerReturnsToListen.returns_to_listen_eq] at back
    exact ((TcpLayerReturnsToListen.returnsToListen_iff row).mp (Library.ok_inj back)).2
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM row out).mp run with
  | mk listen =>
    rw [listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> exact .of_unshut rfl nofun
      (fun over => (over.resolve_left fun closed => by simp [closed] at opening).2 noFin)
      (fun past => opening.elim past.2.2.1 past.2.2.2) fun _ => rfl

private theorem owe_keep_alive_waiter {row out : conn.Conn B E} {now : U64}
    (run : alive.Conn.owe_keep_alive iR iM eR eM row now = ok out) :
    Keeps out row := by
  cases (owe_keep_alive_effect iR iM eR eM row now out).mp run <;> keeps_row

private theorem backoff_waiting_first_waiter {row out : conn.Conn B E} {now : U64} {syn : Bool}
    (run : output.Conn.backoff_waiting_first iR iM eR eM row now syn = ok out) :
    Keeps out row := by
  cases (backoff_waiting_first_effect iR iM eR eM row now syn out).mp run with
  | idle_off => keeps_row
  | idle_quiet _ _ _ arm _ =>
    have kept := arm_idle_waiter arm
    exact kept
  | idle_keep_alive _ _ _ firstArm _ owe secondArm =>
    have armed := arm_idle_waiter firstArm
    exact (arm_idle_waiter secondArm).trans ((owe_keep_alive_waiter owe).trans armed)

private theorem retransmit_timeout_waiter {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok out) :
    Keeps out row := by
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now out).mp run with
  | listen clear _ _ state back listen =>
    have prior := clear_limited_transmit_waiter clear
    exact (passive_back_to_listen_waiter listen back (.inr state)).trans prior
  | close clear _ _ _ _ _ _ _ close =>
    have prior := clear_limited_transmit_waiter clear
    refine HolderKept.trans ?_ prior
    exact close_row_of close rfl rfl rfl
  | waitingFirst clear _ _ _ backoff =>
    have prior := clear_limited_transmit_waiter clear
    exact (backoff_waiting_first_waiter backoff).trans prior
  | retransmit clear _ _ _ _ _ _ refresh _ _ _ rearm =>
    have prior := clear_limited_transmit_waiter clear
    have mid := (refresh_cold_mask_waiter refresh).trans prior
    cases rearm with
    | keep _ => exact mid
    | arm _ arm => exact (arm_idle_waiter arm).trans mid

private theorem TickRetransRun.waiter_eq {row out : conn.Conn B E} {now : U64}
    (run : TickRetransRun iR iM eR eM row now out) : Keeps out row := by
  cases run with
  | not_due => keeps_row
  | timeout _ _ timeout => exact retransmit_timeout_waiter timeout
  | ecn_hold_none _ _ _ _ refresh | ecn_hold_deferred_wait _ _ _ _ _ refresh =>
    have kept := refresh_cold_mask_waiter refresh
    exact kept
  | ecn_hold_deferred_due _ _ _ _ _ _ refresh timeout =>
    have kept := refresh_cold_mask_waiter refresh
    exact (retransmit_timeout_waiter timeout).trans kept

private theorem probe_timeout_waiter {row out : conn.Conn B E} {now : U64} {ended : Bool}
    (probes : probing row = true)
    (run : output.Conn.probe_timeout iR iM eR eM row now = ok (ended, out)) : Keeps out row := by
  obtain ⟨counted, count, rfl⟩ := (probe_timeout_effect iR iM eR eM probes now ended out).mp run
  rcases count with _ | ⟨_, count⟩
  · keeps_row
  cases count with
  | listen _ _ state back listen =>
    have kept := passive_back_to_listen_waiter listen back (.inr state)
    exact kept
  | close _ _ _ _ _ _ _ close => exact close_row_of close rfl rfl rfl
  | goOn => keeps_row

theorem tick_waiter {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.tick iR iM eR eM row now = ok out) :
    Keeps out row := by
  cases tick_to_run iR iM eR eM run with
  | quiet => keeps_row
  | time_wait_close _ _ close => exact close_row_of close rfl rfl rfl
  | fin_wait_2_deleted _ _ _ delete =>
    rw [flush_and_close_eq] at delete
    exact close_row_of delete rfl rfl rfl
  | idle_closed _ _ _ idle => exact idle_due_waiter idle
  | timers _ _ _ idle retrans tail =>
    have prior := retrans.waiter_eq.trans (idle_due_waiter idle)
    cases tail with
    | not_due | persist_due => exact prior
    | probing _ _ probes tail =>
      cases tail with
      | early => exact prior
      | ended _ timeout | owed _ timeout =>
        have probed := probe_timeout_waiter probes timeout
        exact probed.trans prior

#print axioms tick_waiter

end TcpEffect
