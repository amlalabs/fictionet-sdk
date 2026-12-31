import TcpLayer.Effect.Output.ProbeTimeout
import TcpLayer.Effect.Output.TickWaiter

/-! # What the timers of a row leave as it was

`tick_leaves`: a row with nothing unread has nothing unread after its timers, also when they close it, and it keeps its two
sockets, its bound address and who opened it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {now : U64}

/-- With nothing unread before, nothing is unread after. -/
abbrev StaysEmpty (row out : conn.Conn B E) : Prop := row.recv_buffer.len = 0#usize → out.recv_buffer.len = 0#usize

/-- What the timers leave as it was: the sockets of the row with its bound address, who opened it, and the checksum base
and the longest segment that belong to the sockets. -/
abbrev Sockets : Type := conn.Ends × conn.Bound × conn.Opened × U64 × Usize

/-- What `TimersLeave` reads of a row: how much is unread, and its sockets. -/
def timerReads (row : conn.Conn B E) : Usize × Sockets :=
  (row.recv_buffer.len, row.incarnation.ends, row.bound, row.incarnation.opened, row.incarnation.tx_base_sum,
    row.incarnation.tx_max_len)

/-- Nothing comes to read, and the rest is as it was. -/
structure ReadsLeft (before after : Usize × Sockets) : Prop where
  empty : before.1 = 0#usize → after.1 = 0#usize
  rest : after.2 = before.2

/-- What a step of the timers leaves as it was. -/
abbrev TimersLeave (row out : conn.Conn B E) : Prop := ReadsLeft (timerReads row) (timerReads out)

private theorem ReadsLeft.trans {a b c} (first : ReadsLeft a b) (second : ReadsLeft b c) : ReadsLeft a c :=
  ⟨second.empty ∘ first.empty, second.rest.trans first.rest⟩

private theorem close_row_leaves (run : arrive.Conn.close_row iR iM eR eM row = ok out) : TimersLeave row out := by
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  exact ⟨id, rfl⟩

private theorem arm_idle_leaves (run : alive.Conn.arm_idle iR iM eR eM row = ok out) : TimersLeave row out := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  exact ⟨id, rfl⟩

private theorem refresh_leaves (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : TimersLeave row out := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  exact ⟨id, rfl⟩

private theorem clear_leaves (run : conn.Conn.clear_limited_transmit iR iM eR eM row = ok out) :
    TimersLeave row out := by
  rw [conn.Conn.clear_limited_transmit_eq] at run
  obtain rfl := Library.ok_inj run
  exact ⟨id, rfl⟩

private theorem queue_reset_leaves (run : user.Conn.queue_active_reset iR iM eR eM row = ok out) :
    TimersLeave row out := by
  rw [queue_active_reset_eq] at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact ⟨id, rfl⟩
  · obtain rfl := Library.ok_inj run
    exact ⟨id, rfl⟩

private theorem keep_alive_due_leaves {out : Bool × conn.Conn B E}
    (run : alive.Conn.keep_alive_due iR iM eR eM row now = ok out) : TimersLeave row out.2 := by
  cases (keep_alive_due_effect iR iM eR eM row now out).mp run with
  | abort _ _ queue delete =>
    obtain ⟨_, _, _, _, _, _, close⟩ := (delete_timed_out_effect iR iM eR eM _ _ _).mp delete
    have queued := queue_reset_leaves queue
    have closed := close_row_leaves close
    exact queued.trans closed
  | owed | owedAck | restart => exact ⟨id, rfl⟩

private theorem IdleDueRearm.leaves {out : Bool × conn.Conn B E} (run : IdleDueRearm iR iM eR eM row now out) :
    TimersLeave row out.2 := by
  cases run with
  | keepAlive _ keep arm =>
    have alive := keep_alive_due_leaves keep
    exact alive.trans (arm_idle_leaves arm)
  | keepAliveClosed _ keep => exact keep_alive_due_leaves keep
  | noKeepAlive _ arm => exact arm_idle_leaves arm

private theorem idle_due_leaves {out : Bool × conn.Conn B E}
    (run : alive.Conn.idle_due iR iM eR eM row now = ok out) : TimersLeave row out.2 := by
  cases (idle_due_effect iR iM eR eM row now out).mp run with
  | quiet => exact ⟨id, rfl⟩
  | rearm _ _ _ _ arm | answered _ _ _ _ arm => exact arm.leaves
  | close _ _ _ _ _ _ _ _ close =>
    have closed := close_row_leaves close
    exact closed

private theorem owe_keep_alive_leaves (run : alive.Conn.owe_keep_alive iR iM eR eM row now = ok out) :
    TimersLeave row out := by
  cases (owe_keep_alive_effect iR iM eR eM row now out).mp run <;> exact ⟨id, rfl⟩

private theorem backoff_leaves {syn : Bool} (run : output.Conn.backoff_waiting_first iR iM eR eM row now syn = ok out) :
    TimersLeave row out := by
  cases (backoff_waiting_first_effect iR iM eR eM row now syn out).mp run with
  | idle_off => exact ⟨id, rfl⟩
  | idle_quiet _ _ _ arm _ =>
    have armed := arm_idle_leaves arm
    exact armed
  | idle_keep_alive _ _ _ first _ owe second =>
    have armed := arm_idle_leaves first
    exact (ReadsLeft.trans armed (owe_keep_alive_leaves owe)).trans (arm_idle_leaves second)

private theorem back_to_listen_leaves (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok out) :
    TimersLeave row out := by
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM _ out).mp run with
  | mk again =>
    rw [listen_again_eq] at again
    obtain rfl := Library.ok_inj again
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> exact ⟨fun _ => rfl, rfl⟩

private theorem probe_timeout_leaves {ended : Bool} (probes : probing row = true)
    (run : output.Conn.probe_timeout iR iM eR eM row now = ok (ended, out)) : TimersLeave row out := by
  obtain ⟨counted, count, rfl⟩ := (probe_timeout_effect iR iM eR eM probes now ended out).mp run
  rcases count with _ | ⟨_, count⟩
  · exact ⟨id, rfl⟩
  cases count with
  | listen _ _ _ _ listen =>
    have back := back_to_listen_leaves listen
    exact back
  | close _ _ _ _ _ _ _ close =>
    have closed := close_row_leaves close
    exact closed
  | goOn => exact ⟨id, rfl⟩

private theorem retransmit_timeout_leaves (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok out) :
    TimersLeave row out := by
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now out).mp run with
  | listen clear _ _ _ _ listen =>
    have cleared := clear_leaves clear
    have back := back_to_listen_leaves listen
    exact cleared.trans back
  | close clear _ _ _ _ _ _ _ close =>
    have cleared := clear_leaves clear
    have closed := close_row_leaves close
    exact cleared.trans closed
  | waitingFirst clear _ _ _ backoff =>
    have cleared := clear_leaves clear
    have backed := backoff_leaves backoff
    exact cleared.trans backed
  | retransmit clear _ _ _ _ _ _ refresh _ _ _ rearm =>
    have cleared := clear_leaves clear
    have refreshed := refresh_leaves refresh
    have mid := ReadsLeft.trans cleared refreshed
    cases rearm with
    | keep _ => exact mid
    | arm _ arm =>
      have armed := arm_idle_leaves arm
      exact ⟨armed.empty ∘ mid.empty, armed.rest.trans mid.rest⟩

private theorem TickRetransRun.leaves (run : TickRetransRun iR iM eR eM row now out) : TimersLeave row out := by
  cases run with
  | not_due => exact ⟨id, rfl⟩
  | timeout _ _ timeout => exact retransmit_timeout_leaves timeout
  | ecn_hold_none _ _ _ _ refresh | ecn_hold_deferred_wait _ _ _ _ _ refresh =>
    have refreshed := refresh_leaves refresh
    exact refreshed
  | ecn_hold_deferred_due _ _ _ _ _ _ refresh timeout =>
    have refreshed := refresh_leaves refresh
    exact ReadsLeft.trans refreshed (retransmit_timeout_leaves timeout)

/-- **The timers bring nothing to read, and leave the sockets of the row, its bound address and who opened it.** -/
theorem tick_leaves (run : output.Conn.tick iR iM eR eM row now = ok out) : TimersLeave row out := by
  cases tick_to_run iR iM eR eM run with
  | quiet => exact ⟨id, rfl⟩
  | time_wait_close _ _ close =>
    have closed := close_row_leaves close
    exact closed
  | fin_wait_2_deleted _ _ _ delete =>
    rw [flush_and_close_eq] at delete
    have closed := close_row_leaves delete
    exact closed
  | idle_closed _ _ _ idle => exact idle_due_leaves idle
  | timers _ _ _ idle retrans tail =>
    have aged := idle_due_leaves idle
    have sent := aged.trans retrans.leaves
    cases tail with
    | not_due | persist_due => exact sent
    | probing _ _ probes tail =>
      cases tail with
      | early => exact sent
      | ended _ timeout | owed _ timeout =>
        have probed := probe_timeout_leaves probes timeout
        exact sent.trans probed

end TcpEffect
