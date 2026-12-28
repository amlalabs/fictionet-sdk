import TcpLayer.Effect.Output.ProbeTimeout
import TcpLayer.Effect.Output.TickWaiter

/-! # The timers of a row bring no octet

`tick_empty`: a row with nothing unread has nothing unread after its timers, also when they close it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {now : U64}

/-- With nothing unread before, nothing is unread after. -/
abbrev StaysEmpty (row out : conn.Conn B E) : Prop := row.recv_buffer.len = 0#usize → out.recv_buffer.len = 0#usize

private theorem close_row_empty (run : arrive.Conn.close_row iR iM eR eM row = ok out) : StaysEmpty row out := by
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  exact id

private theorem arm_idle_empty (run : alive.Conn.arm_idle iR iM eR eM row = ok out) : StaysEmpty row out := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  exact id

private theorem refresh_empty (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : StaysEmpty row out := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  exact id

private theorem clear_empty (run : conn.Conn.clear_limited_transmit iR iM eR eM row = ok out) :
    StaysEmpty row out := by
  rw [conn.Conn.clear_limited_transmit_eq] at run
  obtain rfl := Library.ok_inj run
  exact id

private theorem queue_reset_empty (run : user.Conn.queue_active_reset iR iM eR eM row = ok out) :
    StaysEmpty row out := by
  rw [queue_active_reset_eq] at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact id
  · obtain rfl := Library.ok_inj run
    exact id

private theorem keep_alive_due_empty {out : Bool × conn.Conn B E}
    (run : alive.Conn.keep_alive_due iR iM eR eM row now = ok out) : StaysEmpty row out.2 := by
  cases (keep_alive_due_effect iR iM eR eM row now out).mp run with
  | abort _ _ queue delete =>
    obtain ⟨_, _, _, _, _, _, close⟩ := (delete_timed_out_effect iR iM eR eM _ _ _).mp delete
    have queued := queue_reset_empty queue
    have closed := close_row_empty close
    exact fun none_ => closed (queued none_)
  | owed | owedAck | restart => exact id

private theorem IdleDueRearm.empty {out : Bool × conn.Conn B E} (run : IdleDueRearm iR iM eR eM row now out) :
    StaysEmpty row out.2 := by
  cases run with
  | keepAlive _ keep arm =>
    have alive := keep_alive_due_empty keep
    exact fun none_ => arm_idle_empty arm (alive none_)
  | keepAliveClosed _ keep => exact keep_alive_due_empty keep
  | noKeepAlive _ arm => exact arm_idle_empty arm

private theorem idle_due_empty {out : Bool × conn.Conn B E}
    (run : alive.Conn.idle_due iR iM eR eM row now = ok out) : StaysEmpty row out.2 := by
  cases (idle_due_effect iR iM eR eM row now out).mp run with
  | quiet => exact id
  | rearm _ _ _ _ arm | answered _ _ _ _ arm => exact arm.empty
  | close _ _ _ _ _ _ _ _ close =>
    have closed := close_row_empty close
    exact closed

private theorem owe_keep_alive_empty (run : alive.Conn.owe_keep_alive iR iM eR eM row now = ok out) :
    StaysEmpty row out := by
  cases (owe_keep_alive_effect iR iM eR eM row now out).mp run <;> exact id

private theorem backoff_empty {syn : Bool} (run : output.Conn.backoff_waiting_first iR iM eR eM row now syn = ok out) :
    StaysEmpty row out := by
  cases (backoff_waiting_first_effect iR iM eR eM row now syn out).mp run with
  | idle_off => exact id
  | idle_quiet _ _ _ arm _ =>
    have armed := arm_idle_empty arm
    exact armed
  | idle_keep_alive _ _ _ first _ owe second =>
    have armed := arm_idle_empty first
    exact fun none_ => arm_idle_empty second (owe_keep_alive_empty owe (armed none_))

private theorem back_to_listen_empty {mid : conn.Conn B E}
    (run : arrive.Conn.passive_back_to_listen iR iM eR eM mid = ok out) : StaysEmpty row out := by
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM _ out).mp run with
  | mk again =>
    rw [listen_again_eq] at again
    obtain rfl := Library.ok_inj again
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> exact fun _ => rfl

private theorem probe_timeout_empty {ended : Bool} (probes : probing row = true)
    (run : output.Conn.probe_timeout iR iM eR eM row now = ok (ended, out)) : StaysEmpty row out := by
  obtain ⟨counted, count, rfl⟩ := (probe_timeout_effect iR iM eR eM probes now ended out).mp run
  rcases count with _ | ⟨_, count⟩
  · exact id
  cases count with
  | listen _ _ _ _ listen => exact back_to_listen_empty listen
  | close _ _ _ _ _ _ _ close =>
    have closed := close_row_empty close
    exact closed
  | goOn => exact id

private theorem retransmit_timeout_empty (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok out) :
    StaysEmpty row out := by
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now out).mp run with
  | listen _ _ _ _ _ listen => exact back_to_listen_empty listen
  | close clear _ _ _ _ _ _ _ close =>
    have cleared := clear_empty clear
    have closed := close_row_empty close
    exact fun none_ => closed (cleared none_)
  | waitingFirst clear _ _ _ backoff =>
    have cleared := clear_empty clear
    have backed := backoff_empty backoff
    exact fun none_ => backed (cleared none_)
  | retransmit clear _ _ _ _ _ _ refresh _ _ _ rearm =>
    have cleared := clear_empty clear
    have refreshed := refresh_empty refresh
    have mid := fun none_ => refreshed (cleared none_)
    cases rearm with
    | keep _ => exact mid
    | arm _ arm => exact fun none_ => arm_idle_empty arm (mid none_)

private theorem TickRetransRun.empty (run : TickRetransRun iR iM eR eM row now out) : StaysEmpty row out := by
  cases run with
  | not_due => exact id
  | timeout _ _ timeout => exact retransmit_timeout_empty timeout
  | ecn_hold_none _ _ _ _ refresh | ecn_hold_deferred_wait _ _ _ _ _ refresh =>
    have refreshed := refresh_empty refresh
    exact refreshed
  | ecn_hold_deferred_due _ _ _ _ _ _ refresh timeout =>
    have refreshed := refresh_empty refresh
    exact fun none_ => retransmit_timeout_empty timeout (refreshed none_)

/-- **The timers bring nothing to read.** -/
theorem tick_empty (run : output.Conn.tick iR iM eR eM row now = ok out) : StaysEmpty row out := by
  cases tick_to_run iR iM eR eM run with
  | quiet => exact id
  | time_wait_close _ _ close =>
    have closed := close_row_empty close
    exact closed
  | fin_wait_2_deleted _ _ _ delete =>
    rw [flush_and_close_eq] at delete
    have closed := close_row_empty delete
    exact closed
  | idle_closed _ _ _ idle => exact idle_due_empty idle
  | timers _ _ _ idle retrans tail =>
    have aged := idle_due_empty idle
    have sent := retrans.empty
    cases tail with
    | not_due | persist_due => exact fun none_ => sent (aged none_)
    | probing _ _ probes tail =>
      cases tail with
      | early => exact fun none_ => sent (aged none_)
      | ended _ timeout | owed _ timeout =>
        have probed := probe_timeout_empty probes timeout
        exact fun none_ => probed (sent (aged none_))

end TcpEffect
