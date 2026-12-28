import TcpLayer.Effect.Output.TickWaiter

/-! # The timers of a row leave its path limit alone

`PathRoom.of_tick`: a row whose path limit holds the Timestamps option and an octet of text has it after its timers.
Only an ICMP report lowers the limit. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {now : U64}

/-- The path limit holds the Timestamps option and more. -/
abbrev PathRoom (row : conn.Conn B E) : Prop := 12 < row.incarnation.send_cold.path_mss.val

private theorem PathRoom.of_close
    (run : arrive.Conn.close_row iR iM eR eM row = ok out) (room : PathRoom row) :
    PathRoom out := by
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  exact room

private theorem PathRoom.of_queue
    (run : user.Conn.queue_active_reset iR iM eR eM row = ok out) (room : PathRoom row) :
    PathRoom out := by
  rw [queue_active_reset_eq] at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact room
  · obtain rfl := Library.ok_inj run
    exact room

private theorem PathRoom.of_arm
    (run : alive.Conn.arm_idle iR iM eR eM row = ok out) (room : PathRoom row) :
    PathRoom out := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  exact room

private theorem PathRoom.of_keep_alive {out : Bool × conn.Conn B E}
    (run : alive.Conn.keep_alive_due iR iM eR eM row now = ok out) (room : PathRoom row) :
    PathRoom out.2 := by
  cases (keep_alive_due_effect iR iM eR eM row now out).mp run with
  | abort _ _ queue delete =>
    obtain ⟨_, _, _, _, _, _, close⟩ := (delete_timed_out_effect iR iM eR eM _ _ _).mp delete
    have room := PathRoom.of_queue queue room
    exact .of_close close room
  | owed | owedAck | restart => exact room

private theorem PathRoom.of_idle {out : Bool × conn.Conn B E}
    (run : alive.Conn.idle_due iR iM eR eM row now = ok out) (room : PathRoom row) :
    PathRoom out.2 := by
  cases (idle_due_effect iR iM eR eM row now out).mp run with
  | quiet => exact room
  | rearm _ _ _ _ arm | answered _ _ _ _ arm =>
    cases arm with
    | keepAlive _ keep arm => exact .of_arm arm (.of_keep_alive keep room)
    | keepAliveClosed _ keep => exact .of_keep_alive keep room
    | noKeepAlive _ arm => exact .of_arm arm room
  | close _ _ _ _ _ _ _ _ close => exact .of_close close room

private theorem PathRoom.of_refresh
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) (room : PathRoom row) :
    PathRoom out := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  exact room

private theorem PathRoom.of_clear
    (run : conn.Conn.clear_limited_transmit iR iM eR eM row = ok out) (room : PathRoom row) :
    PathRoom out := by
  rw [conn.Conn.clear_limited_transmit_eq] at run
  obtain rfl := Library.ok_inj run
  exact room

private theorem PathRoom.of_owe
    (run : alive.Conn.owe_keep_alive iR iM eR eM row now = ok out) (room : PathRoom row) :
    PathRoom out := by
  cases (owe_keep_alive_effect iR iM eR eM row now out).mp run <;> exact room

private theorem PathRoom.of_listen
    (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok out) (room : PathRoom row) :
    PathRoom out := by
  obtain ⟨again⟩ := (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM _ _).mp run
  rw [listen_again_eq] at again
  obtain rfl := Library.ok_inj again
  unfold TcpLayerPassiveBackToListen.abandon
  split <;> exact room

private theorem PathRoom.of_timeout
    (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok out) (room : PathRoom row) :
    PathRoom out := by
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now out).mp run with
  | listen clear _ _ _ _ listen =>
    have room := PathRoom.of_clear clear room
    exact .of_listen listen room
  | close clear _ _ _ _ _ _ _ close =>
    have room := PathRoom.of_clear clear room
    exact .of_close close room
  | waitingFirst clear _ _ _ backoff =>
    have room := PathRoom.of_clear clear room
    cases (backoff_waiting_first_effect iR iM eR eM _ now _ out).mp backoff with
    | idle_off => exact room
    | idle_quiet _ _ _ arm => exact .of_arm arm room
    | idle_keep_alive _ _ _ first _ owe second => exact .of_arm second (.of_owe owe (.of_arm first room))
  | retransmit clear _ _ _ _ _ _ refresh _ _ _ rearm =>
    have room := PathRoom.of_clear clear room
    have room := PathRoom.of_refresh refresh room
    cases rearm with
    | keep => exact room
    | arm _ arm => exact .of_arm arm room

private theorem PathRoom.of_retrans (run : TickRetransRun iR iM eR eM row now out) (room : PathRoom row) :
    PathRoom out := by
  cases run with
  | not_due => exact room
  | timeout _ _ timeout => exact .of_timeout timeout room
  | ecn_hold_none _ _ _ _ refresh | ecn_hold_deferred_wait _ _ _ _ _ refresh => exact .of_refresh refresh room
  | ecn_hold_deferred_due _ _ _ _ _ _ refresh timeout =>
    have room := PathRoom.of_refresh refresh room
    exact .of_timeout timeout room

private theorem PathRoom.of_probe (run : ProbingTail iR iM eR eM row now out)
    (probes : probing row = true) (room : PathRoom row) : PathRoom out := by
  cases run with
  | early => exact room
  | ended _ timeout =>
    obtain ⟨-, -, ended⟩ | ⟨goesOn, -⟩ := probe_timeout_cases probes timeout
    · cases ended with
      | listen _ _ _ _ listen => exact .of_listen listen room
      | close _ _ _ _ _ _ _ close => exact .of_close close room
    · cases goesOn
  | owed _ timeout =>
    obtain ⟨ended, -⟩ | ⟨-, -, rfl⟩ := probe_timeout_cases probes timeout
    · cases ended
    · exact room

theorem PathRoom.of_tick
    (run : output.Conn.tick iR iM eR eM row now = ok out) (room : PathRoom row) :
    PathRoom out := by
  cases tick_to_run iR iM eR eM run with
  | quiet => exact room
  | time_wait_close _ _ close => exact .of_close close room
  | fin_wait_2_deleted _ _ _ delete =>
    rw [flush_and_close_eq] at delete
    exact .of_close delete room
  | idle_closed _ _ _ idle => exact .of_idle idle room
  | timers _ _ _ idle retrans tail =>
    have room := PathRoom.of_retrans retrans (.of_idle idle room)
    cases tail with
    | not_due | persist_due => exact room
    | probing _ _ probes tail => exact .of_probe tail probes room

end TcpEffect
