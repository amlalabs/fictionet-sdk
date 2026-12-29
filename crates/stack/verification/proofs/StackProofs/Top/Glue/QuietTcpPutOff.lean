import StackProofs.Top.Glue.QuietTcpRows
import StackProofs.Top.Glue.PollEndWakeSweep
import StackProofs.Effect.Sockets.ReportsTaken
import TcpLayer.Top.Calls.QuietUnput

/-! # The TCP row put off after a poll was already waiting at its quiet point -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec.HostCalls (tcpNameId)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}
local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

private def KeepsQuietRow (p : PublicProfile) (nm : TcpName) (t : Nat)
    (start host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) : Prop :=
  TcpTop.SameRowEnds p.tcp.fictionet_layer_tcpmemoryMemoryInst nm start host ∧
    (¬ TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst start (tcpNameId nm) →
      TcpTop.QuietUnput p.tcp.fictionet_layer_tcpmemoryMemoryInst t nm host)

variable {nm : TcpName} {t : Nat}
  {start a b : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}

private theorem KeepsQuietRow.next {start a b : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (kept : KeepsQuietRow p nm t start a)
    (ends : TcpTop.SameRowEnds Mem nm a b)
    (quiet : TcpTop.QuietUnput Mem t nm a → TcpTop.QuietUnput Mem t nm b) :
    KeepsQuietRow p nm t start b :=
  ⟨kept.1.trans ends, quiet ∘ kept.2⟩

private theorem egress_keeps_quiet_row {start a b : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    {tick : U64} (early : Machines.callTime tick ≤ t)
    {ready : Bool} (calls : TcpEgressCalls Mem tick a false b ready) (kept : KeepsQuietRow p nm t start a) :
    KeepsQuietRow p nm t start b := by
  let laws := p.storage.tcpLayer
  have move {last : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {ready : Bool} (calls : TcpEgressCalls Mem tick a false last ready) :
      KeepsQuietRow p nm t start last ∧
        (ready = true → ¬ TcpTop.PutOff Mem start (tcpNameId nm) → TcpTop.NotPreparedFor Mem nm last) := by
    induction calls with
    | nil => exact ⟨kept, nofun⟩
    | prepared _ ran ih =>
      exact ⟨KeepsQuietRow.next ih.1 (.of_prepare laws ran) (fun quiet => (quiet.of_prepare laws early ran).1),
        fun _ unput => ((ih.1.2 unput).of_prepare laws early ran).2⟩
    | waiting _ ran ih =>
      exact ⟨KeepsQuietRow.next ih.1 (.of_waiting_for_v6 laws ran) (fun quiet => quiet.of_waiting_for_v6 laws ran),
        fun _ unput => (ih.2 rfl unput).of_waiting_for_v6 laws ran⟩
    | emitted _ ran ih =>
      exact ⟨⟨ih.1.1.trans (.of_emit laws ran),
        fun unput => (ih.1.2 unput).of_emit laws (ih.2 rfl unput) early ran⟩, nofun⟩
    | deferred _ ran ih =>
      exact ⟨⟨ih.1.1.trans (.of_deferred laws ran),
        fun unput => (ih.1.2 unput).of_deferred laws (ih.2 rfl unput) early ran⟩, nofun⟩
    | unsent _ ran ih =>
      exact ⟨⟨ih.1.1.trans (.of_unsent laws ran),
        fun unput => (ih.1.2 unput).of_unsent laws (ih.2 rfl unput) early ran⟩, nofun⟩
  exact (move calls).1

private theorem reports_keep_quiet_row {a b : p.TcpTable} {tick : U64} {more : Bool}
    (early : Machines.callTime tick ≤ t)
    (ran : sockets.tcp.TcpSockets.pull_reports p.tcp a tick = ok (more, b))
    (kept : KeepsQuietRow p nm t start a.host) : KeepsQuietRow p nm t start b.host := by
  have take := StackEffect.tcpSockets_pull_reports_taken ran
  exact (StackEffect.reports_taken_keep (fun kept ran => KeepsQuietRow.next kept (.of_pull p.storage.tcpLayer ran)
    (fun quiet => quiet.of_pull p.storage.tcpLayer early ran)) take kept).1

private theorem unblocked_keeps_quiet_row {before after : p.Sockets}
    (ran : sockets.upper.SocketSet.unblocked_cold p.tcp p.udp before = ok after)
    (kept : KeepsQuietRow p nm t start before.tcp.host) : KeepsQuietRow p nm t start after.tcp.host := by
  obtain ⟨_, _, clears, _, rfl⟩ := StackEffect.socket_unblocked_ran (tcp := p.tcp) (udp := p.udp) (s := before) ran
  exact KeepsQuietRow.next kept (.of_unblocked p.storage.tcpLayer clears)
    (fun quiet => quiet.of_unblocked p.storage.tcpLayer clears)

private theorem pull_keeps_quiet_row {before : p.State} {face : p.Iface} {set : p.Sockets} {returned : Bool}
    (early : Machines.callTime before.ifaceState.stack.last_now ≤ t)
    (ran : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (returned, face, set))
    (kept : KeepsQuietRow p nm t start before.sockets.tcp.host) : KeepsQuietRow p nm t start set.tcp.host := by
  refine TcpPhaseFrame.pull_phase_of (I := fun table => KeepsQuietRow p nm t start table.host)
    ran kept (fun {a b} told held => unblocked_keeps_quiet_row (before := a) (after := b) told held) ?_ ?_ ?_
  · intro _ _ _ ran kept
    obtain ⟨_, ran, shape⟩ := TcpPhaseFrame.failed_v6_host ran
    rw [shape]
    exact KeepsQuietRow.next kept
      (.of_failed_v6 p.storage.tcpLayer (now := before.ifaceState.stack.last_now) ran)
      (fun quiet => quiet.of_failed_v6 p.storage.tcpLayer (now := before.ifaceState.stack.last_now) ran)
  · intro _ _ ran kept
    exact TcpPhaseFrame.pull_transports_of ran kept (reports_keep_quiet_row early)
      (fun kept _ host _ => host ▸ kept)
  · intro _ _ _ ran kept
    obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.mp ran
    exact unblocked_keeps_quiet_row sync.unblocked
      ⟨TcpTop.SameRowEnds.at_mtu_right.mpr kept.1, fun unput => TcpTop.QuietUnput.at_mtu.mpr (kept.2 unput)⟩

/-- A connection still put off after the sending suffix was put off at its quiet point with the same row endpoints. -/
theorem LoopAfter.put_off_before {isIp : Bool} {now : time.Instant} {mid out : p.State} {m : PublicModel p}
    (run : LoopAfter p isIp now mid out) (here : PublicLoopState p isIp mid) (reached : PublicReached p mid m)
    (rest : TcpAtRest p mid.sockets.tcp mid.ifaceState.stack.last_now)
    (clock : mid.sockets.tcp.host.clock.val ≤ mid.ifaceState.stack.last_now.val)
    {swept : Bool} {after : p.Sockets}
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp out.sockets out.ifaceState.stack.last_now = ok (swept, after))
    (put : TcpTop.PutOff Mem after.tcp.host (tcpNameId nm)) :
    TcpTop.PutOff Mem mid.sockets.tcp.host (tcpNameId nm) ∧
      TcpTop.SameRowEnds Mem nm mid.sockets.tcp.host after.tcp.host := by
  obtain ⟨tableClock, t, beforeRest, rests⟩ := rest
  have early : Machines.callTime mid.ifaceState.stack.last_now ≤ t :=
    (Nat.min_le_left _ _).trans beforeRest
  let laws := p.storage.tcpLayer
  have carried : KeepsQuietRow p nm t mid.sockets.tcp.host mid.sockets.tcp.host := by
    refine ⟨.refl _, fun unput => (TcpTop.QuietUnput.at_mtu (mtu := m.base.mtu)).mp ?_⟩
    exact TcpTop.QuietUnput.of_rests reached.tcp.1
      ⟨rests.far, rests.owed, rests.putOff, rests.timeouts, rests.rows⟩ (clock.trans beforeRest) unput
  have phase := LoopCarries.of_tcp_host (p := p) (isIp := isIp) (now := now)
    (tick := mid.ifaceState.stack.last_now) (Q := KeepsQuietRow p nm t mid.sockets.tcp.host)
    (fun {s out _ _ _ _ _} _ same kept ran => by
      obtain ⟨_, calls⟩ := turn_tcp_egress_calls (before := s) (after := out) ran
      exact egress_keeps_quiet_row (same.symm ▸ early) calls kept)
    (fun _ same kept ran => pull_keeps_quiet_row (same.symm ▸ early) ran kept)
    (fun {a b} kept ran => unblocked_keeps_quiet_row (before := a) (after := b) ran kept)
    (fun kept ran => KeepsQuietRow.next kept (.of_held_text_waits laws ran) (fun quiet => quiet.of_held_text_waits laws early ran))
    (fun kept ran => KeepsQuietRow.next kept (.of_run_timers laws ran) (fun quiet => quiet.of_run_timers laws early ran))
  obtain ⟨_, _, carried⟩ := run.keeps (public_poll_step_laws p) phase here (tcpIdle := false) ⟨rfl, carried⟩
  have outClock := (run.tcp_polled.tcp reached.lower.maxTime).clock tableClock
  have carried : KeepsQuietRow p nm t mid.sockets.tcp.host after.tcp.host :=
    (end_egress_poll_keeps (I := KeepsQuietRow p nm t mid.sockets.tcp.host)
      (fun at_ kept ran => KeepsQuietRow.next kept (.of_pull laws ran)
        (fun quiet => quiet.of_pull laws ((at_.elim (·.trans run.tcp_polled.clock) (·.trans outClock)) ▸ early) ran))
      (fun kept ran => KeepsQuietRow.next kept (.of_settle laws ran) (fun quiet => quiet.of_settle laws ran))
      sweep carried).1
  exact ⟨Classical.byContradiction fun unput => (carried.2 unput).not_put_off put, carried.1⟩

end StackGlue.Poll
