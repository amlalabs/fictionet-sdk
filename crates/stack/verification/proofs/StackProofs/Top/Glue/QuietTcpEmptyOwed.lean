import StackProofs.Top.Glue.QuietTcpRows
import StackProofs.Top.Glue.PollEndWakeSweep
import StackProofs.Effect.Sockets.ReportsTaken
import TcpLayer.Top.Calls.EmptyOwedKept

/-! # The origin of resets owed after the quiet point -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}
local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

variable {P : fictionet_proto_tcp.segment.Network → U8 → Prop} {t : Nat}

private theorem egress_keeps_owed_origin {a b : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    {tick : U64} {ready : Bool} (calls : TcpEgressCalls Mem tick a false b ready)
    (early : Machines.callTime tick ≤ t) (began : TcpTop.OwedFromPutOff Mem t P a) :
    TcpTop.OwedFromPutOff Mem t P b := by
  let laws := p.storage.tcpLayer
  have carried : TcpTop.OwedFromPutOff Mem t P b ∧ (ready = true → TcpTop.NotPreparedFrom Mem P b) := by
    induction calls with
    | nil => exact ⟨began, nofun⟩
    | prepared _ ran kept =>
      have prepared := kept.1.of_prepare laws early ran
      exact ⟨prepared.1, fun _ => prepared.2⟩
    | waiting _ ran kept =>
      exact ⟨kept.1.of_waiting_for_v6 laws ran, fun _ => (kept.2 rfl).of_waiting_for_v6 laws ran⟩
    | emitted _ ran kept => exact ⟨kept.1.of_emit laws (kept.2 rfl) early ran, nofun⟩
    | deferred _ ran kept => exact ⟨kept.1.of_deferred laws (kept.2 rfl) early ran, nofun⟩
    | unsent _ ran kept => exact ⟨kept.1.of_unsent laws (kept.2 rfl) early ran, nofun⟩
  exact carried.1

private theorem unblocked_keeps_owed_origin {before after : p.Sockets}
    (ran : sockets.upper.SocketSet.unblocked_cold p.tcp p.udp before = ok after)
    (kept : TcpTop.OwedFromPutOff Mem t P before.tcp.host) : TcpTop.OwedFromPutOff Mem t P after.tcp.host := by
  obtain ⟨_, _, clears, _, rfl⟩ := StackEffect.socket_unblocked_ran (tcp := p.tcp) (udp := p.udp) (s := before) ran
  exact kept.of_unblocked p.storage.tcpLayer clears

private theorem pull_keeps_owed_origin {before : p.State} {face : p.Iface} {set : p.Sockets} {returned : Bool}
    (early : Machines.callTime before.ifaceState.stack.last_now ≤ t)
    (ran : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (returned, face, set))
    (kept : TcpTop.OwedFromPutOff Mem t P before.sockets.tcp.host) : TcpTop.OwedFromPutOff Mem t P set.tcp.host := by
  let laws := p.storage.tcpLayer
  let holds (table : p.TcpTable) := TcpTop.OwedFromPutOff Mem t P table.host
  refine TcpPhaseFrame.pull_phase_of (I := holds) ran kept
    (fun {a b} told held => unblocked_keeps_owed_origin (before := a) (after := b) told held) ?_ ?_ ?_
  · intro _ _ _ ran held
    obtain ⟨_, ran, shape⟩ := TcpPhaseFrame.failed_v6_host ran
    rw [shape]
    exact held.of_failed_v6 laws (now := before.ifaceState.stack.last_now) ran
  · intro _ _ ran held
    refine TcpPhaseFrame.pull_transports_of (I := holds) ran held ?_ ?_
    · intro _ _ _ pulled held
      exact (StackEffect.reports_taken_keep (fun held ran => held.of_pull laws early ran)
        (StackEffect.tcpSockets_pull_reports_taken pulled) held).1
    · intro _ _ held _ host _
      dsimp only [holds] at held ⊢
      rwa [host]
  · intro _ _ _ ran held
    obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.mp ran
    exact unblocked_keeps_owed_origin sync.unblocked (TcpTop.OwedFromPutOff.at_mtu.mpr held)

/-- The resumed loop and sweep preserve which paths may owe a TCP reset. -/
theorem LoopAfter.keeps_owed_origin {isIp : Bool} {now : time.Instant} {mid out : p.State} {m : PublicModel p}
    (run : LoopAfter p isIp now mid out) (here : PublicLoopState p isIp mid) (reached : PublicReached p mid m)
    (tableClock : mid.sockets.tcp.now = mid.ifaceState.stack.last_now)
    (early : Machines.callTime mid.ifaceState.stack.last_now ≤ t)
    (began : TcpTop.OwedFromPutOff Mem t P mid.sockets.tcp.host)
    {swept : Bool} {after : p.Sockets}
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp out.sockets out.ifaceState.stack.last_now = ok (swept, after)) :
    TcpTop.OwedFromPutOff Mem t P after.tcp.host := by
  let laws := p.storage.tcpLayer
  have carries := LoopCarries.of_tcp_host (p := p) (isIp := isIp) (now := now)
    (tick := mid.ifaceState.stack.last_now) (Q := TcpTop.OwedFromPutOff Mem t P)
    (fun {s out _ _ _ _ _} _ same kept ran => by
      obtain ⟨_, calls⟩ := turn_tcp_egress_calls (before := s) (after := out) ran
      exact egress_keeps_owed_origin calls (same.symm ▸ early) kept)
    (fun _ same kept ran => pull_keeps_owed_origin (same.symm ▸ early) ran kept)
    (fun {a b} kept ran => unblocked_keeps_owed_origin (before := a) (after := b) ran kept)
    (fun kept ran => kept.of_held_text_waits laws early ran)
    (fun kept ran => kept.of_run_timers laws early ran)
  obtain ⟨_, _, kept⟩ := run.keeps (public_poll_step_laws p) carries here (tcpIdle := false) ⟨rfl, began⟩
  have outClock := (run.tcp_polled.tcp reached.lower.maxTime).clock tableClock
  exact (end_egress_poll_keeps (I := TcpTop.OwedFromPutOff Mem t P)
    (fun at_ kept ran => kept.of_pull laws ((at_.elim (·.trans run.tcp_polled.clock) (·.trans outClock)) ▸ early) ran)
    (fun kept ran => kept.of_settle laws ran) sweep kept).1

end StackGlue.Poll
