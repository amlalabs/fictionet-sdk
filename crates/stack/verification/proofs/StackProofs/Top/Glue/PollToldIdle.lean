import StackProofs.Effect.Sockets.FailedV6
import StackProofs.Acceptance.PublicNetStart
import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicReachedSettingsFrame
import StackProofs.Top.Glue.PollToldSockets
import TcpLayer.Top.Wake.IdleUntil

/-! # New sockets have nothing to do for TCP, and new addresses give them no work

`new_tcp_idle`: the constructors leave TCP idle. `tell_ip_addrs_tcp_idle`: the word of new addresses at time 0
keeps it so. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_tcp (Tcp)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {wake clock : U64}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

theorem new_tcp_idle {state : p.State} {m : PublicModel p} (start : PublicNetStart p state)
    (reached : PublicReached p state m) :
    TcpTop.IdleUntil Mem state.sockets.tcp.host fictionet_layer_tcp.seq.FAR ∧ state.sockets.tcp.host.clock = 0#u64 := by
  have same : state.sockets.tcp.host = start.tcpHost := (socket_set_new_fields start.socketsNew).tcpHostEq
  obtain ⟨_, _, _, zero, owed, mask, _, count, counted, rows⟩ :=
    tcp_new_initial_fields (tcp := p.tcp) p.storage.tcpLayer.rows start.tcpNew start.installed rfl
  refine ⟨?_, by rw [same]; exact zero⟩
  have idle := TcpTop.TcpRel.idle_until (wake := fictionet_layer_tcp.seq.FAR) reached.tcp.1 (by rw [same]; exact owed)
    (by rw [same]; exact mask) fun i row ⟨n, some_, inside, read⟩ => by
      rw [same] at some_ read
      obtain rfl := Library.ok_inj (counted.symm.trans some_)
      obtain ⟨owes, far⟩ := rows i row inside read
      exact ⟨owes, by rw [far]⟩
  exact idle.frame (rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩)

/-- Nothing to do before `wake`, at the time `clock`. -/
private abbrev Rests (p : PublicProfile) (wake clock : U64) (table : p.TcpTable) : Prop :=
  TcpTop.IdleUntil p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host wake ∧ table.host.clock = clock

private theorem unblocked_rests {a b : p.Sockets} (ran : sockets.upper.SocketSet.unblocked_cold p.tcp p.udp a = ok b)
    (rests : Rests p wake clock a.tcp) : Rests p wake clock b.tcp := by
  obtain ⟨_, _, clears, _, rfl⟩ := StackEffect.socket_unblocked_ran (tcp := p.tcp) (udp := p.udp) (s := a) ran
  cases Library.ok_inj ((tcp_unblocked_idle rests.1.mask).symm.trans clears)
  exact rests

private theorem sync_rests {face : p.Iface} {a b : p.Sockets}
    (ran : iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp face a = ok b) (rests : Rests p wake clock a.tcp) :
    Rests p wake clock b.tcp := by
  obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.mp ran
  exact unblocked_rests sync.unblocked
    ⟨rests.1.frame (rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩), rests.2⟩

theorem tell_ip_addrs_tcp_idle {before after : p.Iface} {set told : p.Sockets}
    (ran : iface.InterfaceOf.tell_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before set = ok (after, told))
    (zero : before.stack.last_now = 0#u64) (idle : TcpTop.IdleUntil Mem set.tcp.host wake) :
    TcpTop.IdleUntil Mem told.tcp.host wake ∧ told.tcp.host.clock = set.tcp.host.clock := by
  have laws := p.storage.tcpLayer
  obtain ⟨synced, _, syncs, pull⟩ := tell_ip_addrs_ran ran
  have rests : Rests p wake set.tcp.host.clock synced.tcp := by
    have clocked : Rests p wake set.tcp.host.clock (clockedSockets set before.stack.last_now before.clockMicros).tcp :=
      ⟨idle.frame (rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩), rfl⟩
    obtain ⟨needs, -, sync⟩ := public_sync_sockets_of_run syncs
    cases needs with
    | false => cases Library.ok_inj sync; exact clocked
    | true => exact sync_rests sync clocked
  refine TcpPhaseFrame.pull_phase_of (I := Rests p wake set.tcp.host.clock) pull rests
    (fun ran rests => unblocked_rests ran rests) ?_ ?_ (fun ran rests => sync_rests ran rests)
  · intro _ _ _ ran rests
    obtain ⟨_, _, failed, -, rfl⟩ := StackEffect.socket_failed_v6_iff.mp ran
    exact ⟨rests.1.failed_v6 laws failed, by
      have clock := congrArg Tcp.clock (TcpLayerTop.failed_v6_frame failed).1
      exact clock.trans rests.2⟩
  · intro _ _ ran rests
    refine TcpPhaseFrame.pull_transports_of ran rests (fun ran rests => ?_) fun rests _ host _ => by rw [Rests, host]; exact rests
    refine (StackEffect.reports_taken_keep (I := fun host => TcpTop.IdleUntil Mem host wake ∧ host.clock = set.tcp.host.clock)
      (fun rests ran => ⟨rests.1.pull laws ran, ?_⟩) (StackEffect.tcpSockets_pull_reports_taken ran) rests).1
    refine ((TcpTop.pull_gives_no_work laws ran).2.resolve_right ?_).trans rests.2
    rw [zero]
    exact Nat.not_lt_zero _

#print axioms new_tcp_idle
#print axioms tell_ip_addrs_tcp_idle

end StackGlue.Poll
