import StackProofs.Effect.Sockets.FailedV6
import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.PollEndWakeSweep
import StackProofs.Top.Glue.PollKept
import StackProofs.Top.Glue.PollPublicReachedSettingsFrame
import TcpLayer.Top.Calls.EmptyOwedKept
import TcpLayer.Top.Calls.OwedAtError

/-! # What the stack does around TCP's turns leaves what TCP owes

`TcpTop.OwedFromPutOff` through what TCP hears from IP, the pull, the end of a phase and the end of a poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {t : Nat} {P : fictionet_proto_tcp.segment.Network → U8 → Prop}
  {start : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {before after : p.Sockets}

/-- What `host` owes since `start`. -/
local notation "Owed" => TcpTop.OwedFromPutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst t P start

theorem HearsErrors.keeps_owed {now : U64} (hears : HearsErrors (socketUpper p.tcp p.udp) now before after)
    (by_ : Machines.callTime now ≤ t) : Owed before.tcp.host → Owed after.tcp.host :=
  hears.keeps (fun kept quiet run => kept.of_error p.storage.tcpLayer by_ quiet run) (fun kept run => kept.of_learned run)

theorem unblocked_keeps_owed (told : (socketUpper p.tcp p.udp).unblocked before = ok after) (kept : Owed before.tcp.host) :
    Owed after.tcp.host := by
  obtain ⟨_, _, clears, _, rfl⟩ := StackEffect.socket_unblocked_ran told
  exact kept.of_unblocked p.storage.tcpLayer clears

private theorem slow_sync_keeps_owed {s : p.Iface}
    (ran : iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp s before = ok after) (kept : Owed before.tcp.host) :
    Owed after.tcp.host := by
  obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.mp ran
  exact unblocked_keeps_owed sync.unblocked (TcpTop.OwedFromPutOff.at_mtu.mpr kept)

/-- The sockets get the stack's configuration, and permits to send from 0.0.0.0. -/
theorem prepare_keeps_owed : PrepareKept p (fun _ set => Owed set.tcp.host) (fun _ set => Owed set.tcp.host) where
  current kept _ := kept
  sync kept ran := slow_sync_keeps_owed ran kept
  refresh kept ran := by rw [TcpPhaseFrame.refresh_ipv4_bootstrap_tcp ran]; exact kept

/-- The sockets hear what the transports owe them. -/
theorem pull_transports_keeps_owed {now : U64} (by_ : Machines.callTime now ≤ t)
    (ran : sockets.upper.SocketSet.pull_transports p.tcp p.udp before now = ok after) (kept : Owed before.tcp.host) :
    Owed after.tcp.host := by
  let Holds (table : p.TcpTable) := Owed table.host
  refine TcpPhaseFrame.pull_transports_of (I := Holds) ran kept (fun pulled kept => ?_) fun kept _ host _ => ?_
  · exact (StackEffect.reports_taken_keep (fun kept ran => kept.of_pull p.storage.tcpLayer by_ ran)
      (StackEffect.tcpSockets_pull_reports_taken pulled) kept).1
  · dsimp only [Holds] at kept ⊢
    rwa [host]

/-- What IP owes the host itself is settled. -/
theorem inside_keeps_owed {s out : p.State} {isIp : Bool} (here : PublicLoopState p isIp s)
    (settles : PhaseSettles p.tcp p.udp s out) (by_ : Machines.callTime s.ifaceState.stack.last_now ≤ t)
    (kept : Owed s.sockets.tcp.host) : Owed out.sockets.tcp.host := by
  obtain ⟨⟨_, at_, synced, _⟩, -⟩ := here
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hears, _⟩ := (public_poll_step_laws p).inside settles _ at_ synced
  exact hears.keeps_owed by_ kept

/-- A step of UDP. -/
theorem udp_step_keeps_owed {s out : p.State} {isIp : Bool} {now : fictionet_core.Time} {went : iface.Went} {finds : Prop}
    (here : PublicTurnState p isIp s finds) (goes : went = .Sent → finds)
    (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, out.toTuple))
    (by_ : Machines.callTime s.ifaceState.stack.last_now ≤ t) (kept : Owed s.sockets.tcp.host) : Owed out.sockets.tcp.host := by
  obtain ⟨⟨_, at_, turn⟩, -⟩ := here
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, native⟩ :=
    (public_poll_step_laws p).udpStep (turn.medium.trans (congrArg _ at_.lower.medium.symm)) ran _ at_ turn.synced
      turn.ready goes
  obtain ⟨_, same, hears⟩ := native.hears rfl
  exact hears.keeps_owed by_ (by rw [same]; exact kept)

/-- The pull at the start of a phase. -/
theorem pull_phase_keeps_owed {s face : p.Iface} {quiet : Bool} (by_ : Machines.callTime s.stack.last_now ≤ t)
    (ran : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s before = ok (quiet, face, after))
    (kept : Owed before.tcp.host) : Owed after.tcp.host := by
  have laws := p.storage.tcpLayer
  let Holds (table : p.TcpTable) := Owed table.host
  refine TcpPhaseFrame.pull_phase_of (I := Holds) ran kept unblocked_keeps_owed (fun failed kept => ?_) (fun ran kept => ?_)
    slow_sync_keeps_owed
  · obtain ⟨_, _, ran, -, rfl⟩ := StackEffect.socket_failed_v6_iff.mp failed
    exact kept.of_failed_v6 laws (now := s.stack.last_now) ran
  · exact pull_transports_keeps_owed by_ ran kept

/-- The end of a poll. -/
theorem end_poll_keeps_owed {now : U64} {swept : Bool} (by_ : Machines.callTime now ≤ t)
    (table : Machines.callTime before.tcp.now ≤ t)
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp before now = ok (swept, after)) (kept : Owed before.tcp.host) :
    Owed after.tcp.host :=
  (end_egress_poll_keeps (I := TcpTop.OwedFromPutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst t P start) p.storage.tcpMemory
    (fun at_ kept ran => kept.of_pull p.storage.tcpLayer (at_.elim (· ▸ by_) (· ▸ table)) ran)
    (fun kept _ ran => kept.of_settle p.storage.tcpLayer ran) sweep kept).1

#print axioms pull_phase_keeps_owed
#print axioms end_poll_keeps_owed

end StackGlue.Poll
