import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Top.Glue.PollEndWakeSweep
import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Acceptance.PublicProfile
import StackProofs.Top.Glue.PollPublicReachedSettingsFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTransports
import StackProofs.Top.Glue.SocketUdpDrains
import TcpLayer.Top.Calls.PutOffOnly
import TcpLayer.Top.Calls.PutOffOnlyKept

/-! # What the socket set's calls do to the segments TCP has put off

A sync with the interface and a change below end with TCP told to go on. After that nothing is put off. What arrives, a
lesson, a lookup that failed, a pull and the sweep keep what was put off. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {t : Nat} {Q : Option fictionet_layer_tcp.Owed → fictionet_proto_tcp.segment.Network → U8 → Prop} {ss after : p.Sockets}

/-- `Q` holds of every segment TCP put off at `t`. -/
abbrev SegmentsPutOff (p : PublicProfile) (t : Nat) (Q : Option fictionet_layer_tcp.Owed → fictionet_proto_tcp.segment.Network → U8 → Prop) (ss : p.Sockets) :
    Prop := TcpTop.PutOffOnly p.tcp.fictionet_layer_tcpmemoryMemoryInst t Q ss.tcp.host

local notation "tcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

namespace SegmentsPutOff

variable (put : SegmentsPutOff p t Q ss)

include put

/-- The end of a change below: TCP is told to go on. -/
theorem unblocked {t' : Nat} {Q' : Option fictionet_layer_tcp.Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}
    (run : (socketUpper p.tcp p.udp).unblocked ss = ok after) : SegmentsPutOff p t' Q' after := by
  obtain ⟨_, _, told, -, rfl⟩ := StackEffect.socket_unblocked_ran run
  exact TcpTop.PutOffOnly.unblocked p.storage.tcpLayer put told

/-- The sockets take the interface's latest configuration. -/
theorem sync {t' : Nat} {Q' : Option fictionet_layer_tcp.Owed → fictionet_proto_tcp.segment.Network → U8 → Prop} {s : p.Iface}
    (run : iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp s ss = ok after) : SegmentsPutOff p t' Q' after := by
  obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.1 run
  refine unblocked (t := t) (Q := Q) ?_ sync.unblocked
  exact TcpTop.PutOffOnly.at_mtu.mpr put

theorem failed_v6 {now : U64} {hop : U128} (run : (socketUpper p.tcp p.udp).failed_v6 ss now hop = ok after) :
    SegmentsPutOff p t Q after := by
  obtain ⟨_, _, _, failed, -, -, -, same⟩ := socket_failed_v6_eq run
  rw [same]
  exact TcpTop.PutOffOnly.failed_v6 (now := now) p.storage.tcpLayer put failed

theorem learned {answer} (run : (socketUpper p.tcp p.udp).too_big_taken ss = ok (answer, after)) :
    SegmentsPutOff p t Q after := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken p.tcp p.udp ss = ok (answer, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
  obtain ⟨⟨lesson, _⟩, learned, run⟩ := Library.bind_ok_inv run
  have kept := TcpTop.PutOffOnly.learned put learned
  cases lesson with
  | some => cases (Library.ok_pair_inj run).2; exact kept
  | none =>
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2; exact kept

theorem arrive {now : U64} {record answer} (run : (socketUpper p.tcp p.udp).arrive ss now record = ok (answer, after)) :
    SegmentsPutOff p t Q after := by
  rcases socket_arrive_tcp run with same | ⟨⟨_, took⟩, -⟩
  · unfold SegmentsPutOff; rwa [same]
  · exact TcpTop.PutOffOnly.arrive p.storage.tcpLayer put took

omit put in
private theorem pulls {now : U64} {reports} {host last} (put : TcpTop.PutOffOnly tcpMem t Q host)
    (steps : TcpPullSteps tcpMem now host reports last) : TcpTop.PutOffOnly tcpMem t Q last := by
  induction steps with
  | nil => exact put
  | cons step _ ih => exact ih (TcpTop.PutOffOnly.pull p.storage.tcpLayer put step)

/-- The transports hand up their reports. -/
theorem pull {now : U64} (run : sockets.upper.SocketSet.pull_transports p.tcp p.udp ss now = ok after) :
    SegmentsPutOff p t Q after := by
  obtain ⟨_, _, -, -, steps, -⟩ := socket_pull_transports_calls run
  exact pulls put steps

/-- TCP hands up its reports at the end of a poll that sends. -/
theorem reported {now : U64} (run : sockets.upper.SocketSet.pull_tcp p.tcp p.udp ss now = ok after) :
    SegmentsPutOff p t Q after := by
  obtain ⟨_, _, reports, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp run
  obtain ⟨_, _, -, -, steps⟩ := tcp_pull_report_reads p.tcp reports
  exact pulls put steps

/-- After that nothing is put off at a time before the pull. -/
theorem pulled {now : U64} (run : sockets.upper.SocketSet.pull_transports p.tcp p.udp ss now = ok after) {t' : Nat}
    {Q' : Option fictionet_layer_tcp.Owed → fictionet_proto_tcp.segment.Network → U8 → Prop} (before : t' < Machines.callTime now) :
    SegmentsPutOff p t' Q' after := by
  obtain ⟨reads, _, -, -, steps, -⟩ := socket_pull_transports_calls run
  generalize pulled : reads.map (fun r => layer.Pulled.Up r.1) ++ [.Nothing] = reports at steps
  unfold SegmentsPutOff
  generalize after.tcp.host = last at steps ⊢
  cases steps with
  | nil => exact absurd pulled (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | cons step steps => exact pulls (TcpTop.PutOffOnly.pulled p.storage.tcpLayer put step before) steps

/-- The sweep at the end of a poll. -/
theorem finish {swept : Bool} (run : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp ss = ok (swept, after)) :
    SegmentsPutOff p t Q after :=
  (finish_egress_poll_keeps p.storage.tcpMemory (fun put run => TcpTop.PutOffOnly.pull p.storage.tcpLayer put run)
    (fun put _ run => TcpTop.PutOffOnly.settle p.storage.tcpLayer put run) run put).1

end SegmentsPutOff

#print axioms SegmentsPutOff.sync
#print axioms SegmentsPutOff.pull
#print axioms SegmentsPutOff.finish

end StackGlue.Poll
