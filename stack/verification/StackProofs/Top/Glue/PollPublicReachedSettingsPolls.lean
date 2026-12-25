import StackProofs.Top.Glue.PollPublicReachedSettingsEgress
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # A fact about the TCP entries through every public poll

`poll`, `poll_ingress_single` and `poll_egress` keep what `TcpPollFrame`
carries, at any time, on any interface and with any device. Up to the egress
loop, or the sweep where there is none, they keep what `TcpPhaseFrame` carries. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {I : sockets.tcp.TcpSockets TM TE B G C O → Prop}

namespace TcpPhaseFrame

private theorem deliver_branch (frame : TcpPhaseFrame tcp I) {isIp acquiring : Bool} {st st' : Stack R MB}
    {ss after : Socks} {octets}
    (run : deliverForBranch isIp acquiring tcp udp st ss octets = ok (st', after)) (start : I ss.tcp) :
    I after.tcp := by
  unfold deliverForBranch at run
  split at run
  · exact frame.deliver_frame run start
  · split at run
    · exact frame.deliver_frame_ip run start
    · exact frame.deliver_frame_eth run start

private theorem receive_frames (frame : TcpPhaseFrame tcp I) {isIp acquiring : Bool}
    {s next : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D} {before after : Socks} {received : Bool}
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp s tick d before =
      ok (received, next, d', after)) (start : I before.tcp) : I after.tcp := by
  have loop : ∀ {s0 : iface.InterfaceOf R MB} {d0 : D} {b0 : Socks} {rec0 : Bool} {res},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s0 d0 b0 rec0 res → I b0.tcp → I res.2.2.2.tcp := by
    intro s0 d0 b0 rec0 res run
    induction run with
    | stop _ => exact id
    | step _ delivered _ _ ih => exact fun h => ih (frame.deliver_branch delivered h)
  exact loop ((receive_frames_loop_iff isIp acquiring driver tcp udp tick s d before false _).mp run) start

theorem before_egress (frame : TcpPhaseFrame tcp I) {start : State} {timestamp : time.Instant}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) (held : I start.sockets.tcp) :
    I input.state.sockets.tcp := by
  obtain ⟨_, timed, _, synced, _, _, first, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp run
  have held := frame.same (b := (clockedSockets start.sockets timed.stack.last_now).tcp) held ⟨rfl, rfl, rfl⟩ rfl rfl
  have sync : I synced.tcp := by
    cases first with
    | matched _ => exact held
    | regular _ _ run => exact frame.sync_sockets_slow run held
    | bootstrap _ _ _ run =>
      split at run
      · exact frame.sync_sockets_slow run held
      · cases Library.ok_inj run; exact held
  cases rest with
  | regular firstPull rx pull =>
    exact frame.pull_phase pull (frame.receive_frames rx (frame.pull_phase firstPull sync))
  | bootstrap refresh firstPull prepare _ rx _ lastPull _ =>
    exact frame.pull_phase lastPull (frame.receive_frames rx (frame.prepare_sockets_bootstrap prepare
      (frame.pull_phase firstPull (by rw [refresh_ipv4_bootstrap_tcp refresh]; exact sync))))

/-- The part of `poll_egress` before the loop. -/
theorem egress_entry (frame : TcpPhaseFrame tcp I) {cfg final : iface.InterfaceOf R MB} {before synced ready : Socks}
    (entered : StandaloneEgressEntry tcp udp cfg before synced final ready) (held : I before.tcp) : I ready.tcp := by
  cases entered with
  | matched _ pull => exact frame.pull_phase pull held
  | regular _ _ sync pull => exact frame.pull_phase pull (frame.sync_sockets_slow sync held)
  | acquiring _ _ _ sync refresh pull prepare =>
    refine frame.prepare_sockets_bootstrap prepare (frame.pull_phase pull ?_)
    rw [refresh_ipv4_bootstrap_tcp refresh]
    split at sync
    · exact frame.sync_sockets_slow sync held
    · cases Library.ok_inj sync; exact held

/-- The part of `poll_ingress_single` before it asks the device. -/
theorem ingress_entry (frame : TcpPhaseFrame tcp I) {cfg final : iface.InterfaceOf R MB} {before ready : Socks}
    {acquiring active : Bool} (entered : IngressSingleEntry tcp udp cfg before acquiring active final ready)
    (held : I before.tcp) : I ready.tcp := by
  cases entered with
  | matched _ pull => exact frame.pull_phase pull held
  | regular _ _ sync pull => exact frame.pull_phase pull (frame.sync_sockets_slow sync held)
  | acquiring _ _ prepare pull again =>
    exact frame.prepare_sockets_bootstrap again
      (frame.pull_phase pull (frame.prepare_sockets_bootstrap prepare held))

/-- `poll_ingress_single` has no loop, so only its sweep is asked besides. -/
theorem poll_ingress_single (frame : TcpPhaseFrame tcp I)
    (sweep : ∀ {ss after : Socks} {swept : Bool},
      sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after) → I ss.tcp → I after.tcp)
    {start out : State} {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) (held : I start.sockets.tcp) : I out.sockets.tcp := by
  obtain ⟨_, timed, _, _, _, ready, _, _, _, entry, _, receive⟩ := ingress_single_run_iff.1 run
  have asked := frame.ingress_entry entry
    (frame.same (b := (clockedSockets start.sockets timed.stack.last_now).tcp) held ⟨rfl, rfl, rfl⟩ rfl rfl)
  cases receive with
  | empty _ _ finish _ =>
    unfold sockets.upper.SocketSet.finish_poll at finish
    exact frame.same (sweep finish (frame.same asked ⟨rfl, rfl, rfl⟩ rfl rfl)) ⟨rfl, rfl, rfl⟩ rfl rfl
  | frame _ _ _ deliver _ _ pull finish _ =>
    have pulled := frame.pull_phase pull (frame.deliver_frame deliver asked)
    unfold sockets.upper.SocketSet.finish_poll at finish
    exact sweep finish (frame.same pulled ⟨rfl, rfl, rfl⟩ rfl rfl)

theorem poll_maintenance (frame : TcpPhaseFrame tcp I) {s s' : iface.InterfaceOf R MB} {ss after : Socks}
    {timestamp : time.Instant} (run : iface.InterfaceOf.poll_maintenance tcp udp s timestamp ss = ok (s', after))
    (held : I ss.tcp) : I after.tcp := by
  obtain ⟨_, _, _, _, _, -, -, told, pull⟩ := poll_maintenance_ran run
  exact frame.pull_phase pull (frame.sync_sockets told (frame.same held ⟨rfl, rfl, rfl⟩ rfl rfl))

end TcpPhaseFrame

namespace TcpPollFrame

theorem poll (frame : TcpPollFrame tcp I) {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (held : I start.sockets.tcp) : I out.sockets.tcp := by
  obtain ⟨input, mid, changed, swept, prepared, egress, sweep, _, _, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 run
  exact frame.finish_egress_poll sweep
    (frame.same (frame.phase.before_egress prepared held) (egress_loop_tcp_entries egress))

theorem poll_egress (frame : TcpPollFrame tcp I) {start out : State} {timestamp : time.Instant}
    {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (held : I start.sockets.tcp) : I out.sockets.tcp := by
  obtain ⟨_, timed, _, _, _, entry, mid, _, _, _, _, entered, _, _, loop, sweep, _, _⟩ :=
    (standalone_egress_run_iff driver tcp udp).1 run
  have held := frame.same (b := (clockedSockets start.sockets timed.stack.last_now).tcp) held ⟨rfl, rfl, rfl⟩
  exact frame.finish_egress_poll sweep
    (frame.same (frame.phase.egress_entry entered held) (egress_loop_tcp_entries loop))

end TcpPollFrame

#print axioms TcpPollFrame.poll
#print axioms TcpPollFrame.poll_egress
#print axioms TcpPhaseFrame.poll_ingress_single
#print axioms TcpPhaseFrame.poll_maintenance

end StackGlue.Poll
