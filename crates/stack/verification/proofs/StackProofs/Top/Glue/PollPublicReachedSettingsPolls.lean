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
open _root_.Ip.Calls (IpMemory)
open Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {I : sockets.tcp.TcpSockets TM TE B G C O → Prop}

namespace TcpPhaseFrame

private theorem deliver_branch (frame : TcpPhaseFrame tcp I) {isIp acquiring : Bool} {st st' : stackOn! lm im}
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
    {s next : ifaceOn! lm im} {tick : fictionet_core.Time} {d d' : D} {before after : Socks} {received : Bool}
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring lm.mem im.mem driver tcp udp s tick d before =
      ok (received, next, d', after)) (start : I before.tcp) : I after.tcp := by
  have loop : ∀ {s0 : ifaceOn! lm im} {d0 : D} {b0 : Socks} {rec0 : Bool} {res},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s0 d0 b0 rec0 res → I b0.tcp → I res.2.2.2.tcp := by
    intro s0 d0 b0 rec0 res run
    induction run with
    | stop _ => exact id
    | step _ delivered _ _ ih => exact fun h => ih (frame.deliver_branch delivered h)
  exact loop ((receive_frames_loop_iff isIp acquiring driver tcp udp tick s d before false _).mp run) start

theorem before_egress (frame : TcpPhaseFrame tcp I) {start : State} {timestamp : fictionet_core.Time}
    {input : PollEgressInput lm im D TM UM TE UE B G C O U P Rows Addr}
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) (held : I start.sockets.tcp) :
    I input.state.sockets.tcp := by
  obtain ⟨_, timed, _, synced, _, _, first, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp run
  have held := frame.clocked timed.stack.last_now timed.clockMicros held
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
theorem egress_entry (frame : TcpPhaseFrame tcp I) {cfg final : ifaceOn! lm im} {before synced ready : Socks}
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
theorem ingress_entry (frame : TcpPhaseFrame tcp I) {cfg final : ifaceOn! lm im} {before ready : Socks}
    {acquiring active : Bool} (entered : IngressSingleEntry tcp udp cfg before acquiring active final ready)
    (held : I before.tcp) : I ready.tcp := by
  cases entered with
  | matched _ pull => exact frame.pull_phase pull held
  | regular _ _ sync pull => exact frame.pull_phase pull (frame.sync_sockets_slow sync held)
  | acquiring _ _ prepare pull again =>
    exact frame.prepare_sockets_bootstrap again
      (frame.pull_phase pull (frame.prepare_sockets_bootstrap prepare held))

/-- `poll_ingress_single` has no loop, so only its end is asked besides. -/
theorem poll_ingress_single (frame : TcpPhaseFrame tcp I)
    (ends : ∀ {ss after : Socks} {now : U64} {swept : Bool},
      sockets.upper.SocketSet.finish_poll tcp udp ss now = ok (swept, after) → I ss.tcp → I after.tcp)
    {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) (held : I start.sockets.tcp) : I out.sockets.tcp := by
  obtain ⟨_, timed, _, _, _, ready, _, _, _, entry, _, receive⟩ := ingress_single_run_iff.1 run
  have asked := frame.ingress_entry entry
    (frame.clocked timed.stack.last_now timed.clockMicros held)
  cases receive with
  | empty _ _ finish _ => have ended := ends finish asked; exact ended
  | frame _ _ _ deliver _ _ pull finish _ => exact ends finish (frame.pull_phase pull (frame.deliver_frame deliver asked))

theorem tell_ip_addrs (frame : TcpPhaseFrame tcp I) {s s' : ifaceOn! lm im} {ss after : Socks}
    (run : iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp s ss = ok (s', after))
    (held : I ss.tcp) : I after.tcp := by
  obtain ⟨_, _, told, pull⟩ := tell_ip_addrs_ran run
  exact frame.pull_phase pull (frame.sync_sockets told (frame.clocked _ _ held))

end TcpPhaseFrame

namespace TcpPollFrame

theorem poll (frame : TcpPollFrame tcp I) {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (held : I start.sockets.tcp) : I out.sockets.tcp := by
  obtain ⟨input, mid, changed, swept, prepared, egress, sweep, _, _, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 run
  exact frame.end_egress_poll sweep
    (frame.egress_loop egress (frame.phase.before_egress prepared held))

theorem poll_egress (frame : TcpPollFrame tcp I) {start out : State} {timestamp : fictionet_core.Time}
    {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (held : I start.sockets.tcp) : I out.sockets.tcp := by
  obtain ⟨_, timed, _, _, _, entry, mid, _, _, _, _, entered, _, _, loop, sweep, _, _⟩ :=
    (standalone_egress_run_iff driver tcp udp).1 run
  have held := frame.same (b := (clockedSockets start.sockets timed.stack.last_now timed.clockMicros).tcp) held
      rfl
  exact frame.end_egress_poll sweep
    (frame.egress_loop loop (frame.phase.egress_entry entered held))

end TcpPollFrame

#print axioms TcpPollFrame.poll
#print axioms TcpPollFrame.poll_egress
#print axioms TcpPhaseFrame.poll_ingress_single
#print axioms TcpPhaseFrame.tell_ip_addrs

end StackGlue.Poll
