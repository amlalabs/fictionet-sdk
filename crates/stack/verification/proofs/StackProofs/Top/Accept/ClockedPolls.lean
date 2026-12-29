import StackProofs.Top.Accept.ClockedAdvance
import StackProofs.Top.Accept.DeviceClock
import StackProofs.Top.Glue.PollNetTraceIpBeforeRan
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicIngressSingleRun

/-! # The clock after each of the three polls (for the clause `Clocked` of the whole-stack statement)

Each poll writes the interface's clock once, in `advance_time`, and nothing after that in the
same run writes it again (`poll_clock`, `poll_egress_clock`, `poll_one_clock` of `DeviceClock`). So the clock is then the
later of the clock before and the time asked. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAcceptJoin

open StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- **`poll`.** -/
theorem poll_now {p : PublicProfile} {start out : p.State} {timestamp : time.Instant} {answer : iface.PollResult}
    (ready : LowerStackReady start.ifaceState.stack)
    (most : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (run : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    out.ifaceState.now.micros.val = max start.ifaceState.now.micros.val timestamp.micros.val := by
  obtain ⟨input, mid, _, _, before, loop, _, _, last, _⟩ :=
    (public_poll_run_iff p.driver p.tcp p.udp start out timestamp answer).mp run
  obtain ⟨eff, timed, cfg, acquiring, first, _, advance, owed, -, receive, -⟩ := poll_before_egress_steps before
  have asked : input.now = eff := by cases receive <;> rfl
  obtain ⟨-, -, timedNow⟩ := advance_time_keeps_ready advance ready
  rw [StackAccept.poll_clock ready run before, asked, ← timedNow]
  exact advance_time_now most timeRead advance

/-- **`poll_egress`.** -/
theorem poll_egress_now {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {start out : State} {timestamp : time.Instant}
    {answer : iface.PollResult}
    (ready : LowerStackReady start.ifaceState.stack)
    (most : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (run : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    out.ifaceState.now.micros.val = max start.ifaceState.now.micros.val timestamp.micros.val := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, native⟩ :=
    (standalone_egress_run_iff driver tcp udp).mp run
  obtain ⟨-, -, timedNow⟩ := advance_time_keeps_ready native.advance ready
  rw [StackAccept.poll_egress_clock ready run native.advance, ← timedNow]
  exact advance_time_now most timeRead native.advance

/-- **`poll_ingress_single`.** -/
theorem poll_ingress_single_now {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {start out : State} {timestamp : time.Instant}
    {answer : iface.PollIngressSingleResult}
    (ready : LowerStackReady start.ifaceState.stack)
    (most : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (run : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    out.ifaceState.now.micros.val = max start.ifaceState.now.micros.val timestamp.micros.val := by
  obtain ⟨eff, timed, cfg, acquiring, active, prepared, frame, native⟩ := ingress_single_run_iff.mp run
  obtain ⟨-, -, timedNow⟩ := advance_time_keeps_ready native.advance ready
  rw [StackAccept.poll_one_clock ready run native.advance, ← timedNow]
  exact advance_time_now most timeRead native.advance

end StackAcceptJoin
