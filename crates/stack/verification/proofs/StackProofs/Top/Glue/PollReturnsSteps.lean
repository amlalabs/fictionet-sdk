import UdpLayer.Top.PullWork
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollReturnsDevice
import StackProofs.Top.Glue.PollReturnsPulled
import StackProofs.Top.Glue.PollReturnsSyncSockets
import StackProofs.Effect.Iface.TurnBack

/-! # The steps of a poll that the loops ask to return

One statement for each native step. What the step leaves is reached again by the step laws, so a
statement says only that it returns, and of a device that it stands as before. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkReceiveLimit (unboundedReceive)

set_option autoImplicit false

namespace StackGlue.Poll

variable (p : PublicProfile)

/-- The longest frame a poll asks room for: an IP packet of the interface's MTU, and on Ethernet
Link's bound, the header before it and no frame under 60 octets. -/
def PublicBase.frameMost {p : PublicProfile} (b : PublicBase p) : Nat :=
  match b.medium with
  | .Ip => b.mtu.val
  | .Ethernet => _root_.Link.Calls.linkMaxFrameFor b.mtu

/-- The reports of both transports, taken until none is owed. -/
def ReportsPullReturns : Prop := ∀ {m : PublicModel p} {ss : p.Sockets} (now : U64), PollTables p m ss →
  ∃ next, sockets.upper.SocketSet.pull_transports p.tcp p.udp ss now = ok next ∧ PollTables p m next

/-- A failed IPv6 lookup, told to both transports. Its number is not 0: that is the number of a
connection that waits for nothing. -/
def FailedLookupReturns : Prop := ∀ {m : PublicModel p} {ss : p.Sockets} (now : U64) (hop : U128), hop ≠ 0#u128 →
    PollTables p m ss →
  ∃ next, sockets.upper.SocketSet.report_failed_v6 p.tcp p.udp ss now hop = ok next ∧ PollTables p m next

/-- The reports UDP owes in the middle of the egress. -/
def UdpPullReturns : Prop := ∀ {m : PublicModel p} {ss : p.Sockets} (now : U64), PollTables p m ss →
  ∃ handed next, sockets.udp.UdpSockets.pull_all p.udp ss.udp now = ok (handed, next) ∧
    UdpLayerTop.TableReads p.udp.fictionet_layer_udpmemoryMemoryInst m.udpRows next.udp

/-- Whether a socket has a datagram queued. -/
def UdpWaitingReturns : Prop := ∀ {m : PublicModel p} {ss : p.Sockets}, PollTables p m ss →
  ∃ waits, sockets.udp.UdpSockets.waiting p.udp ss.udp = ok waits

/-- The end of a poll. -/
def SweepReturns : Prop := ∀ {m : PublicModel p} {ss : p.Sockets}, PollTables p m ss →
  ∃ swept next, sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp ss = ok (swept, next)

/-- Whether a binding still acquires its address. -/
def BootstrapReadReturns : Prop := ∀ {m : PublicModel p} {ss : p.Sockets}, PollTables p m ss →
  ∃ active next, sockets.upper.SocketSet.refresh_ipv4_bootstrap p.tcp p.udp ss = ok (active, next) ∧ PollTables p m next

/-- One datagram, or none. -/
def UdpStepReturns : Prop := ∀ {Holds : p.D → Prop} {before : p.State} {m : PublicModel p} (now : fictionet_core.Time),
  DeviceSends p.driver Holds m.base.frameMost → Holds before.dev →
  PublicReached p before m → PublicSynced p before m → PublicTurnReady p before m →
    ∃ went after, iface.egress.InterfaceOf.udp_step (isIpMediumBool before.ifaceState.stack.link.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp
      before.ifaceState now before.dev before.sockets = ok (went, EgressState.toTuple after) ∧ Holds after.dev

/-- One segment, or none. -/
def TcpStepReturns : Prop := ∀ {Holds : p.D → Prop} {before : p.State} {m : PublicModel p} (now : fictionet_core.Time),
  DeviceSends p.driver Holds m.base.frameMost → Holds before.dev →
  PublicReached p before m → PublicSynced p before m → PublicTurnReady p before m →
    ∃ went after, iface.egress.InterfaceOf.tcp_step (isIpMediumBool before.ifaceState.stack.link.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp
      before.ifaceState now before.dev before.sockets = ok (went, EgressState.toTuple after) ∧ Holds after.dev

open Classical in
/-- What UDP has left to do at `tick`, over all the rows there are. -/
noncomputable def udpWork (tick : U64) (us : p.UdpTable) : Nat :=
  if counted : ∃ rows, (udpRowsOf p.udp).count us.udp.rows = ok rows then
    UdpLayerTop.pullWork p.udp.fictionet_layer_udpmemoryMemoryInst counted.choose tick us.udp
  else 0

theorem udpWork_eq {rows : Usize} {us : p.UdpTable} (tick : U64) (count : (udpRowsOf p.udp).count us.udp.rows = ok rows) :
    udpWork p tick us = UdpLayerTop.pullWork p.udp.fictionet_layer_udpmemoryMemoryInst rows tick us.udp := by
  have counted : ∃ rows, (udpRowsOf p.udp).count us.udp.rows = ok rows := ⟨rows, count⟩
  rw [udpWork, dite_eq_left counted, Library.ok_inj (counted.choose_spec.symm.trans count)]

/-- A step of UDP keeps the clock of the stack. Unless it takes a datagram of the host in, it leaves UDP no more to do
then, and less when the egress goes on after it, and TCP as it was. -/
def UdpStepWorkFalls : Prop := ∀ {rows : Usize} {isIp : Bool} {now : fictionet_core.Time} {s s' : p.Iface} {dev dev' : p.D}
    {set set' : p.Sockets} {went : iface.Went}, s.stack.last_now.val < U64.max →
  UdpLayerTop.TableReads p.udp.fictionet_layer_udpmemoryMemoryInst rows set.udp.udp →
  iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s now dev set = ok (went, s', dev', set') →
    s'.stack.last_now = s.stack.last_now ∧ (StackEffect.Iface.InsideTurn went s s' ∨
      s'.local_turns = s.local_turns ∧ set'.tcp = set.tcp ∧ udpWork p s.stack.last_now set'.udp ≤ udpWork p s.stack.last_now set.udp
          ∧
      ((went = .Sent ∨ went = .Retry) → udpWork p s.stack.last_now set'.udp < udpWork p s.stack.last_now set.udp))

/-- The pull of UDP's reports at one clock leaves it no more to do, and what UDP then gives can go
or UDP wants no poll now. -/
def UdpPullWorkFalls : Prop := ∀ {rows : Usize} {tick : U64} {us us' : p.UdpTable} {handed : Bool},
  UdpLayerTop.TableReads p.udp.fictionet_layer_udpmemoryMemoryInst rows us.udp →
  sockets.udp.UdpSockets.pull_all p.udp us tick = ok (handed, us') →
  udpWork p tick us' ≤ udpWork p tick us ∧
  (UdpLayerTop.FirstsOutbound p.udp.fictionet_layer_udpmemoryMemoryInst us'.udp →
    UdpLayerTop.UdpSettled p.udp.fictionet_layer_udpmemoryMemoryInst tick us'.udp)

/-- A frame within the receive limit is taken as without one. -/
def FittingArrivalReturns : Prop := ∀ {link out : p.link.State} {now : U64} {frame : Slice U8} {a},
  frame.length ≤ link.receive_limit.val →
  p.link.takes.arrive (unboundedReceive link) now { bytes := frame } = ok (a, out) →
    ∃ out', p.link.takes.arrive link now { bytes := frame } = ok (a, out')

end StackGlue.Poll
