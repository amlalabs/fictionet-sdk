import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixContinue
import StackProofs.Top.Glue.PollUdpPublicPollDeviceHistory
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeFinish

/-! # One whole public poll while cold wildcards wait: what it did

`PublicResolvingPollTrace` names the states, histories, reports and device frames
of one native `InterfaceOf.poll`. `PublicResolvingWholePoll` says what they are:
the calls before egress, the egress loop with its sweep, and the stage the next
poll can start from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr E : Type}
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {linkBase : StackDriven.LinkState} {mtu : U32}

/-- A state between two public polls: the sockets with any lookups, the Link and
IP histories (staged or at their clock), and the facts of the stack a poll reads. -/
structure PublicResolvingStage (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (history : ColdWildcardResolvingHistory) (target : U64)
    (ll : List E) (lh : List PollLinkEv) (il : List IpNativeRoutedEv) (ih : List IpEv) (state : State) : Prop where
  sockets : history.At udp c₀ facts₀ n state.sockets
  lower : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor state.ifaceState.stack target ll lh il ih
  sources : StackUdpSourcesValid state.ifaceState.stack
  ready : LowerStackReady state.ifaceState.stack

section Kinds

variable (R MB D TM UM TE UE B G C O U P Rows Addr)

/-- The round of the egress loop, for each clock, medium, queue mode, pair of
conditions, and state and Link history where the loop began. -/
abbrev EgressRoundKind : Type :=
  time.Instant → (isIp udpEmpty : Bool) → (live : State → List PollLinkEv → Prop) →
    (turnReady : Stack R MB → List PollLinkEv → Prop) → (origin : State) → (links : List PollLinkEv) →
    Bool → State → Bool → ColdWildcardResolvingHistory → EgressAdvance State → ColdWildcardResolvingHistory →
      List Ab → Prop

/-- The pull before a resume, for the same arguments. -/
abbrev EgressPullKind : Type :=
  time.Instant → (isIp udpEmpty : Bool) → (live : State → List PollLinkEv → Prop) →
    (turnReady : Stack R MB → List PollLinkEv → Prop) → (origin : State) → (links : List PollLinkEv) →
    State → ColdWildcardResolvingHistory → Sockets → ColdWildcardResolvingHistory → List Ab → Prop

variable (E)

/-- What one public poll went through. -/
structure PublicResolvingPollTrace where
  /-- The clock the poll used. -/
  eff : time.Instant
  timed : iface.InterfaceOf R MB
  cfg : iface.InterfaceOf R MB
  /-- The sockets the first sync left. -/
  synced : Sockets
  /-- The literal input of egress. -/
  input : Input
  /-- The state the egress loop returned, before the sweep. -/
  mid : State
  /-- The histories after the first sync, at egress, and at the end. -/
  first : ColdWildcardResolvingHistory
  entry : ColdWildcardResolvingHistory
  last : ColdWildcardResolvingHistory
  firstReports : List TransportReport
  entryReports : List TransportReport
  added : ColdWildcardEgressEvents
  lookupAdded : List ColdWildcardLookupEvent
  /-- The frames taken from the device, and the Link and IP events up to egress. -/
  received : List (Slice U8)
  target : U64
  linkLog : List E
  linkEvents : List PollLinkEv
  ipLog : List IpNativeRoutedEv
  ipEvents : List IpEv
  /-- The egress loop's queue mode, its native calls in order, and its answers. -/
  tcpIdle : Bool
  calls : List (ColdWildcardResolvingSeen R MB D TM UM TE UE B G C O U P Rows Addr)
  changed : Bool
  swept : Bool
  /-- The device writes of egress, and its Link and IP events. -/
  sent : List (DeviceTransmitFrame D)
  endTarget : U64
  sentLinkLog : List E
  sentLinkEvents : List PollLinkEv
  sentIpLog : List IpNativeRoutedEv
  sentIpEvents : List IpEv

end Kinds

local notation "Trace" => PublicResolvingPollTrace R MB D TM UM TE UE B G C O U P Rows Addr E

/-- The reports handed up by the poll, in order. Egress calls pull UDP only. -/
def PublicResolvingPollTrace.reports (t : Trace) : List TransportReport :=
  t.firstReports ++ t.entryReports ++ (t.calls.flatMap (·.reports)).map .udp

/-- The weak condition of this poll's egress: the Link, IP and socket histories
went on from the ones at its input. -/
abbrev PublicResolvingPollTrace.Live (t : Trace) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (ll : List E) (il : List IpNativeRoutedEv) (ih : List IpEv) : State → List PollLinkEv → Prop :=
  PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor (t.entry.Reaches udp c₀ facts₀ n)
    (ll ++ t.linkLog) (il ++ t.ipLog) (ih ++ t.ipEvents)

/-- What a transport turn of this poll needs besides: a fresh route cache, and
Link at its clock. -/
abbrev PublicResolvingPollTrace.TurnReady (t : Trace) (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop)
    (ll : List E) (il : List IpNativeRoutedEv) (ih : List IpEv) : Stack R MB → List PollLinkEv → Prop :=
  IndexedPublicTransportReady (ipCfg := ipCfg) (e4 := e4) (g4 := g4) (g6 := g6) (six := six) (ctor := ctor) pack
    (ll ++ t.linkLog) (il ++ t.ipLog) (ih ++ t.ipEvents)

/-- The poll up to the literal input of egress. -/
structure PublicResolvingPollEntered (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (start : State) (timestamp : time.Instant) (history : ColdWildcardResolvingHistory)
    (ll : List E) (lh : List PollLinkEv) (il : List IpNativeRoutedEv) (ih : List IpEv) (t : Trace) : Prop where
  native : pollBeforeEgress driver tcp udp start timestamp = ok t.input
  /-- The medium egress uses is the one the interface has. -/
  medium : t.input.isIp = isIpMediumBool t.input.state.ifaceState.stack.link.medium
  mediumKept : t.input.state.ifaceState.stack.link.medium = start.ifaceState.stack.link.medium
  advance : iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (t.eff, t.timed)
  routes : (if t.timed.changed then iface.InterfaceOf.routes_due t.timed else ok t.timed) = ok t.cfg
  sync : FirstSocketSync tcp udp t.cfg (clockedSockets start.sockets t.timed.stack.last_now) t.synced
  syncCall : ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n t.cfg history
    (clockedSockets start.sockets t.timed.stack.last_now) t.first t.synced t.firstReports
  next : FirstSyncToEgress driver tcp udp t.cfg t.eff start.dev t.synced t.input
  path : ColdWildcardResolvingToEgress driver tcp udp c₀ facts₀ n t.cfg t.eff start.dev t.first t.synced t.input
    t.entry t.entryReports
  follows : ColdWildcardResolvingFollows history t.entry t.added t.lookupAdded (t.firstReports ++ t.entryReports)
  nothingOwed : t.input.state.sockets.udp.udp.send_error = none
  noRefusal : t.entry.base.refusal = none
  noneFailed : ∀ i hop, t.entry.lookups i ≠ .failed hop
  now : t.input.now = t.eff
  device : RxDeviceTrace driver t.input.now start.dev t.received t.input.state.dev
  receivedAny : t.input.received = !t.received.isEmpty
  linkFrames : linkDeviceFrames t.linkEvents = t.received.map (fun frame => .received frame.val)
  noIpUnit : IpEvDeltaNoUnit t.ipEvents
  stage : PublicResolvingStage udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n t.entry t.target
    (ll ++ t.linkLog) (lh ++ t.linkEvents) (il ++ t.ipLog) (ih ++ t.ipEvents) t.input.state

/-- The egress of the poll, from that input to the public return. -/
structure PublicResolvingPollSent (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (Round : EgressRoundKind R MB D TM UM TE UE B G C O U P Rows Addr)
    (Pull : EgressPullKind R MB D TM UM TE UE B G C O U P Rows Addr)
    (answer : iface.PollResult) (finish : State)
    (ll : List E) (lh : List PollLinkEv) (il : List IpNativeRoutedEv) (ih : List IpEv) (t : Trace) : Prop where
  loop : EgressLoopRun driver t.input.now tcp udp t.input.isIp t.input.udpEmpty t.input.state t.mid t.input.received
    t.changed
  queues : EgressQueueChoice tcp t.input.state t.input.udpEmpty t.tcpIdle
  /-- The native calls of that loop, in order. Each starts at the state and the
  history the one before it left. -/
  calls : ColdWildcardResolvingCalls driver t.input.now tcp udp t.input.isIp t.input.udpEmpty t.tcpIdle c₀ facts₀ n
    (fun s => EgressLinkDeviceReached driver t.input.now
      (t.Live udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n ll il ih) t.input.state s (lh ++ t.linkEvents))
    (fun s => EgressLinkDeviceReached driver t.input.now
      (fun s h => t.Live udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n ll il ih s h ∧
        t.TurnReady pack ipCfg e4 g4 g6 six ctor ll il ih s.ifaceState.stack h)
      t.input.state s (lh ++ t.linkEvents))
    (Round t.input.now t.input.isIp t.input.udpEmpty (t.Live udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n ll il ih)
      (t.TurnReady pack ipCfg e4 g4 g6 six ctor ll il ih) t.input.state (lh ++ t.linkEvents))
    (Pull t.input.now t.input.isIp t.input.udpEmpty (t.Live udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n ll il ih)
      (t.TurnReady pack ipCfg e4 g4 g6 six ctor ll il ih) t.input.state (lh ++ t.linkEvents))
    (.drain t.input.received) t.input.state t.entry t.calls .ended t.mid t.last
  sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp t.mid.sockets = ok (t.swept, finish.sockets)
  sweptTcp : EgressPollSwept tcp t.mid.sockets t.swept finish.sockets
  answered : answer = (if t.changed || t.swept then .SocketStateChanged else .None)
  returned : finish = { t.mid with sockets := { t.mid.sockets with tcp := finish.sockets.tcp, arrived_changed := false } }
  device : LinkDeviceTransmitTrace driver t.input.now t.input.state.dev finish.dev t.sentLinkEvents t.sent
  /-- The next public poll can start here. -/
  stage : PublicResolvingStage udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n t.last t.endTarget
    (ll ++ t.linkLog ++ t.sentLinkLog) (lh ++ t.linkEvents ++ t.sentLinkEvents) (il ++ t.ipLog ++ t.sentIpLog)
    (ih ++ t.ipEvents ++ t.sentIpEvents) finish

/-- One native public `poll`, from the stage it started at to the next one. -/
structure PublicResolvingWholePoll (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (Round : EgressRoundKind R MB D TM UM TE UE B G C O U P Rows Addr)
    (Pull : EgressPullKind R MB D TM UM TE UE B G C O U P Rows Addr)
    (start : State) (timestamp : time.Instant) (answer : iface.PollResult) (finish : State)
    (history : ColdWildcardResolvingHistory)
    (ll : List E) (lh : List PollLinkEv) (il : List IpNativeRoutedEv) (ih : List IpEv) (t : Trace) : Prop where
  poll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
    ok (answer, finish.toTuple)
  entered : PublicResolvingPollEntered driver tcp udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n start timestamp
    history ll lh il ih t
  sent : PublicResolvingPollSent driver tcp udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n Round Pull answer finish
    ll lh il ih t

end StackGlue.Poll
