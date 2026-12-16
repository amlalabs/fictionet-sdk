import StackProofs.Top.Glue.PollPublicPollJoinState
import StackProofs.Top.Glue.PollPublicRun

/-! # The laws of the native calls inside a poll

Each law is about one native call that returned, from any reached state: any UDP rows
in use, any lookups, any owed reports. None asks for a quiet table, a medium, a
destination or an answer. Each can be proved alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable (p : PublicProfile)

/-- A native call on the stack or the sockets that takes no device. -/
abbrev PublicQuietStep (before after : p.State) : Prop :=
  ∀ m, PublicPollAt p before m → PublicPollRan p before after m (PublicNoDevice before after)

/-- The same once TCP has the device MTU. It stays so. -/
abbrev PublicSyncedStep (before after : p.State) : Prop :=
  ∀ m, PublicPollAt p before m → PublicSynced p before m →
    PublicPollRan p before after m (PublicNoDevice before after) (PublicSynced p after)

/-! Before egress -/

def PublicClockLaw : Prop := ∀ {before : p.State} {timestamp eff : time.Instant} {timed : p.Iface},
  iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (eff, timed) →
    PublicQuietStep p before (before.withIface timed)

/-- The configure an interface owes, at the state the clock step left. -/
def PublicRoutesLaw : Prop := ∀ {before : p.State} {next : p.Iface},
  before.ifaceState.changed = true → iface.InterfaceOf.routes_due before.ifaceState = ok next →
    PublicQuietStep p before (before.withIface next)

/-- It gives TCP the device MTU, and calls IP not at all. -/
def PublicSlowSyncLaw : Prop := ∀ {before : p.State} {next : p.Sockets},
  iface.InterfaceOf.sync_sockets_slow p.tcp p.udp before.ifaceState before.sockets = ok next →
    ∀ m, PublicPollAt p before m → PublicPollRan p before (before.withSockets next) m
      (PublicNoDevice before (before.withSockets next))
      (fun last => PublicSynced p (before.withSockets next) last ∧ last.owed = m.owed)

def PublicBootstrapReadLaw : Prop := ∀ {before : p.State} {active : Bool} {next : p.Sockets},
  sockets.upper.SocketSet.refresh_ipv4_bootstrap p.tcp p.udp before.sockets = ok (active, next) →
    PublicSyncedStep p before (before.withSockets next)

def PublicAcquiringLaw : Prop := ∀ {before : p.State} {active : Bool} {next : Stack p.R p.MB},
  Stack.set_acquiring4 before.ifaceState.stack active = ok next →
    PublicSyncedStep p before (before.withStack next)

/-- One frame the device gave, delivered and released. A frame past the receive limit
is shown as such and no layer reads it. On Ethernet it still moves Link's clock. -/
def PublicFrameLaw : Prop := ∀ {before : p.State} {now : time.Instant} {frame : Slice U8} {lent released : p.D}
  {stack : Stack p.R p.MB} {set : p.Sockets},
  p.driver.receive before.dev now = ok (some frame, lent) →
  Stack.deliver_frame (socketUpper p.tcp p.udp) before.ifaceState.stack before.sockets frame = ok (stack, set) →
  p.driver.release lent = ok released →
  ∀ m, PublicPollAt p before m → PublicSynced p before m →
    PublicPollRan p before ⟨{ before.ifaceState with stack }, released, set⟩ m
      (fun events => events = [.received frame])
      (PublicSynced p ⟨{ before.ifaceState with stack }, released, set⟩)

/-- The notices Link owes, the reports both transports owe, and IP's addresses. -/
def PublicPullPhaseLaw : Prop := ∀ {before : p.State} {quiet : Bool} {next : p.Iface} {set : p.Sockets},
  iface.InterfaceOf.pull_phase p.tcp p.udp before.ifaceState before.sockets = ok (quiet, next, set) →
    PublicSyncedStep p before ⟨next, before.dev, set⟩

/-! Egress -/

/-- A frame IP or Link owed, or why none went. It asks nothing of the route cache. -/
def PublicLowerStepLaw : Prop := ∀ {before : p.State} {now : time.Instant} {went : iface.Went}
  {stack : Stack p.R p.MB} {dev : p.D},
  iface.egress.InterfaceOf.lower_step p.driver before.ifaceState.stack now before.dev = ok (went, stack, dev) →
  ∀ m, PublicPollAt p before m →
    PublicPollRan p before ⟨{ before.ifaceState with stack }, dev, before.sockets⟩ m
      (PublicDeviceSent p now before ⟨{ before.ifaceState with stack }, dev, before.sockets⟩)

/-- A drain that goes on leaves the route cache and Link at the clock of the stack. It
starts with clocks that are not past it. -/
def PublicDrainReadyLaw : Prop := ∀ {before : p.State} {now : time.Instant} {stack : Stack p.R p.MB} {dev : p.D}
  {marked changed : Bool} {m : PublicModel p},
  LowerStackReady before.ifaceState.stack → before.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS →
  LowerDrain p.driver now before.ifaceState.stack before.dev marked stack dev true changed →
  PublicPollAt p ⟨{ before.ifaceState with stack }, dev, before.sockets⟩ m →
    PublicTurnReady p ⟨{ before.ifaceState with stack }, dev, before.sockets⟩ m

def PublicTransportStep (now : time.Instant) (before after : p.State) : Prop :=
  ∀ m, PublicPollAt p before m → PublicSynced p before m → PublicTurnReady p before m →
    PublicPollRan p before after m (PublicDeviceSent p now before after)
      (fun next => PublicSynced p after next ∧ PublicTurnReady p after next)

def PublicTcpStepLaw : Prop := ∀ {before after : p.State} {now : time.Instant} {went : iface.Went} {isIp : Bool},
  isIp = isIpMediumBool before.ifaceState.stack.link.medium →
  iface.egress.InterfaceOf.tcp_step isIp p.driver p.tcp p.udp before.ifaceState now before.dev before.sockets =
    ok (went, after.toTuple) → PublicTransportStep p now before after

def PublicUdpStepLaw : Prop := ∀ {before after : p.State} {now : time.Instant} {went : iface.Went} {isIp : Bool},
  isIp = isIpMediumBool before.ifaceState.stack.link.medium →
  iface.egress.InterfaceOf.udp_step isIp p.driver p.tcp p.udp before.ifaceState now before.dev before.sockets =
    ok (went, after.toTuple) → PublicTransportStep p now before after

/-- UDP's reports at the clock of the stack, whatever it owes. -/
def PublicUdpPullLaw : Prop := ∀ {before : p.State} {next : p.UdpTable},
  sockets.udp.UdpSockets.pull_all p.udp before.sockets.udp before.ifaceState.stack.last_now = ok next →
    PublicSyncedStep p before (before.withUdp next)

def PublicSweepLaw : Prop := ∀ {before : p.State} {swept : Bool} {next : p.Sockets},
  sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp before.sockets = ok (swept, next) →
    PublicSyncedStep p before (before.withSockets next)

/-- `poll_ingress_single` settles both tables at its end. -/
def PublicFinishPollLaw : Prop := ∀ {before : p.State} {tick : U64} {swept : Bool} {next : p.Sockets},
  sockets.upper.SocketSet.finish_poll p.tcp p.udp before.sockets tick = ok (swept, next) →
    PublicSyncedStep p before (before.withSockets next)

/-- The stack's timers alone: what Link hands up goes to no transport. -/
def PublicMaintenanceLaw : Prop := ∀ {before : p.State} {timestamp : time.Instant} {next : p.Iface},
  iface.InterfaceOf.poll_maintenance before.ifaceState timestamp = ok next →
    PublicQuietStep p before (before.withIface next)

/-- Every law the five calls need. -/
structure PublicPollStepLaws : Prop where
  clock : PublicClockLaw p
  routes : PublicRoutesLaw p
  slowSync : PublicSlowSyncLaw p
  bootstrapRead : PublicBootstrapReadLaw p
  acquiring : PublicAcquiringLaw p
  frame : PublicFrameLaw p
  pullPhase : PublicPullPhaseLaw p
  lowerStep : PublicLowerStepLaw p
  drainReady : PublicDrainReadyLaw p
  tcpStep : PublicTcpStepLaw p
  udpStep : PublicUdpStepLaw p
  udpPull : PublicUdpPullLaw p
  sweep : PublicSweepLaw p
  finishPoll : PublicFinishPollLaw p
  maintenance : PublicMaintenanceLaw p

end StackGlue.Poll
