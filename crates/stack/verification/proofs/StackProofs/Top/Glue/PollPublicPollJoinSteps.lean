import StackProofs.Top.Glue.OwesStay
import StackProofs.Top.Glue.PollBetween
import StackProofs.Top.Glue.PollEgressEnd
import StackProofs.Top.Glue.PollPublicPollJoinKept
import StackProofs.Top.Glue.PollPublicPollJoinLowerSent
import StackProofs.Top.Glue.PollPublicPollJoinTurnUnit
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollPublicSlowSyncLogged
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.HearsErrors
import StackProofs.Top.Glue.PollRankLowerIp

/-! # The laws of the native calls inside a poll

Each law is about one native call that returned, from any reached state: any UDP rows
in use, any lookups, any owed reports. None asks for a quiet table, a medium, a
destination or an answer. Each can be proved alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable (p : PublicProfile)

/-- A native call on the stack or the sockets that takes no device. `kept` is what it leaves of
the messages IP owes: IP and its log where they were, or at least nothing sent. -/
abbrev PublicQuietStep (kept : PublicModel p → PublicModel p → Prop) (before after : p.State)
    (T : PollClock := pollClock before) : Prop :=
  ∀ m, PublicPollAt p before m → PublicPollRan p before after m (PublicNoDevice before after) (kept m) T

/-- The same once TCP has the device MTU. It stays so. -/
abbrev PublicSyncedStep (kept : PublicModel p → PublicModel p → Prop) (before after : p.State)
    (told : Prop := SocketsMarked after.sockets) : Prop :=
  ∀ m, PublicPollAt p before m → PublicSynced p before m →
    PublicPollRan (told := told) p before after m (PublicNoDevice before after) fun next =>
      PublicSynced p after next ∧ kept m next

/-! Before egress -/

/-- The interface's clock, and the TCP table's clock set to the stack's. The step ends at the clock it
moved the stack to, and adds nothing to TCP's log. -/
def PublicClockLaw : Prop := ∀ {before : p.State} {timestamp eff : fictionet_core.Time} {timed : p.Iface},
  iface.InterfaceOf.advance_time p.link.mem p.ip.mem before.ifaceState timestamp = ok (eff, timed) →
    PublicQuietStep p PublicBookStill before
      ((before.withIface timed).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros))
          ⟨timed.stack.last_now, timed.clockMicros⟩

/-- The configure an interface owes, at the state the clock step left. -/
def PublicRoutesLaw : Prop := ∀ {before : p.State} {next : p.Iface},
  before.ifaceState.changed = true → iface.InterfaceOf.routes_due p.link.mem p.ip.mem before.ifaceState = ok next →
    PublicQuietStep p PublicReceived before (before.withIface next)

/-- It gives TCP the device MTU, and calls IP not at all. -/
def PublicSlowSyncLaw : Prop := ∀ {before : p.State} {next : p.Sockets},
  iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok next →
    ∀ m, PublicPollAt p before m → PublicPollRan p before (before.withSockets next) m
      (PublicNoDevice before (before.withSockets next))
      (fun last => PublicSynced p (before.withSockets next) last ∧ PublicBookStill m last ∧ PublicSlowSyncLogged before m last)

def PublicBootstrapReadLaw : Prop := ∀ {before : p.State} {active : Bool} {next : p.Sockets},
  sockets.upper.SocketSet.refresh_ipv4_bootstrap p.tcp p.udp before.sockets = ok (active, next) →
    PublicSyncedStep p PublicBookStill before (before.withSockets next)

def PublicAcquiringLaw : Prop := ∀ {before : p.State} {active : Bool} {next : stackOn! p.link p.ip},
  Stack.set_acquiring4 p.link.mem p.ip.mem before.ifaceState.stack active = ok next →
    PublicSyncedStep p PublicReceived before (before.withStack next)

/-- One frame the device gave, delivered and released. A frame past the receive limit
is shown as such and no layer reads it. On Ethernet it still moves Link's clock. Where Link carries IPv6, it gives a
place away only for a neighbor heard of. -/
def PublicFrameLaw : Prop := ∀ {before : p.State} {now : fictionet_core.Time} {frame : Slice U8} {lent released : p.D}
  {stack : stackOn! p.link p.ip} {set : p.Sockets},
  p.driver.receive before.dev now = ok (some frame, lent) →
  Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) before.ifaceState.stack before.sockets frame = ok (stack, set) →
  p.driver.release lent = ok released →
  ∀ m, PublicPollAt p before m → PublicSynced p before m →
    PublicPollRan p before ⟨{ before.ifaceState with stack }, released, set⟩ m
      (fun events => events = [.received frame])
      (fun next => PublicSynced p ⟨{ before.ifaceState with stack }, released, set⟩ next ∧ PublicReceived m next)

/-- The notices Link owes, the reports both transports owe, and IP's addresses. -/
def PublicPullPhaseLaw : Prop := ∀ {before : p.State} {quiet : Bool} {next : p.Iface} {set : p.Sockets},
  iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (quiet, next, set) →
    PublicSyncedStep p PublicReceived before ⟨next, before.dev, set⟩

/-! Egress -/

/-- A frame IP or Link owed, or why none went, once what IP owes the host itself is settled. It asks nothing of the route cache. The
messages IP sends in it are those `lowerStepSent` reads off the native step. -/
def PublicLowerStepLaw : Prop := ∀ {before : p.State} {now : fictionet_core.Time} {went : iface.Went}
  {stack : stackOn! p.link p.ip} {dev : p.D},
  iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver before.ifaceState.stack now before.dev = ok (went, stack, dev) →
  InsideSettled before.ifaceState.stack → ∀ m, PublicPollAt p before m →
    PublicPollRan p before ⟨{ before.ifaceState with stack }, dev, before.sockets⟩ m
      (PublicDeviceSent p now before ⟨{ before.ifaceState with stack }, dev, before.sockets⟩)
      (fun next => (∀ sent, lowerStepSent p.driver now before.ifaceState.stack before.dev = ok sent →
        ipOwedOutputs next.ipLog = ipOwedOutputs m.ipLog ++ sent) ∧ PublicUnasked m next)

/-- What IP owes the host itself is settled at the head of a phase, and nothing is left. The sockets hear of it as of a frame,
and IP goes on choosing its next hops from the same routes. -/
def PublicInsideLaw : Prop := ∀ {before after : p.State}, PhaseSettles p.tcp p.udp before after →
  PublicSyncedStep p (fun m next => PublicReceived m next ∧ InsideSettled after.ifaceState.stack ∧
    HearsErrors (socketUpper p.tcp p.udp) before.ifaceState.stack.last_now before.sockets after.sockets ∧
    IpLayerTop.routing after.ifaceState.stack.ip.host = IpLayerTop.routing before.ifaceState.stack.ip.host ∧
    InsideTakesWork before.ifaceState.stack after.ifaceState.stack before.sockets after.sockets ∧
    SettleLeaves before.ifaceState.stack after.ifaceState.stack.ip) before after

/-- Before the transports' turn between two frames every clock is the poll's and IP drops what can't go any more. IP sends
nothing, and a transport may go. -/
def PublicBetweenLaw : Prop := ∀ {before after : p.State}, BetweenClocked before after →
  InsideSettled before.ifaceState.stack →
  PublicSyncedStep p (fun m next => PublicReceived m next ∧ PublicTurnReady p after next) before after

/-- One step of the transport `turn`: IP sent nothing it owed, and was given the unit of the
step if it sent one, with the one device call that wrote it. Where a report of IP may not find its place, this is said of a
step that sends nothing. -/
def PublicTransportStep (turn : layer.Turn) (isIp : Bool) (now : fictionet_core.Time) (went : iface.Went)
    (before after : p.State) : Prop :=
  ∀ m, PublicPollAt p before m → PublicSynced p before m → ∀ {finds : Prop}, PublicTurnReady p before m finds →
    (_ : went = .Sent → finds := by exact fun _ => trivial) →
    PublicPollRan p before after m (PublicDeviceSent p now before after)
      (fun next => (PublicSynced p after next ∧ PublicTurnReady p after next finds) ∧ PublicSentStill m next ∧
        ∃ entries calls unit, PublicStepOrder p.driver now isIp before.dev went entries calls after.dev ∧
          PublicTurnUnit turn went calls m next unit ∧
          PublicTurnNative p turn isIp now calls before after m next unit)

def PublicTcpStepLaw : Prop := ∀ {before after : p.State} {now : fictionet_core.Time} {went : iface.Went} {isIp : Bool},
  isIp = isIpMediumBool before.ifaceState.stack.link.medium →
  iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState now before.dev before.sockets =
    ok (went, after.toTuple) → PublicTransportStep p .First isIp now went before after

def PublicUdpStepLaw : Prop := ∀ {before after : p.State} {now : fictionet_core.Time} {went : iface.Went} {isIp : Bool},
  isIp = isIpMediumBool before.ifaceState.stack.link.medium →
  iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState now before.dev before.sockets =
    ok (went, after.toTuple) → PublicTransportStep p .Second isIp now went before after

/-- UDP's reports at the clock of the stack, whatever it owes. The answer tells of a report. -/
def PublicUdpPullLaw : Prop := ∀ {before : p.State} {next : p.UdpTable} {handed : Bool},
  sockets.udp.UdpSockets.pull_all p.udp before.sockets.udp before.ifaceState.stack.last_now = ok (handed, next) →
    PublicSyncedStep p PublicBelowStill before (before.withUdp next) (SocketsMarked before.sockets ∨ handed = true)

/-- The device was full: the text TCP holds back waits from the clock of the stack. -/
def PublicTextWaitsLaw : Prop := ∀ {before : p.State} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O},
  fictionet_layer_tcp.Tcp.held_text_waits p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host
    before.ifaceState.stack.last_now = ok host →
    PublicSyncedStep p PublicBookStill before (before.withTcp { before.sockets.tcp with host })

/-- The device was full: TCP's timers run at the clock of the stack, and the sweep of the poll looks at every row. -/
def PublicRunTimersLaw : Prop := ∀ {before : p.State} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O},
  fictionet_layer_tcp.Tcp.run_timers p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host
    before.ifaceState.stack.last_now = ok host →
    PublicSyncedStep p PublicBookStill before (before.withTcp { before.sockets.tcp with host, touched := true })

/-- Where the device ends the poll, a lookup that was put off may take its place. -/
def PublicPlaceLaw : Prop := ∀ {before : p.State} {stack : stackOn! p.link p.ip},
  StackEffect.Tx.PlaceTaken before.ifaceState.stack stack → PublicSyncedStep p PublicNoneSent before (before.withStack stack)

/-- The turn of the lookups at the end of a phase. IP and the sockets may be told that they may send. -/
def PublicLookupsLaw : Prop := ∀ {before after : p.State}, LookupsTurn p.tcp p.udp before after →
  PublicSyncedStep p PublicNoneSent before after

/-- The end of a poll that sends hands up TCP's reports at the stack's clock, and its sweep pulls them at the clock
of the TCP table, which a poll has set to the stack's. Its answer tells of the marks it clears and of a report. Link
is not called. -/
def PublicSweepLaw : Prop := ∀ {before : p.State} {swept : Bool} {next : p.Sockets},
  sockets.upper.SocketSet.end_egress_poll p.tcp p.udp before.sockets before.ifaceState.stack.last_now = ok (swept, next) →
  before.sockets.tcp.now = before.ifaceState.stack.last_now →
    PublicSyncedStep p PublicBelowStill before (before.withSockets next) (swept = true)

/-- `poll_ingress_single` settles both tables at its end, at the stack's clock. -/
def PublicFinishPollLaw : Prop := ∀ {before : p.State} {tick : U64} {swept : Bool} {next : p.Sockets},
  sockets.upper.SocketSet.finish_poll p.tcp p.udp before.sockets tick = ok (swept, next) →
  tick = before.ifaceState.stack.last_now →
    PublicSyncedStep p PublicBookStill before (before.withSockets next) (swept = true)

theorem PublicSyncedStep.book {p : PublicProfile} {a b : p.State} {told : Prop}
    (step : PublicSyncedStep p PublicBelowStill a b told) :
    PublicSyncedStep p PublicBookStill a b told := fun m at_ synced =>
  (step m at_ synced).weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, h.2.toPublicBookStill⟩

theorem PublicSyncedStep.sent {p : PublicProfile} {a b : p.State} (step : PublicSyncedStep p PublicBookStill a b) :
    PublicSyncedStep p PublicNoneSent a b := fun m at_ synced =>
  (step m at_ synced).weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, h.2.sent⟩

theorem PublicSyncedStep.received {p : PublicProfile} {a b : p.State} (step : PublicSyncedStep p PublicBookStill a b) :
    PublicSyncedStep p PublicReceived a b := fun m at_ synced =>
  (step m at_ synced).weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, h.2.received⟩

theorem PublicSyncedStep.then {p : PublicProfile} {kept : PublicModel p → PublicModel p → Prop}
    (trans : ∀ {x y z}, kept x y → kept y z → kept x z) {a b c : p.State} {told₁ told : Prop}
    (first : PublicSyncedStep p kept a b told₁) (second : PublicSyncedStep p kept b c told)
    (carry : told₁ → SocketsMarked b.sockets ∨ told := by exact .inl) :
    PublicSyncedStep p kept a c told := fun m at_ synced => by
  obtain ⟨mid, seen₁, follows₁, device₁, frames₁, bypass₁, read₁, over₁, limit₁, quiet₁, timed₁, there, done, still₁⟩
    := first m at_ synced
  refine PublicPollRan.then (d₁ := PublicNoDevice a b) (d₂ := PublicNoDevice b c) (e₁ := fun next => next = mid) ⟨mid, seen₁, follows₁, device₁, frames₁, bypass₁, read₁,
    over₁, limit₁, quiet₁, timed₁, there, rfl⟩ (fun m' at' same => ?_) (fun _ _ ⟨x, d⟩ ⟨y, e⟩ =>
      ⟨by simp [x, y], e.trans d⟩) carry
  subst same
  obtain ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, done, still⟩ := second m'
    at' done
  exact ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, done, trans still₁ still⟩

theorem PublicBookStill.trans {p : PublicProfile} {x y z : PublicModel p} (a : PublicBookStill x y)
    (b : PublicBookStill y z) : PublicBookStill x z :=
  ⟨b.base.trans a.base, b.owed.trans a.owed, b.ipLog.trans a.ipLog, a.unasked.trans b.unasked, a.placed.trans a.base b.placed⟩

theorem PublicBelowStill.trans {p : PublicProfile} {x y z : PublicModel p} (a : PublicBelowStill x y)
    (b : PublicBelowStill y z) : PublicBelowStill x z :=
  { a.toPublicBookStill.trans b.toPublicBookStill with
    linkLog := b.linkLog.trans a.linkLog
    linkEvents := b.linkEvents.trans a.linkEvents
    ipEvents := b.ipEvents.trans a.ipEvents }

theorem PublicNoneSent.trans {p : PublicProfile} {x y z : PublicModel p} (a : PublicNoneSent x y)
    (b : PublicNoneSent y z) : PublicNoneSent x z :=
  ⟨Eq.trans b.sent a.sent, a.unasked.trans b.unasked⟩

theorem PublicReceived.trans {p : PublicProfile} {x y z : PublicModel p} (a : PublicReceived x y)
    (b : PublicReceived y z) : PublicReceived x z :=
  ⟨a.toPublicNoneSent.trans b.toPublicNoneSent, b.base.trans a.base, a.placed.trans a.base b.placed⟩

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
  inside : PublicInsideLaw p
  between : PublicBetweenLaw p
  tcpStep : PublicTcpStepLaw p
  udpStep : PublicUdpStepLaw p
  udpPull : PublicUdpPullLaw p
  place : PublicPlaceLaw p
  lookups : PublicLookupsLaw p
  textWaits : PublicTextWaitsLaw p
  runTimers : PublicRunTimersLaw p
  sweep : PublicSweepLaw p
  finishPoll : PublicFinishPollLaw p

end StackGlue.Poll
