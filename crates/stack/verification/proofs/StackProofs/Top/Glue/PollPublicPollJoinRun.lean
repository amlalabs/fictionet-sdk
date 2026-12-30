import LinkLayer.Top.LimitKept
import StackProofs.Top.Glue.PollAppliedHeldQuiet
import StackProofs.Top.Glue.PollLinkAddressesKept
import StackProofs.Top.Glue.PollPublicPollJoinSince
import StackProofs.Top.Glue.PollPublicPollJoinParts
import StackProofs.Top.Glue.PollPublicPollJoinReportsJoined
import StackProofs.Top.Glue.PollSegmentsPlacedStep

/-! # From the joined layers to one step of the model

A native step becomes a call of the joined layers. `PublicPollAt.joined` starts them at
the state before it, and `PublicJoinedSince.ran` reads the step of the model off the
state after it: what Link, IP, TCP and UDP did, from one run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The joined layers at a native state, Link read without the receive limit. -/
abbrev publicView (state : p.State) (control : Control) :
    Joined p.link p.ip p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr :=
  joinedView { state.ifaceState with stack := unlimitedStack state.ifaceState.stack } state.sockets control

/-- The Link the joined layers start from: the native one, or the native one brought to
the time its history has reached. The clock laws say both answer the next call alike. -/
def PublicLinkFrom (m : PublicModel p) (state : p.State) (link : p.link.State) : Prop :=
  link = (unlimitedStack state.ifaceState.stack).link ∨
    ∃ target, m.base.linkClock.Stage (unlimitedStack state.ifaceState.stack).link target m.linkLog m.linkEvents ∧
      target.val ≤ (Machines.callNow state.ifaceState.stack.last_now).val ∧
      link = m.base.linkClock.atTarget (unlimitedStack state.ifaceState.stack).link target

/-- The reached record is at the exact Link state and clock supplied to a joined step. -/
theorem PublicPollAt.link_arp_at {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    {link : p.link.State} (from_ : PublicLinkFrom m state link)
    (related : m.base.link.Rel₁ link m.linkLog m.linkEvents) : LinkArpAt m.base link m.linkLog := by
  intro eth
  obtain ⟨cap, called, _⟩ := callTime_eq_val_of_le_max_instant at_.lower.maxTime
  rcases from_ with rfl | ⟨target, stage, early, rfl⟩
  · exact ⟨lt_of_le_of_lt at_.lower.ready.linkClock cap,
      at_.lower.arp.at_link eth (by cases (unlimitedStack state.ifaceState.stack).link; rfl) related⟩
  · have exactTime := m.base.linkClock.atTarget_clock stage
    have bound : target.val < U64.max := by rw [called] at early; exact lt_of_le_of_lt early cap
    exact ⟨by rw [exactTime]; exact bound, at_.lower.arp.at_link eth
      (by rw [exactTime]; exact m.base.ethernet_atTarget eth _ _) related⟩

/-- UDP where a step starts: nothing has passed yet, and its history is the model's. -/
theorem PublicPollAt.udpSince {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m) :
    ∃ owing q tagged, PublicUdpAt m state.sockets.udp.udp [] m.udp [] m.accepted [] owing q tagged := by
  obtain ⟨q, tagged, st, aligned⟩ := at_.udp.aligned
  obtain ⟨owing, ledger, owes⟩ := at_.udp.ledger
  exact ⟨owing, q, tagged, ⟨[], by simp, .none rfl⟩, by simp, rfl, .nil, by simpa using ledger, owes, .nil,
    at_.udp.carrier.rows.1, st, aligned, .refl _, fun _ h => nomatch h⟩

/-- The ends of the step come after those of the model, each with the item UDP passed for it. -/
theorem PublicPollAt.endsRead {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    {next : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {tagged : List (Usize × Udp.Host.PendingSend)}
    {crossed items : List PublicUdpHistoryItem} (logged : next.log = m.udp.log ++ log)
    (aligned : PublicUdpOrdinalAlignment accepted next tagged) (was : UdpEndsRead m.accepted m.ended crossed)
    (read : UdpEndsRead accepted ends items) : UdpEndsRead accepted (m.ended ++ ends) (crossed ++ items) := by
  obtain ⟨_, _, _, before⟩ := at_.udp.aligned
  exact (was.kept (more := log.sends) (by
    rw [aligned.sends, before.sends, logged, PublicUdpLog.sends_append])).append read

/-- Nothing has passed yet at the state a step starts from. -/
theorem PublicPollAt.joined {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) {clock : StackDriven.IpState p.ip → List IpEv → Prop}
    (ready : clock state.ifaceState.stack.ip []) (control : Control) {T : U64} {heard takes : Prop} :
    ∃ link, PublicLinkFrom m state link ∧
      (PublicTurnReady p state m → link = (unlimitedStack state.ifaceState.stack).link) ∧
      PublicJoinedSince m (tcpAtMtu state.sockets.tcp.host m.base.mtu) T clock heard takes
        { publicView state control with lower := { (publicView state control).lower with lower := link } } [] := by
  obtain ⟨link, from_, native, rel, ip⟩ : ∃ link, PublicLinkFrom m state link ∧
      (PublicTurnReady p state m → link = (unlimitedStack state.ifaceState.stack).link) ∧
      m.base.link.Rel₁ link m.linkLog m.linkEvents ∧
      IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart state.ifaceState.stack.ip m.ipLog
        m.ipEvents := by
    by_cases turn : PublicTurnReady p state m
    · exact ⟨_, .inl rfl, fun _ => rfl, turn.2.link, turn.2.ip⟩
    · rcases at_.lower.lower with staged | aligned
      · exact ⟨_, .inr ⟨_, staged.link, staged.targetTime, rfl⟩, (turn · |>.elim),
          m.base.linkClock.at_target staged.link,
          staged.ip⟩
      · exact ⟨_, .inl rfl, fun _ => rfl, aligned.link, aligned.ip⟩
  refine ⟨link, from_, native, [], [], ⟨[], ⟨[], [], LayerTimed.start ⟨⟨⟨rel, .refl⟩, at_.linkLeft⟩, at_.link_arp_at from_ rel, fun _ => .same rfl⟩,
    ⟨LayerTimed.start ⟨⟨ip, .refl⟩, rfl⟩, ready⟩, Linked.nil, rfl, rfl, rfl, rfl, rfl, .inl rfl,
    KeepsDeferrals.nil⟩, rfl⟩, ⟨⟨[], [], at_.tcp.since synced.1 T, ⟨⟨_, _, _, _, at_.udpSince⟩, .nil⟩, .nil⟩,
    fromBelow_nil⟩, Linked.nil, rfl, rfl, rfl, rfl, rfl, .inl rfl, KeepsDeferrals.nil⟩

/-- What a step leaves that the four layers do not say: the facts of the interface and
the socket tables. Each is read off the native call. -/
structure PublicStepFrame (before after : p.State) (m : PublicModel p) : Prop where
  ready : LowerStackReady after.ifaceState.stack
  sources : StackUdpAddressValidity after.ifaceState.stack
  anyIpCopied : (addressListsOf after.ifaceState.stack.addresses).any_ip = after.ifaceState.stack.ip.host.config.any_ip
  sizesCopied : PayloadsAt m.base.mtu.val after.ifaceState.stack.sizes
  medium : after.ifaceState.stack.link.medium = before.ifaceState.stack.link.medium
  marked : StackConfigGenMarked after.ifaceState.stack.config_gen
  maxTime : after.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS
  timeRead : fictionet_core.clock.micros_to_ms after.ifaceState.now.micros = ok after.ifaceState.stack.last_now
  installed : InstalledRoutesFrom after.ifaceState m.applied
  limit : after.ifaceState.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit
  changed : after.ifaceState.changed = before.ifaceState.changed
  context : after.ifaceState.cx = before.ifaceState.cx
  link {P : U64 → p.link.State → Prop} (keeps : LinkKeeps P)
    (stands : P before.ifaceState.stack.last_now before.ifaceState.stack.link) :
    P after.ifaceState.stack.last_now after.ifaceState.stack.link
  table : UdpSocketOccupiedTable p.udp after.sockets.udp m.udpRows
  rooms : UdpRoomsMade p.udp after.sockets.udp
  queues : UdpSizesKept before.sockets.udp after.sockets.udp
  synced : PublicSynced p after m

/-- Link and IP at the logs a step of the poll made, with what the step leaves of the interface. -/
theorem PublicStepFrame.lower {before after : p.State} {m : PublicModel p} (frame : PublicStepFrame before after m)
    (at_ : PublicLowerReached p before.ifaceState m) {linkLog : List LinkConfigEv} {link : List PollLinkEv}
    {ipLog : List IpNativeRoutedEv} {ip : List IpEv} {tcpLog tcpEvents udp accepted ended}
    (lower : ColdWildcardIngressLower m.base.link m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      (unlimitedStack after.ifaceState.stack) (m.linkLog ++ linkLog) (m.linkEvents ++ link) (m.ipLog ++ ipLog)
      (m.ipEvents ++ ip))
    (normal : ∀ e ∈ linkLog, LinkEvNormal e) (linked : LinkedRecords link ip) (quiet : ∀ e ∈ ipLog, IpEvQuiet e)
    (arp : LinkArpAt m.base (unlimitedStack after.ifaceState.stack).link (m.linkLog ++ linkLog)) :
    PublicLowerReached p after.ifaceState { m with
      linkLog := m.linkLog ++ linkLog, linkEvents := m.linkEvents ++ link, ipLog := m.ipLog ++ ipLog
      ipEvents := m.ipEvents ++ ip, tcpLog, tcpEvents, udp, accepted, ended, owed := ⟨after.ifaceState.stack.ip⟩ } :=
  { frame with
    lower := .inr lower
    medium := frame.medium.trans at_.medium
    called := frame.link linkCalled_calls.toLinkKeeps at_.called
    deviceMtu := (congrArg (·.device_ip_mtu) frame.context).trans at_.deviceMtu
    owed := ⟨rfl⟩
    held := .quiet (m := m) at_ (target := m.linkTarget) (.inr lower) (frame.link (held4_keeps _) rfl) normal linked quiet
      frame.context frame.changed
    arp := PublicArpRecorded.of_aligned lower.link (fun eth => (arp eth).2) }

/-- A frame taken, read or too long, or a frame written. -/
def PublicObservation.ofDevice : PublicObservation p → Prop
  | .received _ | .overLimit _ | .transmitted _ => True
  | _ => False

section Seen

open PublicObservation

variable (shown : List (PublicObservation p)) (linkLog : List LinkConfigEv) (link : List PollLinkEv)
  (ipLog : List IpNativeRoutedEv) (ip : List IpEv) (tcpLog : List TcpLayerTopJoin.TcpSettleEv)
  (tcp : List TcpLayerTopJoin.LayerEvSettle) (ordinary : List RetainedUdpEvent) (log : PublicUdpLog)
  (ends : List (Nat × UdpOutcome))

/-- What one step shows. -/
def publicStepSeen : List (PublicObservation p) :=
  shown ++ linkLog.map .linkStep ++ link.map .link ++ ipLog.map .ipStep ++ ip.map .ip ++ tcpLog.map .tcpStep ++
    tcp.map .tcp ++ ordinary.map .udpStep ++ log.map .udp ++ ends.map (fun e => .udpEnded e.1 e.2)

private theorem filterMap_none {α β : Type} {f : α → Option β} {l : List α} (all : ∀ x, f x = none) :
    l.filterMap f = [] := List.filterMap_eq_nil_iff.mpr fun x _ => all x

private theorem filterMap_id {α : Type} {f : α → Option α} (l : List α) (all : ∀ x, f x = some x) :
    l.filterMap f = l := by
  rw [funext all]; exact List.filterMap_some

local macro "read_shown" : tactic => `(tactic| (
  simp only [publicStepSeen, links, linkSteps, ips, ipSteps, tcps, tcpSteps, udps, udpSteps, udpEnds, deviceLinkFrames,
    device, framesRead, framesOverLimit, List.filterMap_append, List.filterMap_map, Function.comp_def]
  simp (config := { failIfUnchanged := false }) [filterMap_none, filterMap_id]))

local notation "Shown" => publicStepSeen (p := p) shown linkLog link ipLog ip tcpLog tcp ordinary log ends

variable {shown linkLog link ipLog ip tcpLog tcp ordinary log ends}

/-- What the device part shows of no layer. -/
private theorem shown_none (dev : ∀ o ∈ shown, o.ofDevice) {β : Type} {f : PublicObservation p → Option β}
    (a : ∀ x, f (.received x) = none) (b : ∀ x, f (.overLimit x) = none) (c : ∀ x, f (.transmitted x) = none) :
    shown.filterMap f = [] :=
  List.filterMap_eq_nil_iff.mpr fun o here => by
    have := dev o here
    cases o <;> first | exact a _ | exact b _ | exact c _ | exact this.elim

theorem publicStepSeen_links (dev : ∀ o ∈ shown, o.ofDevice) : links Shown = link := by
  read_shown
  exact List.filterMap_eq_nil_iff.mp (shown_none dev (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
theorem publicStepSeen_linkSteps (dev : ∀ o ∈ shown, o.ofDevice) : linkSteps Shown = linkLog := by
  read_shown
  exact List.filterMap_eq_nil_iff.mp (shown_none dev (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
theorem publicStepSeen_ipSteps (dev : ∀ o ∈ shown, o.ofDevice) : ipSteps Shown = ipLog := by
  read_shown
  exact List.filterMap_eq_nil_iff.mp (shown_none dev (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
theorem publicStepSeen_tcpSteps (dev : ∀ o ∈ shown, o.ofDevice) : tcpSteps Shown = tcpLog := by
  read_shown
  exact List.filterMap_eq_nil_iff.mp (shown_none dev (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
theorem publicStepSeen_tcps (dev : ∀ o ∈ shown, o.ofDevice) : tcps Shown = tcp := by
  read_shown
  exact List.filterMap_eq_nil_iff.mp (shown_none dev (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
theorem publicStepSeen_udps (dev : ∀ o ∈ shown, o.ofDevice) : udps Shown = log := by
  read_shown
  exact List.filterMap_eq_nil_iff.mp (shown_none dev (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
theorem publicStepSeen_device : PublicObservation.device Shown = PublicObservation.device shown := by read_shown
theorem publicStepSeen_deviceLink : deviceLinkFrames Shown = deviceLinkFrames shown := by read_shown
theorem publicStepSeen_read : framesRead Shown = framesRead shown := by read_shown
theorem publicStepSeen_over : framesOverLimit Shown = framesOverLimit shown := by read_shown

theorem publicStepSeen_follows (dev : ∀ o ∈ shown, o.ofDevice) {m : PublicModel p} {next : PublicSourceHistory}
    {accepted : List PublicUdpOrdinalEntry}
    {owed : IpOwedPoint p.ip}
    (nextRun : next.ordinary = m.udp.ordinary ++ ordinary) (nextLog : next.log = m.udp.log ++ log)
    (ledgerKept : UdpLedgerKept m.accepted accepted) :
    m.Follows Shown { m with
      linkLog := m.linkLog ++ linkLog, linkEvents := m.linkEvents ++ link, ipLog := m.ipLog ++ ipLog
      ipEvents := m.ipEvents ++ ip, tcpLog := m.tcpLog ++ tcpLog, tcpEvents := m.tcpEvents ++ tcp, udp := next
      accepted, ended := m.ended ++ ends, owed } := by
  constructor
  · rfl
  all_goals try first | exact ledgerKept | exact UdpRowsMade.same
  all_goals try first | rw [nextRun] | rw [nextLog]
  all_goals
    congr 1; symm; read_shown
    exact List.filterMap_eq_nil_iff.mp (shown_none dev (fun _ => rfl) (fun _ => rfl) fun _ => rfl)

end Seen

/-- What the transports heard comes from their calls: with no record for TCP and nothing handed up, they heard
nothing. -/
theorem unheard_of_calls {shown : List (PublicObservation p)} (dev : ∀ o ∈ shown, o.ofDevice)
    {linkLog link ipLog ip tcpLog tcp ordinary log ends pair udp old n₁ n₂}
    (merged : Merge ipUpRouted n₁ n₂ pair tcp udp) (crossing : PublicUdpCrossing old log udp)
    (others : ∀ record ∈ arrivals pair, ipUpRouted.protocol record ≠ ok n₁) (silent : ups pair = []) :
    PublicUnheard (publicStepSeen (p := p) shown linkLog link ipLog ip tcpLog tcp ordinary log ends) := by
  obtain ⟨tcpUps, udpUps⟩ := merged.ups_nil silent
  refine ⟨?_, fun e here tells => ?_, fun t here => ?_⟩
  · rw [publicStepSeen_tcps dev]; exact merged.belows_first_nil others
  · rw [publicStepSeen_tcps dev] at here
    cases e with
    | up t => exact List.eq_nil_iff_forall_not_mem.mp tcpUps t (List.mem_filterMap.mpr ⟨_, here, rfl⟩)
    | _ => exact tells
  · rw [publicStepSeen_udps dev] at here
    exact List.eq_nil_iff_forall_not_mem.mp udpUps t (List.mem_filterMap.mpr ⟨_, crossing.model_mem here, rfl⟩)

/-- TCP has the interface's device MTU, by its own relation, and UDP keeps the payload sizes. -/
theorem PublicJoinedSince.synced {before : p.State} {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64}
    {clock : StackDriven.IpState p.ip → List IpEv → Prop}
    {heard takes : Prop} {after : p.State} {control : Control} {H}
    (joined : PublicJoinedSince m host T clock heard takes (publicView after control) H) (at_ : PublicPollAt p before m)
    (was : PublicSynced p before m) : PublicSynced p after m := by
  have sizes := joined.sizes at_ was.2
  obtain ⟨_, _, _, ⟨⟨_, _, ⟨⟨_, ⟨⟨⟨_, _, top, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := joined
  exact ⟨top.clock_inv.device_mtu_eq, sizes⟩

/-- The step of the model. Every event of the four layers comes from the one joined run
that passed `H`. `shown` is what the native step took from the device and wrote to it; a
frame past the receive limit is shown as such and is not in `H`. One step takes frames or
writes them, not both. Where it returned, Link is at its clock. What a transport heard in it marks the sockets
(`marks`), and their entries hold what the transports handed up (`written`). No transport asks IP for a SEND in it
(`unasked`). -/
theorem PublicJoinedSince.ran {before after : p.State} {m : PublicModel p}
    {clock : StackDriven.IpState p.ip → List IpEv → Prop} {heard takes : Prop} {control : Control} {H}
    (at_ : PublicPollAt p before m)
    (reached : PublicJoinedSince m (tcpAtMtu before.sockets.tcp.host m.base.mtu) before.ifaceState.stack.last_now clock heard takes (publicView after control) H)
    (unasked : ∀ {s h}, clock s h → NoUnitAbove h) (frame : PublicStepFrame before after m)
    (marks : SocketsMarked before.sockets ∨ heard ∨ outs H ≠ [] → SocketsMarked after.sockets)
    (written : EntriesTold m.base.mtu.val before.sockets after.sockets (outs H))
    {shown : List (PublicObservation p)} (dev : ∀ o ∈ shown, o.ofDevice)
    {device : List (PublicDeviceEvent p.D) → Prop} (native : device (PublicObservation.device shown))
    (frames : PublicObservation.deviceLinkFrames shown = framesOf H)
    (bypass : ∀ op, .transmitted (.fromIp op) ∈ shown → m.base.medium = .Ip)
    (oneWay : (came H).filterMap cameFrame = [] ∨ (downs H).filterMap wentFrame = [])
    (read : ∀ taken ∈ PublicObservation.framesRead shown,
      taken.length ≤ before.ifaceState.stack.link.receive_limit.val)
    (over : ∀ taken ∈ PublicObservation.framesOverLimit shown,
      before.ifaceState.stack.link.receive_limit.val < taken.length)
    (now : after.ifaceState.now = before.ifaceState.now := by rfl) :
    PublicPollRan p before after m device fun next => PublicSynced p after next ∧
      ipOwedOutputs next.ipLog = ipOwedOutputs m.ipLog ∧
      (∃ more, next.ipEvents = m.ipEvents ++ more ∧ clock after.ifaceState.stack.ip more) ∧
      ColdWildcardIngressLower next.base.link next.base.ipCfg [] [] [] publicInitialSix next.base.ipStart
        (unlimitedStack after.ifaceState.stack) next.linkLog next.linkEvents next.ipLog next.ipEvents ∧
      (takes → LinkPlaced m next.linkLog) := by
  obtain ⟨_, pairCrossed, ⟨netCrossed, ⟨link, ip, ⟨linkLog, ⟨linkRel, arp, placed⟩, linkStamped⟩, ⟨⟨ipLog, ⟨ipRel, sent⟩, ipStamped⟩, passedIp⟩, inner, _, cameLink,
    downLink, upIp, aboveIp, held, _⟩, rfl⟩, ⟨⟨tcp, udp, ⟨⟨tcpLog, ⟨tcpRel, texts, listeners⟩, tcpStamped⟩, noCall⟩,
      ⟨udpSince, noUdp⟩, merged⟩, hears⟩,
      outer, _,
      cameNet, downNet, outNet,
    _⟩ := reached
  obtain ⟨next, log, accepted, ends, owing, q, tagged, ⟨ordinary, nextRun, _⟩, nextLog, quiet, crossing, ledger, owes, read_,
    logged, st, aligned, ledgerKept, noUdpCall⟩ := udpSince
  have settled : losts netCrossed = [] := by
    rcases held with none_ | ⟨⟨t, n, b, t', run⟩, -⟩
    · exact none_
    · exact absurd run (LinkLayerTop.arrive_ne_held (s := t) (s' := t') (now := n) b)
  rw [came_unlesson] at cameNet
  rw [downs_unlesson] at downNet
  have linkFrames : linkDeviceFrames link = framesOf H := by
    rw [← framesOf_link]
    rcases oneWay with wrote | took
    · rw [framesOf_wrote wrote, framesOf_wrote (by rw [← cameLink, ← cameNet]; exact wrote), downNet, downLink]
    · rw [framesOf_took took, framesOf_took (by rw [← downLink, ← downNet]; exact took), cameNet, cameLink]
  have passed : LinkedRecords (unlesson ipLessonCall ipLessonAnswer ip) pairCrossed := by
    constructor
    · rw [← outer.up, ups_unlesson, ups_unlesson, ← upIp, outs_of_losts _ settled]
    · rw [← outer.down, aboves_unlesson, aboves_unlesson, aboveIp]
  have told {seen : List (PublicObservation p)} (calls : ¬ heard → outs H = [] → PublicUnheard seen) :
      SocketsMarked before.sockets ∨ ¬ PublicUnheard seen → SocketsMarked after.sockets := fun was =>
    marks (was.imp_right fun loud => by
      by_contra neither
      obtain ⟨still, silent⟩ := not_or.mp neither
      exact loud (calls still (not_not.mp silent)))
  rw [outNet] at written
  obtain ⟨tcpReports, udpErrors⟩ := written.merged merged
  have linkKept := m.base.link.m₁.kept linkRel.1.1
  obtain ⟨crossedBefore, Hbefore, wasCrossing, wasRead, wasLinked, wasMerged, wasAnswered⟩ := at_.crossed.upper
  have answered : StackAccept.Answered pairCrossed := .of_merge merged noCall.2 noUdp.2 fun asked here => by
    have there : .request asked ∈ aboves (unlesson ipLessonCall ipLessonAnswer ip) :=
      passed.down ▸ List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨_, here, rfl⟩, rfl⟩
    rw [aboves_unlesson] at there
    exact (unasked passedIp).2 asked (mem_aboves.mp (List.mem_of_mem_filter there))
  refine ⟨{ m with
      linkLog := m.linkLog ++ linkLog, linkEvents := m.linkEvents ++ link, ipLog := m.ipLog ++ ipLog
      ipEvents := m.ipEvents ++ ip, tcpLog := m.tcpLog ++ tcpLog, tcpEvents := m.tcpEvents ++ tcp, udp := next
      accepted, ended := m.ended ++ ends, owed := ⟨after.ifaceState.stack.ip⟩ },
    publicStepSeen shown linkLog link ipLog ip tcpLog tcp ordinary log ends,
    publicStepSeen_follows dev nextRun nextLog ledgerKept,
    ?_, ?_, ?_, ?_, ?_, frame.limit,
    ⟨.of_normal frame.changed (congrArg (·.addressing) frame.context)
      (by rw [publicStepSeen_ipSteps dev]; exact ipRel.2.extract)
      (by rw [publicStepSeen_linkSteps dev]; exact linkRel.1.2.extract)
      (by rw [publicStepSeen_udps dev]; exact ⟨_, crossing⟩)
      (by rw [publicStepSeen_tcps dev]; exact noCall.noUser) (by rw [publicStepSeen_udps dev]; exact quiet)
      (by rw [publicStepSeen_udps dev]; exact noUdpCall)
      (told fun still silent => unheard_of_calls dev merged crossing
        (fun record here isTcp => still (hears.arrivals record here isTcp)) (outNet.symm.trans silent)),
      by rwa [publicStepSeen_tcps dev], ⟨_, by rwa [publicStepSeen_udps dev], udpErrors⟩,
      by rw [publicStepSeen_tcpSteps dev, publicStepSeen_tcps dev, publicStepSeen_ipSteps dev, publicStepSeen_linkSteps dev]
         exact at_.crossed.segments_placed linkKept ipRel.1.kept tcpRel.1.1 inner.records passed merged noCall.2.refused
           (.inl (unasked passedIp)),
      by
        rw [publicStepSeen_tcpSteps dev]
        exact .since frame.synced.1 texts listeners⟩,
    ⟨?_, listeners.micros, linkStamped, ipStamped, tcpStamped⟩, ?_, frame.synced, ?_⟩
  · rw [publicStepSeen_device]; exact native
  · rw [publicStepSeen_links dev, publicStepSeen_deviceLink, linkFrames, frames]
  · intro op here
    exact bypass op (by simpa [publicStepSeen] using here)
  · rw [publicStepSeen_read]; exact read
  · rw [publicStepSeen_over]; exact over
  · have read := frame.timeRead
    rw [now] at read
    exact Library.ok_inj (read.symm.trans at_.lower.timeRead)
  · have ipNow : after.ifaceState.stack.ip.host.now.val ≤ callTime after.ifaceState.stack.last_now := by
      rw [(callTime_eq_val_of_le_max_instant frame.maxTime).2.2]; exact frame.ready.ipClock
    constructor
    · exact frame.lower at_.lower ⟨linkRel.1.1, ipRel.1, ipNow⟩ linkRel.1.2.extract inner.records ipRel.2.extract arp
    · unfold PublicTcpReached; rw [frame.synced.tcp_at_mtu]; exact tcpRel
    · exact ⟨PublicSourceHistory.OnRows.carrier ⟨logged, q, tagged, st⟩ frame.table aligned.source_positions,
        ⟨q, tagged, st, aligned⟩, ⟨owing, ledger, owes⟩, frame.rooms, frame.queues.queues at_.udp.queues,
        ledgerKept.order at_.udp.order⟩
    · exact ⟨⟨linkKept, ipRel.1.kept, LinkedRecords.append at_.crossed.lower.linked inner.records⟩, ipRel.1.kept,
        tcpRel.1.1, st.kept.toKept,
        _, _, by rw [nextLog]; exact wasCrossing.append crossing, at_.endsRead nextLog aligned wasRead read_,
        by rw [unlesson_append]; exact LinkedRecords.append wasLinked passed, Merge.append wasMerged merged,
        wasAnswered.append ⟨answered, noCall.2, noUdp.2⟩⟩
    · exact .inl frame.synced
    · exact linkRel.2
  · exact ⟨sent, ⟨ip, rfl, passedIp⟩, ⟨linkRel.1.1, ipRel.1,
      by rw [(callTime_eq_val_of_le_max_instant frame.maxTime).2.2]; exact frame.ready.ipClock⟩, placed⟩

#print axioms PublicPollAt.joined
#print axioms PublicJoinedSince.synced
#print axioms PublicJoinedSince.ran

end StackGlue.Poll
