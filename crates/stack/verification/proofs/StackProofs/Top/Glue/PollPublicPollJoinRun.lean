import LinkLayer.Top.LimitKept
import StackProofs.Top.Glue.PollAppliedHeldQuiet
import StackProofs.Top.Glue.PollLinkAddressesKept
import StackProofs.Top.Glue.PollPublicPollJoinKept
import StackProofs.Top.Glue.PollPublicPollJoinSince
import StackProofs.Top.Glue.PollPublicPollJoinParts
import StackProofs.Top.Glue.PollPublicPollJoinReportsJoined
import StackProofs.Top.Glue.PollSegmentsPlacedStep
import StackProofs.Top.Glue.StepInside

/-! # From the joined layers to one step of the model

A native step becomes a call of the joined layers. `PublicPollAt.joined` starts them at
the state before it, and `PublicJoinedOver.ran` reads the step of the model off the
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
  · exact ⟨lt_of_le_of_lt at_.lower.ready.any_limit.linkClock cap,
      at_.lower.arp.at_link eth (by cases (unlimitedStack state.ifaceState.stack).link; rfl) related⟩
  · have exactTime := m.base.linkClock.atTarget_clock stage
    have bound : target.val < U64.max := by rw [called] at early; exact lt_of_le_of_lt early cap
    exact ⟨by rw [exactTime]; exact bound, at_.lower.arp.at_link eth
      (by rw [exactTime]; exact m.base.ethernet_atTarget eth _ _) related⟩

/-- UDP where a step starts: nothing has passed yet, and its history is the model's. -/
theorem PublicPollAt.udpSince {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m) :
    ∃ owing q tagged, PublicUdpAt m state.sockets.udp.udp [] m.udp [] m.accepted [] owing q tagged := by
  obtain ⟨q, tagged, st, aligned⟩ := at_.udp.aligned
  obtain ⟨owing, ledger, owes, told⟩ := at_.udp.ledger
  exact ⟨owing, q, tagged, ⟨[], by simp⟩, by simp, rfl, .nil, by simpa using ledger, by simpa using told, owes, .nil,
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

/-- The joined layers where nothing has passed yet. -/
theorem publicJoined_start {links : p.link.State → List PollLinkEv → Prop} {ips : StackDriven.IpState p.ip → List IpEv → Prop}
    {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {heard : Prop}
    {s : Joined p.link p.ip p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr} (link : links s.lower.lower [])
    (ip : ips s.lower.upper [])
    (tcp : PublicTcpSince m host T s.upper.first []) (udp : PublicUdpSince m s.upper.second []) :
    PublicJoinedAs links ips m host T heard s [] :=
  ⟨[], [], ⟨[], ⟨[], [], link, ip, Linked.nil, rfl, rfl, rfl, rfl, rfl, .inl rfl, KeepsDeferrals.nil⟩, rfl⟩,
    ⟨⟨[], [], tcp, udp, .nil⟩, fromBelow_nil⟩, Linked.nil, rfl, rfl, rfl, rfl, rfl, .inl rfl, KeepsDeferrals.nil⟩

/-- IP at the state a step starts from. -/
theorem PublicPollAt.ip_at {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m) :
    IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart state.ifaceState.stack.ip m.ipLog m.ipEvents :=
  at_.lower.lower.elim (·.ip) (·.ip)

/-- Nothing has passed yet at the state a step starts from, whatever the step has of Link. -/
theorem PublicPollAt.joined_over {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) {clock : StackDriven.IpState p.ip → List IpEv → Prop}
    (ready : clock state.ifaceState.stack.ip []) (control : Control) {T : U64} {heard : Prop}
    {links : p.link.State → List PollLinkEv → Prop} {link : p.link.State} (rests : links link []) :
    PublicJoinedOver links m (tcpAtMtu state.sockets.tcp.host m.base.mtu) T clock heard
      { publicView state control with lower := { (publicView state control).lower with lower := link } } [] :=
  publicJoined_start rests ⟨LayerTimed.start ⟨⟨at_.ip_at, .refl⟩, rfl⟩, ready⟩ (at_.tcp.since synced T)
    ⟨⟨_, _, _, _, at_.udpSince⟩, .nil⟩

/-- Link where a step starts, at the clock its log came to. -/
theorem PublicPollAt.link_since {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m) {T : U64} {takes : Prop} :
    ∃ link, PublicLinkFrom m state link ∧
      (PublicTurnReady p state m → link = (unlimitedStack state.ifaceState.stack).link) ∧ PublicLinkSince m T takes link [] := by
  obtain ⟨link, from_, native, rel⟩ : ∃ link, PublicLinkFrom m state link ∧
      (PublicTurnReady p state m → link = (unlimitedStack state.ifaceState.stack).link) ∧
      m.base.link.Rel₁ link m.linkLog m.linkEvents := by
    by_cases turn : PublicTurnReady p state m
    · exact ⟨_, .inl rfl, fun _ => rfl, turn.lower.link⟩
    · rcases at_.lower.lower with staged | aligned
      · exact ⟨_, .inr ⟨_, staged.link, staged.targetTime, rfl⟩, (turn · |>.elim),
          m.base.linkClock.at_target staged.link⟩
      · exact ⟨_, .inl rfl, fun _ => rfl, aligned.link⟩
  exact ⟨link, from_, native,
    LayerTimed.start ⟨⟨⟨rel, .refl⟩, at_.linkLeft⟩, at_.link_arp_at from_ rel, fun _ => .same rfl⟩⟩

/-- Nothing has passed yet at the state a step starts from. -/
theorem PublicPollAt.joined {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) {clock : StackDriven.IpState p.ip → List IpEv → Prop}
    (ready : clock state.ifaceState.stack.ip []) (control : Control) {T : U64} {heard takes : Prop} :
    ∃ link, PublicLinkFrom m state link ∧
      (PublicTurnReady p state m → link = (unlimitedStack state.ifaceState.stack).link) ∧
      PublicJoinedSince m (tcpAtMtu state.sockets.tcp.host m.base.mtu) T clock heard takes
        { publicView state control with lower := { (publicView state control).lower with lower := link } } [] :=
  have ⟨link, from_, native, since⟩ := at_.link_since
  ⟨link, from_, native, at_.joined_over synced ready control since⟩

/-- What a step leaves that the four layers do not say: the facts of the interface and
the socket tables. Each is read off the native call. -/
structure PublicStepFrame (before after : p.State) (m : PublicModel p) : Prop where
  ready : LowerStackReady after.ifaceState.stack
  sources : StackUdpAddressValidity after.ifaceState.stack
  anyIpCopied : (addressListsOf after.ifaceState.stack.addresses).any_ip = after.ifaceState.stack.ip.host.config.any_ip
  sizesCopied : PayloadsAt m.base.mtu.val after.ifaceState.stack.sizes
  medium : after.ifaceState.stack.link.medium = before.ifaceState.stack.link.medium
  bare : after.ifaceState.stack.link.medium = .Ip → after.ifaceState.stack.lookups = .Last
  marked : StackConfigGenMarked after.ifaceState.stack.config_gen
  maxTime : after.ifaceState.stack.last_now.val ≤ U64.max / 1000
  timeRead : fictionet_core.Time.as_millis after.ifaceState.now = ok after.ifaceState.stack.last_now
  installed : InstalledRoutesFrom after.ifaceState m.applied
  limit : after.ifaceState.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit
  changed : after.ifaceState.changed = before.ifaceState.changed
  context : after.ifaceState.cx = before.ifaceState.cx
  link {P : U64 → p.link.State → Prop} (keeps : LinkKeeps P)
    (stands : P before.ifaceState.stack.last_now before.ifaceState.stack.link) :
    P after.ifaceState.stack.last_now after.ifaceState.stack.link
  table : UdpSocketOccupiedTable p.udp after.sockets.udp m.udpRows
  rooms : UdpRoomsMade p.udp after.sockets.udp
  synced : PublicSynced p after m

/-- What a step at the time `T` leaves of Link: its log grew by `es` while `h` passed. -/
structure PublicLinkLeft (m : PublicModel p) (T : U64) (after : p.Iface) (es : List LinkConfigEv) (h : List PollLinkEv) : Prop where
  related : ∃ s, m.base.link.Rel₁ s (m.linkLog ++ es) (m.linkEvents ++ h)
  lower {l : List IpNativeRoutedEv} {events : List IpEv}
    (ip : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart after.stack.ip l events)
    (clock : after.stack.ip.host.now.val ≤ callTime after.stack.last_now) :
    ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      (unlimitedStack after.stack) m.linkTarget (m.linkLog ++ es) (m.linkEvents ++ h) l events
  normal : ∀ e ∈ es, LinkEvNormal e
  left : LinkLeftOnly m.base.medium m.base.linkCfg m.base.link.r₁ (m.linkLog ++ es) (m.linkEvents ++ h)
  arp : PublicArpRecorded p after { m with linkLog := m.linkLog ++ es }
  stamped : Stamped m.linkRules m.linkLog T (m.linkLog ++ es)

/-- Link where the layers left it, at its clock. -/
theorem PublicLinkSince.left {m : PublicModel p} {T : U64} {takes : Prop} {after : p.Iface} {h : List PollLinkEv}
    (since : PublicLinkSince m T takes (unlimitedStack after.stack).link h) :
    ∃ es, PublicLinkLeft m T after es h ∧
      m.base.link.Rel₁ (unlimitedStack after.stack).link (m.linkLog ++ es) (m.linkEvents ++ h) ∧
      (takes → LinkPlaced m (m.linkLog ++ es)) :=
  let ⟨es, ⟨rel, arp, placed⟩, stamped⟩ := since
  ⟨es, {
    related := ⟨_, rel.1.1⟩
    lower := fun ip clock => .inr ⟨rel.1.1, ip, clock⟩
    normal := rel.1.2.extract
    left := rel.2
    arp := .of_aligned (m := { m with linkLog := m.linkLog ++ es, linkEvents := m.linkEvents ++ h }) rel.1.1 fun eth => (arp eth).2
    stamped }, rel.1.1, placed⟩

/-- The same, with where Link gave places away. -/
theorem PublicLinkSince.remains {m : PublicModel p} {T : U64} {takes : Prop} {after : p.Iface} {h : List PollLinkEv}
    (since : PublicLinkSince m T takes (unlimitedStack after.stack).link h) :
    ∃ es, PublicLinkLeft m T after es h ∧ ∀ next : PublicModel p, next.base = m.base → next.linkLog = m.linkLog ++ es →
      next.linkEvents = m.linkEvents ++ h → takes → LinkPlaced m next.linkLog :=
  let ⟨es, left, _, placed⟩ := since.left
  ⟨es, left, fun _ _ log _ => log ▸ placed⟩

/-- Link and IP at the logs a step of the poll made, with what the step leaves of the interface. -/
theorem PublicStepFrame.lower {before after : p.State} {m : PublicModel p} (frame : PublicStepFrame before after m)
    (at_ : PublicLowerReached p before.ifaceState m) {linkLog : List LinkConfigEv} {link : List PollLinkEv}
    {ipLog : List IpNativeRoutedEv} {ip : List IpEv} {T : U64} {tcpLog tcpEvents udp accepted ended}
    (left : PublicLinkLeft m T after.ifaceState linkLog link)
    (native : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart after.ifaceState.stack.ip (m.ipLog ++ ipLog)
      (m.ipEvents ++ ip)) (linked : LinkedRecords link ip) (quiet : ∀ e ∈ ipLog, IpEvSetsNothing e) :
    PublicLowerReached p after.ifaceState { m with
      linkLog := m.linkLog ++ linkLog, linkEvents := m.linkEvents ++ link, ipLog := m.ipLog ++ ipLog
      ipEvents := m.ipEvents ++ ip, tcpLog, tcpEvents, udp, accepted, ended, owed := ⟨after.ifaceState.stack.ip⟩ } :=
  have lower := left.lower native (by
    rw [(callTime_eq_val_of_le_max_instant frame.maxTime).2.2]; exact frame.ready.ipClock)
  { frame with
    lower
    medium := frame.medium.trans at_.medium
    called := frame.link linkCalled_calls.toLinkKeeps at_.called
    deviceMtu := (congrArg (·.device_ip_mtu) frame.context).trans at_.deviceMtu
    owed := ⟨rfl⟩
    held := .quiet (m := m) at_ (target := m.linkTarget) lower (frame.link (held4_keeps _) rfl) left.normal linked quiet
      frame.context frame.changed
    arp := left.arp }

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
    exact absurd (List.mem_filterMap.mpr ⟨_, crossing.model_mem here, rfl⟩ : t ∈ ups udp) (List.eq_nil_iff_forall_not_mem.mp udpUps t)

/-- What the four layers did in one step: what each of them logged and passed, and what the transports passed together. -/
structure PublicStepDone (p : PublicProfile) where
  linkLog : List LinkConfigEv
  link : List PollLinkEv
  ipLog : List IpNativeRoutedEv
  ip : List IpEv
  tcpLog : List TcpLayerTopJoin.TcpSettleEv
  tcp : List TcpLayerTopJoin.LayerEvSettle
  /-- UDP's history after the step, its events and its log in the step, and what it accepted and ended. -/
  udp : PublicSourceHistory
  ordinary : List RetainedUdpEvent
  log : PublicUdpLog
  accepted : List PublicUdpOrdinalEntry
  ends : List (Nat × UdpOutcome)
  items : List PublicUdpHistoryItem
  pair : List (Ev PollIpUp (layer.Either TcpLayerTop.Ab Ab) (layer.Either layer.NoUnit layer.NoUnit)
    (layer.Either TcpLayerTop.Ur Ur) (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) PollIpRefusal
    (layer.Either TcpLayerTopJoin.TcpSettleCall PublicUdpQuestion)
    (layer.Either TcpLayerTopJoin.TcpSettleAnswer PublicUdpAnswer) fictionet_interface_datagrams.SendRefusal)

/-- TCP has the device MTU of its history. -/
theorem TcpSinceRel.device_mtu {mem laws cfg key cookieKey mtu start began log events}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (rel : TcpSinceRel mem laws cfg key cookieKey mtu start began host log events) : host.device_mtu = mtu :=
  let ⟨⟨⟨_, _, top, _⟩, _⟩, _⟩ := rel
  top.clock_inv.device_mtu_eq

namespace PublicStepDone

variable (done : PublicStepDone p)

/-- The model after it, with IP as the step left it. -/
def next (m : PublicModel p) (ip : StackDriven.IpState p.ip) : PublicModel p := { m with
  linkLog := m.linkLog ++ done.linkLog, linkEvents := m.linkEvents ++ done.link, ipLog := m.ipLog ++ done.ipLog
  ipEvents := m.ipEvents ++ done.ip, tcpLog := m.tcpLog ++ done.tcpLog, tcpEvents := m.tcpEvents ++ done.tcp, udp := done.udp
  accepted := done.accepted, ended := m.ended ++ done.ends, owed := ⟨ip⟩ }

/-- What it shows, after what the device shows. -/
def seen (shown : List (PublicObservation p)) : List (PublicObservation p) :=
  publicStepSeen shown done.linkLog done.link done.ipLog done.ip done.tcpLog done.tcp done.ordinary done.log done.ends

/-- Each layer went on so at the time `T`, from the model `m` and the TCP host `host` to the state `after`, and took what the
layer beside it passed. The transports gave IP at most one SEND. -/
structure Stands (m : PublicModel p) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64) (after : p.State) : Prop where
  link : PublicLinkLeft m T after.ifaceState done.linkLog done.link
  ip : PublicIpStayed m after.ifaceState.stack.ip (m.ipLog ++ done.ipLog) (m.ipEvents ++ done.ip)
  ipStamped : PublicIpAt m T (m.ipLog ++ done.ipLog)
  tcp : TcpSinceRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey
    m.base.mtu host m.tcpLog after.sockets.tcp.host (m.tcpLog ++ done.tcpLog) (m.tcpEvents ++ done.tcp)
  tcpStamped : Stamped m.tcpRules m.tcpLog T (m.tcpLog ++ done.tcpLog)
  tcpCalls : NoCallAbove done.tcp
  udp : ∃ owing q tagged,
    PublicUdpAt m after.sockets.udp.udp done.items done.udp done.log done.accepted done.ends owing q tagged
  ordinary : done.udp.ordinary = m.udp.ordinary ++ done.ordinary
  udpAnswered : StackAccept.Answered done.items
  merged : Merge (Bl := PollIpUp) ipUpRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL done.pair done.tcp done.items
  lower : LinkedRecords done.link done.ip
  upper : LinkedRecords (unlesson ipLessonCall ipLessonAnswer done.ip) done.pair
  answered : StackAccept.Answered done.pair
  one : NoUnitAbove done.ip ∨ OneSend m.base.ipCfg.mtu.val done.pair

variable {done}

/-- TCP still has the interface's device MTU. -/
theorem Stands.synced {after : p.State} {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64}
    (stands : done.Stands m host T after) : PublicSynced p after m := stands.tcp.device_mtu

/-- **The step of the model.** `shown` is what the native step took from the device and wrote to it; a frame past the receive limit
is shown as such and passed no layer. What a transport heard marks the sockets (`told`), and their entries hold what the
transports handed up (`written`). -/
theorem Stands.ran {before after : p.State} {m : PublicModel p}
    (stands : done.Stands m (tcpAtMtu before.sockets.tcp.host m.base.mtu) before.ifaceState.stack.last_now after)
    (at_ : PublicPollAt p before m) (inside : m.Inside m.ipLog → m.Inside (m.ipLog ++ done.ipLog))
    (frame : PublicStepFrame before after m)
    (sameClock : after.ifaceState.stack.last_now = before.ifaceState.stack.last_now)
    {shown : List (PublicObservation p)} (dev : ∀ o ∈ shown, o.ofDevice)
    (told : SocketsMarked before.sockets ∨ ¬ PublicUnheard (done.seen shown) → SocketsMarked after.sockets)
    (written : EntriesTold before.sockets after.sockets (ups done.pair))
    {device : List (PublicDeviceEvent p.D) → Prop} (native : device (PublicObservation.device shown))
    (frames : PublicObservation.deviceLinkFrames shown = linkDeviceFrames done.link)
    (bypass : ∀ op, .transmitted (.fromIp op) ∈ shown → m.base.medium = .Ip)
    (read : ∀ taken ∈ PublicObservation.framesRead shown, taken.length ≤ before.ifaceState.stack.link.receive_limit.val)
    (over : ∀ taken ∈ PublicObservation.framesOverLimit shown,
      before.ifaceState.stack.link.receive_limit.val < taken.length) :
    PublicPollRan p before after m device (· = done.next m after.ifaceState.stack.ip) := by
  obtain ⟨left, ⟨ipRel, -⟩, ipStamped, ⟨tcpRel, texts, listeners⟩, tcpStamped, tcpCalls, ⟨owing, q, tagged, since⟩, ordinary,
    udpAnswered, merged,
    lower, upper, answered, one⟩ := stands
  obtain ⟨-, nextLog, quiet, crossing, ledger, longTold, owes, read_, logged, st, aligned, ledgerKept, noUdpCall⟩ := since
  obtain ⟨tcpReports, udpErrors⟩ := written.merged merged tcpCalls
  have linkKept := m.base.link.m₁.kept left.related.choose_spec
  obtain ⟨crossedBefore, Hbefore, wasCrossing, wasRead, wasLinked, wasMerged, wasAnswered⟩ := at_.crossed.upper
  refine ⟨done.next m after.ifaceState.stack.ip, done.seen shown, publicStepSeen_follows dev ordinary nextLog ledgerKept,
    ?_, ?_, ?_, ?_, ?_, frame.limit,
    ⟨.of_normal frame.changed (congrArg (·.asked) frame.context)
      (by rw [seen, publicStepSeen_ipSteps dev]; exact ipRel.2.extract)
      (by rw [seen, publicStepSeen_linkSteps dev]; exact left.normal)
      (by rw [seen, publicStepSeen_udps dev]; exact ⟨_, crossing⟩)
      (by rw [seen, publicStepSeen_tcps dev]; exact tcpCalls.noUser) (by rw [seen, publicStepSeen_udps dev]; exact quiet)
      (by rw [seen, publicStepSeen_udps dev]; exact noUdpCall) told,
      by rwa [seen, publicStepSeen_tcps dev], ⟨_, by rwa [seen, publicStepSeen_udps dev], udpErrors⟩,
      by rw [seen, publicStepSeen_tcpSteps dev, publicStepSeen_tcps dev, publicStepSeen_ipSteps dev, publicStepSeen_linkSteps dev]
         exact at_.crossed.segments_placed linkKept ipRel.1.kept tcpRel.1.1 lower upper merged tcpCalls.2.refused one,
      by rw [seen, publicStepSeen_tcpSteps dev]; exact .since frame.synced texts listeners⟩,
    ⟨sameClock, listeners.micros, left.stamped, ipStamped, tcpStamped⟩, ?_, rfl⟩
  · rw [seen, publicStepSeen_device]; exact native
  · rw [seen, publicStepSeen_links dev, publicStepSeen_deviceLink, frames]
  · intro op here
    exact bypass op (by simpa [seen, publicStepSeen] using here)
  · rw [seen, publicStepSeen_read]; exact read
  · rw [seen, publicStepSeen_over]; exact over
  · constructor
    · exact frame.lower at_.lower left ipRel.1 lower ipRel.2.extract
    · show TcpLeftRel _ _ _ _ _ _ (tcpAtMtu after.sockets.tcp.host m.base.mtu) _ _
      rw [frame.synced.tcp_at_mtu]; exact tcpRel
    · exact ⟨PublicSourceHistory.OnRows.carrier ⟨logged, q, tagged, st⟩ frame.table aligned.source_positions,
        ⟨q, tagged, st, aligned⟩, ⟨owing, ledger, owes, longTold⟩, frame.rooms,
        ledgerKept.order at_.udp.order⟩
    · exact ⟨⟨linkKept, ipRel.1.kept, LinkedRecords.append at_.crossed.lower.linked lower⟩, ipRel.1.kept,
        tcpRel.1.1, st.kept.toKept, inside at_.crossed.inside,
        _, _, by rw [next, nextLog]; exact wasCrossing.append crossing, at_.endsRead nextLog aligned wasRead read_,
        by rw [next, unlesson_append]; exact LinkedRecords.append wasLinked upper, Merge.append wasMerged merged,
        wasAnswered.append ⟨answered, tcpCalls.2, udpAnswered,
          StackAccept.refusedSends_interleave merged answered tcpCalls.2 udpAnswered (one_request one upper)⟩⟩
    · exact .inl frame.synced
    · exact left.left

end PublicStepDone

/-- TCP has the interface's device MTU, by its own relation. -/
theorem PublicJoinedOver.synced {links : p.link.State → List PollLinkEv → Prop} {m : PublicModel p}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64}
    {clock : StackDriven.IpState p.ip → List IpEv → Prop}
    {heard : Prop} {after : p.State} {link : p.link.State} {control : Control} {H}
    (joined : PublicJoinedOver links m host T clock heard
      { publicView after control with lower := { (publicView after control).lower with lower := link } } H) :
    PublicSynced p after m := by
  obtain ⟨_, _, _, ⟨⟨_, _, ⟨⟨_, rel, _⟩, _⟩, _⟩, _⟩, _⟩ := joined
  exact rel.device_mtu

/-- What the four layers did is read off the one joined run that passed `H`. `Left` is what the step knows of what it leaves of
Link. No transport asks IP for a SEND in it (`unasked`), and IP's clock is not past `T` after it. -/
theorem PublicJoinedOver.done {links : p.link.State → List PollLinkEv → Prop} {after : p.State} {m : PublicModel p}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {clock : StackDriven.IpState p.ip → List IpEv → Prop}
    {heard : Prop}
    {link : p.link.State} {control : Control} {H} {Left : List LinkConfigEv → List PollLinkEv → Prop}
    (reached : PublicJoinedOver links m host T clock heard
      { publicView after control with lower := { (publicView after control).lower with lower := link } } H)
    (remains : ∀ {h}, links link h → ∃ es, PublicLinkLeft m T after.ifaceState es h ∧ Left es h)
    (unasked : ∀ {s h}, clock s h → NoUnitAbove h) (early : after.ifaceState.stack.ip.host.now.val ≤ callTime T) :
    ∃ done : PublicStepDone p, done.Stands m host T after ∧ Left done.linkLog done.link ∧
      clock after.ifaceState.stack.ip done.ip ∧ NoCallAbove done.items ∧ ups done.pair = outs H ∧
      (∀ record ∈ arrivals done.pair, ipUpRouted.protocol record = ok fictionet_layer_tcp.PROTOCOL → heard) ∧
      ((came H).filterMap cameFrame = [] ∨ (downs H).filterMap wentFrame = [] → linkDeviceFrames done.link = framesOf H) ∧
      ∀ e ∈ done.ipLog, StackAccept.insideOnly e = true → m.Apart := by
  obtain ⟨_, pairCrossed, ⟨netCrossed, ⟨link, ip, since, ⟨⟨ipLog, ipRel, ipStamped⟩, passedIp⟩, inner, _, cameLink,
    downLink, upIp, aboveIp, held, _⟩, rfl⟩, ⟨⟨tcp, udp, ⟨⟨tcpLog, tcpRel, tcpStamped⟩, noCall⟩,
      ⟨udpSince, noUdp⟩, merged⟩, hears⟩, outer, _, cameNet, downNet, outNet, _⟩ := reached
  obtain ⟨linkLog, left, known⟩ := remains since
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := udpSince
  obtain ⟨ordinary, nextRun⟩ := id at_.run
  have settled : losts netCrossed = [] := by
    rcases held with none_ | ⟨⟨t, n, b, t', run⟩, -⟩
    · exact none_
    · exact absurd run (LinkLayerTop.arrive_ne_held (s := t) (s' := t') (now := n) b)
  rw [came_unlesson] at cameNet
  rw [downs_unlesson] at downNet
  have passed : LinkedRecords (unlesson ipLessonCall ipLessonAnswer ip) pairCrossed := by
    constructor
    · rw [← outer.up, ups_unlesson, ups_unlesson, ← upIp, outs_of_losts _ settled]
    · rw [← outer.down, aboves_unlesson, aboves_unlesson, aboveIp]
  have answered : StackAccept.Answered pairCrossed :=
    .of_merge merged noCall.2 noUdp.2 ((unasked passedIp).no_request passed)
  refine ⟨⟨linkLog, link, ipLog, ip, tcpLog, tcp, next, ordinary, log, accepted, ends, udp, pairCrossed⟩,
    ⟨left, ipRel.stayed, .of_clock ipStamped ipRel.1.2.extract (ipRel.1.1.clock early), tcpRel, tcpStamped, noCall,
      ⟨owing, q, tagged, at_⟩, nextRun, noUdp.2, merged, inner.records, passed,
      answered, .inl (unasked passedIp)⟩, known, passedIp, noUdp, outNet.symm, hears.arrivals, fun oneWay => ?_,
    fun e here => (ipRel.1.2.extract e here).2.2⟩
  rw [← framesOf_link]
  rcases oneWay with wrote | took
  · rw [framesOf_wrote wrote, framesOf_wrote (by rw [← cameLink, ← cameNet]; exact wrote), downNet, downLink]
  · rw [framesOf_took took, framesOf_took (by rw [← downLink, ← downNet]; exact took), cameNet, cameLink]

/-- The step of the model. Every event of the four layers comes from the one joined run
that passed `H`. One step takes frames or writes them, not both. What a transport heard in it marks the sockets
(`marks`), and their entries hold what the transports handed up (`written`). No transport asks IP for a SEND in it
(`unasked`). `remains` says what the step leaves of Link, and `placed` what else is known of the model for it. -/
theorem PublicJoinedOver.ran {links : p.link.State → List PollLinkEv → Prop} {before after : p.State} {m : PublicModel p}
    {clock : StackDriven.IpState p.ip → List IpEv → Prop} {heard : Prop} {link : p.link.State} {control : Control} {H}
    {placed : PublicModel p → Prop} (at_ : PublicPollAt p before m)
    (reached : PublicJoinedOver links m (tcpAtMtu before.sockets.tcp.host m.base.mtu) before.ifaceState.stack.last_now clock heard
      { publicView after control with lower := { (publicView after control).lower with lower := link } } H)
    (remains : ∀ {h}, links link h → ∃ es, PublicLinkLeft m before.ifaceState.stack.last_now after.ifaceState es h ∧
      ∀ next : PublicModel p, next.base = m.base → next.linkLog = m.linkLog ++ es → next.linkEvents = m.linkEvents ++ h →
        placed next)
    (unasked : ∀ {s h}, clock s h → NoUnitAbove h) (frame : PublicStepFrame before after m)
    (marks : SocketsMarked before.sockets ∨ heard ∨ outs H ≠ [] → SocketsMarked after.sockets)
    (written : EntriesTold before.sockets after.sockets (outs H))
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
      IpNativeUnifiedRel next.base.ipCfg [] [] [] publicInitialSix next.base.ipStart after.ifaceState.stack.ip next.ipLog
        next.ipEvents ∧ placed next := by
  have sameClock : after.ifaceState.stack.last_now = before.ifaceState.stack.last_now := by
    have read := frame.timeRead
    rw [now] at read
    exact Library.ok_inj (read.symm.trans at_.lower.timeRead)
  obtain ⟨done, stands, known, passedIp, -, out, hears, linkFrames, apart⟩ := reached.done remains unasked (by
    rw [← sameClock]
    exact frame.ready.ipClock.trans_eq
      ((congrArg (·.val) (callNow_eq_of_le_max_instant_ms frame.maxTime).2).symm.trans (callNow_val _)))
  refine PublicPollRan.weaken (stands.ran at_ (fun was => was.turn at_.ip_at stands.ip stands.ipStamped apart
    fun _ asked => ((unasked passedIp).not_asked asked).elim) frame sameClock dev (fun was => marks (was.imp_right fun loud => ?_))
      (out ▸ written)
    native (frames.trans (linkFrames oneWay).symm) bypass read over) (fun _ took => took) ?_
  · by_contra neither
    obtain ⟨still, silent⟩ := not_or.mp neither
    obtain ⟨_, _, _, since⟩ := stands.udp
    exact loud (unheard_of_calls dev stands.merged since.crossing (fun record here isTcp => still (hears record here isTcp))
      (out.trans (not_not.mp silent)))
  · rintro _ - - rfl
    exact ⟨frame.synced, ipOwedOutputs_congr stands.ip.2, ⟨_, rfl, passedIp⟩, stands.ip.1.1, known _ rfl rfl rfl⟩

#print axioms PublicPollAt.joined
#print axioms PublicJoinedOver.synced
#print axioms PublicStepDone.Stands.ran
#print axioms PublicJoinedOver.ran

end StackGlue.Poll
