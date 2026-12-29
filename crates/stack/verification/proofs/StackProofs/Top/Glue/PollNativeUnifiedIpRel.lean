import StackProofs.Acceptance.OnMemory
import IpLayer.Top.Form.Stays
import IpLayer.Top.PutOff
import IpLayer.Top.Runs.DefaultRoutes4
import StackProofs.Top.Control.LeftOnly
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollNativeUnifiedIpOrigin
import StackProofs.Top.Glue.PollNativeRoutedLiftRuns
import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollNativeErrorsCounted4
import StackProofs.Top.Glue.PollNativeErrorsCounted4Start
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollConfiguredBoundaryLessons
import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open IpLayerV6
open IpLayerBuild (initialWholeState)
open IpLayerReconfig (assigned_configuredOf)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

section UnifiedRelation

variable {R MB : Usize}

/-- State-level unified native IP relation over `IpNativeRoutedStep` /
`ipNativeRoutedRfc`, combining `IpNativeRoutedInv`, IPv4 Redirect cache cleanliness (`noStale4`), IPv6 route-cache
cleanliness (`clean6`), no Redirect in force after a record that took none (`noRedirect`), and then the hop of each owed IPv4 message
chosen at an event of the record (`hops`), the routes as they were set (`tables`), the native limit on the
rate of IPv4 errors, which has counted those the record owes (`errors`), the reason for every event of
a record of covered events (`control`), and the reason for each packet left alone (`left`). -/
structure IpNativeUnifiedAt
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (st : IpEvolvedState) : Prop where
  cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addrs4Eq : st.addrs4 = e4
  routes4Eq : st.tried4 = r4
  routes6Eq : st.tried6 = r6
  tables : liveTables s = (st.routes4, st.routes6)
  places : IpPlaces six₀ s
  runs : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor (IpLayerId4.hostIds s.host) l st
  inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q
  noStale4 : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths
  clean6 : IpNativeStaticRoutes6Clean r6 st.q.paths
  noRedirect : (∀ ev ∈ l, IpLayerTop.TakesNoRedirect c₀ ev) → redirOf s.host = none
  hops : (∀ ev ∈ l, IpLayerTop.TakesNoRedirect c₀ ev) → OwedHops4 c₀ l st
  v6_entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm
  kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l
  errors : ErrorsCounted s.host.limit4 ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l) (errorTimes4 l)
  aged : st.q.aged = s.host.now.val
  control : Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l st
  left : IpLeftOnly c₀ e4₀ g4 g6 six₀ ctor l h

macro_rules
  | `(tactic| ip_places) => `(tactic| exact (IpNativeUnifiedAt.places (by assumption)).kept (by keeps_places))

/-- Public existential unified native IP relation over `68..65535`. -/
def IpNativeUnifiedRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 st, IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st

/-- The limit on the rate of IPv4 errors is the same after a call of IP among the hypotheses. -/
macro "keeps_limit4" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | exact (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws (by assumption))).limit4_eq
    | exact (SameFitted.of (IpLayerTop.prepare_reads StackDriven.ipMem_laws (by assumption))).limit4_eq
    | exact (SameFitted.of (IpLayerTop.unsent_reads StackDriven.ipMem_laws (by assumption))).limit4_eq
    | exact (SameFitted.of (IpLayerTop.path_too_big_reads StackDriven.ipMem_laws (by assumption))).limit4_eq)

/-- A call that leaves the limit on the rate of IPv4 errors, and owes none for a refused datagram,
keeps the count. -/
theorem IpNativeUnifiedAt.errors_after
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st es} {s' : StackDriven.IpState R MB}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (limit4 : s'.host.limit4 = s.host.limit4 := by keeps_limit4) (quiet4 : errorTimes4 es = [] := by rfl) :
    ErrorsCounted s'.host.limit4 ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) (errorTimes4 (l ++ es)) :=
  errorsCounted_after atSt.errors limit4 (latest_le_append _ l es) quiet4

/-- A call that brings no Redirect in force keeps `noRedirect`. -/
theorem IpNativeUnifiedAt.noRedirect_after
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st es} {s' : StackDriven.IpState R MB}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (keeps : redirOf s.host = none → redirOf s'.host = none := by exact id) :
    (∀ ev ∈ l ++ es, IpLayerTop.TakesNoRedirect c₀ ev) → redirOf s'.host = none :=
  fun plain => keeps (atSt.noRedirect fun ev member => plain ev (List.mem_append_left _ member))

theorem IpNativeUnifiedAt.runsInit
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st :=
  atSt.runs.runsAny

/-- With no Redirect taken, all that its next events need. -/
theorem IpNativeUnifiedAt.defaultHops
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (plain : ∀ ev ∈ l, IpLayerTop.TakesNoRedirect c₀ ev) : DefaultHops4 c₀ l st where
  stored := ipNativeRoutedRuns_stored atSt.runsInit plain
  routes := atSt.inv.paths.default4 atSt.noStale4 (atSt.noRedirect plain) atSt.routes4Eq
    (by rw [atSt.cfgBase]) atSt.inv.gateway4
  hops := atSt.hops plain

/-- Events that make no IPv4 message keep `hops`. -/
theorem IpNativeUnifiedAt.hops_after
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st es} {st' : IpEvolvedState}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (more : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (still : es.any (·.touchesHops4) = false := by rfl) :
    (∀ ev ∈ l ++ es, IpLayerTop.TakesNoRedirect c₀ ev) → OwedHops4 c₀ (l ++ es) st' :=
  fun plain => (atSt.hops fun ev member => plain ev (List.mem_append_left _ member)).quiet_run more still

theorem IpNativeUnifiedAt.hops_step
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st ev} {st' : IpEvolvedState}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (step : IpNativeRoutedStep c₀ st ev st') (still : [ev].any (·.touchesHops4) = false := by rfl) :
    (∀ x ∈ l ++ [ev], IpLayerTop.TakesNoRedirect c₀ x) → OwedHops4 c₀ (l ++ [ev]) st' :=
  atSt.hops_after (.snoc (log := []) (.nil rfl) step) still

/-- No event is later than the clock IP checks its messages at. -/
theorem IpNativeUnifiedAt.time_le
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st} {later : U64}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    ∀ ev ∈ l, ∀ time, ipNativeRoutedTime c₀ ev = some time → time ≤ (core.cmp.impls.OrdU64.max later s.host.now).val :=
  fun ev member time when => by
    have := le_latest_of_mem (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) time l ⟨ev, member, when⟩
    rw [core.cmp.impls.OrdU64.max_val, atSt.now_eq]
    omega

theorem IpNativeUnifiedAt.hostConfig_eq
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
  rw [atSt.addrs4Eq]
  exact hostsOfConfig_now atSt.cfgBase atSt.inv.six
    (atSt.inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase)))
    atSt.inv.loopback atSt.inv.timeout4

theorem IpNativeUnifiedAt.mtu_eq_base
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    c.mtu = c₀.mtu := by
  rw [atSt.cfgBase]

theorem IpNativeUnifiedAt.floor
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    68 ≤ c₀.mtu.val := by
  rw [← atSt.mtu_eq_base]
  exact (nativeConfigOk_mtu4_ge_68 atSt.inv.cfgOk).1

/-- The events between two related states, all at the time `t`, are on time. -/
theorem IpNativeUnifiedAt.onTime
    {c₀ c c' e4₀ e4 e4' e6 e6' r4 r4' r6 r6' g4 g6 six₀ ctor s s' l es h h' st st' t}
    (before : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (after : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c' e4' e6' r4' r6' s' (l ++ es) h' st')
    (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t t :=
  ipNativeRouted_onTime_of_runs before.floor before.runsInit (fun k r inside _ => before.inv.sound k r inside)
    after.runs after.inv.heldNone (after.inv.owedFits after.mtu_eq_base) timed

/-- The same at every later time, when the reassembly table is as it was. -/
theorem IpNativeUnifiedAt.onTime_from
    {c₀ c c' e4₀ e4 e4' e6 e6' r4 r4' r6 r6' g4 g6 six₀ ctor s s' l es h h' st st' t t'}
    (before : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (after : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c' e4' e6' r4' r6' s' (l ++ es) h' st')
    (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es) (kept : st'.q.reasm = st.q.reasm) (later : t ≤ t') :
    OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t' t' :=
  ipNativeRouted_onTime_from_of_runs before.floor before.runsInit (fun k r inside _ => before.inv.sound k r inside)
    after.runs after.inv.heldNone (after.inv.owedFits after.mtu_eq_base) timed kept later

/-- IP's MTU at every related state is the one it was made with. -/
theorem IpNativeUnifiedRel.host_mtu {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    s.host.config.mtu = c₀.mtu := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact (congrArg Config.mtu atSt.inv.cfgEq).trans atSt.mtu_eq_base

/-- An event of the unchanged rules is a step of the relation's state. -/
theorem IpNativeUnifiedAt.step_normal
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {ev : Whole.Ev} {q' : Whole.State}
    (hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev q') (hnr : ¬ ev.Reconfig)
    (other : endsReasm4 ev = false := by rfl)
    (quiet : ¬ ev.SetsHost := by not_sets_host) (stays : st.after ev q' = { st with q := q' } := by rfl) :
    IpNativeRoutedStep c₀ st (.evolved (.normal ev)) { st with q := q' } := by
  refine ⟨(IpEvolvedStep.normal_stays quiet q' hnr ?_ stays), IpEvolvedEv.noEnd4 other⟩
  show Whole.Step (st.hostConfig c₀) ipChoices st.q ev q'
  rw [atSt.hostConfig_eq]; exact hstep

theorem IpNativeUnifiedAt.snoc_normal
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {ev : Whole.Ev} {q' : Whole.State} {i : Whole.Ids4}
    (hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev q') (hnr : ¬ ev.Reconfig)
    (ids : IpLayerId4.IdsStep c₀ st.q (IpLayerId4.hostIds s.host) ev q' i)
    (other : endsReasm4 ev = false := by rfl)
    (quiet : ¬ ev.SetsHost := by not_sets_host) (stays : st.after ev q' = { st with q := q' } := by rfl) :
    RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i (l ++ [.evolved (.normal ev)]) { st with q := q' } :=
  atSt.runs.snoc (atSt.step_normal hstep hnr other quiet stays) ids

theorem IpNativeUnifiedRel.kept
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact atSt.kept

/-- A record of covered events is a run in which every event is explained. When the run ends owing a message and
IP's wake is later than `t`, IP waits at `t` with the first one it owes, or was told to wait and not for which hop. -/
theorem IpNativeUnifiedRel.controlled
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (covered : ∀ e ∈ l, CoveredEvent c₀ e) :
    ∃ st, StackAccept.ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l st ∧
      ∀ f more t wake, st.q.owed = f :: more →
        Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake (ipMem R MB) s = ok wake →
        t < wake → PutOff s t f.nextHop ∨ PutOffUnnamed s := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  exact ⟨st, (atSt.control covered).control, fun _ _ _ _ first run later =>
    wake_put_off (first ▸ atSt.inv.owed) run later⟩

/-- Every packet a record of covered events left alone is one the text lets IP leave. -/
theorem IpNativeUnifiedRel.left_only
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (covered : ∀ e ∈ l, CoveredEvent c₀ e) :
    StackAccept.LeftOnly (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (StackAccept.IpBusy c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)) l h := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  exact atSt.left.covered covered

/-- IP has places for four addresses and eight routes of each family. -/
theorem IpNativeUnifiedRel.table_limits {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    tableLimits s.host = ((4#usize, 4#usize), (8#usize, 8#usize)) := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  exact atSt.places.1

theorem IpNativeUnifiedRel.egressMtu
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpEgressMtu c₀.mtu s := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  exact .of_nativeInv atSt.inv ((congrArg Config.mtu atSt.inv.cfgEq).trans atSt.mtu_eq_base)

theorem IpNativeUnifiedRel.now_below_max
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    s.host.now.val < U64.max := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact atSt.inv.nowBelowMax

theorem IpNativeUnifiedRel.clock
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {now : U64} (hLe : s.host.now.val ≤ callTime now) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now = callTime now := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  unfold Machines.Rfc.clock
  rw [← atSt.now_eq]
  exact Nat.max_eq_left hLe

theorem IpNativeUnifiedRel.device_mtu_floor_68
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    68 ≤ s.host.config.mtu.val := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  exact atSt.inv.nativeBounds.mtuGe

theorem IpNativeUnifiedRel.v6_transport_from_below
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {protocol : U8} {datagram : Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport protocol datagram))) : IpEv) ∈ h)
    {a b : U128} (endpoint : datagram.endpoints = .V6 a b) :
    ∃ (p : Slice U8) (mc : Bool), (Ev.below (ToIp.Packet (.Ipv6 p mc)) : IpEv) ∈ h :=
  ipNativeRouted_kept_v6_transport_from_below rel.kept handed endpoint

theorem IpNativeUnifiedRel.stack_copied_udpSourcesValid
    {c₀ e4₀ g4 g6 six₀ ctor} {source copied : stackOn! lm R MB} {l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor source.ip l h)
    (hCopy : Stack.copied lm.mem source = ok copied) :
    StackUdpSourcesValid copied := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  have inv := atSt.inv
  obtain ⟨s4, reads4, _, take4⟩ := inv.addr4
  obtain ⟨s6, reads6, _, take6⟩ := inv.addr6
  have read4 : s4 = source.ip.host.v4.to_slice := (Library.ok_inj reads4).symm
  have read6 : s6 = source.ip.host.v6.to_slice := (Library.ok_inj reads6).symm
  subst s4; subst s6; rw [Array.val_to_slice] at take4 take6
  have take4' : source.ip.host.v4.val.take source.ip.host.v4_len.val = _ := take4
  have take6' : source.ip.host.v6.val.take source.ip.host.v6_len.val = _ := take6
  exact stack_copied_udpSourcesValid_of_addresses
    (by simpa only [liveAddrs4, take4'] using inv.cfgOk.addrs4_ok)
    (by simpa only [liveAddrs6, take6'] using fun e he => (inv.cfgOk.addrs6_ok e he).2.1) hCopy

theorem IpNativeUnifiedRel.at_live_routes
    {c₀ e4₀ g4 g6 six₀ ctor} {ip₁ ip₂ : StackDriven.IpState R MB} {l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor ip₁ l h)
    (hEq : ip₁ = ip₂) :
    ∃ c e4 e6 st,
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 (triedRoutes4 ip₂) (triedRoutes6 ip₂) ip₁ l h st := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hr4 : triedRoutes4 ip₂ = r4 := by rw [← hEq]; exact atSt.inv.routes4Take
  have hr6 : triedRoutes6 ip₂ = r6 := by rw [← hEq]; exact atSt.inv.routes6Take
  exact ⟨c, e4, e6, st, hr4.symm ▸ hr6.symm ▸ atSt⟩

/-- Constructor seed for `IpNativeUnifiedRel` directly from `InterfaceOf.new`
across the full `68..65535` MTU range. -/
theorem ipNativeUnifiedRel_start_of_iface_new {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : time.Instant) (s : ifaceOn! lm R MB)
    (hNew : iface.InterfaceOf.new R MB lm.mem driver arenas address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    ∃ (mtu : Usize) (loopback : Bool),
      s.cx.device_ip_mtu.val = mtu.val ∧ 68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
      max 576 mtu.val ≤ s.stack.ip.reasm.data_max.val + 20 ∧
      IpPayloadFitsMtu s.stack.ip ∧ IpEgressMtu mtu s.stack.ip ∧
      let cfg := initStackIpConfig mtu loopback ipv4Ids.seed
      let six₀ := publicInitialSix
      let q₀ := { initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) six₀.table with
        loopback := cfg.loopback, timeout4 := cfg.reassembly_timeout_ms.val }
      IpNativeUnifiedRel cfg [] [] [] six₀ (fun q => q = q₀) s.stack.ip [] [] := by
  obtain ⟨mtu, loopback, hmtu, hlo, hhi, hroom, hfit, hegr, ⟨c, e4, e6, r4, r6, st, atSt⟩, _⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s hNew
  have hInit : ipEvolvedStart (initStackIpConfig mtu loopback ipv4Ids.seed) [] [] [] publicInitialSix
      (fun q => q = { initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
        loopback := (initStackIpConfig mtu loopback ipv4Ids.seed).loopback
        timeout4 := (initStackIpConfig mtu loopback ipv4Ids.seed).reassembly_timeout_ms.val }) st := by
    have hr := atSt.runs
    generalize hl : ([] : List IpEvolvedEv) = l0 at hr
    cases hr with
    | nil h0 => exact h0
    | snoc _ _ => exact absurd hl.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  have hRuns := RoutedDrawsRun.start hInit (counters_of_iface_new hNew)
  have ⟨_, hAllowed, _⟩ := hRuns.allowed
  obtain ⟨-, -, none4, -, none6, -, initial, -, -⟩ := id hInit
  have hr4 : r4 = [] := by rw [← atSt.routes4Eq, triedOrder_eq_nil]; exact none4
  have hr6 : r6 = [] := by rw [← atSt.routes6Eq, triedOrder_eq_nil]; exact none6
  exact ⟨mtu, loopback, hmtu, hlo, hhi, hroom, hfit, hegr,
    c, e4, e6, r4, r6, st,
    { atSt with
      places := atSt.places.kept (by keeps_places)
      runs := hRuns
      tables := Prod.ext ((triedRoutes4_eq_nil.mp (atSt.inv.routes4Take.trans hr4)).trans none4.symm)
        ((triedRoutes6_eq_nil.mp (atSt.inv.routes6Take.trans hr6)).trans none6.symm)
      noStale4 := Or.inl hr4
      clean6 := by subst hr6; exact .of_empty _
      kept := ⟨⟨_, hAllowed⟩, rfl, rfl, .nil, .nil⟩
      now_eq := by simpa [Machines.Rfc.latest, ipNativeRoutedRfc, ipNativeEvolvedRfc] using atSt.now_eq
      noRedirect := fun _ => Option.eq_none_iff_forall_ne_some.mpr fun ⟨rs, rd, rt, rg⟩ learned => by
        have entry := List.mem_of_find?_eq_some (atSt.inv.paths.inForce rs rd rt rg learned)
        rw [initial.1.1] at entry; cases entry
      hops := fun _ f owed => by rw [initial.2.1] at owed; cases owed
      errors := errorsCounted_of_iface_new hNew _
      control := fun _ => .nil hInit
      left := .nil _ }⟩

/-- Native IP boundary witness for `IpNativeUnifiedRel`. -/
theorem ipNativeUnifiedBoundaryWitness
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} :
    IpBoundaryWitness R MB (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  apply IpBoundaryWitness.of_owes_and_fields
  · rintro _ _ _ ⟨_, _, _, _, _, _, atIp⟩
    exact ⟨_, atIp.inv.owed⟩
  · rintro _ _ _ deferAt retry ⟨c, e4, e6, r4, r6, st, atIp⟩
    exact ⟨c, e4, e6, r4, r6, st,
      { atIp with inv := atIp.inv.with_retry deferAt retry }⟩
  · rintro s l h ⟨c, e4, e6, r4, r6, st, atIp⟩
    refine ⟨c, e4, e6, r4, r6, st,
      { atIp with inv := atIp.inv.with_failed_v6 0#u128, kept := ?_, left := ?_ }⟩ <;>
      by_cases empty : s.failed_v6 = 0#u128
    · simpa [empty] using atIp.kept
    · simpa [empty] using kept_append_failedUp atIp.kept s.failed_v6.val
    · simpa [empty] using atIp.left
    · simpa [empty] using atIp.left.append_events (by simp)
  · rintro _ _ _ token ⟨c, e4, e6, r4, r6, st, atIp⟩
    exact ⟨c, e4, e6, r4, r6, st,
      { atIp with
        kept := kept_append_failed atIp.kept token.val rfl
        left := atIp.left.append_events (by simp) }⟩
  · rintro _ _ _ _ token ⟨c, e4, e6, r4, r6, st, atIp⟩
    exact ⟨c, e4, e6, r4, r6, st,
      { atIp with
        kept := kept_insert_waiting_before_deferred atIp.kept token.val rfl
        left := atIp.left.of_append.append_events (by simp) }⟩

end UnifiedRelation

#print axioms ipNativeUnifiedRel_start_of_iface_new
#print axioms IpNativeUnifiedRel.controlled
#print axioms IpNativeUnifiedRel.v6_transport_from_below
#print axioms ipNativeUnifiedBoundaryWitness

end StackGlue.Poll
