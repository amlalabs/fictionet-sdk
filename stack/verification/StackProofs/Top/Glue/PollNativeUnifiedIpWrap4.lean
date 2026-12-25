import IpLayer.Top.Held4
import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4Header
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixEmit

/-! IPv4 wrapping, ordered route selection and Redirect retirement on unified IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerQueue IpLayerTop IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The actual wrapped bytes and ordered IPv4 route are recorded at their
respective native clocks, keeping the quiet-event tail from `l₀`. -/
theorem IpNativeUnifiedAt.wrap_v4_quiet
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (out : Slice U8)
    (length : out.length = hd.requested.bytes.val) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es selected, (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      NativeWrap4Selected c e4 r4 (redirOf s.host) rq hd s.host.now selected ∧
      s'.host.last6 = s.host.last6 ∧ s'.host.last6_until = s.host.last6_until ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  intro r
  obtain ⟨selected, s', out', dg, actual, wroteLen, suffix, clock, selectedRoute,
      _, _, _, _, last6, last6Until, inv, noStale, wrapStep⟩ :=
    ipNativeRoutedInv_wrap4_of_header atSt.inv atSt.aged
      atSt.hostConfig_eq (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq atSt.noStale4 destination header now out length
  have fitted := SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws actual).mono fun _ _ => IpLayerTop.Wrapped.fitted)
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let q₁ : Whole.State := { st.q with sent4 := st.q.sent4 ++ [(s'.host.now.val, (hostOf c e4 e6 st.groups4 st.groups6).mdl, dg)] }
  let afterWrap : IpEvolvedState := { st with q := q₁ }
  let ev : IpNativeRoutedEv := .evolved
    (.routedWrap4
      (.send4 s'.host.now.val 0 (sendOf rq (wire (out.val.drop hd.len.val))) (.sent frame.nextHop [dg]) [frame] .sent)
      st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected (redirOf s.host))
  have wrapStep' : IpNativeRoutedStep c₀ st ev afterWrap := wrapStep
  have forward : q₁.aged ≤ s'.host.now.val := by
    change st.q.aged ≤ s'.host.now.val
    rw [atSt.aged, clock]
    exact Nat.le_max_right _ _
  obtain ⟨k4, k6, q₂, age, after, shape⟩ := inv.age_step s'.host.now.val forward le_rfl
  let ageEv : IpNativeRoutedEv := .evolved (.normal (.age s'.host.now.val k4 k6))
  let es : List IpNativeRoutedEv := [ev, ageEv]
  have ageStep : IpNativeRoutedStep c₀ afterWrap ageEv { st with q := q₂ } := by
    refine ⟨(IpEvolvedStep.normal id q₂ (by simp [Whole.Ev.Reconfig]) ?_), IpEvolvedEv.noEnd4 rfl⟩
    change Whole.Step (st.hostConfig c₀) ipChoices q₁ _ q₂
    rwa [atSt.hostConfig_eq]
  have localRun : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := q₂ } := by
    have initial : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) [] st :=
      .nil rfl
    exact .snoc (.snoc initial wrapStep') ageStep
  have eff : s'.host.now.val = r.clock l now := by
    rw [clock, show r.clock l now = max (callTime now) (r.latest l) by rfl, ← atSt.now_eq]
    rfl
  have timed : r.At (r.clock l now) es := by
    intro event member t eventTime
    rcases List.mem_cons.mp member with rfl | member
    · change some s'.host.now.val = some t at eventTime
      exact (Option.some.inj eventTime).symm.trans eff
    · obtain rfl := List.mem_singleton.mp member
      change some s'.host.now.val = some t at eventTime
      exact (Option.some.inj eventTime).symm.trans eff
  have latest : s'.host.now.val = r.latest (l ++ es) := by
    change _ = r.latest (l ++ ([ev] ++ [ageEv]))
    rw [IpLayerTop.latest_append, IpLayerTop.latest_append, latest_singleton_some _ _ _ rfl,
      latest_singleton_some _ _ _ rfl, Nat.max_self, ← atSt.now_eq, clock]
    exact (Nat.max_eq_right (Nat.le_max_right _ _)).symm
  let xs : List IpEv := [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]
  have below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs := by
    simp [xs, tookBelow, es, ev, ageEv, ipNativeRoutedBelow, ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps]
  have above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs := by
    simp [xs, tookAbove, RfcFormIpReading.ipReading, es, ev, ageEv, ipNativeRoutedAbove,
      ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ipSendOf_eq, ipWire_eq_ev]
  have up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)) := .nil
  have down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀)) := by
    apply List.Forall₂.cons _ .nil
    simp [RfcFormIpReading.ipReading, frame, ipAddrOf_eq, ipWire_eq_ev]
  have routes : q₂.paths.routes = q₁.paths.routes := by rw [shape]
  have noStale' : r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q₂.paths := by
    exact noStale.imp id (fun h entry member ipv4 => h entry (routes ▸ member) ipv4)
  have clean' : IpNativeStaticRoutes6Clean r6 q₂.paths :=
    atSt.clean6.of_same_routes routes
  have reached := atSt.of_routed_suffix_with_paths localRun (atSt.hops_after localRun)
    after fitted.settled.limits fitted.limit4_eq (Prod.mk.inj (wrap_held4 actual)).2.trans noStale' clean'
    (by rw [shape]; exact atSt.v6_entries) latest (by rw [shape]) below above up down rfl
    (atSt.control.after localRun) (by simp [xs])
  exact ⟨s', out', es, selected, actual, wroteLen, suffix, selectedRoute,
    last6, last6Until,
    ⟨⟨c, e4, e6, r4, r6, _, reached⟩,
      htail.append (fun e he => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [ev, ageEv, IpEvQuiet])⟩, timed,
    fun _ later =>
      ipNativeRouted_onTime_from_of_runs atSt.runsInit (fun k a member _ => atSt.inv.sound k a member)
        reached.runsInit after.heldNone
        (after.owedFits atSt.mtu_eq_base) timed
        (by rw [shape]; rfl) later⟩

/-- The actual wrapped bytes and ordered IPv4 route are recorded at their
respective native clocks, with the post-wrap Redirect and capacity intact. -/
theorem IpNativeUnifiedAt.wrap_v4
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (out : Slice U8)
    (length : out.length = hd.requested.bytes.val) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es selected, (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      NativeWrap4Selected c e4 r4 (redirOf s.host) rq hd s.host.now selected ∧
      s'.host.last6 = s.host.last6 ∧ s'.host.last6_until = s.host.last6_until ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨s', out', es, sel, actual, wlen, suf, selR, l6, l6u, hrel, timed, onTime⟩ :=
    atSt.wrap_v4_quiet .refl destination header now out length
  exact ⟨s', out', es, sel, actual, wlen, suf, selR, l6, l6u, hrel.1, timed, onTime⟩

#print axioms IpNativeUnifiedAt.wrap_v4_quiet
#print axioms IpNativeUnifiedAt.wrap_v4

end StackGlue.Poll
