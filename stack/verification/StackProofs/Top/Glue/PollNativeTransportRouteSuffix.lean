import StackProofs.Top.Glue.PollNativeTransportRouteReceipt
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory

/-! The exact transport route event appended to the returned native IP history. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerQueue IpLayerTop IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The transport send and its age readback are the literal two events in the
same appended IP history. The boundary call history reads the same request,
payload, and wrapped frame. -/
def NativeTransportWrapSuffix
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s s' : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (rq : IpSend U32 Unit) (hd : layer.Header (Frame U32)) (now : U64)
    (out out' : Slice U8) : Prop :=
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  ∃ event k4 k6,
    let es := [event, IpNativeRoutedEv.evolved (.normal (.age s'.host.now.val k4 k6))]
    NativeTransportFrameEvent s'.host.now.val s.host.now.val
      (sendOf rq (wire (out.val.drop hd.len.val))) frame event ∧
    out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
    IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
      (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

private theorem transport_wrap_v4_suffix
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (out : Slice U8)
    (length : out.length = hd.requested.bytes.val) :
    ∃ s' out', (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      NativeTransportWrapSuffix c₀ e4₀ g4 g6 six₀ ctor s s' l h rq hd now out out' := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let shadow : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  have shadowConfig : shadow.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    change (hostsOfConfig (st.settings c₀) st.gateway4 st.addrs4 st.groups4 st.groups6 shadow.q.six).now shadow.q = _
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase atSt.inv.shadowRouted.six (atSt.inv.shadowRouted.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) atSt.inv.shadowRouted.loopback atSt.inv.shadowRouted.timeout4
  have headerShadow : Host.header_for (ipMem R MB) (withShadowSix s e6).host rq = ok (.Now hd) :=
    IpLayerTop.header_now_any_table (ipMem R MB) s.host _ _ header
  obtain ⟨selected, sSh', out', dg, wrapSh, wroteLen, suffix, clock, _,
      _, _, _, _, _, _, inv, noStale, wrapStep⟩ :=
    ipNativeRoutedInv_wrap4_of_header (st := shadow) atSt.inv.shadowRouted atSt.aged
      shadowConfig (by rw [atSt.cfgBase]) (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq atSt.noStale4 destination headerShadow now out length
  obtain ⟨s', actual, six, -, shEq⟩ := sixLim_transport_swap
    (f := fun ip => (ipLayer R MB).wrap ip now rq out)
    (fun ip configured cap => ip_layer_wrap_sixLim (ipMem R MB) ip now rq out configured cap) wrapSh
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let q₁ : Whole.State := { shadow.q with sent4 := shadow.q.sent4 ++ [(sSh'.host.now.val, (hostOf c e4 e6 st.groups4 st.groups6).mdl, dg)] }
  let afterWrap : IpEvolvedState := { st with q := q₁ }
  let ev : IpNativeRoutedEv := .evolved
    (.routedWrap4
      (.send4 sSh'.host.now.val 0 (sendOf rq (wire (out.val.drop hd.len.val))) (.sent frame.nextHop [dg]) [frame] .sent)
      shadow.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected (redirOf s.host))
  have wrapStep' : IpNativeRoutedStep c₀ shadow ev afterWrap := wrapStep
  have forward : q₁.aged ≤ sSh'.host.now.val := by
    change st.q.aged ≤ sSh'.host.now.val
    rw [atSt.aged, clock]
    exact Nat.le_max_right _ _
  obtain ⟨k4, k6, q₂, age, after, shape⟩ := inv.age_step sSh'.host.now.val forward le_rfl
  let ageEv : IpNativeRoutedEv := .evolved (.normal (.age sSh'.host.now.val k4 k6))
  let es : List IpNativeRoutedEv := [ev, ageEv]
  have ageStep : IpNativeRoutedStep c₀ afterWrap ageEv { st with q := q₂ } := by
    refine ⟨(IpEvolvedStep.normal id q₂ (by simp [Whole.Ev.Reconfig]) ?_), IpEvolvedEv.noEnd4 rfl⟩
    change Whole.Step (shadow.hostConfig c₀) ipChoices q₁ _ q₂
    rwa [shadowConfig]
  have localRun : Machines.Rfc.Runs (· = shadow) (IpNativeRoutedStep c₀) es { st with q := q₂ } := by
    have initial : Machines.Rfc.Runs (· = shadow) (IpNativeRoutedStep c₀) [] shadow :=
      .nil rfl
    exact .snoc (.snoc initial wrapStep') ageStep
  have eff : sSh'.host.now.val = r.clock l now := by
    rw [clock, show r.clock l now = max (callTime now) (r.latest l) by rfl, ← atSt.now_eq]
    rfl
  have timed : r.At (r.clock l now) es := by
    intro event member t eventTime
    rcases List.mem_cons.mp member with rfl | member
    · change some sSh'.host.now.val = some t at eventTime
      exact (Option.some.inj eventTime).symm.trans eff
    · obtain rfl := List.mem_singleton.mp member
      change some sSh'.host.now.val = some t at eventTime
      exact (Option.some.inj eventTime).symm.trans eff
  have latest : sSh'.host.now.val = r.latest (l ++ es) := by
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
    have redirect : redirOf s'.host = redirOf sSh'.host :=
      congrArg (fun ip => redirOf ip.host) shEq
    rw [redirect]
    exact noStale.imp id (fun h entry member ipv4 => h entry (routes ▸ member) ipv4)
  have clean' : IpNativeStaticRoutes6Clean r6 q₂.paths :=
    atSt.clean6.of_same_routes routes
  have reached := atSt.of_routed_shadow_suffix_with_paths localRun
    (fun e member => by
      rcases List.mem_cons.mp member with rfl | tail
      · trivial
      · obtain rfl := List.mem_singleton.mp tail
        simp [ageEv, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig])
    (shEq.symm ▸ after) six (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws actual).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled.limits (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws actual).mono fun _ _ => IpLayerTop.Wrapped.fitted)).limit4_eq
    (Prod.mk.inj (wrap_held4 actual)).2.trans noStale' clean'
    (by rw [shape]; exact atSt.v6_entries) (by
      change (withShadowSix s' e6).host.now.val = _
      rw [shEq]; exact latest)
    (by change q₂.aged = (withShadowSix s' e6).host.now.val; rw [shEq, shape])
    below above up down (taken := by simp [xs])
  have clockEq : sSh'.host.now.val = s'.host.now.val :=
    (congrArg (·.host.now.val) shEq).symm
  have frameEvent : NativeTransportFrameEvent s'.host.now.val s.host.now.val
      (sendOf rq (wire (out.val.drop hd.len.val))) frame ev := by
    rw [← clockEq, ← atSt.aged]
    exact .v4 _ selected dg (redirOf s.host)
  refine ⟨s', out', actual, ev, k4, k6, frameEvent, wroteLen, suffix, ?_, ?_, ?_⟩
  · rw [← clockEq]
    exact ⟨c, e4, e6, r4, r6, _, reached⟩
  · rw [← clockEq]
    exact timed
  · rw [← clockEq]
    exact ipNativeRouted_onTime_of_runs atSt.runsInit
      (fun k a member _ => atSt.inv.shadowRouted.sound k a member)
      reached.runsInit after.heldNone
      (after.owedFits atSt.mtu_eq_base) timed

private theorem transport_wrap_v6_suffix
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (admitted : s.host.now.val ≤ callTime now) (out : Slice U8)
    (length : out.length = hd.requested.bytes.val) :
    ∃ s' out', (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      NativeTransportWrapSuffix c₀ e4₀ g4 g6 six₀ ctor s s' l h rq hd now out out' := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let shadow : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  have view : SendView c₀ c e4 e6 r4 r6 st.groups4 st.groups6 shadow := atSt.shadowSendView
  have headerShadow : Host.header_for (ipMem R MB) (withShadowSix s e6).host rq = ok (.Now hd) :=
    IpLayerTop.header_now_any_table (ipMem R MB) s.host _ _ header
  obtain ⟨selected, sSh', out', wrapSh, wroteLen, suffix, clock, _, redirect, inv, wrapStep⟩ :=
    ipNativeRoutedInv_wrap6_of_header (st := shadow) atSt.inv.shadowRouted atSt.aged
      view destination headerShadow now admitted out length
  obtain ⟨s', actual, six, -, shEq⟩ := sixLim_transport_swap
    (f := fun ip => (ipLayer R MB).wrap ip now rq out)
    (fun ip configured cap => ip_layer_wrap_sixLim (ipMem R MB) ip now rq out configured cap) wrapSh
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let q₁ : Whole.State := { shadow.q with sent6 := shadow.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
  let afterWrap : IpEvolvedState := { st with q := q₁ }
  let ev : IpNativeRoutedEv := .evolved
    (.routedWrap6 (.send6 sSh'.host.now.val (sendOf rq (wire (out.val.drop hd.len.val))) [frame] .sent)
      shadow.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected)
  have wrapStep' : IpNativeRoutedStep c₀ shadow ev afterWrap := wrapStep
  have forward : q₁.aged ≤ sSh'.host.now.val := by
    change st.q.aged ≤ sSh'.host.now.val
    rw [atSt.aged, clock]
    exact Nat.le_max_right _ _
  obtain ⟨k4, k6, q₂, age, after, shape⟩ := inv.age_step sSh'.host.now.val forward le_rfl
  let ageEv : IpNativeRoutedEv := .evolved (.normal (.age sSh'.host.now.val k4 k6))
  let es : List IpNativeRoutedEv := [ev, ageEv]
  have ageStep : IpNativeRoutedStep c₀ afterWrap ageEv { st with q := q₂ } := by
    refine ⟨(IpEvolvedStep.normal id q₂ (by simp [Whole.Ev.Reconfig]) ?_), IpEvolvedEv.noEnd4 rfl⟩
    change Whole.Step (shadow.hostConfig c₀) ipChoices q₁ _ q₂
    rwa [view.host]
  have localRun : Machines.Rfc.Runs (· = shadow) (IpNativeRoutedStep c₀) es { st with q := q₂ } := by
    have initial : Machines.Rfc.Runs (· = shadow) (IpNativeRoutedStep c₀) [] shadow :=
      .nil rfl
    exact .snoc (.snoc initial wrapStep') ageStep
  have eff : sSh'.host.now.val = r.clock l now := by
    rw [clock, show r.clock l now = max (callTime now) (r.latest l) by rfl, ← atSt.now_eq]
    rfl
  have timed : r.At (r.clock l now) es := by
    intro event member t eventTime
    rcases List.mem_cons.mp member with rfl | member
    · change some sSh'.host.now.val = some t at eventTime
      exact (Option.some.inj eventTime).symm.trans eff
    · obtain rfl := List.mem_singleton.mp member
      change some sSh'.host.now.val = some t at eventTime
      exact (Option.some.inj eventTime).symm.trans eff
  have latest : sSh'.host.now.val = r.latest (l ++ es) := by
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
  have reached := atSt.of_routed_shadow_suffix localRun
    (fun e member => by
      rcases List.mem_cons.mp member with rfl | tail
      · trivial
      · obtain rfl := List.mem_singleton.mp tail
        simp [ageEv, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig])
    (shEq.symm ▸ after) six (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws actual).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled.limits (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws actual).mono fun _ _ => IpLayerTop.Wrapped.fitted)).limit4_eq (by
      change redirOf (withShadowSix s' e6).host = redirOf s.host
      rw [shEq]; exact redirect)
    (by rw [shape]; rfl) (by rw [shape]; exact atSt.v6_entries) (by
      change (withShadowSix s' e6).host.now.val = _
      rw [shEq]; exact latest)
    (by change q₂.aged = (withShadowSix s' e6).host.now.val; rw [shEq, shape])
    below above up down (taken := by simp [xs])
  have clockEq : sSh'.host.now.val = s'.host.now.val :=
    (congrArg (·.host.now.val) shEq).symm
  have frameEvent : NativeTransportFrameEvent s'.host.now.val s.host.now.val
      (sendOf rq (wire (out.val.drop hd.len.val))) frame ev := by
    rw [← clockEq, ← atSt.aged]
    exact .v6 _ selected
  refine ⟨s', out', actual, ev, k4, k6, frameEvent, wroteLen, suffix, ?_, ?_, ?_⟩
  · rw [← clockEq]
    exact ⟨c, e4, e6, r4, r6, _, reached⟩
  · rw [← clockEq]
    exact timed
  · rw [← clockEq]
    exact ipNativeRouted_onTime_of_runs atSt.runsInit
      (fun k a member _ => atSt.inv.shadowRouted.sound k a member)
      reached.runsInit after.heldNone
      (after.owedFits atSt.mtu_eq_base) timed

/-- The actual native wrap extends the same reached IP history with the
request-indexed transport event and the corresponding native age event. -/
theorem IpNativeUnifiedRel.transport_wrap_suffix
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (live : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {rq : IpSend U32 Unit} {hd : layer.Header (Frame U32)}
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    {now : U64} {out out' : Slice U8} {s' : StackDriven.IpState R MB}
    (v6Ready : ∀ da, rq.destination = .V6 da → s.host.now.val ≤ callTime now)
    (size : out.length = hd.requested.bytes.val)
    (actual : (ipLayer R MB).wrap s now rq out = ok (s', out')) :
    NativeTransportWrapSuffix c₀ e4₀ g4 g6 six₀ ctor s s' l h rq hd now out out' := by
  obtain ⟨_, _, _, _, atSt⟩ := live.at_live_routes rfl
  cases destination : rq.destination with
  | V4 da =>
    obtain ⟨_, _, run, exactSuffix⟩ := transport_wrap_v4_suffix atSt destination header now out size
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (run.symm.trans actual))
    exact exactSuffix
  | V6 da =>
    have admitted := v6Ready da destination
    obtain ⟨_, _, run, exactSuffix⟩ := transport_wrap_v6_suffix atSt destination header now admitted out size
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (run.symm.trans actual))
    exact exactSuffix

/-- Read the route at this precise position in the returned history.
Combining this with `transport_wrap_suffix` gives the native route before
the matching transport wrap, including its exact static-route decision. -/
theorem IpNativeUnifiedRel.transport_route_of_append
    {c₀ e4₀ g4 g6 six₀ ctor s l h event tail}
    (reached : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s (l ++ event :: tail) h) :
    ∃ before after,
      Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l before ∧
      IpNativeRoutedStep c₀ before event after ∧
      NativeTransportRouteAt before event :=
  reached.transport_route_history l event tail rfl

#print axioms IpNativeUnifiedRel.transport_wrap_suffix
#print axioms IpNativeUnifiedRel.transport_route_of_append

end StackGlue.Poll
