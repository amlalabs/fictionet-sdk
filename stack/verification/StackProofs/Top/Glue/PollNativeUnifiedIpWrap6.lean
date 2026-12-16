import StackProofs.Top.Glue.PollNativeRoutedLiftWrap6Header
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory

/-! IPv6 wrapping preserves the native capacity relation and records exact egress. -/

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

/-- The actual wrapped bytes are recorded at the admitted egress clock while
the selected IPv6 route is recorded at the native header clock. -/
theorem IpNativeUnifiedAt.wrap_v6
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (fresh : Last6Fresh r6 s) (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (admitted : s.host.now.val ≤ callTime now) (out : Slice U8)
    (length : out.length = hd.requested.bytes.val) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      Last6Fresh r6 s' ∧ s'.host.six = s.host.six ∧ s'.host.address_limits = s.host.address_limits ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  let shadow : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  have shadowConfig : shadow.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    change (hostsOfConfig (st.settings c₀) st.gateway4 st.addrs4 st.groups4 st.groups6 shadow.q.six).now shadow.q.six = _
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase atSt.inv.shadowRouted.six
  have headerShadow : Host.header_for (ipMem R MB) (withShadowSix s e6).host rq = ok (.Now hd) := by
    change Host.header_for (ipMem R MB) (withSixLimHost s.host _ _) rq = ok (.Now hd)
    rwa [host_header_for_sixLim]
  obtain ⟨selected, sSh', out', wrapSh, wroteLen, suffix, clock, freshSh, redirect, inv, wrapStep⟩ :=
    ipNativeRoutedInv_wrap6_of_header (st := shadow) atSt.inv.shadowRouted atSt.aged
      shadowConfig atSt.routes6Eq fresh destination headerShadow now admitted out length
  obtain ⟨s', actual, six, limits, shEq⟩ := sixLim_transport_swap
    (f := fun ip => (ipLayer R MB).wrap ip now rq out)
    (fun ip configured cap => ip_layer_wrap_sixLim (ipMem R MB) ip now rq out configured cap) wrapSh
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let q₁ : Whole.State := { shadow.q with sent6 := shadow.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
  let afterWrap : IpEvolvedState := { st with q := q₁ }
  let ev : IpNativeRoutedEv := .evolved
    (.routedWrap6 (.send6 sSh'.host.now.val (sendOf rq (wire (out.val.drop hd.len.val))) [frame] .sent)
      shadow.q.aged selected)
  have wrapStep' : IpNativeRoutedStep c₀ shadow ev afterWrap := wrapStep
  have forward : q₁.aged ≤ sSh'.host.now.val := by
    change st.q.aged ≤ sSh'.host.now.val
    rw [atSt.aged, clock]
    exact Nat.le_max_right _ _
  obtain ⟨k4, k6, q₂, age, after, shape⟩ := inv.age_step sSh'.host.now.val forward le_rfl
  let ageEv : IpNativeRoutedEv := .evolved (.normal (.age sSh'.host.now.val k4 k6))
  let es : List IpNativeRoutedEv := [ev, ageEv]
  have ageStep : IpNativeRoutedStep c₀ afterWrap ageEv { st with q := q₂ } := by
    refine ⟨q₂, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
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
  have reached := atSt.of_routed_shadow_suffix localRun
    (fun e member => by
      rcases List.mem_cons.mp member with rfl | tail
      · trivial
      · obtain rfl := List.mem_singleton.mp tail
        simp [ageEv, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig])
    (shEq.symm ▸ after) six limits (by
      change redirOf (withShadowSix s' e6).host = redirOf s.host
      rw [shEq]; exact redirect)
    (by rw [shape]; rfl) (by rw [shape]; exact atSt.v6_entries) (by
      change (withShadowSix s' e6).host.now.val = _
      rw [shEq]; exact latest)
    (by change q₂.aged = (withShadowSix s' e6).host.now.val; rw [shEq, shape])
    below above up down
  have freshReal : Last6Fresh r6 s' := by
    change Last6Fresh r6 (withShadowSix s' e6)
    rwa [shEq]
  exact ⟨s', out', es, actual, wroteLen, suffix, freshReal, six, limits,
    ⟨c, e4, e6, r4, r6, _, reached⟩, timed,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k a member _ => atSt.inv.shadowRouted.sound k a member)
      reached.runsInit after.heldNone
      (fun f member => by rw [← atSt.mtu_eq_base]; exact after.owedWire f member) timed⟩

#print axioms IpNativeUnifiedAt.wrap_v6

end StackGlue.Poll
