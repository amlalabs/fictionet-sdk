import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollNativeRoutedLiftPreparedOps
import StackProofs.Top.Glue.PollEntryIpNativeCapOps
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! Native requested and prepared egress on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerPmtu IpLayerPathReport IpLayerV4 IpLayerV6 IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section UnifiedIpCoreOps

variable {R MB : Usize}

private theorem unified_forall₂_snoc {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ P xs ys) (hxy : P x y) : List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

theorem ipNativeUnifiedRel_want_of_header_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rq : IpSend U32 Unit)
    (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (header : ∃ o v, (ipTakes R MB).LayerInst.header s rq = ok (o, v)) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.want s now rq = ok s' ∧
      s'.host.six = s.host.six ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨o, v, header⟩ := header
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header _ _ _ = _ at header
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at header
  obtain ⟨hd, rawHeader, _⟩ := Library.bind_ok_inv header
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  have inv := atSt.inv.toRoutedInv
  obtain ⟨s', wanted, frame⟩ :=
    ip_want_of_header_within now rq inv.nowBelowMax inv.ident4Clock inv.ident4Deadline inv.pmtu4 ⟨_, rawHeader⟩
  refine ⟨s', [], wanted, ?_, ?_, (fun _ member => by cases member), (fun recoverable => by simpa using recoverable)⟩
  · rcases frame with rfl | ⟨_, _, _, rfl⟩ <;> rfl
  · rw [List.append_nil]
    rcases frame with rfl | ⟨_, _, bound, rfl⟩
    · exact ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩
    · exact ⟨⟨c, e4, e6, r4, r6, st,
        { atSt with places := atSt.places.kept rfl, inv := IpNativeRoutedInv.toUnified (IpNativeEvolvedInv.with_wakes inv bound) }⟩, htail⟩

theorem ipNativeUnifiedRel_want_of_header
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rq : IpSend U32 Unit)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (header : ∃ o v, (ipTakes R MB).LayerInst.header s rq = ok (o, v)) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.want s now rq = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', es, wanted, hsix, hrel, hAt, hOn⟩ :=
    ipNativeUnifiedRel_want_of_header_quiet now rq ⟨rel, .refl⟩ header
  exact ⟨s', es, wanted, hsix, hrel.1, hAt, hOn⟩

/-! ### Prepared-frame `emit`, `unsent`, and `deferred` -/

/-- The head frame in `st.q.owed` fits the active IPv6 path limit whenever it is
an IPv6 frame (holds unconditionally when `c₀.mtu ≤ 1280` or after `prepare`). -/
def IpNativeUnifiedPreparedFrameFits
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv) : Prop :=
  ∀ {c e4 e6 r4 r6 st},
    IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    ∀ frame rest, st.q.owed = frame :: rest →
      decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6) = true →
      frame.bytes.length ≤ (st.q.cfg6 (st.hostConfig c₀)).mtu6 ∧
      frame.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (Whole.key6 frame.bytes)

/-- Consume the prepared head frame and record its emitted wire bytes on
`IpNativeUnifiedRel`, keeping the quiet-event tail from `l₀`. -/
theorem ipNativeUnifiedRel_prepared_emit_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (out : Slice U8)
    (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd))
    (fits : IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h)
    (length : out.length = hd.len.val) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipTakes R MB).LayerInst.emit s now out = ok (s', out') ∧
      s'.host.six = s.host.six ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, state, related⟩, htail⟩ := rel
  let stSh : IpEvolvedState := { state with q := withShadowQSix state.q s.host.six e6 }
  have hHeldEq : state.q.six.held = stSh.q.six.held := related.inv.six.held
  have hDefEq : state.q.six.defaultRouter = stSh.q.six.defaultRouter := by
    change state.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter
    unfold Whole.Six.defaultRouter shadowQSixOf
    rw [related.inv.six.gateway, related.inv.six.router]
  have hCfgSh : stSh.hostConfig c₀ = state.hostConfig c₀ :=
    (IpEvolvedState.hostConfig_withSix c₀ stSh state.q.six hHeldEq hDefEq).symm
  obtain ⟨sSh', out', frame, keep4, keep6, afterSh, ranSh, _, hdown, step1Sh, stepAgeSh,
      invSh', hRoutesSh', hReasmSh', hNowSh', hAgedSh'⟩ :=
    ipNativeRoutedInv_prepared_emit (st := stSh) now out related.cfgBase related.addrs4Eq
      related.inv.shadowRouted front length (fun fr rest hq h6 => by
        rw [hCfgSh]; exact fits related fr rest hq h6)
  have ran : (ipTakes R MB).LayerInst.emit s now out =
      ok ({ s with host := { s.host with now := sSh'.host.now, icmp := sSh'.host.icmp } }, out') := by
    obtain ⟨s', ranReal, hSix', hLim', hShEq'⟩ :=
      sixLim_transport_swap (f := fun s0 => (ipTakes R MB).LayerInst.emit s0 now out)
        (fun s0 x lim => ip_layer_emit_sixLim (ipMem R MB) s0 now out x lim) ranSh
    have hEqS' : s' = { s with host := { s.host with now := sSh'.host.now, icmp := sSh'.host.icmp } } := by
      have h1 : (ipTakes R MB).LayerInst.emit s now out = ok (s', out') := ranReal
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = _ at h1
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h1
      obtain ⟨eff, _, htk⟩ := host_tick_val (ipMem R MB) s.host now
      rw [htk.run, bind_ok, htk.host_eq] at h1
      obtain ⟨⟨ic', o'⟩, hpop, hfin⟩ := Library.bind_ok_inv h1
      have hState : { s with host := { s.host with now := eff, icmp := ic' } } = s' :=
        congrArg Prod.fst (Library.ok_inj hfin)
      rw [← hState] at hShEq' ⊢
      have hNowEq : eff = sSh'.host.now := congrArg (·.host.now) hShEq'
      have hIcmpEq : ic' = sSh'.host.icmp := congrArg (·.host.icmp) hShEq'
      rw [hNowEq, hIcmpEq]
    rw [← hEqS']; exact ranReal
  let s' : StackDriven.IpState R MB :=
    { s with host := { s.host with now := sSh'.host.now, icmp := sSh'.host.icmp } }
  have hShMatch : withShadowSix s' e6 = sSh' := by
    obtain ⟨s1, ran1, hSix1, _, hShEq1⟩ :=
      sixLim_transport_swap (f := fun s0 => (ipTakes R MB).LayerInst.emit s0 now out)
        (fun s0 x lim => ip_layer_emit_sixLim (ipMem R MB) s0 now out x lim) ranSh
    have hEq1 : s1 = s' := (Prod.mk.inj (Library.ok_inj (ran1.symm.trans ran))).1
    rw [← hEq1]; exact hShEq1
  have ⟨hSix1, step1⟩ := ipNativeRoutedStep_lift_six (ev := .evolved (.configuredOut _ frame))
    trivial hHeldEq hDefEq step1Sh
  have ⟨hSix2, stepAge⟩ := ipNativeRoutedStep_lift_six (ev := .evolved (.normal (.age _ keep4 keep6)))
    (by simp [IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig])
    (hHeldEq.trans (congrArg Whole.Six.held hSix1.symm))
    (hDefEq.trans (congrArg Whole.Six.defaultRouter hSix1.symm)) stepAgeSh
  let effVal := max (Machines.callTime now) s.host.now.val
  let ev : IpNativeRoutedEv := .evolved (.configuredOut effVal frame)
  let ageEvent : IpNativeRoutedEv := .evolved (.normal (.age effVal keep4 keep6))
  let after : IpEvolvedState := { afterSh with q := { afterSh.q with six := state.q.six } }
  have hRuns : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [ev, ageEvent]) after := by
    rw [show l ++ [ev, ageEvent] = (l ++ [ev]) ++ [ageEvent] by simp]
    exact (related.runs.snoc step1).snoc stepAge
  have hRunsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev, ageEvent]) after :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns
  have effClock : effVal = r.clock l now := by
    rw [show r.clock l now = max (Machines.callTime now) (r.latest l) by rfl, ← related.now_eq]
  have hAt : r.At (r.clock l now) [ev, ageEvent] := by
    intro event member t timedEvent
    rcases List.mem_cons.mp member with rfl | member
    · change some effVal = some t at timedEvent
      exact (Option.some.inj timedEvent).symm.trans effClock
    · obtain rfl := List.mem_singleton.mp member
      change some effVal = some t at timedEvent
      exact (Option.some.inj timedEvent).symm.trans effClock
  have hB : [ev, ageEvent].flatMap (ipNativeRoutedBelow c₀) = [] := rfl
  have hA : [ev, ageEvent].flatMap (ipNativeRoutedAbove c₀) = [] := rfl
  have hU : [ev, ageEvent].flatMap (ipNativeRoutedUp c₀) = [] := rfl
  have hD : [ev, ageEvent].flatMap (ipNativeRoutedDown c₀) = [.frame frame] := rfl
  have hKept : Kept r RfcFormIpReading.ipReading (l ++ [ev, ageEvent])
      (h ++ [.down (.unit hd.requested out'.val)]) := by
    refine ⟨⟨_, hRunsInit⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
        hB, List.flatMap_append] using related.kept.below
    · simpa [tookAbove_append, tookAbove, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
        hA, List.flatMap_append] using related.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append] using related.kept.up
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using
        unified_forall₂_snoc related.kept.down hdown
  have hInvUni' : IpNativeUnifiedInv c e4 e6 r4 r6 state.groups4 state.groups6 s' after.q :=
    related.inv.of_shadowStep (s' := s') (qSh' := afterSh.q) rfl rfl (hSix2.trans hSix1) (hShMatch.symm ▸ invSh')
  have hMtu : c.mtu = c₀.mtu := by rw [related.cfgBase]
  refine ⟨s', out', [ev, ageEvent], ran, rfl, ⟨⟨c, e4, e6, r4, r6, after, ?_⟩,
    htail.append (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [ev, ageEvent, IpEvQuiet])⟩, hAt, ?_⟩
  · obtain ⟨⟨⟨_, _, _, stateEq⟩, _⟩, _⟩ := stepAgeSh
    have hShape : afterSh = { stSh with q := afterSh.q } := by
      rw [stateEq]
    exact {
      cfgBase := by show c = { afterSh.settings c₀ with gateway4 := afterSh.gateway4, gateway6 := c.gateway6 }
                    rw [hShape]; exact related.cfgBase
      addrs4Eq := by show afterSh.addrs4 = e4; rw [hShape]; exact related.addrs4Eq
      routes4Eq := by show afterSh.routes4 = r4; rw [hShape]; exact related.routes4Eq
      routes6Eq := by show afterSh.routes6 = r6; rw [hShape]; exact related.routes6Eq, places := related.places.kept (by keeps_places)
      runs := hRuns
      inv := by show IpNativeUnifiedInv c e4 e6 r4 r6 afterSh.groups4 afterSh.groups6 s' after.q
                rw [hShape]; exact hInvUni'
      noStale4 := related.noStale4.imp id (fun hns e hm hv4 => hns e (hRoutesSh' ▸ hm) hv4)
      clean6 := related.clean6.of_same_routes hRoutesSh'
      lt1280NoV6 := related.lt1280NoV6
      v6_entries := by show ReasmV6Inv _ afterSh.q.reasm; rw [hReasmSh']; exact related.v6_entries
      kept := hKept
      control := related.control.after (.snoc (log := [_]) (.snoc (log := []) (.nil rfl) step1) stepAge)
      left := related.left.append (by simp)
      noRedirect := related.noRedirect_after
      hops := related.hops_after (.snoc (log := [_]) (.snoc (log := []) (.nil rfl) step1) stepAge)
      errors := related.errors_after
      now_eq := by
        change sSh'.host.now.val = r.latest (l ++ [ev, ageEvent])
        have hLatest : r.latest [ev, ageEvent] = effVal := by
          change r.latest ([ev] ++ [ageEvent]) = _
          rw [IpLayerTop.latest_append, latest_singleton_some _ _ _ rfl,
            latest_singleton_some _ _ _ rfl, Nat.max_self]
        rw [IpLayerTop.latest_append, hLatest, hNowSh', ← related.now_eq]
        exact (Nat.max_eq_right (Nat.le_max_right _ _)).symm
      aged := by show afterSh.q.aged = sSh'.host.now.val; rw [hAgedSh', hNowSh'] }
  · exact ipNativeRouted_onTime_of_runs related.runsInit
      (fun k a member _ => related.inv.shadowRouted.sound k a member) hRunsInit invSh'.heldNone
      (invSh'.owedFits hMtu) hAt

/-- Consume the prepared head frame and record its emitted wire bytes on
`IpNativeUnifiedRel`, emitting `.evolved (.configuredOut eff frame)` followed
by `.evolved (.normal (.age eff keep4 keep6))`. -/
theorem ipNativeUnifiedRel_prepared_emit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (out : Slice U8)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd))
    (fits : IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h)
    (length : out.length = hd.len.val) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipTakes R MB).LayerInst.emit s now out = ok (s', out') ∧
      s'.host.six = s.host.six ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', out', es, ran, hsix, hrel, hAt, hOn⟩ :=
    ipNativeUnifiedRel_prepared_emit_quiet now out ⟨rel, .refl⟩ front fits length
  exact ⟨s', out', es, ran, hsix, hrel.1, hAt, hOn⟩

/-- Discard the prepared head frame on `IpNativeUnifiedRel`, keeping the quiet-event tail from `l₀`. -/
theorem ipNativeUnifiedRel_prepared_unsent_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (why : SendRefusal)
    (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd)) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.unsent s now why = ok s' ∧
      s'.host.six = s.host.six ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.down (.request hd.requested), .unsent why]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, state, related⟩, htail⟩ := rel
  let stSh : IpEvolvedState := { state with q := withShadowQSix state.q s.host.six e6 }
  have hHeldEq : state.q.six.held = stSh.q.six.held := related.inv.six.held
  have hDefEq : state.q.six.defaultRouter = stSh.q.six.defaultRouter := by
    change state.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter
    unfold Whole.Six.defaultRouter shadowQSixOf
    rw [related.inv.six.gateway, related.inv.six.router]
  obtain ⟨sSh', frame, nextSh, ranSh, hreq, stepSh, invSh', hRoutes', hReasm', hNow', hAged'⟩ :=
    ipNativeRoutedInv_prepared_unsent (st := stSh) now why related.cfgBase related.inv.shadowRouted front
  obtain ⟨s', ran, hSix', hLim', hShEq'⟩ :=
    sixLim_transport_state (f := fun s0 => (ipTakes R MB).LayerInst.unsent s0 now why)
      (fun s0 x lim => ip_layer_unsent_sixLim (ipMem R MB) s0 now why x lim) ranSh
  have ⟨hSixStep, step⟩ := ipNativeRoutedStep_lift_six
    (ev := .evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why)))
    trivial hHeldEq hDefEq stepSh
  let ev : IpNativeRoutedEv :=
    .evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why))
  let next : IpEvolvedState := { nextSh with q := { nextSh.q with six := state.q.six } }
  have hRuns := related.runs.snoc step
  have hRunsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) next :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns
  have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht => by
    simp only [List.mem_singleton] at hx; subst hx; cases ht
  have hKept : Kept r RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent why]) := by
    refine ⟨⟨_, hRunsInit⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
        ipNativeRoutedBelow, ipEvolvedBelow, ev, RfcFormIpReading.ipReading, List.flatMap_append]
        using congrArg (· ++ [Whole.Below.unsent (RfcFormIpReading.ipSendRefusalOf why)]) related.kept.below
    · simpa [tookAbove_append, tookAbove, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
        ipNativeRoutedAbove, ipEvolvedAbove, ev, List.flatMap_append] using related.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedUp, ipEvolvedUp, ev,
        List.flatMap_append] using related.kept.up
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedDown,
        ipEvolvedDown, ev, List.flatMap_append] using unified_forall₂_snoc related.kept.down hreq
  have hInvUni' : IpNativeUnifiedInv c e4 e6 r4 r6 state.groups4 state.groups6 s' next.q :=
    related.inv.of_shadowStep (s' := s') (qSh' := nextSh.q) hSix' hLim' hSixStep (hShEq'.symm ▸ invSh')
  have hNowEq : s'.host.now = s.host.now := (congrArg (·.host.now) hShEq').trans hNow'
  have hRedirEq : redirOf s'.host = redirOf s.host := by
    have h1 : redirOf (withShadowSix s' e6).host = redirOf sSh'.host :=
      congrArg (fun x => redirOf x.host) hShEq'
    have h2 : redirOf sSh'.host = redirOf s.host := by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) (withShadowSix s e6) now why = _ at ranSh
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at ranSh
      obtain ⟨ic', _, hfin⟩ := Library.bind_ok_inv ranSh
      have hEq : { withShadowSix s e6 with host := { (withShadowSix s e6).host with icmp := ic' } } = sSh' := Library.ok_inj hfin
      rw [← hEq]
      rfl
    exact h1.trans h2
  have hMtu : c.mtu = c₀.mtu := by rw [related.cfgBase]
  obtain ⟨⟨_, _, _, _, stateEq⟩, _⟩ := stepSh
  have hShape : nextSh = { stSh with q := nextSh.q } := by
    rw [stateEq]
  refine ⟨s', [ev], ran, hSix', ⟨⟨c, e4, e6, r4, r6, next, {
    cfgBase := by show c = { nextSh.settings c₀ with gateway4 := nextSh.gateway4, gateway6 := c.gateway6 }
                  rw [hShape]; exact related.cfgBase
    addrs4Eq := by show nextSh.addrs4 = e4; rw [hShape]; exact related.addrs4Eq
    routes4Eq := by show nextSh.routes4 = r4; rw [hShape]; exact related.routes4Eq
    routes6Eq := by show nextSh.routes6 = r6; rw [hShape]; exact related.routes6Eq, places := related.places.kept (by keeps_places)
    runs := hRuns
    inv := by show IpNativeUnifiedInv c e4 e6 r4 r6 nextSh.groups4 nextSh.groups6 s' next.q
              rw [hShape]; exact hInvUni'
    noStale4 := related.noStale4.imp id (fun hns e hm hv4 => by
      rw [hRedirEq]; exact hns e (hRoutes' ▸ hm) hv4)
    clean6 := related.clean6.of_same_routes hRoutes'
    lt1280NoV6 := fun hLt => by rw [hSix']; exact related.lt1280NoV6 hLt
    v6_entries := by show ReasmV6Inv _ nextSh.q.reasm; rw [hReasm']; exact related.v6_entries
    kept := hKept
    control := related.control.step step
    left := related.left.append (by simp)
    noRedirect := related.noRedirect_after hRedirEq.trans
    hops := related.hops_step step
    errors := related.errors_after
    now_eq := by
      rw [hNowEq, related.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := by show nextSh.q.aged = s'.host.now.val; rw [hAged', hNowEq]; exact related.aged }⟩,
    htail.snoc (by simp [ev, IpEvQuiet])⟩, hAt,
    ipNativeRouted_onTime_of_runs related.runsInit
      (fun k a member _ => related.inv.shadowRouted.sound k a member) hRunsInit invSh'.heldNone
      (invSh'.owedFits hMtu) hAt⟩

/-- Discard the prepared head frame on `IpNativeUnifiedRel`, recording its
request and refusal via `.evolved (.configuredOutUnsent ...)`. -/
theorem ipNativeUnifiedRel_prepared_unsent
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (why : SendRefusal)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd)) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.unsent s now why = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.request hd.requested), .unsent why]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', es, ran, hsix, hrel, hAt, hOn⟩ :=
    ipNativeUnifiedRel_prepared_unsent_quiet now why ⟨rel, .refl⟩ front
  exact ⟨s', es, ran, hsix, hrel.1, hAt, hOn⟩

end UnifiedIpCoreOps

#print axioms ipNativeUnifiedRel_want_of_header
#print axioms ipNativeUnifiedRel_prepared_emit
#print axioms ipNativeUnifiedRel_prepared_unsent

end StackGlue.Poll
