import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollNativeRoutedLiftPreparedOps
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixEmit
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
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨o, v, header⟩ := header
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header _ _ _ = _ at header
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at header
  obtain ⟨hd, rawHeader, _⟩ := Library.bind_ok_inv header
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  have inv := atSt.inv
  obtain ⟨s', wanted, frame⟩ :=
    ip_want_of_header_within now rq inv.nowBelowMax inv.ident4Clock inv.ident4Deadline inv.pmtu4 ⟨_, rawHeader⟩
  refine ⟨s', [], wanted, ?_, (fun _ member => by cases member), (fun recoverable => by simpa using recoverable)⟩
  rw [List.append_nil]
  rcases frame with rfl | ⟨_, _, bound, rfl⟩
  · exact ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩
  · exact ⟨⟨c, e4, e6, r4, r6, st,
      { atSt with places := atSt.places.kept rfl, inv := IpNativeEvolvedInv.with_wakes inv bound }⟩, htail⟩

theorem ipNativeUnifiedRel_want_of_header
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rq : IpSend U32 Unit)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (header : ∃ o v, (ipTakes R MB).LayerInst.header s rq = ok (o, v)) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.want s now rq = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', es, wanted, hrel, hAt, hOn⟩ :=
    ipNativeUnifiedRel_want_of_header_quiet now rq ⟨rel, .refl⟩ header
  exact ⟨s', es, wanted, hrel.1, hAt, hOn⟩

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
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, state, related⟩, htail⟩ := rel
  obtain ⟨s', out', frame, keep4, keep6, after, ran, _, hdown, step1, stepAge,
      inv', routesKept, reasmKept, nowEq, agedEq⟩ :=
    ipNativeRoutedInv_prepared_emit now out related.cfgBase related.addrs4Eq related.inv front length (fits related)
  have hRedirEq := ip_emit_keeps_redirect ran
  let effVal := max (Machines.callTime now) s.host.now.val
  let ev : IpNativeRoutedEv := .evolved (.configuredOut effVal frame)
  let ageEvent : IpNativeRoutedEv := .evolved (.normal (.age effVal keep4 keep6))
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
  have hMtu : c.mtu = c₀.mtu := by rw [related.cfgBase]
  refine ⟨s', out', [ev, ageEvent], ran, ⟨⟨c, e4, e6, r4, r6, after, ?_⟩,
    htail.append (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [ev, ageEvent, IpEvQuiet])⟩, hAt, ?_⟩
  · obtain ⟨⟨⟨_, _, _, stateEq⟩, _⟩, _⟩ := stepAge
    have hShape : after = { state with q := after.q } := by
      rw [stateEq]
    exact {
      cfgBase := by show c = { after.settings c₀ with gateway4 := after.gateway4, gateway6 := c.gateway6 }
                    rw [hShape]; exact related.cfgBase
      addrs4Eq := by show after.addrs4 = e4; rw [hShape]; exact related.addrs4Eq
      routes4Eq := by show after.routes4 = r4; rw [hShape]; exact related.routes4Eq
      routes6Eq := by show after.routes6 = r6; rw [hShape]; exact related.routes6Eq, places := related.places.kept (by keeps_places)
      runs := hRuns
      inv := by rw [hShape]; exact inv'
      noStale4 := related.noStale4.imp id (fun hns e hm hv4 => by
        rw [hRedirEq]; exact hns e (routesKept ▸ hm) hv4)
      clean6 := related.clean6.of_same_routes routesKept
      v6_entries := by show ReasmV6Inv _ after.q.reasm; rw [reasmKept]; exact related.v6_entries
      kept := hKept
      control := related.control.after (.snoc (log := [_]) (.snoc (log := []) (.nil rfl) step1) stepAge)
      left := related.left.append (by simp)
      noRedirect := related.noRedirect_after
      hops := related.hops_after (.snoc (log := [_]) (.snoc (log := []) (.nil rfl) step1) stepAge)
      errors := related.errors_after
      now_eq := by
        change s'.host.now.val = r.latest (l ++ [ev, ageEvent])
        have hLatest : r.latest [ev, ageEvent] = effVal := by
          change r.latest ([ev] ++ [ageEvent]) = _
          rw [IpLayerTop.latest_append, latest_singleton_some _ _ _ rfl,
            latest_singleton_some _ _ _ rfl, Nat.max_self]
        rw [IpLayerTop.latest_append, hLatest, nowEq, ← related.now_eq]
        exact (Nat.max_eq_right (Nat.le_max_right _ _)).symm
      aged := agedEq.trans nowEq.symm }
  · exact ipNativeRouted_onTime_of_runs related.runsInit
      (fun k a member _ => related.inv.sound k a member) hRunsInit inv'.heldNone
      (inv'.owedFits hMtu) hAt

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
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', out', es, ran, hrel, hAt, hOn⟩ :=
    ipNativeUnifiedRel_prepared_emit_quiet now out ⟨rel, .refl⟩ front fits length
  exact ⟨s', out', es, ran, hrel.1, hAt, hOn⟩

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
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.down (.request hd.requested), .unsent why]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, state, related⟩, htail⟩ := rel
  obtain ⟨s', frame, next, ran, hreq, step, inv', routesKept, reasmKept, nowEq, agedEq⟩ :=
    ipNativeRoutedInv_prepared_unsent now why related.cfgBase related.inv front
  have hRedirEq := ip_unsent_keeps_redirect ran
  let ev : IpNativeRoutedEv :=
    .evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why))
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
  have hMtu : c.mtu = c₀.mtu := by rw [related.cfgBase]
  obtain ⟨⟨_, _, _, _, stateEq⟩, _⟩ := step
  have hShape : next = { state with q := next.q } := by
    rw [stateEq]
  refine ⟨s', [ev], ran, ⟨⟨c, e4, e6, r4, r6, next, {
    cfgBase := by show c = { next.settings c₀ with gateway4 := next.gateway4, gateway6 := c.gateway6 }
                  rw [hShape]; exact related.cfgBase
    addrs4Eq := by show next.addrs4 = e4; rw [hShape]; exact related.addrs4Eq
    routes4Eq := by show next.routes4 = r4; rw [hShape]; exact related.routes4Eq
    routes6Eq := by show next.routes6 = r6; rw [hShape]; exact related.routes6Eq, places := related.places.kept (by keeps_places)
    runs := hRuns
    inv := by rw [hShape]; exact inv'
    noStale4 := related.noStale4.imp id (fun hns e hm hv4 => by
      rw [hRedirEq]; exact hns e (routesKept ▸ hm) hv4)
    clean6 := related.clean6.of_same_routes routesKept
    v6_entries := by show ReasmV6Inv _ next.q.reasm; rw [reasmKept]; exact related.v6_entries
    kept := hKept
    control := related.control.step step
    left := related.left.append (by simp)
    noRedirect := related.noRedirect_after hRedirEq.trans
    hops := related.hops_step step
    errors := related.errors_after
    now_eq := by
      rw [nowEq, related.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := by show next.q.aged = s'.host.now.val; rw [agedEq, nowEq]; exact related.aged }⟩,
    htail.snoc (by simp [ev, IpEvQuiet])⟩, hAt,
    ipNativeRouted_onTime_of_runs related.runsInit
      (fun k a member _ => related.inv.sound k a member) hRunsInit inv'.heldNone
      (inv'.owedFits hMtu) hAt⟩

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
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.request hd.requested), .unsent why]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', es, ran, hrel, hAt, hOn⟩ :=
    ipNativeUnifiedRel_prepared_unsent_quiet now why ⟨rel, .refl⟩ front
  exact ⟨s', es, ran, hrel.1, hAt, hOn⟩

end UnifiedIpCoreOps

#print axioms ipNativeUnifiedRel_want_of_header
#print axioms ipNativeUnifiedRel_prepared_emit
#print axioms ipNativeUnifiedRel_prepared_unsent

end StackGlue.Poll
