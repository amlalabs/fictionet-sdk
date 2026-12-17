import StackProofs.Top.Glue.PollNativeRouteCacheCleanEmitV4

/-! Operative IPv6 `.routedWrap6` transitions and combined reached-clock header
assembly preserving `IpNativeCleanRel` across the full `68..65535` native MTU
range with zero `clean6` and zero `cleanSteps` premise.

1. `ipNativeCleanAt_wrap6_routedWrap6`: emits `.routedWrap6 (.send6 ..)` for
   both on-link and off-link sends at nonempty `r6`, preserving the unchanged
   routed path view `routedWrap6PathView st.q.paths = st.q.paths`;
2. `ipNativeCleanAt_header_v6_now` and `ipNativeCleanAt_header_v6_clean`:
   handle both empty `r6` (`.normal (.send6 ..)` at `hasR6 = false`) and
   nonempty `r6` (`.routedWrap6 (.send6 ..)`), with zero `clean6` hypothesis;
3. `ipNativeCleanRel_header_at_last6Fresh`: combines IPv4 and IPv6 header
   clauses at real reached-clock cache freshness `Last6Fresh (liveRoutes6 s) s`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RouteCacheCleanOps

variable {R MB : Usize}

/-- Operative IPv6 wrap at nonempty `r6` under `IpNativeCleanAt`: emits
`.routedWrap6 (.send6 ..)` for **both** on-link and off-link sends, using the
unchanged routed path view `routedWrap6PathView st.q.paths = st.q.paths`. -/
theorem ipNativeCleanAt_wrap6_routedWrap6
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (nonempty : r6 ≠ [])
    (hFresh : Last6Fresh r6 s)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (hMono : s.host.now.val ≤ callTime now) (out : Slice U8)
    (outSize : out.length = hd.requested.bytes.val) :
    ∃ (selected : Option U128) (s' : StackDriven.IpState R MB) (out' : Slice U8),
      let frame : StackBoundary.Frame :=
        ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let after : Whole.State :=
        { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
      let ev : IpEvolvedEv :=
        .routedWrap6 (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop 40))) [frame] .sent)
          st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧
      out'.val.drop 40 = out.val.drop 40 ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      Last6Fresh r6 s' ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' after ∧
      routedWrap6PathView st.q.paths = st.q.paths ∧
      IpNativeEvolvedStep c₀ st ev { st with q := after } ∧
      IpNativeRoutes6CacheCleanStep st ev { st with q := after } ∧
      ipEvolvedBelow c₀ ev = [] ∧
      ipEvolvedAbove c₀ ev = [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
      ipEvolvedUp c₀ ev = [] ∧
      ipEvolvedDown c₀ ev = [.frame frame] ∧
      ipEvolvedTime c₀ ev = some s'.host.now.val := by
  have hPathView : routedWrap6PathView st.q.paths = st.q.paths :=
    atC.routes6Clean.pathView_eq nonempty
  obtain ⟨selected, s', out', ev, hwrap, hLen, hDrop40, hNow', hFresh', _, hInvAfter, _, _,
      hLongestAged, hDstBytes, hStep, _, hB, hA, hU, hD, hT, hBranch⟩ :=
    ipNativeEvolvedAt_wrap6_operative atC.atSt hFresh destination header now hMono out outSize
  let frame : StackBoundary.Frame :=
    ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let after : Whole.State :=
    { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
  let ev6 : IpEvolvedEv :=
    .routedWrap6 (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop 40))) [frame] .sent)
      st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected
  have hStep6 : IpNativeEvolvedStep c₀ st ev6 { st with q := after } := by
    rcases hBranch with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨q', hWhole, hEq⟩ := sendEv_step_inv rfl hStep
      have hq' : q' = after := congrArg IpEvolvedState.q hEq.symm
      subst hq'
      have hReqDst : (sendOf rq (wire (out.val.drop 40))).destination = destination6 frame.bytes := by
        rw [hDstBytes]
        simp [sendOf, RfcFormIpReading.ipSendOf, destination, RfcFormIpReading.ipAddrOf,
          IpLayerSend.ipWire_eq_wire]
      have hLongestReq : LongestPrefixRoute6 (st.routes6.map toSpecRoute6)
          (addr6 (sendOf rq (wire (out.val.drop 40))).destination) st.q.aged
          (selected.map UScalar.bv) := by
        rw [atC.atSt.routes6Eq, hReqDst]
        exact hLongestAged
      refine ⟨s'.host.now.val, sendOf rq (wire (out.val.drop 40)), frame, after,
        rfl, rfl, ⟨s.host.now, atC.atSt.aged.symm, atC.atSt.sendView.taking _⟩, hLongestReq, ⟨after, ?_, rfl⟩, rfl⟩
      simpa only [hPathView] using hWhole
    · exact hStep
  have hA6 : ipEvolvedAbove c₀ ev6 = [.send (sendOf rq (wire (out.val.drop hd.len.val)))] := by
    rcases hBranch with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact sendEv_reads.2.1.symm.trans hA
    · exact hA
  exact ⟨selected, s', out', hwrap, hLen, hDrop40, hNow', hFresh', hInvAfter, hPathView,
    hStep6, trivial, rfl, hA6, rfl, rfl, rfl⟩

/-- Complete IPv6 `.Now` header clause on `IpNativeCleanAt` with zero `clean6`
hypothesis: uses `.normal (.send6 ..)` at `r6 = []` (where `hasR6 = false`) and
`.routedWrap6 (.send6 ..)` for both on-link and off-link sends at `r6 ≠ []`. -/
theorem ipNativeCleanAt_header_v6_now
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hFresh : Last6Fresh r6 s)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd)) :
    IpNativeCleanHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  have relBefore : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h := ⟨c, e4, e6, r4, r6, st, atC⟩
  have atSt := atC.atSt
  by_cases empty : r6 = []
  · subst empty
    obtain ⟨o, hrfc⟩ := ipNativeEvolvedInv_header_v6_rfc atSt.inv atSt.aged destination
    have hHasR6 : ipEvolvedLogHasRoutes6 l false = false := by
      rw [ipEvolvedLogHasRoutes6_eq_of_runs atSt.runs, atSt.routes6Eq]; rfl
    refine ipNativeCleanRel_header_of_rfcPost_clean atC hrfc
      (ipNativeEvolvedAt_header_v6_now atSt atC.routes6Clean hFresh destination header) ?_
    intro e _ _ _ hAbv
    cases e with
    | send6 _ _ _ _ => exact hHasR6
    | out _ _ =>
      change ([] : List Whole.FromTransport) = [_] at hAbv
      cases hAbv
    | _ => trivial
  · dsimp only [IpNativeCleanHeaderClause]
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have hclk (now : U64) : r.clock l now = max (callTime now) s.host.now.val := by
      simp only [Machines.Rfc.clock, r, atSt.now_eq]
    obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v6 atSt.inv hFresh atSt.aged destination
    have hEqO : o = .Now hd := Library.ok_inj (post.header_eq.symm.trans header)
    obtain ⟨_, _, _, hBytes, _, hNowDst, _, _⟩ := post.now hd hEqO
    simp only [destination] at hNowDst
    obtain ⟨_, _, _, hLenEq, _, _⟩ := hNowDst
    have hLenVal : hd.len.val = 40 := by rw [hLenEq]; rfl
    refine ⟨.Now hd, header, ?_, (fun bad => by cases bad), (fun _ bad => by cases bad)⟩
    intro hd' hEqHd
    injection hEqHd with hEqHd
    subst hEqHd
    refine ⟨?_, ?_⟩
    · intro now hMono out hfit hsized
      have houtLen : out.length = hd.requested.bytes.val := by omega
      have ht_eq : r.clock l now = max (callTime now) s.host.now.val := hclk now
      obtain ⟨selected, s', out', hwrap, _, hdrop40, hs'Now, _, hInv1, _,
          hStep1, _, hB1, hA1, hU1, hD1, hT1⟩ :=
        ipNativeCleanAt_wrap6_routedWrap6 atC empty hFresh destination header now hMono out houtLen
      have hs'Clock : s'.host.now.val = r.clock l now := by rw [hs'Now, ht_eq]
      let frame : StackBoundary.Frame :=
        ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let q1 : Whole.State :=
        { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
      let ev : IpEvolvedEv :=
        .routedWrap6 (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop 40))) [frame] .sent)
          st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected
      have hle_t : q1.aged ≤ r.clock l now := by
        show st.q.aged ≤ r.clock l now
        rw [atSt.aged, ht_eq]; exact Nat.le_max_right _ _
      obtain ⟨keep4, keep6, q2, hStep2, hInv2, hq2Eq⟩ :=
        hInv1.age_step (r.clock l now) hle_t (by rw [hs'Clock])
      let eva : IpEvolvedEv := .normal (.age (r.clock l now) keep4 keep6)
      let es : List IpEvolvedEv := [ev, eva]
      have hRuns1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
          (IpNativeEvolvedStep c₀) (l ++ [ev]) { st with q := q1 } :=
        .snoc atSt.runs hStep1
      have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ =
          hostOf c e4 e6 st.groups4 st.groups6 := by
        unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
        rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hInv1.six
      have hRuns2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
          (IpNativeEvolvedStep c₀) (l ++ es) { st with q := q2 } := by
        rw [show l ++ es = (l ++ [ev]) ++ [eva] by simp [es]]
        exact .snoc hRuns1 ⟨q2, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
          change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀)
            ipChoices q1 _ q2
          rw [hHost1]; exact hStep2), rfl⟩
      have hRunsInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) { st with q := q2 } :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
          hi.2.2.2.2.2.1, trivial⟩) hRuns2
      have hB1' : ipEvolvedBelow c₀ ev = [] := hB1
      have hA1' : ipEvolvedAbove c₀ ev = [.send (sendOf rq (wire (out.val.drop hd.len.val)))] := hA1
      have hU1' : ipEvolvedUp c₀ ev = [] := hU1
      have hD1' : ipEvolvedDown c₀ ev = [.frame frame] := hD1
      have hT1' : ipEvolvedTime c₀ ev = some (r.clock l now) := by rw [← hs'Clock]; exact hT1
      have hBA : ipEvolvedBelow c₀ eva = [] := rfl
      have hAA : ipEvolvedAbove c₀ eva = [] := rfl
      have hUA : ipEvolvedUp c₀ eva = [] := rfl
      have hDA : ipEvolvedDown c₀ eva = [] := rfl
      have hTA : ipEvolvedTime c₀ eva = some (r.clock l now) := rfl
      have hKept2 : Kept r RfcFormIpReading.ipReading (l ++ es)
          (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) := by
        refine ⟨⟨_, hRunsInit2⟩, ?_, ?_, ?_, ?_⟩
        · simpa [es, tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
            hB1', hBA, List.flatMap_append] using atSt.kept.below
        · simpa [es, tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r,
            ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hA1', hAA, List.flatMap_append,
            ipSendOf_eq, IpLayerSend.ipWire_eq_wire, wire_drop] using
            congrArg (· ++ [Whole.FromTransport.send (sendOf rq (wire (out.val.drop hd.len.val)))])
              atSt.kept.above
        · simpa [es, Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons,
            List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU1', hUA,
            List.flatMap_append] using atSt.kept.up
        · simpa [es, Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
            List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
            hD1', hDA, List.flatMap_append] using
            forall₂_snoc_clean atSt.kept.down
              (by simp [frame, RfcFormIpReading.ipReading, ipAddrOf_eq, IpLayerSend.ipWire_eq_wire])
      have hAt : r.At (r.clock l now) es := by
        intro x hx t' ht'
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Option.some.inj (ht'.symm.trans hT1')
        · exact Option.some.inj (ht'.symm.trans hTA)
      have hLatest2 : r.latest (l ++ es) = r.clock l now := by
        rw [IpLayerTop.latest_append]
        have hEsLat : r.latest es = r.clock l now := by
          change r.latest ([ev] ++ [eva]) = _
          rw [IpLayerTop.latest_append,
            IpLayerTop.latest_singleton_some r ev (r.clock l now) hT1',
            IpLayerTop.latest_singleton_some r eva (r.clock l now) hTA,
            Nat.max_self]
        rw [hEsLat, ← atSt.now_eq, ht_eq]; omega
      have hV6_2 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q2.reasm := by
        rw [hq2Eq]; exact atSt.v6_entries
      have hClean' : IpNativeRoutes6CleanLog (l ++ es) false :=
        ipNativeRoutes6CleanLog_append.mpr ⟨atC.cleanLog, ⟨trivial, trivial, trivial⟩⟩
      refine ⟨s', out', es, hwrap, by rw [hLenVal]; exact hdrop40,
        ⟨c, e4, e6, r4, r6, { st with q := q2 }, ⟨{
          cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
          routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
          runs := hRuns2, inv := hInv2, v6_entries := hV6_2, kept := hKept2
          now_eq := by rw [hs'Clock, hLatest2]
          aged := by rw [hq2Eq]; exact hs'Clock.symm }, hClean'⟩⟩,
        hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit
          (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunsInit2 hInv2.heldNone
          (fun f hf => by rw [← hMtu]; exact hInv2.owedWire f hf) hAt⟩
    · refine ipNativeCleanRel_lift_headerRefusal relBefore (fun f sel => ?_)
      obtain ⟨g, hRef, _, hStepRef⟩ :=
        ipNativeEvolvedAt_headerRefusal_v6 atSt atC.routes6Clean hFresh empty destination header f sel
      exact ⟨g, hRef, hStepRef⟩

/-- Complete IPv6 header clause on `IpNativeCleanAt` across `68..65535` and
arbitrary live static routes from `Last6Fresh r6 s` alone — zero `clean6`
hypothesis. -/
theorem ipNativeCleanAt_header_v6_clean
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hFresh : Last6Fresh r6 s)
    (destination : rq.destination = .V6 da) :
    IpNativeCleanHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  have relBefore : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h := ⟨c, e4, e6, r4, r6, st, atC⟩
  obtain ⟨o, hHeader⟩ := ipNativeEvolvedInv_header_totality atC.atSt.inv rq
  cases o with
  | Now hd => exact ipNativeCleanAt_header_v6_now atC hFresh destination hHeader
  | Later =>
    exact ipNativeCleanHeaderClause_of_evolved_nonNow relBefore hHeader
      (fun _ bad => by cases bad)
      (ipNativeEvolvedAt_header_v6_of_clean atC.atSt atC.routes6Clean hFresh destination)
  | Never f =>
    exact ipNativeCleanHeaderClause_of_evolved_nonNow relBefore hHeader
      (fun _ bad => by cases bad)
      (ipNativeEvolvedAt_header_v6_of_clean atC.atSt atC.routes6Clean hFresh destination)

/-- Combined IPv4 and IPv6 header clause on `IpNativeCleanRel` at real
reached-clock cache freshness `Last6Fresh (liveRoutes6 s) s`, requiring only
`IpNativeStaticRoutes4Clean` (zero `clean6` and zero `cleanSteps`). -/
theorem ipNativeCleanRel_header_at_last6Fresh
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (clean4 : ∀ {c e4 e6 r4 r6 st},
      IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (hFresh : Last6Fresh (liveRoutes6 s) s) :
    IpNativeCleanHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  obtain ⟨c, e4, e6, r4, r6, st, atC⟩ := rel
  cases hDst : rq.destination with
  | V4 da => exact ipNativeCleanAt_header_v4_of_clean atC (clean4 atC) hDst
  | V6 da =>
    have hFreshR6 : Last6Fresh r6 s := by rw [← atC.atSt.inv.routes6Take]; exact hFresh
    exact ipNativeCleanAt_header_v6_clean atC hFreshR6 hDst

end RouteCacheCleanOps

#print axioms ipNativeCleanAt_wrap6_routedWrap6
#print axioms ipNativeCleanAt_header_v6_now
#print axioms ipNativeCleanAt_header_v6_clean
#print axioms ipNativeCleanRel_header_at_last6Fresh

end StackGlue.Poll
