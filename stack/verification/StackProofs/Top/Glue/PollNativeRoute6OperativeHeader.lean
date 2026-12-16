import StackProofs.Top.Glue.PollNativeRoute6OperativeWrap

/-! Complete operative lift of IPv4 and IPv6 routed headers into
`IpNativeHeaderClause`, `IpNativeStaticHeaderRouteObligation`, and
`ipNativeEvolvedRel_admittedClockSpec_full_range`:
1. `ipNativeEvolvedAt_header_never_v6`: lifts all 5 IPv6 `.Never f` variants
   directly onto `IpNativeEvolvedAt` under `Last6Fresh r6 s` (no `Stack` wrapper
   required);
2. `ipNativeEvolvedAt_header_v6_now` and `ipNativeEvolvedAt_header_v6_of_clean`:
   discharge every IPv6 `Host.header_for` outcome across `68..65535` and
   arbitrary `r4`/`r6` under `IpNativeStaticRoutes6Clean` and `Last6Fresh r6 s`;
3. `ipNativeEvolvedAt_header_v4_of_clean_complete`: discharges every IPv4
   `Host.header_for` outcome across `68..65535` and arbitrary `r4`/`r6` under
   `IpNativeStaticRoutes4Clean` alone (eliminating the residual `.TooLarge _`
   premise);
4. `ipNativeStaticHeaderRouteObligation_of_clean` and
   `ipNativeHighMtuLiveRouteObligations_of_clean_wraps`: close 100% of
   `IpNativeStaticHeaderRouteObligation` from `(IpNativeStaticRoutes4Clean,
   IpNativeStaticRoutes6Clean, Last6Fresh)` alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeRoute6OperativeHeader

variable {R MB : Usize}

private theorem forall₂_snoc_wrap6 {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ P xs ys) (hxy : P x y) : List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

/-- Complete IPv6 `.Never f` header clause on `IpNativeEvolvedAt` across
`68..65535` and arbitrary `r4`/`r6` under `Last6Fresh r6 s` alone. -/
theorem ipNativeEvolvedAt_header_never_v6
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    {f : fictionet_interface_datagrams.SendRefusal}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hFresh : Last6Fresh r6 s)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never f)) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v6 atSt.inv hFresh atSt.aged destination
  obtain rfl := Library.ok_inj (post.header_eq.symm.trans header)
  have hv6 (pay : List UInt8) : (sendOf rq pay).ipv6 = true := by
    simp [sendOf, RfcFormIpReading.ipSendOf, destination]
  cases f with
  | Arguments =>
    have refused := post.never .Arguments rfl
    simp only [ConfiguredHeaderRefusal, destination] at refused
    rcases refused with ⟨_, invalid⟩ | ⟨bad, _⟩ | ⟨_, bad, _⟩
    · apply ipNativeEvolvedRel_never_clause_of_step atSt header
      intro _
      have hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
          (.send6Refused (RfcFormIpReading.ipRequestOf rq) .arguments) st.q := by
        apply Whole.StepSend6RefusedFacts.step
        refine ⟨fun pay hpay => ?_, rfl⟩
        exact ⟨hv6 pay, (fun bad => by cases bad),
          Or.inr ⟨rfl, Or.inl ⟨rfl, invalid pay hpay⟩⟩,
          (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)), (fun _ _ _ bad => by cases bad)⟩
      exact ⟨.normal (.send6Refused (RfcFormIpReading.ipRequestOf rq) .arguments),
        ⟨st.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
          change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
          rw [atSt.hostConfig_eq]
          exact hStep), rfl⟩,
        rfl, rfl, rfl, rfl, rfl⟩
    · cases bad
    · cases bad
  | NoRoute =>
    have refused := post.never .NoRoute rfl
    simp only [ConfiguredHeaderRefusal, destination] at refused
    rcases refused with ⟨bad, _⟩ | ⟨_, hConf⟩ | ⟨_, bad, _⟩
    · cases bad
    · set dst128 := core.num.U128.from_be_bytes da
      have hkey (pay : List UInt8) : sendKey (sendOf rq pay) =
          ⟨true, RfcFormIpReading.ipAddrOf rq.source, natBytes 16 dst128.val, rq.tos.val⟩ := by
        simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, destination,
          RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire]
      have hno := ipNative_no_firstHop6_of_configuredHop6_none (e4 := e4) (g4 := st.groups4) (g6 := st.groups6)
        (src := RfcFormIpReading.ipAddrOf rq.source) (tos := rq.tos.val) atSt.inv.paths hConf
      apply ipNativeEvolvedRel_never_clause_of_step atSt header
      intro _
      have hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
          (.send6Refused (RfcFormIpReading.ipRequestOf rq) .noRoute) st.q := by
        apply Whole.StepSend6RefusedFacts.step
        refine ⟨fun pay _ => ?_, rfl⟩
        exact ⟨hv6 pay, (fun bad => by cases bad),
          Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, fun ⟨nh, hfh⟩ => by
            rw [RfcFormIpReading.ipRequestOf_send, hkey, Whole.firstHop_cfg6] at hfh
            exact hno ⟨nh, hfh⟩⟩)⟩,
          (fun _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
          (fun _ _ _ bad => by cases bad)⟩
      exact ⟨.normal (.send6Refused (RfcFormIpReading.ipRequestOf rq) .noRoute),
        ⟨st.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
          change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
          rw [atSt.hostConfig_eq]
          exact hStep), rfl⟩,
        rfl, rfl, rfl, rfl, rfl⟩
    · cases bad
  | TooLarge most6 =>
    have refused := post.never (.TooLarge most6) rfl
    simp only [ConfiguredHeaderRefusal, destination] at refused
    rcases refused with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨most6', heq, hgt, sa, nh, hsrc_eq, hConf, hcap⟩
    · cases bad
    · cases bad
    · injection heq with heq
      subst heq
      have hbuilt := ipNative_header_tooLarge_v6_built atSt.inv destination hsrc_eq hgt hcap header
      set dst128 := core.num.U128.from_be_bytes da
      have hkey (pay : List UInt8) : sendKey (sendOf rq pay) =
          ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩ := by
        simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, destination,
          RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire]
      apply ipNativeEvolvedRel_never_clause_of_step atSt header
      intro _
      rcases ipNative_firstHop6_of_configuredHop6_some (e4 := e4) (g4 := st.groups4) (g6 := st.groups6)
          (src := wire sa.val) (tos := rq.tos.val) atSt.inv.paths hConf with
          ⟨hop, hfh⟩ | ⟨gw, hlpm, hfh⟩
      · have hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
            (.send6Refused (RfcFormIpReading.ipRequestOf rq) .tooLarge) st.q := by
          apply Whole.StepSend6RefusedFacts.step
          refine ⟨fun pay hpay => ?_, rfl⟩
          exact ⟨hv6 pay, (fun bad => by cases bad),
            Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hbuilt pay hpay,
              ⟨hop, by rw [RfcFormIpReading.ipRequestOf_send, hkey, Whole.firstHop_cfg6]; exact hfh⟩⟩))⟩,
            (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
            (fun _ _ _ bad => by cases bad)⟩
        exact ⟨.normal (.send6Refused (RfcFormIpReading.ipRequestOf rq) .tooLarge),
          ⟨st.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
            change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
            rw [atSt.hostConfig_eq]
            exact hStep), rfl⟩,
          rfl, rfl, rfl, rfl, rfl⟩
      · have hStep : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) none (some gw))
            ipChoices st.q (.send6Refused (RfcFormIpReading.ipRequestOf rq) .tooLarge) st.q := by
          apply Whole.StepSend6RefusedFacts.step
          refine ⟨fun pay hpay => ?_, rfl⟩
          exact ⟨hv6 pay, (fun bad => by cases bad),
            Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hbuilt pay hpay,
              ⟨natBytes 16 gw.val, by rw [RfcFormIpReading.ipRequestOf_send, hkey, Whole.firstHop_cfg6]; exact hfh⟩⟩))⟩,
            (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
            (fun _ _ _ bad => by cases bad)⟩
        exact ⟨.routed (.send6Refused (RfcFormIpReading.ipRequestOf rq) .tooLarge) st.q.aged none (some gw),
          atSt.step_routed (by simp [Whole.Ev.Reconfig]) (fun _ h => by cases h)
            (fun gw' h => by injection h with h; subst h; exact ⟨dst128.bv, hlpm⟩) hStep,
          rfl, rfl, rfl, rfl, rfl⟩
  | LocalNetwork =>
    exact False.elim ((ipNative_header_never_variant_cases post).2.1 rfl)
  | AddressUnreachable6 =>
    exact False.elim ((ipNative_header_never_variant_cases post).2.2 rfl)

/-- Complete IPv6 `.Now` header clause (`wrap` + `age` and `headerRefusal`) on
`IpNativeEvolvedRel` across `68..65535` and arbitrary `r4`/`r6` under
`IpNativeStaticRoutes6Clean` and `Last6Fresh r6 s`. Empty `r6` retains existing
`.normal` replay; nonempty `r6` retains `.routed` on on-link sends and emits
`.routedWrap6` on off-link sends. -/
theorem ipNativeEvolvedAt_header_v6_now
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean6 : IpNativeStaticRoutes6Clean r6 st.q.paths)
    (hFresh : Last6Fresh r6 s)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd)) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  by_cases empty : r6 = []
  · exact ipNativeEvolvedRel_header_v6_of_empty_r6 ⟨c, e4, e6, r4, r6, st, atSt⟩
      (atSt.inv.routes6Take.trans empty) destination
  · dsimp only [IpNativeHeaderClause]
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
      obtain ⟨_, s', out', ev, hwrap, _, hdrop40, hs'Now, _, _, hInv1, _, _, _, _,
          hStep1, _, hB1, hA1, hU1, hD1, hT1, _⟩ :=
        ipNativeEvolvedAt_wrap6_operative atSt hFresh destination header now hMono out houtLen
      have hs'Clock : s'.host.now.val = r.clock l now := by rw [hs'Now, ht_eq]
      let frame : StackBoundary.Frame :=
        ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let q1 : Whole.State :=
        { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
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
      have hT1' : ipEvolvedTime c₀ ev = some (r.clock l now) := by rw [hT1, hs'Clock]
      have hBA : ipEvolvedBelow c₀ eva = [] := rfl
      have hAA : ipEvolvedAbove c₀ eva = [] := rfl
      have hUA : ipEvolvedUp c₀ eva = [] := rfl
      have hDA : ipEvolvedDown c₀ eva = [] := rfl
      have hTA : ipEvolvedTime c₀ eva = some (r.clock l now) := rfl
      have hKept2 : Kept r RfcFormIpReading.ipReading (l ++ es)
          (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) := by
        refine ⟨⟨_, hRunsInit2⟩, ?_, ?_, ?_, ?_⟩
        · simpa [es, tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
            hB1, hBA, List.flatMap_append] using atSt.kept.below
        · simpa [es, tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r,
            ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hA1, hAA, List.flatMap_append,
            ipSendOf_eq, IpLayerSend.ipWire_eq_wire, wire_drop] using
            congrArg (· ++ [Whole.FromTransport.send (sendOf rq (wire (out.val.drop hd.len.val)))])
              atSt.kept.above
        · simpa [es, Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons,
            List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU1, hUA,
            List.flatMap_append] using atSt.kept.up
        · simpa [es, Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
            List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
            hD1, hDA, List.flatMap_append] using
            forall₂_snoc_wrap6 atSt.kept.down
              (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq, IpLayerSend.ipWire_eq_wire])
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
      refine ⟨s', out', es, hwrap, by rw [hLenVal]; exact hdrop40,
        ⟨c, e4, e6, r4, r6, { st with q := q2 }, {
          cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
          routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
          runs := hRuns2, inv := hInv2, v6_entries := hV6_2, kept := hKept2
          now_eq := by rw [hs'Clock, hLatest2]
          aged := by rw [hq2Eq]; exact hs'Clock.symm }⟩,
        hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit
          (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunsInit2 hInv2.heldNone
          (fun f hf => by rw [← hMtu]; exact hInv2.owedWire f hf) hAt⟩
    · intro f sel
      obtain ⟨g, hRef, _, hStepRef⟩ :=
        ipNativeEvolvedAt_headerRefusal_v6 atSt clean6 hFresh empty destination header f sel
      exact ⟨g, hRef, hStepRef⟩

/-- Complete IPv6 header clause (`IpNativeHeaderClause`) on `IpNativeEvolvedRel`
across `68..65535` and arbitrary `r4`/`r6` under `IpNativeStaticRoutes6Clean`
and `Last6Fresh r6 s`, covering all 7 `Host.header_for` outcomes. -/
theorem ipNativeEvolvedAt_header_v6_of_clean
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean6 : IpNativeStaticRoutes6Clean r6 st.q.paths)
    (hFresh : Last6Fresh r6 s)
    (destination : rq.destination = .V6 da) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  obtain ⟨o, hHeader⟩ := ipNativeEvolvedInv_header_totality atSt.inv rq
  cases o with
  | Now hd => exact ipNativeEvolvedAt_header_v6_now atSt clean6 hFresh destination hHeader
  | Later => exact ipNativeEvolvedRel_header_later_clause ⟨c, e4, e6, r4, r6, st, atSt⟩ hHeader
  | Never f => exact ipNativeEvolvedAt_header_never_v6 atSt hFresh destination hHeader

/-- Complete IPv4 header clause (`IpNativeHeaderClause`) on `IpNativeEvolvedRel`
across `68..65535` and arbitrary `r4`/`r6` under `IpNativeStaticRoutes4Clean`
alone — discharging `.Now`, `.Later`, and all 5 `.Never` variants including
`.TooLarge _` with zero residual IPv4 header premise. -/
theorem ipNativeEvolvedAt_header_v4_of_clean_complete
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean4 : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (destination : rq.destination = .V4 da) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq :=
  ipNativeEvolvedAt_header_v4_of_clean atSt clean4 destination
    (fun most4 _ => (ipNativeV4RefusalOperativeReady_tooLarge_of_clean (most4 := most4)
      atSt clean4 destination).1)

/-- Complete closure of `IpNativeStaticHeaderRouteObligation` (both `routedV4`
and `routedV6`) from `IpNativeStaticRoutes4Clean`, `IpNativeStaticRoutes6Clean`,
and `Last6Fresh` alone. -/
theorem ipNativeStaticHeaderRouteObligation_of_clean
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit}
    (v4Clean : ∀ c e4 e6 r4 r6 st,
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (v6Clean : ∀ c e4 e6 r4 r6 st,
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeStaticRoutes6Clean r6 st.q.paths)
    (fresh6 : liveRoutes6 s ≠ [] → Last6Fresh (liveRoutes6 s) s) :
    IpNativeStaticHeaderRouteObligation c₀ e4₀ g4 g6 six₀ ctor s l h rq where
  routedV4 := fun da hdst _ c e4 e6 r4 r6 st _ atSt _ =>
    ipNativeEvolvedAt_header_v4_of_clean_complete atSt (v4Clean c e4 e6 r4 r6 st atSt) hdst
  routedV6 := fun da hdst hne =>
    ⟨fresh6 hne, fun c e4 e6 r4 r6 st _ atSt _ =>
      ipNativeEvolvedAt_header_v6_of_clean atSt (v6Clean c e4 e6 r4 r6 st atSt)
        (by rw [← atSt.inv.routes6Take]; exact fresh6 hne) hdst⟩

/-- Direct assembly of `IpNativeHighMtuLiveRouteObligations` (consumed by
`ipNativeEvolvedRel_admittedClockSpec_full_range`) with 100% of `headerStatic`
discharged via `.routedWrap4` and `.routedWrap6` from route-cache cleanliness
and `Last6Fresh` alone. -/
theorem ipNativeHighMtuLiveRouteObligations_of_clean_wraps
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (arriveReady : ∀ {c e4 e6 r4 r6 s l h st} (now : U64),
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      s.host.now.val ≤ callTime now →
      IpEvolvedArriveReady c e4 r4 r6 s st now)
    (sixFit : ∀ {s l h},
      IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      SixFitBounds s)
    (prepareClean : ∀ {c e4 e6 r4 r6 s l h st},
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (clean6 : ∀ {c e4 e6 r4 r6 s l h st},
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeStaticRoutes6Clean r6 st.q.paths)
    (fresh6 : ∀ {s l h},
      IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      liveRoutes6 s ≠ [] → Last6Fresh (liveRoutes6 s) s) :
    IpNativeHighMtuLiveRouteObligations R MB c₀ e4₀ g4 g6 six₀ ctor where
  arriveReady := arriveReady
  sixFit := sixFit
  headerStatic := fun _ rel =>
    ipNativeStaticHeaderRouteObligation_of_clean
      (fun _ _ _ _ _ _ atSt => prepareClean atSt)
      (fun _ _ _ _ _ _ atSt => clean6 atSt)
      (fresh6 rel)
  prepareClean := prepareClean

end NativeRoute6OperativeHeader

#print axioms ipNativeEvolvedAt_header_never_v6
#print axioms ipNativeEvolvedAt_header_v6_now
#print axioms ipNativeEvolvedAt_header_v6_of_clean
#print axioms ipNativeEvolvedAt_header_v4_of_clean_complete
#print axioms ipNativeStaticHeaderRouteObligation_of_clean
#print axioms ipNativeHighMtuLiveRouteObligations_of_clean_wraps

end StackGlue.Poll
