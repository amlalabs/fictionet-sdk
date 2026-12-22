import StackProofs.Top.Glue.PollNativeRoute4OperativeWrap
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusals
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuPackets

/-! Direct lift of the operative `.routedWrap4` IPv4 wrap transition into
`IpNativeHeaderClause`, `IpNativeStaticHeaderRouteObligation`, and
`ipNativeEvolvedRel_admittedClockSpec_full_range`:
1. `ipNativeEvolvedAt_header_v4_now`: discharges the complete `.Now` branch
   (both `wrap` + `age` and `headerRefusal`) of `IpNativeHeaderClause` on
   `IpNativeEvolvedRel` across `68..65535` and arbitrary live static routes
   `r4`/`r6` under `IpNativeStaticRoutes4Clean`;
2. `ipNativeV4RefusalOperativeReady_noRoute_of_clean`: discharges the IPv4
   `.Never .NoRoute` operative readiness condition directly from
   `IpNativeStaticRoutes4Clean`;
3. `ipNativeEvolvedAt_header_v4_of_clean`: discharges ALL IPv4 `Host.header_for`
   outcomes (`.Now`, `.Later`, `.Never f`) into `IpNativeHeaderClause` on
   `IpNativeEvolvedRel` under `IpNativeStaticRoutes4Clean` plus the residual
   `.TooLarge _` check when `r4 ≠ []`;
4. `ipNativeStaticHeaderRouteObligation_of_v4_clean`: directly supplies
   `IpNativeStaticHeaderRouteObligation.routedV4` for consumption by
   `ipNativeEvolvedRel_header_of_static_obligation` and
   `ipNativeEvolvedRel_admittedClockSpec_full_range`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeRoute4OperativeHeader

variable {R MB : Usize}

private theorem forall₂_snoc_wrap4 {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ P xs ys) (hxy : P x y) : List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

/-- Complete IPv4 `.Now` header clause (`wrap` + `headerRefusal`) on the actual
operative `IpNativeEvolvedRel` across `68..65535` and arbitrary `r4`/`r6` under
`IpNativeStaticRoutes4Clean`. Empty `r4` retains existing `.normal` replay;
nonempty `r4` retains `.routed` whenever cached-first-hop holds and emits
`.routedWrap4` when an off-link static-route send has no matching persistent entry. -/
theorem ipNativeEvolvedAt_header_v4_now
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd)) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  by_cases empty : r4 = []
  · exact ipNativeEvolvedRel_header_v4_of_empty_r4 ⟨c, e4, e6, r4, r6, st, atSt⟩
      (atSt.inv.routes4Take.trans empty) destination
  · dsimp only [IpNativeHeaderClause]
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have hclk (now : U64) : r.clock l now = max (callTime now) s.host.now.val := by
      simp only [Machines.Rfc.clock, r, atSt.now_eq]
    obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged destination
    have hEqO : o = .Now hd := Library.ok_inj (post.header_eq.symm.trans header)
    obtain ⟨_, _, _, hBytes, _, _, _, _⟩ := post.now hd hEqO
    refine ⟨.Now hd, header, ?_, (fun bad => by cases bad), (fun _ bad => by cases bad)⟩
    intro hd' hEqHd
    injection hEqHd with hEqHd
    subst hEqHd
    refine ⟨?_, ?_⟩
    · intro now _ out hfit hsized
      have houtLen : out.length = hd.requested.bytes.val := by omega
      have ht_eq : r.clock l now = max (callTime now) s.host.now.val := hclk now
      obtain ⟨selected, s', out', dg, ev, hwrap, _, _, hdrop, hs'Now, _, hInv1, _, _,
          hStep1, hB1, hA1, hU1, hD1, hT1, _⟩ :=
        ipNativeEvolvedAt_wrap4_operative atSt clean empty destination header now out houtLen
      have hs'Clock : s'.host.now.val = r.clock l now := by rw [hs'Now, ht_eq]
      let q1 : Whole.State := { st.q with
        paths := persistentPathsAfterWrap4 st.q.paths (redirOf s.host) (redirOf s'.host)
        sent4 := st.q.sent4 ++ [(s'.host.now.val, (hostOf c e4 e6 st.groups4 st.groups6).mdl, dg)] }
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
        rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hInv1.six (hInv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hInv1.loopback hInv1.timeout4
      have hRuns2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
          (IpNativeEvolvedStep c₀) (l ++ es) { st with q := q2 } := by
        rw [show l ++ es = (l ++ [ev]) ++ [eva] by simp [es]]
        exact .snoc hRuns1 ⟨id, q2, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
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
            forall₂_snoc_wrap4 atSt.kept.down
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
      refine ⟨s', out', es, hwrap, hdrop,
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
        ipNativeEvolvedAt_headerRefusal_v4 atSt clean destination header f sel
      exact ⟨g, hRef, hStepRef⟩

/-- Under `IpNativeStaticRoutes4Clean`, an IPv4 `.Never .NoRoute` decision
never collides with a cached route entry at `sendKey (sendOf rq [])`,
discharging `IpNativeV4RefusalOperativeReady` directly. -/
theorem ipNativeV4RefusalOperativeReady_noRoute_of_clean
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never .NoRoute)) :
    IpNativeV4RefusalOperativeReady c e4 r4 st rq .NoRoute := by
  by_cases empty : r4 = []
  · subst empty; exact IpNativeV4RefusalOperativeReady.of_empty_r4
  · apply IpNativeV4RefusalOperativeReady.of_route_none
    cases hFind : st.q.paths.route (sendKey (sendOf rq [])) with
    | none => rfl
    | some entry =>
      exfalso
      have hMem : entry ∈ st.q.paths.routes := by
        unfold HostPaths.route at hFind; exact List.mem_of_find?_eq_some hFind
      have hEntryKey : entry.key = sendKey (sendOf rq []) := by
        unfold HostPaths.route at hFind
        simpa using List.find?_some hFind
      have hIs4 : entry.key.ipv6 = false := by
        rw [hEntryKey]; simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, destination]
      obtain ⟨rs, rd, rt, rg, hRedir, hKeyRed, _⟩ := clean.noStaleDefault empty entry hMem hIs4
      obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged destination
      have hEqO : o = .Never .NoRoute := Library.ok_inj (post.header_eq.symm.trans header)
      have refused := post.never .NoRoute hEqO
      simp only [NativeHeaderRefusal, destination] at refused
      rcases refused with ⟨bad, _⟩ | ⟨_, sa, hSrcEq, hConf⟩ | ⟨_, bad, _⟩
      · cases bad
      · set src32 := core.num.U32.from_be_bytes sa
        set dst32 := core.num.U32.from_be_bytes da
        have hSendKey : sendKey (sendOf rq []) =
            ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
          simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hSrcEq, destination,
            RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32,
            ← u32_from_be_bytes_wire]
        rw [hEntryKey, hSendKey] at hKeyRed
        have hSrcBytes : natBytes 4 src32.val = natBytes 4 rs.val := congrArg PathKey.source hKeyRed
        have hDstBytes : natBytes 4 dst32.val = natBytes 4 rd.val := congrArg PathKey.destination hKeyRed
        have hTosEq : rq.tos.val = rt.val := congrArg PathKey.tos hKeyRed
        have hrs : rs = src32 := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hSrcBytes.symm)
        have hrd : rd = dst32 := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hDstBytes.symm)
        have hrt : rt = rq.tos := UScalar.eq_of_val_eq hTosEq.symm
        subst hrs; subst hrd; subst hrt
        have hRedNonBcast : bcastHop4 e4 rg = false := by
          unfold redirOf at hRedir
          split_ifs at hRedir with hSet
          injection hRedir with hProd
          have hRg : s.host.redirect4_gw = rg := congrArg (fun x => x.2.2.2) hProd
          exact hRg ▸ atSt.inv.redirGateway hSet
        obtain ⟨sg, _, hNone⟩ := hConf
        have hNone := senderHop4_none hNone
        unfold hop4WithStatic at hNone
        by_cases hDir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src32.val) (natBytes 4 dst32.val) = true
        · simp [hDir] at hNone
        · have hDirF : direct4 (hostOf c e4 [] [] []) (natBytes 4 src32.val) (natBytes 4 dst32.val) = false :=
            Bool.eq_false_iff.mpr hDir
          simp [hDirF, hRedir, IpLayerHost.gatewayHop4, hRedNonBcast] at hNone
      · cases bad

/-- Complete IPv4 header clause (`IpNativeHeaderClause`) on `IpNativeEvolvedRel`
across `68..65535` and arbitrary `r4`/`r6` under `IpNativeStaticRoutes4Clean`,
discharging `.Now`, `.Later`, `.Never .Arguments`, `.Never .NoRoute`, and
unreachable variants automatically and leaving only the residual `.TooLarge _`
operative readiness condition when `r4 ≠ []`. -/
theorem ipNativeEvolvedAt_header_v4_of_clean
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (destination : rq.destination = .V4 da)
    (tooLargeReady : ∀ most4,
      Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge most4)) →
      IpNativeV4RefusalOperativeReady c e4 r4 st rq (.TooLarge most4)) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  obtain ⟨o, hHeader⟩ := ipNativeEvolvedInv_header_totality atSt.inv rq
  cases o with
  | Now hd => exact ipNativeEvolvedAt_header_v4_now atSt clean destination hHeader
  | Later => exact ipNativeEvolvedRel_header_later_clause ⟨c, e4, e6, r4, r6, st, atSt⟩ hHeader
  | Never f =>
    cases f with
    | Arguments => exact ipNativeEvolvedAt_header_never_v4 atSt destination hHeader trivial
    | NoRoute =>
      exact ipNativeEvolvedAt_header_never_v4 atSt destination hHeader
        (ipNativeV4RefusalOperativeReady_noRoute_of_clean atSt clean destination hHeader)
    | TooLarge most4 =>
      exact ipNativeEvolvedAt_header_never_v4 atSt destination hHeader (tooLargeReady most4 hHeader)
    | LocalNetwork => exact ipNativeEvolvedAt_header_never_v4 atSt destination hHeader trivial
    | AddressUnreachable6 => exact ipNativeEvolvedAt_header_never_v4 atSt destination hHeader trivial

/-- Direct `IpNativeStaticHeaderRouteObligation` assembly consuming the new
`.routedWrap4` transition for the entire `routedV4` field (plugged directly into
`ipNativeEvolvedRel_header_of_static_obligation`, `IpNativeHighMtuLiveRouteObligations`,
and `ipNativeEvolvedRel_admittedClockSpec_full_range`). -/
theorem ipNativeStaticHeaderRouteObligation_of_v4_clean
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit}
    (v4Clean : ∀ c e4 e6 r4 r6 st,
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (v4TooLargeReady : ∀ c e4 e6 r4 r6 st da most4,
      rq.destination = .V4 da → liveRoutes4 s ≠ [] →
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge most4)) →
      IpNativeV4RefusalOperativeReady c e4 r4 st rq (.TooLarge most4))
    (routedV6 : ∀ da, rq.destination = .V6 da → liveRoutes6 s ≠ [] →
      (∀ c e4 e6 r4 r6 st o,
        IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
        IpNativeHeaderPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o →
        IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq)) :
    IpNativeStaticHeaderRouteObligation c₀ e4₀ g4 g6 six₀ ctor s l h rq where
  routedV4 := fun da hdst hne c e4 e6 r4 r6 st _ atSt _ =>
    ipNativeEvolvedAt_header_v4_of_clean atSt (v4Clean c e4 e6 r4 r6 st atSt) hdst
      (fun most4 hTL => v4TooLargeReady c e4 e6 r4 r6 st da most4 hdst hne atSt hTL)
  routedV6 := routedV6

/-- Direct consumption of the operative `.routedWrap4` header lift inside
`ipNativeEvolvedRel_admittedClockSpec_full_range`: constructs
`IpNativeHighMtuLiveRouteObligations` with `headerStatic`'s IPv4 routed branch
discharged via `ipNativeStaticHeaderRouteObligation_of_v4_clean`. -/
theorem ipNativeHighMtuLiveRouteObligations_of_v4_operative_wrap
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
    (v4TooLargeReady : ∀ {c e4 e6 r4 r6 s l h st} (rq : IpSend U32 Unit) (da : Array U8 4#usize) (most4 : U32),
      rq.destination = .V4 da → liveRoutes4 s ≠ [] →
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge most4)) →
      IpNativeV4RefusalOperativeReady c e4 r4 st rq (.TooLarge most4))
    (routedV6 : ∀ {s l h} (rq : IpSend U32 Unit),
      IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      ∀ da, rq.destination = .V6 da → liveRoutes6 s ≠ [] →
        (∀ c e4 e6 r4 r6 st o,
          IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
          IpNativeHeaderPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o →
          IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq)) :
    IpNativeHighMtuLiveRouteObligations R MB c₀ e4₀ g4 g6 six₀ ctor where
  arriveReady := arriveReady
  sixFit := sixFit
  headerStatic := fun rq rel =>
    ipNativeStaticHeaderRouteObligation_of_v4_clean
      (fun _ _ _ _ _ _ atSt => prepareClean atSt)
      (fun _ _ _ _ _ _ da most4 hdst hne atSt hTL => v4TooLargeReady rq da most4 hdst hne atSt hTL)
      (routedV6 rq rel)
  prepareClean := prepareClean

end NativeRoute4OperativeHeader

#print axioms ipNativeEvolvedAt_header_v4_now
#print axioms ipNativeV4RefusalOperativeReady_noRoute_of_clean
#print axioms ipNativeEvolvedAt_header_v4_of_clean
#print axioms ipNativeStaticHeaderRouteObligation_of_v4_clean
#print axioms ipNativeHighMtuLiveRouteObligations_of_v4_operative_wrap

end StackGlue.Poll
