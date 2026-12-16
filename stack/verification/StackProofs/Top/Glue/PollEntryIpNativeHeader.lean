import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollNativeLowerQuietCache

/-! Native `68..65535` IP header specification over `IpNativeEvolvedRel`:
1. `IpNativeHeaderClause`: exact statement matching `IpNativeAdmittedOperations.header`
   (`PollEntryIpNativeMinMtuAdmitted.lean`) across the full native `68..65535`
   device MTU range;
2. `ipNativeEvolvedRel_header_of_empty_routes` (and per-family
   `ipNativeEvolvedRel_header_v4_of_empty_r4` /
   `ipNativeEvolvedRel_header_v6_of_empty_r6`): proves the exact
   `IpNativeHeaderClause` on unmodified `IpNativeEvolvedRel` across the entire
   `68..65535` range when the relevant static route table is empty;
3. Unconditional full-range `ipNativeEvolvedRel_header_totality`,
   `ipNativeEvolvedRel_header_later`, and `IpNativeHeaderPost` readback
   for arbitrary live static routes `r4`/`r6`;
4. `IpNativeStaticHeaderRouteObligation`: exact symbolic obligations for the
   remaining static-route branches citing `IpNativeEvolvedInv.paths` (`ConfiguredPaths`),
   `IpConfiguredRouteCache` (`Last6Fresh`), and `IpEvolvedStep.routed`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderRel

variable {R MB : Usize}

/-- Exact header specification clause matching `IpNativeAdmittedOperations.header`
for a single state `(s, l, h)` and send request `rq`. -/
def IpNativeHeaderClause
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (rq : IpSend U32 Unit) : Prop :=
  let m := ipTakes R MB
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  let Rel := IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
  ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o ∧
    (∀ hd, o = .Now hd →
      (∀ (now : U64), s.host.now.val ≤ callTime now →
        ∀ (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.payload.val →
        ∃ s'' out' es, m.LayerInst.wrap s now rq out = ok (s'', out') ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          Rel s'' (l ++ es)
            (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
                   .down (.unit hd.requested out'.val)]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
      ∀ f selected, ∃ g, headerRefusal m.LayerInst s hd.len selected f = ok g ∧
        ∀ now : U64, ∃ es,
          Rel s (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
    (o = .Later → ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max) ∧
    (∀ f, o = .Never f → ∀ now : U64, ∃ es,
      Rel s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))

private theorem forall₂_snoc {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ P xs ys) (hxy : P x y) : List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

/-- Lift a link refusal after a header on the current model state into the
operational history, including its link request and both refusal observations. -/
theorem ipNativeEvolvedRel_headerRefusal_of_step
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    {f g : fictionet_interface_datagrams.SendRefusal} {ev : IpEvolvedEv}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hSameReason : sendRefusalOf g = sendRefusalOf f)
    (step : IpNativeEvolvedStep c₀ st ev st)
    (hB : ipEvolvedBelow c₀ ev = [.unsent (sendRefusalOf f)])
    (hA : ipEvolvedAbove c₀ ev = [.request (RfcFormIpReading.ipRequestOf rq)])
    (hD : ipEvolvedDown c₀ ev = [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val])
    (hU : ipEvolvedUp c₀ ev = [.refused (sendRefusalOf f)])
    (hT : ipEvolvedTime c₀ ev = none)
    (now : U64) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ [ev])
        (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
      r.At (r.clock l now) [ev] ∧ OnTime r l [ev] (r.clock l now) (r.clock l now) := by
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hRuns' := Machines.Rfc.Runs.snoc atSt.runs step
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) := by
    refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
        Machines.Rfc.ofSteps, hB, List.flatMap_append, ipSendRefusalOf_eq] using
        congrArg (· ++ [Whole.Below.unsent (sendRefusalOf f)]) atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
        Machines.Rfc.ofSteps, hA, List.flatMap_append, ipSendOf_eq] using
        congrArg (· ++ [Whole.FromTransport.request (RfcFormIpReading.ipRequestOf rq)]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons,
        List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
        hU, List.flatMap_append] using
        forall₂_snoc atSt.kept.up
          (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq, hSameReason])
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
        hD, List.flatMap_append] using
        forall₂_snoc atSt.kept.down
          (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq])
  have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht' => by
    rw [List.mem_singleton] at hx
    rw [hx, show r.time ev = none from hT] at ht'
    cases ht'
  exact ⟨⟨c, e4, e6, r4, r6, st, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
    routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
    runs := hRuns', inv := atSt.inv, v6_entries := atSt.v6_entries, kept := hKept'
    now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, IpLayerTop.latest_singleton_none r ev hT, Nat.max_zero]
    aged := atSt.aged }⟩, hAt,
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunsInit' atSt.inv.heldNone (fun f0 hf0 => by rw [← hMtu]; exact atSt.inv.owedWire f0 hf0) hAt⟩

private theorem ipNativeEvolvedRel_header_of_rfcPost
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {o}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hrfc : IpNativeHeaderRfcPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  dsimp only [IpNativeHeaderClause]
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hclk (now : U64) : r.clock l now = max (callTime now) s.host.now.val := by
    simp only [Machines.Rfc.clock, r, atSt.now_eq]
  refine ⟨o, hrfc.header_eq, ?_, hrfc.later, ?_⟩
  · intro hd ho
    obtain ⟨_, _, hbytes, hwrapSpec, hunsentSpec⟩ := hrfc.now hd ho
    refine ⟨?_, ?_⟩
    · intro now hMono out hfit hsized
      have houtLen : out.length = hd.requested.bytes.val := by omega
      have ht_eq : r.clock l now = max (callTime now) s.host.now.val := hclk now
      obtain ⟨s', out', e, q1, hwrap, _, hdrop, hStep1, hNr1, hBel1, hAbv1, hUp1, hDwn1,
          hTime1, hs'Now, hq1Reasm, hq1Aged, hInv1⟩ :=
        hwrapSpec now (r.clock l now) out ht_eq houtLen
      have hle_t : st.q.aged ≤ r.clock l now := by rw [atSt.aged, ht_eq]; exact Nat.le_max_right _ _
      obtain ⟨keep4, keep6, q2, hStep2, hInv2, hq2Eq⟩ :=
        hInv1.age_step (r.clock l now) (by rw [hq1Aged]; exact hle_t) (by rw [hs'Now])
      let eva : IpEvolvedEv := .normal (.age (r.clock l now) keep4 keep6)
      let es : List IpEvolvedEv := [.normal e, eva]
      have hRuns1 := atSt.snoc_normal hStep1 hNr1
      have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
        unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
        rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hInv1.six
      have hRuns2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
          (l ++ es) { st with q := q2 } := by
        rw [show l ++ es = (l ++ [.normal e]) ++ [eva] by simp [es]]
        exact .snoc hRuns1 ⟨q2, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
          change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 _ q2
          rw [hHost1]; exact hStep2), rfl⟩
      have hRunsInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) { st with q := q2 } :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
          hRuns2
      have hB1 : ipEvolvedBelow c₀ (.normal e) = [] := hBel1
      have hA1 : ipEvolvedAbove c₀ (.normal e) = [.send (sendOf rq (wire (out.val.drop hd.len.val)))] := hAbv1
      have hU1 : ipEvolvedUp c₀ (.normal e) = [] := hUp1
      have hD1 : ipEvolvedDown c₀ (.normal e) = [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] := hDwn1
      have hT1 : ipEvolvedTime c₀ (.normal e) = some (r.clock l now) := hTime1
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
        · simpa [es, tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
            Machines.Rfc.ofSteps, hA1, hAA, List.flatMap_append, ipSendOf_eq,
            IpLayerSend.ipWire_eq_wire, wire_drop] using
            congrArg (· ++ [Whole.FromTransport.send (sendOf rq (wire (out.val.drop hd.len.val)))])
              atSt.kept.above
        · simpa [es, Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons,
            List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU1, hUA,
            List.flatMap_append] using atSt.kept.up
        · simpa [es, Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
            List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
            hD1, hDA, List.flatMap_append] using
            forall₂_snoc atSt.kept.down
              (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq, IpLayerSend.ipWire_eq_wire])
      have hAt : r.At (r.clock l now) es := by
        intro x hx t' ht'
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Option.some.inj (ht'.symm.trans hT1)
        · exact Option.some.inj (ht'.symm.trans hTA)
      have hLatest2 : r.latest (l ++ es) = r.clock l now := by
        rw [IpLayerTop.latest_append]
        have hEsLat : r.latest es = r.clock l now := by
          change r.latest ([.normal e] ++ [eva]) = _
          rw [IpLayerTop.latest_append,
            IpLayerTop.latest_singleton_some r (.normal e) (r.clock l now) hT1,
            IpLayerTop.latest_singleton_some r eva (r.clock l now) hTA,
            Nat.max_self]
        rw [hEsLat, ← atSt.now_eq, ht_eq]; omega
      have hV6_2 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q2.reasm := by
        rw [hq2Eq]; dsimp only; rw [hq1Reasm]; exact atSt.v6_entries
      refine ⟨s', out', es, hwrap, hdrop,
        ⟨c, e4, e6, r4, r6, { st with q := q2 }, {
          cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
          routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
          runs := hRuns2, inv := hInv2, v6_entries := hV6_2, kept := hKept2
          now_eq := by rw [hs'Now, hLatest2]
          aged := by rw [hq2Eq]; dsimp only; exact hs'Now.symm }⟩,
        hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit
          (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunsInit2 hInv2.heldNone
          (fun f hf => by rw [← hMtu]; exact hInv2.owedWire f hf) hAt⟩
    · intro f selected
      obtain ⟨g, hRef, hSameReason⟩ := configured_headerRefusal_ok s hd.len f selected
      refine ⟨g, hRef, fun now => ?_⟩
      obtain ⟨e, hStep, hNr, hBel, hAbv, hUp, hDwn, hTime⟩ := hunsentSpec (r.clock l now) f
      have step : IpNativeEvolvedStep c₀ st (.normal e) st := by
        refine ⟨st.q, (Whole.hostStep_iff hNr).2 ?_, rfl⟩
        change Whole.Step (st.hostConfig c₀) ipChoices st.q e st.q
        rw [atSt.hostConfig_eq]
        exact hStep
      exact ⟨[.normal e], ipNativeEvolvedRel_headerRefusal_of_step atSt hSameReason
        step hBel hAbv hDwn hUp hTime now⟩
  · intro f ho now
    obtain ⟨e, hStep, hNr, hBel, hAbv, hUp, hDwn, hTime⟩ := hrfc.never f ho (r.clock l now)
    have hRuns' := atSt.snoc_normal hStep hNr
    have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal e]) st :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
        hRuns'
    have hB : ipEvolvedBelow c₀ (.normal e) = [] := hBel
    have hA : ipEvolvedAbove c₀ (.normal e) = [.request (RfcFormIpReading.ipRequestOf rq)] := hAbv
    have hU : ipEvolvedUp c₀ (.normal e) = [.refused (sendRefusalOf f)] := hUp
    have hD : ipEvolvedDown c₀ (.normal e) = [] := hDwn
    have hT : ipEvolvedTime c₀ (.normal e) = none := hTime
    have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [.normal e])
        (h ++ [.above (.request rq), .up (.never f)]) := by
      refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
      · simpa [tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
          hB, List.flatMap_append] using atSt.kept.below
      · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
          Machines.Rfc.ofSteps, hA, List.flatMap_append, ipSendOf_eq] using
          congrArg (· ++ [Whole.FromTransport.request (RfcFormIpReading.ipRequestOf rq)]) atSt.kept.above
      · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons,
          List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
          hU, List.flatMap_append] using
          forall₂_snoc atSt.kept.up
            (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq])
      · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
          List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hD,
          List.flatMap_append] using atSt.kept.down
    have hAt : r.At (r.clock l now) [.normal e] := fun x hx _ ht' => by
      simp only [List.mem_singleton] at hx; subst hx; rw [show r.time (.normal e) = none from hT] at ht'; cases ht'
    exact ⟨[.normal e], ⟨c, e4, e6, r4, r6, st, {
      cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
      routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
      runs := hRuns', inv := atSt.inv, v6_entries := atSt.v6_entries, kept := hKept'
      now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, IpLayerTop.latest_singleton_none r (.normal e) hT, Nat.max_zero]
      aged := atSt.aged }⟩, hAt,
      ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        hRunsInit' atSt.inv.heldNone (fun f0 hf0 => by rw [← hMtu]; exact atSt.inv.owedWire f0 hf0) hAt⟩

private theorem ipNative_arguments_rfcPost
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {rq : IpSend U32 Unit}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (post : IpNativeHeaderPost c e4 e6 r4 r6 g4 g6 s q rq (.Never .Arguments)) :
    IpNativeHeaderRfcPost c e4 e6 r4 r6 g4 g6 s q rq (.Never .Arguments) := by
  refine {
    header_eq := post.header_eq
    now := fun _ bad => by cases bad
    later := fun bad => by cases bad
    never := ?_ }
  intro f same now
  cases same
  have refused := post.never .Arguments rfl
  cases destination : rq.destination with
  | V4 dst =>
      simp only [ConfiguredHeaderRefusal, destination] at refused
      rcases refused with ⟨_, invalid⟩ | ⟨bad, _⟩ | ⟨_, bad, _⟩
      · refine ⟨.send4Refused now 0 (RfcFormIpReading.ipRequestOf rq) .arguments,
          ?_, by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩
        apply Whole.StepSend4RefusedFacts.step
        refine ⟨?_, inv.sent4Ids.unique, rfl⟩
        intro pay length
        have unbuilt := invalid pay length
        exact ⟨⟨rfl, fun ⟨_, dg, _, sendable, _⟩ => unbuilt ⟨dg, sendable.1⟩⟩,
          Or.inl ⟨rfl, unbuilt⟩⟩
      · cases bad
      · cases bad
  | V6 dst =>
      simp only [ConfiguredHeaderRefusal, destination] at refused
      rcases refused with ⟨_, invalid⟩ | ⟨bad, _⟩ | ⟨_, bad, _⟩
      · refine ⟨.send6Refused (RfcFormIpReading.ipRequestOf rq) .arguments,
          ?_, by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩
        apply Whole.StepSend6RefusedFacts.step
        refine ⟨?_, rfl⟩
        intro pay length
        have family : ((RfcFormIpReading.ipRequestOf rq).send pay).ipv6 = true := by
          simp [Whole.SendRequest.send, RfcFormIpReading.ipRequestOf, destination]
        exact ⟨family, (fun bad => by cases bad),
          Or.inr ⟨rfl, Or.inl ⟨rfl, invalid pay length⟩⟩,
          (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)), (fun _ _ _ bad => by cases bad)⟩
      · cases bad
      · cases bad

/-- The actual `.Never .Arguments` header extends the public poll trace by
the normal SEND refusal, for any installed route tables. -/
theorem ipNativeEvolvedRel_header_arguments_at_poll_clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : Stack R MB} {l : List IpEvolvedEv} {h : List IpEv} {rq : IpSend U32 Unit}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s.ip l h)
    (ready : IpLast6FreshAtPollClock s)
    (header : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Never .Arguments)) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s.ip l h rq := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have post : ∃ o, IpNativeHeaderPost c e4 e6 r4 r6 st.groups4 st.groups6 s.ip st.q rq o := by
    cases destination : rq.destination with
    | V4 da => exact ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged destination
    | V6 da =>
        have fresh : Last6Fresh r6 s.ip := by
          intro nonempty hasHop
          have live : liveRoutes6 s.ip ≠ [] := by rwa [atSt.inv.routes6Take]
          exact (ready.2 live).resolve_left hasHop
        exact ipNativeEvolvedInv_header_v6 atSt.inv fresh atSt.aged destination
  obtain ⟨o, post⟩ := post
  obtain rfl := Library.ok_inj (post.header_eq.symm.trans header)
  exact ipNativeEvolvedRel_header_of_rfcPost atSt (ipNative_arguments_rfcPost atSt.inv post)

/-- Exact `IpNativeAdmittedOperations.header` clause for any IPv4 request across
the full `68..65535` native device MTU range on unmodified `IpNativeEvolvedRel`
whenever IPv4 static routes are empty (`liveRoutes4 s = []`). -/
theorem ipNativeEvolvedRel_header_v4_of_empty_r4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hEmpty4 : liveRoutes4 s = []) (hdst : rq.destination = .V4 da) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hr4 : r4 = [] := atSt.inv.routes4Take.symm.trans hEmpty4
  subst hr4
  obtain ⟨_, hrfc⟩ := ipNativeEvolvedInv_header_v4_rfc atSt.inv atSt.aged hdst
  exact ipNativeEvolvedRel_header_of_rfcPost atSt hrfc

/-- Exact `IpNativeAdmittedOperations.header` clause for any IPv6 request across
the full `68..65535` native device MTU range on unmodified `IpNativeEvolvedRel`
whenever IPv6 static routes are empty (`liveRoutes6 s = []`). -/
theorem ipNativeEvolvedRel_header_v6_of_empty_r6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hEmpty6 : liveRoutes6 s = []) (hdst : rq.destination = .V6 da) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hr6 : r6 = [] := atSt.inv.routes6Take.symm.trans hEmpty6
  subst hr6
  obtain ⟨_, hrfc⟩ := ipNativeEvolvedInv_header_v6_rfc atSt.inv atSt.aged hdst
  exact ipNativeEvolvedRel_header_of_rfcPost atSt hrfc

/-- **Full `68..65535` empty-route header theorem on unmodified `IpNativeEvolvedRel`:**
establishes the exact `IpNativeAdmittedOperations.header` specification (including
`wrap`, payload suffix preservation, `headerRefusal`, `Later` Busy + post-`prepare`
finite wake, `Never` refusals, `r.At`, and `OnTime`) for every IPv4 and IPv6
request whenever `liveRoutes4 s = [] ∧ liveRoutes6 s = []`. -/
theorem ipNativeEvolvedRel_header_of_empty_routes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hEmpty4 : liveRoutes4 s = []) (hEmpty6 : liveRoutes6 s = []) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  cases hdst : rq.destination with
  | V4 da => exact ipNativeEvolvedRel_header_v4_of_empty_r4 rel hEmpty4 hdst
  | V6 da => exact ipNativeEvolvedRel_header_v6_of_empty_r6 rel hEmpty6 hdst

/-- Unconditional totality of `Host.header_for` on `IpNativeEvolvedRel` across
the full `68..65535` device MTU range and arbitrary live static routes `r4`/`r6`. -/
theorem ipNativeEvolvedRel_header_totality
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  exact ipNativeEvolvedInv_header_totality atSt.inv rq

/-- Unconditional `Sending.Later` clause of `IpNativeAdmittedOperations.header`
on `IpNativeEvolvedRel` across the full `68..65535` device MTU range and
arbitrary live static routes `r4`/`r6`. -/
theorem ipNativeEvolvedRel_header_later
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hLater : Host.header_for (ipMem R MB) s.host rq = ok .Later) :
    let m := ipTakes R MB
    ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  exact ipNativeEvolvedInv_header_later_clause atSt.inv hLater

/-- Full `68..65535` static-route `IpNativeHeaderPost` readback on
`IpNativeEvolvedRel` for arbitrary live static routes `r4`/`r6` under
`Last6Fresh (liveRoutes6 s) s`. -/
theorem ipNativeEvolvedRel_header_exact_inv
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hFresh : Last6Fresh (liveRoutes6 s) s) :
    ∃ c e4 e6 r4 r6 st o,
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st ∧
      IpNativeHeaderPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  cases hdst : rq.destination with
  | V4 da =>
    obtain ⟨o, hp⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged hdst
    exact ⟨c, e4, e6, r4, r6, st, o, atSt, hp⟩
  | V6 da =>
    have hFresh6 : Last6Fresh r6 s := by rw [← atSt.inv.routes6Take]; exact hFresh
    obtain ⟨o, hp⟩ := ipNativeEvolvedInv_header_v6 atSt.inv hFresh6 atSt.aged hdst
    exact ⟨c, e4, e6, r4, r6, st, o, atSt, hp⟩

/-- Exact symbolic obligations for extending `IpNativeHeaderClause` from
`liveRoutes4 s = [] ∧ liveRoutes6 s = []` to nonempty live static routes on
`IpNativeEvolvedRel`:
1. `routedV4`: lifts a nonempty-`r4` IPv4 request from `IpNativeHeaderPost`
   (already proved across `68..65535` with exact `ConfiguredHop4`) into
   `IpNativeHeaderClause` across `IpEvolvedStep.routed` and
   `IpNativeEvolvedInv.paths` (`ConfiguredPaths` vs `CacheAfterSend` route insertion);
2. `routedV6`: lifts a nonempty-`r6` IPv6 request from `IpNativeHeaderPost`
   (already proved across `68..65535` under `Last6Fresh` with exact
   `ConfiguredHop6`) into `IpNativeHeaderClause` across `IpEvolvedStep.routed`,
   `IpNativeEvolvedInv.paths`, and `IpConfiguredRouteCache` (`Last6Fresh` vs
   `Host.tick` clock advance). -/
structure IpNativeStaticHeaderRouteObligation
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (rq : IpSend U32 Unit) : Prop where
  routedV4 : ∀ da, rq.destination = .V4 da → liveRoutes4 s ≠ [] →
    (∀ c e4 e6 r4 r6 st o,
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeHeaderPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o →
      IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq)
  routedV6 : ∀ da, rq.destination = .V6 da → liveRoutes6 s ≠ [] →
    Last6Fresh (liveRoutes6 s) s ∧
    (∀ c e4 e6 r4 r6 st o,
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeHeaderPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o →
      IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq)

/-- Full `68..65535` header clause on `IpNativeEvolvedRel` discharging empty-route
families unconditionally and reducing nonempty static-route families to
`IpNativeStaticHeaderRouteObligation`. -/
theorem ipNativeEvolvedRel_header_of_static_obligation
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (ob : IpNativeStaticHeaderRouteObligation c₀ e4₀ g4 g6 six₀ ctor s l h rq) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  cases hdst : rq.destination with
  | V4 da =>
    by_cases h4 : liveRoutes4 s = []
    · exact ipNativeEvolvedRel_header_v4_of_empty_r4 rel h4 hdst
    · obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
      obtain ⟨o, hp⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged hdst
      exact ob.routedV4 da hdst h4 c e4 e6 r4 r6 st o atSt hp
  | V6 da =>
    by_cases h6 : liveRoutes6 s = []
    · exact ipNativeEvolvedRel_header_v6_of_empty_r6 rel h6 hdst
    · obtain ⟨hFresh, hLift⟩ := ob.routedV6 da hdst h6
      obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
      have hFresh6 : Last6Fresh r6 s := by rw [← atSt.inv.routes6Take]; exact hFresh
      obtain ⟨o, hp⟩ := ipNativeEvolvedInv_header_v6 atSt.inv hFresh6 atSt.aged hdst
      exact hLift c e4 e6 r4 r6 st o atSt hp

end NativeHeaderRel

#print axioms ipNativeEvolvedRel_header_arguments_at_poll_clock
#print axioms ipNativeEvolvedRel_headerRefusal_of_step
#print axioms ipNativeEvolvedRel_header_v4_of_empty_r4
#print axioms ipNativeEvolvedRel_header_v6_of_empty_r6
#print axioms ipNativeEvolvedRel_header_of_empty_routes
#print axioms ipNativeEvolvedRel_header_totality
#print axioms ipNativeEvolvedRel_header_later
#print axioms ipNativeEvolvedRel_header_exact_inv
#print axioms ipNativeEvolvedRel_header_of_static_obligation

end StackGlue.Poll
