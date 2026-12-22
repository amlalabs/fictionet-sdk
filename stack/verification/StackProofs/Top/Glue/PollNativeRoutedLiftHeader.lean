import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollNativeRoutedLiftRuns
import StackProofs.Top.Glue.PollCursorFreshIpSpec

/-! Relation-level `IpNativeRoutedHeaderClause`, clock-free `headerDecision`
(matching `IpAdmittedClockSpec.headerDecision`), empty-route discharge, and
static-route obligation wiring on `IpNativeRoutedRel` / `ipNativeRoutedRfc`,
preserving `IpNativeStaticRoutes6Clean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftHeaderRel

variable {R MB : Usize}

/-- Exact header specification clause on `IpNativeRoutedRel` / `ipNativeRoutedRfc`. -/
def IpNativeRoutedHeaderClause
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (rq : IpSend U32 Unit) : Prop :=
  let m := ipTakes R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let Rel := IpNativeRoutedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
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

/-- Clock-free `headerDecision` on `IpNativeRoutedRel` matching
`IpAdmittedClockSpec.headerDecision` (`PollCursorFreshIpSpec.lean`). -/
theorem ipNativeRoutedRel_header_decision
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {log : List IpNativeRoutedEv} {hist : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s log hist) :
    ∃ o, (ipLayer R MB).header s rq = ok (o, s) ∧
      ∀ hd, o = .Now hd →
        hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧ hd.least.val ≤ RfcFormIpReading.ipMaxPacketLen := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  obtain ⟨o, decision⟩ := ipNativeRoutedInv_header_totality atSt.inv rq
  refine ⟨o, layer_header_of_host decision, ?_⟩
  intro hd ready; subst o
  obtain ⟨bound, least, _⟩ := IpLayerPads.header_shape (ipMem R MB) _ rq hd decision
  exact ⟨bound.trans (by decide), by rw [least]; exact Nat.zero_le _⟩

/-- Unconditional totality of `Host.header_for` on `IpNativeRoutedRel`. -/
theorem ipNativeRoutedRel_header_totality
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact ipNativeRoutedInv_header_totality atSt.inv rq

/-- Unconditional `Sending.Later` clause on `IpNativeRoutedRel`. -/
theorem ipNativeRoutedRel_header_later
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    {rq : IpSend U32 Unit}
    (rel : IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hLater : Host.header_for (ipMem R MB) s.host rq = ok .Later) :
    let m := ipTakes R MB
    ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact ipNativeRoutedInv_header_later_clause atSt.inv hLater

private theorem routed_forall₂_snoc {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ P xs ys) (hxy : P x y) : List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

theorem IpNativeRoutedAt.hostConfig_eq
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]
  exact hostsOfConfig_now atSt.cfgBase atSt.inv.six (atSt.inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) atSt.inv.loopback atSt.inv.timeout4

theorem IpNativeRoutedAt.runsInit
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) atSt.runs

/-- Lift an `IpNativeRoutedHeaderRfcPost` into `IpNativeRoutedHeaderClause`,
preserving `IpNativeRoutedInv` and `IpNativeStaticRoutes6Clean`. -/
theorem ipNativeRoutedRel_header_of_rfcPost
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {o}
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hrfc : IpNativeRoutedHeaderRfcPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o) :
    IpNativeRoutedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  dsimp only [IpNativeRoutedHeaderClause]
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hclk (now : U64) : r.clock l now = max (callTime now) s.host.now.val := by
    simp only [Machines.Rfc.clock, r, atSt.now_eq]
  refine ⟨o, hrfc.header_eq, ?_, hrfc.later, ?_⟩
  · intro hd ho
    obtain ⟨_, _, hbytes, hwrapSpec, hunsentSpec⟩ := hrfc.now hd ho
    refine ⟨?_, ?_⟩
    · intro now _ out hfit hsized
      have houtLen : out.length = hd.requested.bytes.val := by omega
      have ht_eq : r.clock l now = max (callTime now) s.host.now.val := hclk now
      obtain ⟨s', out', e, q1, hwrap, _, hdrop, hStep1, hNr1, hBel1, hAbv1, hUp1, hDwn1,
          hTime1, hs'Now, hq1Reasm, hq1Aged, hClean1, hInv1⟩ :=
        hwrapSpec now (r.clock l now) out ht_eq houtLen
      have hle_t : st.q.aged ≤ r.clock l now := by rw [atSt.aged, ht_eq]; exact Nat.le_max_right _ _
      obtain ⟨keep4, keep6, q2, hStep2, hInv2, hq2Eq⟩ :=
        hInv1.age_step (r.clock l now) (by rw [hq1Aged]; exact hle_t) (by rw [hs'Now])
      let ev1 : IpNativeRoutedEv := .evolved (.normal e)
      let eva : IpNativeRoutedEv := .evolved (.normal (.age (r.clock l now) keep4 keep6))
      let es : List IpNativeRoutedEv := [ev1, eva]
      have hStep1R : IpNativeRoutedStep c₀ st ev1 { st with q := q1 } :=
        ⟨⟨(by cases e <;> first | exact id | cases hAbv1), q1, (Whole.hostStep_iff hNr1).2 (by
          change Whole.Step (st.hostConfig c₀) ipChoices st.q e q1; rw [atSt.hostConfig_eq]; exact hStep1), rfl⟩,
          IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above (c₀ := c₀) (hAbv1.trans rfl))⟩
      have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
        unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hInv1.six (hInv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hInv1.loopback hInv1.timeout4
      have hStep2R : IpNativeRoutedStep c₀ { st with q := q1 } eva { st with q := q2 } :=
        ⟨⟨id, q2, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
          change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 _ q2
          rw [hHost1]; exact hStep2), rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
      have hRuns2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
          (l ++ es) { st with q := q2 } := by
        rw [show l ++ es = (l ++ [ev1]) ++ [eva] by simp [es]]; exact (atSt.runs.snoc hStep1R).snoc hStep2R
      have hRunsInit2 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) { st with q := q2 } :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns2
      have hB1 : ipNativeRoutedBelow c₀ ev1 = [] := hBel1
      have hA1 : ipNativeRoutedAbove c₀ ev1 = [.send (sendOf rq (wire (out.val.drop hd.len.val)))] := hAbv1
      have hU1 : ipNativeRoutedUp c₀ ev1 = [] := hUp1
      have hD1 : ipNativeRoutedDown c₀ ev1 =
          [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] := hDwn1
      have hT1 : ipNativeRoutedTime c₀ ev1 = some (r.clock l now) := hTime1
      have hBA : ipNativeRoutedBelow c₀ eva = [] := rfl
      have hAA : ipNativeRoutedAbove c₀ eva = [] := rfl
      have hUA : ipNativeRoutedUp c₀ eva = [] := rfl
      have hDA : ipNativeRoutedDown c₀ eva = [] := rfl
      have hTA : ipNativeRoutedTime c₀ eva = some (r.clock l now) := rfl
      have hKept2 : Kept r RfcFormIpReading.ipReading (l ++ es)
          (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) := by
        refine ⟨⟨_, hRunsInit2⟩, ?_, ?_, ?_, ?_⟩
        · simpa [es, tookBelow_append, tookBelow, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
            hB1, hBA, List.flatMap_append] using atSt.kept.below
        · simpa [es, tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeRoutedRfc,
            Machines.Rfc.ofSteps, hA1, hAA, List.flatMap_append, ipSendOf_eq,
            IpLayerSend.ipWire_eq_wire, wire_drop] using
            congrArg (· ++ [Whole.FromTransport.send (sendOf rq (wire (out.val.drop hd.len.val)))]) atSt.kept.above
        · simpa [es, Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons,
            List.filterMap_nil, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
            hU1, hUA, List.flatMap_append] using atSt.kept.up
        · simpa [es, Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
            List.filterMap_nil, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
            hD1, hDA, List.flatMap_append] using
            routed_forall₂_snoc atSt.kept.down
              (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq, IpLayerSend.ipWire_eq_wire])
      have hAt : r.At (r.clock l now) es := by
        intro x hx t' ht'; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Option.some.inj (ht'.symm.trans hT1)
        · exact Option.some.inj (ht'.symm.trans hTA)
      have hLatest2 : r.latest (l ++ es) = r.clock l now := by
        rw [IpLayerTop.latest_append]
        have hEsLat : r.latest es = r.clock l now := by
          change r.latest ([ev1] ++ [eva]) = _
          rw [IpLayerTop.latest_append, IpLayerTop.latest_singleton_some r ev1 (r.clock l now) hT1,
            IpLayerTop.latest_singleton_some r eva (r.clock l now) hTA, Nat.max_self]
        rw [hEsLat, ← atSt.now_eq, ht_eq]; omega
      refine ⟨s', out', es, hwrap, hdrop,
        ⟨c, e4, e6, r4, r6, { st with q := q2 }, {
          cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
          runs := hRuns2, inv := hInv2
          clean6 := (hClean1 atSt.clean6).of_same_routes (by rw [hq2Eq])
          v6_entries := by rw [hq2Eq]; dsimp only; rw [hq1Reasm]; exact atSt.v6_entries
          kept := hKept2, now_eq := by rw [hs'Now, hLatest2]
          aged := by rw [hq2Eq]; dsimp only; exact hs'Now.symm }⟩,
        hAt, ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          hRunsInit2 hInv2.heldNone (fun f hf => by rw [← hMtu]; exact hInv2.owedWire f hf) hAt⟩
    · intro f selected
      obtain ⟨g, hRef, hSameReason⟩ := configured_headerRefusal_ok s hd.len f selected
      refine ⟨g, hRef, fun now => ?_⟩
      obtain ⟨e, hStep, hNr, hBel, hAbv, hUp, hDwn, hTime⟩ := hunsentSpec (r.clock l now) f
      let ev : IpNativeRoutedEv := .evolved (.normal e)
      have hStepR : IpNativeRoutedStep c₀ st ev st :=
        ⟨⟨(by cases e <;> first | exact id | cases hAbv), st.q, (Whole.hostStep_iff hNr).2 (by
          change Whole.Step (st.hostConfig c₀) ipChoices st.q e st.q; rw [atSt.hostConfig_eq]; exact hStep), rfl⟩,
          IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above (c₀ := c₀) (hAbv.trans rfl))⟩
      have hRuns' := atSt.runs.snoc hStepR
      have hRunsInit' : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
      have hB : ipNativeRoutedBelow c₀ ev = [.unsent (sendRefusalOf f)] := hBel
      have hA : ipNativeRoutedAbove c₀ ev = [.request (RfcFormIpReading.ipRequestOf rq)] := hAbv
      have hU : ipNativeRoutedUp c₀ ev = [.refused (sendRefusalOf f)] := hUp
      have hD : ipNativeRoutedDown c₀ ev = [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] := hDwn
      have hT : ipNativeRoutedTime c₀ ev = none := hTime
      have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [ev])
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) := by
        refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
        · simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading, r, ipNativeRoutedRfc,
            Machines.Rfc.ofSteps, hB, List.flatMap_append, ipSendRefusalOf_eq] using
            congrArg (· ++ [Whole.Below.unsent (sendRefusalOf f)]) atSt.kept.below
        · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeRoutedRfc,
            Machines.Rfc.ofSteps, hA, List.flatMap_append, ipSendOf_eq] using
            congrArg (· ++ [Whole.FromTransport.request (RfcFormIpReading.ipRequestOf rq)]) atSt.kept.above
        · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil, r,
            ipNativeRoutedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append] using
            routed_forall₂_snoc atSt.kept.up (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq, hSameReason])
        · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil, r,
            ipNativeRoutedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using
            routed_forall₂_snoc atSt.kept.down (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq])
      have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht' => by
        rw [List.mem_singleton] at hx; rw [hx, show r.time ev = none from hT] at ht'; cases ht'
      exact ⟨[ev], ⟨c, e4, e6, r4, r6, st, {
        atSt with
        runs := hRuns'
        kept := hKept'
        now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, IpLayerTop.latest_singleton_none r ev hT, Nat.max_zero] }⟩,
        hAt, ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          hRunsInit' atSt.inv.heldNone (fun f0 hf0 => by rw [← hMtu]; exact atSt.inv.owedWire f0 hf0) hAt⟩
  · intro f ho now
    obtain ⟨e, hStep, hNr, hBel, hAbv, hUp, hDwn, hTime⟩ := hrfc.never f ho (r.clock l now)
    let ev : IpNativeRoutedEv := .evolved (.normal e)
    have hStepR : IpNativeRoutedStep c₀ st ev st :=
      ⟨⟨(by cases e <;> first | exact id | cases hAbv), st.q, (Whole.hostStep_iff hNr).2 (by
        change Whole.Step (st.hostConfig c₀) ipChoices st.q e st.q; rw [atSt.hostConfig_eq]; exact hStep), rfl⟩,
          IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above (c₀ := c₀) (hAbv.trans rfl))⟩
    have hRuns' := atSt.runs.snoc hStepR
    have hRunsInit' : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
    have hB : ipNativeRoutedBelow c₀ ev = [] := hBel
    have hA : ipNativeRoutedAbove c₀ ev = [.request (RfcFormIpReading.ipRequestOf rq)] := hAbv
    have hU : ipNativeRoutedUp c₀ ev = [.refused (sendRefusalOf f)] := hUp
    have hD : ipNativeRoutedDown c₀ ev = [] := hDwn
    have hT : ipNativeRoutedTime c₀ ev = none := hTime
    have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [ev]) (h ++ [.above (.request rq), .up (.never f)]) := by
      refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
      · simpa [tookBelow_append, tookBelow, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
          hB, List.flatMap_append] using atSt.kept.below
      · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeRoutedRfc,
          Machines.Rfc.ofSteps, hA, List.flatMap_append, ipSendOf_eq] using
          congrArg (· ++ [Whole.FromTransport.request (RfcFormIpReading.ipRequestOf rq)]) atSt.kept.above
      · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil, r,
          ipNativeRoutedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append] using
          routed_forall₂_snoc atSt.kept.up (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq])
      · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil, r,
          ipNativeRoutedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using
          atSt.kept.down
    have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht' => by
      simp only [List.mem_singleton] at hx; subst hx; rw [show r.time ev = none from hT] at ht'; cases ht'
    exact ⟨[ev], ⟨c, e4, e6, r4, r6, st, {
      atSt with
        runs := hRuns'
        kept := hKept'
        now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, IpLayerTop.latest_singleton_none r ev hT, Nat.max_zero] }⟩,
      hAt, ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        hRunsInit' atSt.inv.heldNone (fun f0 hf0 => by rw [← hMtu]; exact atSt.inv.owedWire f0 hf0) hAt⟩

/-- Exact `IpNativeRoutedHeaderClause` for any IPv4 request when `liveRoutes4 s = []`. -/
theorem ipNativeRoutedRel_header_v4_of_empty_r4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (rel : IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hEmpty4 : liveRoutes4 s = []) (hdst : rq.destination = .V4 da) :
    IpNativeRoutedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hr4 : r4 = [] := atSt.inv.routes4Take.symm.trans hEmpty4; subst hr4
  obtain ⟨_, hrfc⟩ := ipNativeRoutedInv_header_v4_rfc atSt.inv atSt.aged hdst
  exact ipNativeRoutedRel_header_of_rfcPost atSt hrfc

/-- Exact `IpNativeRoutedHeaderClause` for any IPv6 request when `liveRoutes6 s = []`
and `liveRoutes4 s = []` (full empty-route projection). -/
theorem ipNativeRoutedRel_header_of_empty_routes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hEmpty4 : liveRoutes4 s = []) (hEmpty6 : liveRoutes6 s = []) :
    IpNativeRoutedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  cases hdst : rq.destination with
  | V4 da => exact ipNativeRoutedRel_header_v4_of_empty_r4 rel hEmpty4 hdst
  | V6 da =>
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    have hr4 : r4 = [] := atSt.inv.routes4Take.symm.trans hEmpty4; subst hr4
    have hr6 : r6 = [] := atSt.inv.routes6Take.symm.trans hEmpty6; subst hr6
    obtain ⟨o, hr⟩ := ipNativeEvolvedInv_header_v6_rfc atSt.inv atSt.aged hdst
    exact ipNativeRoutedRel_header_of_rfcPost atSt {
      header_eq := hr.header_eq
      now := fun hd ho => by
        obtain ⟨h1, h2, h3, hwrap, hunsent⟩ := hr.now hd ho
        refine ⟨h1, h2, h3, fun now t out hclk hout => ?_, hunsent⟩
        obtain ⟨s', out', e, q', hw, hl, hd', hst, hnr, hb, ha, hu, hdw, ht, hnow', hre, hag, hinv'⟩ :=
          hwrap now t out hclk hout
        exact ⟨s', out', e, q', hw, hl, hd', hst, hnr, hb, ha, hu, hdw, ht, hnow', hre, hag,
          fun _ => IpNativeStaticRoutes6Clean.of_empty _, hinv'⟩
      later := hr.later
      never := hr.never }

/-- Routed static-route header obligation discharging nonempty route families
from `IpNativeRoutedAt` + `IpNativeRoutedHeaderPost`. -/
structure IpNativeRoutedStaticHeaderObligation
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (rq : IpSend U32 Unit) : Prop where
  routedV4 : ∀ da, rq.destination = .V4 da → liveRoutes4 s ≠ [] →
    (∀ c e4 e6 r4 r6 st o,
      IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeRoutedHeaderPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o →
      IpNativeRoutedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq)
  routedV6 : ∀ da, rq.destination = .V6 da → (liveRoutes4 s ≠ [] ∨ liveRoutes6 s ≠ []) →
    (∀ c e4 e6 r4 r6 st o,
      IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeRoutedHeaderPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o →
      IpNativeRoutedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq)

/-- Full `68..65535` header clause on `IpNativeRoutedRel` discharging empty-route
families unconditionally and reducing nonempty static-route families to
`IpNativeRoutedStaticHeaderObligation`. -/
theorem ipNativeRoutedRel_header_of_static_obligation
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (ob : IpNativeRoutedStaticHeaderObligation c₀ e4₀ g4 g6 six₀ ctor s l h rq) :
    IpNativeRoutedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  cases hdst : rq.destination with
  | V4 da =>
    by_cases h4 : liveRoutes4 s = []
    · exact ipNativeRoutedRel_header_v4_of_empty_r4 rel h4 hdst
    · obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
      obtain ⟨o, hp⟩ := ipNativeRoutedInv_header_v4 atSt.inv atSt.aged hdst
      exact ob.routedV4 da hdst h4 c e4 e6 r4 r6 st o atSt hp
  | V6 da =>
    by_cases h46 : liveRoutes4 s = [] ∧ liveRoutes6 s = []
    · exact ipNativeRoutedRel_header_of_empty_routes rq rel h46.1 h46.2
    · have hne : liveRoutes4 s ≠ [] ∨ liveRoutes6 s ≠ [] := by
        by_cases h4 : liveRoutes4 s = []
        · exact Or.inr fun h6 => h46 ⟨h4, h6⟩
        · exact Or.inl h4
      have hLift := ob.routedV6 da hdst hne
      obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
      obtain ⟨o, hp⟩ := ipNativeRoutedInv_header_v6 atSt.inv atSt.aged hdst
      exact hLift c e4 e6 r4 r6 st o atSt hp

end RoutedLiftHeaderRel

#print axioms ipNativeRoutedRel_header_decision
#print axioms ipNativeRoutedRel_header_totality
#print axioms ipNativeRoutedRel_header_later
#print axioms ipNativeRoutedRel_header_of_rfcPost
#print axioms ipNativeRoutedRel_header_v4_of_empty_r4
#print axioms ipNativeRoutedRel_header_of_empty_routes
#print axioms ipNativeRoutedRel_header_of_static_obligation

end StackGlue.Poll
