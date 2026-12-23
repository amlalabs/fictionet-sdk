import StackProofs.Top.Glue.PollEntryIpNativeCapOps
import StackProofs.Top.Glue.PollEntryIpNativeHeaderV4
import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6

/-!
Empty-route `header`, `wrap`, `headerRefusal`, and `Later`/`Never`
specifications for the capacity-aware IPv6 relation across the full
`68..65535` MTU range.
-/

set_option autoImplicit false

namespace StackGlue.Poll

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

section CapHeader

variable {R MB : Usize}

private theorem cap_forall₂_snoc {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    {x : α} {y : β} (h : List.Forall₂ P xs ys) (hxy : P x y) :
    List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons h1 _ ih => exact .cons h1 ih

private theorem wrap_keeps_six {s s' : StackDriven.IpState R MB} {now : U64} {rq : IpSend U32 Unit}
    {out out' : Slice U8} (run : (ipTakes R MB).LayerInst.wrap s now rq out = ok (s', out')) :
    s'.host.six = s.host.six := by
  have framed := ip_layer_wrap_sixLim (ipMem R MB) s now rq out s.host.six s.host.address_limits
  change (ipTakes R MB).LayerInst.wrap s now rq out = Std.bind ((ipTakes R MB).LayerInst.wrap s now rq out) _ at framed
  rw [run, Std.bind_ok] at framed
  exact congrArg (fun u => u.1.host.six) (Result.ok_injective framed)

private theorem ipNativeCapEvolvedRel_header_of_rfcPost
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {o}
    (atSt : IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hrfc : IpNativeHeaderRfcPost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q rq o) :
    let m := ipTakes R MB
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
    Host.header_for (ipMem R MB) s.host rq = ok o ∧
      (∀ hd, o = .Now hd →
        (∀ (now : U64), s.host.now.val ≤ callTime now →
          ∀ (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.payload.val →
          ∃ s'' out' es, m.LayerInst.wrap s now rq out = ok (s'', out') ∧
            s''.host.six = s.host.six ∧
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
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) := by
  let m := ipTakes R MB
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hclk (now : U64) : r.clock l now = max (callTime now) s.host.now.val := by
    simp only [Machines.Rfc.clock, r, atSt.now_eq]
  refine ⟨hrfc.header_eq, ?_, hrfc.later, ?_⟩
  · intro hd ho
    obtain ⟨_, _, hbytes, hwrapSpec, hunsentSpec⟩ := hrfc.now hd ho
    refine ⟨?_, ?_⟩
    · intro now hMono out hfit hsized
      have houtLen : out.length = hd.requested.bytes.val := by omega
      have ht_eq : r.clock l now = max (callTime now) s.host.now.val := hclk now
      obtain ⟨s', out', e, q1, hwrapReal, _, hdrop, hStep1, hNr1, hBel1, hAbv1, hUp1, hDwn1,
          hTime1, hs'Now, hq1Reasm, hq1Aged, hInv1⟩ :=
        hwrapSpec now (r.clock l now) out ht_eq houtLen
      have hSix' := wrap_keeps_six hwrapReal
      have hle_t : st.q.aged ≤ r.clock l now := by rw [atSt.aged, ht_eq]; exact Nat.le_max_right _ _
      obtain ⟨keep4, keep6, q2, hStep2, hInv2, hq2Eq⟩ :=
        hInv1.age_step (r.clock l now) (by rw [hq1Aged]; exact hle_t) (by rw [hs'Now])
      let eva : IpEvolvedEv := .normal (.age (r.clock l now) keep4 keep6)
      let es : List IpEvolvedEv := [.normal e, eva]
      have hRuns1 := atSt.snoc_normal hStep1 hNr1 (by cases e <;> first | exact id | cases hAbv1)
      have hNs1 : ¬ e.SetsHost := by
        intro sets; cases e <;> first | exact sets.elim | cases hTime1
      have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
        (Whole.step_now (H := st.hosts c₀) hStep1 hNs1).trans atSt.hostConfig_eq
      have hRuns2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
          (l ++ es) { st with q := q2 } := by
        rw [show l ++ es = (l ++ [.normal e]) ++ [eva] by simp [es]]
        exact .snoc hRuns1 (IpEvolvedStep.normal id q2 (by simp [Whole.Ev.Reconfig]) (by
          change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 _ q2
          rw [hHost1]; exact hStep2))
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
            congrArg (· ++ [Whole.FromTransport.send (sendOf rq (wire (out.val.drop hd.len.val)))]) atSt.kept.above
        · simpa [es, Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
            r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU1, hUA, List.flatMap_append] using atSt.kept.up
        · simpa [es, Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil,
            r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hD1, hDA, List.flatMap_append] using
            cap_forall₂_snoc atSt.kept.down (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq, IpLayerSend.ipWire_eq_wire])
      have hAt2 : r.At (r.clock l now) es := by
        intro x hx tx htx
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Option.some.inj (htx.symm.trans hT1)
        · exact Option.some.inj (htx.symm.trans hTA)
      have hLatest2 : r.latest (l ++ es) = r.clock l now := by
        rw [IpLayerTop.latest_append]
        have hEsLat : r.latest es = r.clock l now := by
          change r.latest ([.normal e] ++ [eva]) = _
          rw [IpLayerTop.latest_append, IpLayerTop.latest_singleton_some r (.normal e) (r.clock l now) hT1,
            IpLayerTop.latest_singleton_some r eva (r.clock l now) hTA, Nat.max_self]
        rw [hEsLat, ← atSt.now_eq, ht_eq]; omega
      exact ⟨s', out', es, hwrapReal, hSix', hdrop, ⟨c, e4, e6, r4, r6, { st with q := q2 }, { atSt with
        places := atSt.places.kept (by keeps_places), runs := hRuns2, inv := hInv2.toCap
        v6_entries := by show ReasmV6Inv _ q2.reasm; rw [hq2Eq, hq1Reasm]; exact atSt.v6_entries
        kept := hKept2
        now_eq := by rw [hs'Now, hLatest2]
        aged := by show q2.aged = s'.host.now.val; rw [hq2Eq, hs'Now] }⟩, hAt2,
        ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
          hRunsInit2 hInv2.heldNone (fun f0 hf0 => by rw [← hMtu]; exact hInv2.owedWire f0 hf0) hAt2⟩
    · intro f selected
      obtain ⟨g, hRef, hSameReason⟩ := configured_headerRefusal_ok s hd.len f selected
      refine ⟨g, hRef, fun now => ?_⟩
      obtain ⟨ev, hStep, hNr, hBel, hAbv, hUp, hDwn, hTime⟩ := hunsentSpec (r.clock l now) f
      have hRuns' := atSt.snoc_normal hStep hNr (by cases ev <;> first | exact id | cases hAbv)
      have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev]) st :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
          hRuns'
      have hB : ipEvolvedBelow c₀ (.normal ev) = [.unsent (sendRefusalOf f)] := hBel
      have hA : ipEvolvedAbove c₀ (.normal ev) = [.request (RfcFormIpReading.ipRequestOf rq)] := hAbv
      have hU : ipEvolvedUp c₀ (.normal ev) = [.refused (sendRefusalOf f)] := hUp
      have hD : ipEvolvedDown c₀ (.normal ev) = [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] := hDwn
      have hT : ipEvolvedTime c₀ (.normal ev) = none := hTime
      have hAt : r.At (r.clock l now) [.normal ev] := fun x hx _ ht' => by
        rw [List.mem_singleton] at hx; rw [hx, show r.time (.normal ev) = none from hT] at ht'; cases ht'
      have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev])
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) := by
        refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
        · simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
            Machines.Rfc.ofSteps, hB, List.flatMap_append, ipSendRefusalOf_eq] using
            congrArg (· ++ [Whole.Below.unsent (sendRefusalOf f)]) atSt.kept.below
        · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
            Machines.Rfc.ofSteps, hA, List.flatMap_append, ipSendOf_eq] using
            congrArg (· ++ [Whole.FromTransport.request (RfcFormIpReading.ipRequestOf rq)]) atSt.kept.above
        · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
            r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append] using
            cap_forall₂_snoc atSt.kept.up (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq, hSameReason])
        · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil,
            r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using
            cap_forall₂_snoc atSt.kept.down (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq])
      exact ⟨[.normal ev], ⟨c, e4, e6, r4, r6, st, { atSt with
        places := atSt.places.kept (by keeps_places), runs := hRuns'
        kept := hKept'
        now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, IpLayerTop.latest_singleton_none r (.normal ev) hT, Nat.max_zero] }⟩, hAt,
        ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
          hRunsInit' atSt.inv.shadowInv.heldNone (fun f0 hf0 => by rw [← hMtu]; exact atSt.inv.shadowInv.owedWire f0 hf0) hAt⟩
  · intro f hf now
    obtain ⟨ev, hStep, hNr, hBel, hAbv, hUp, hDwn, hTime⟩ := hrfc.never f hf (r.clock l now)
    have hRuns' := atSt.snoc_normal hStep hNr (by cases ev <;> first | exact id | cases hAbv)
    have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev]) st :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
        hRuns'
    have hB : ipEvolvedBelow c₀ (.normal ev) = [] := hBel
    have hA : ipEvolvedAbove c₀ (.normal ev) = [.request (RfcFormIpReading.ipRequestOf rq)] := hAbv
    have hU : ipEvolvedUp c₀ (.normal ev) = [.refused (sendRefusalOf f)] := hUp
    have hD : ipEvolvedDown c₀ (.normal ev) = [] := hDwn
    have hT : ipEvolvedTime c₀ (.normal ev) = none := hTime
    have hAt : r.At (r.clock l now) [.normal ev] := fun x hx _ ht' => by
      rw [List.mem_singleton] at hx; rw [hx, show r.time (.normal ev) = none from hT] at ht'; cases ht'
    have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev])
        (h ++ [.above (.request rq), .up (.never f)]) := by
      refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
      · simpa [tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
          hB, List.flatMap_append] using atSt.kept.below
      · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
          Machines.Rfc.ofSteps, hA, List.flatMap_append, ipSendOf_eq] using
          congrArg (· ++ [Whole.FromTransport.request (RfcFormIpReading.ipRequestOf rq)]) atSt.kept.above
      · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
          r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append] using
          cap_forall₂_snoc atSt.kept.up (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq])
      · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil,
          r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using atSt.kept.down
    exact ⟨[.normal ev], ⟨c, e4, e6, r4, r6, st, { atSt with
      places := atSt.places.kept (by keeps_places), runs := hRuns'
      kept := hKept'
      now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, IpLayerTop.latest_singleton_none r (.normal ev) hT, Nat.max_zero] }⟩, hAt,
      ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
        hRunsInit' atSt.inv.shadowInv.heldNone (fun f0 hf0 => by rw [← hMtu]; exact atSt.inv.shadowInv.owedWire f0 hf0) hAt⟩

/-- Empty-route `header` / `wrap` / `headerRefusal` specification on
`IpNativeCapEvolvedRel` across the entire `68..65535` MTU range. -/
theorem ipNativeCapEvolvedRel_header_of_empty_routes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hr4 : liveRoutes4 s = []) (hr6 : liveRoutes6 s = []) :
    let m := ipTakes R MB
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
    ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o ∧
      (∀ hd, o = .Now hd →
        (∀ (now : U64), s.host.now.val ≤ callTime now →
          ∀ (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.payload.val →
          ∃ s'' out' es, m.LayerInst.wrap s now rq out = ok (s'', out') ∧
            s''.host.six = s.host.six ∧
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
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hR4Nil : r4 = [] := atSt.inv.shadowInv.routes4Take.symm.trans hr4
  have hR6Nil : r6 = [] := atSt.inv.shadowInv.routes6Take.symm.trans hr6
  subst hR4Nil; subst hR6Nil
  cases hdst : rq.destination with
  | V4 da =>
    obtain ⟨o, hrfc⟩ := ipNativeEvolvedInv_header_v4_rfc atSt.inv.toNativeInv atSt.aged hdst
    exact ⟨o, ipNativeCapEvolvedRel_header_of_rfcPost atSt hrfc⟩
  | V6 da =>
    obtain ⟨o, hrfc⟩ := ipNativeEvolvedInv_header_v6_rfc atSt.inv.toNativeInv atSt.aged hdst
    exact ⟨o, ipNativeCapEvolvedRel_header_of_rfcPost atSt hrfc⟩

end CapHeader

end StackGlue.Poll
