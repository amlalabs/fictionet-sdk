import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.ReportDropRuns
import IpLayer.Lemmas.V6.Reasm.V6HeldData
import IpLayer.Step.V4.Reasm
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Top.Rfc.IpRelClose
import IpLayer.Top.Rfc.HeldRests
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.SpecFields.HostStep

/-! # IP layer top theorem against `rfc/ip` (`Whole.wholeAnyIds4`)

This file: `heldThen_v4`, `held_v4_onTime`, `walkFrom_cfg6`, `accepted6_cfg6`, `heldThen_v6_entries`, `heldThen_v6_stored`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `HeldThen` helpers for `V4HeldData` and `V6HeldData` -/

private theorem flatMap_drops_quiet {α β : Type} (drops : List α) :
    drops.flatMap (fun _ => ([] : List β)) = [] :=
  List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)

private theorem held_report_run {H : Whole.Hosts} {cfg : HostConfig} {ct : Whole.State → Prop} {c : Config}
    {i i' : Ids4} {l : List Whole.Ev} {q left q' : Whole.State} {back : Whole.Ev} {t : Nat}
    {drops : List StackBoundary.Frame}
    (run : DrawsRun H ct (counterOf c) i l q) (host : HostIs H q cfg)
    (prefix_ : Machines.Rfc.Runs (· = q) (Whole.Step cfg ipChoices) (drops.map (Whole.Ev.outTooBig t)) left)
    (step : Whole.Step cfg ipChoices left back q') (ids : IdsStep c left i back q' i')
    (ordinary : ¬ back.Reconfig) (same : ¬ back.SetsHost) :
    DrawsRun H ct (counterOf c) i' (l ++ (drops.map (Whole.Ev.outTooBig t) ++ [back])) q' ∧ HostIs H q' cfg := by
  refine runs_append_steps run host ((IdsRun.queue_drops prefix_).snoc step ids) ?_ ?_
  · intro e member
    rcases List.mem_append.mp member with dropped | final
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped
      not_reconfig
    · cases List.mem_singleton.mp final
      exact ordinary
  · intro e member
    rcases List.mem_append.mp member with dropped | final
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped
      not_sets_host
    · cases List.mem_singleton.mp final
      exact same

private theorem held_report_clock {H : Whole.Hosts} {l : List Whole.Ev} {complete back : Whole.Ev}
    {t : Nat} (drops : List StackBoundary.Frame)
    (latest : (Whole.wholeAnyIds4 H ipChoices).latest (l ++ [complete]) = t)
    (completed : (Whole.wholeAnyIds4 H ipChoices).time complete = none ∨
      (Whole.wholeAnyIds4 H ipChoices).time complete = some t)
    (refused : (Whole.wholeAnyIds4 H ipChoices).time back = some t) :
    let events := complete :: (drops.map (Whole.Ev.outTooBig t) ++ [back])
    (Whole.wholeAnyIds4 H ipChoices).At t events ∧ (Whole.wholeAnyIds4 H ipChoices).latest (l ++ events) = t := by
  let r := Whole.wholeAnyIds4 H ipChoices
  let reports := drops.map (Whole.Ev.outTooBig t) ++ [back]
  have timed (e : Whole.Ev) (member : e ∈ reports) : r.time e = some t := by
    rcases List.mem_append.mp member with dropped | final
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped
      rfl
    · cases List.mem_singleton.mp final
      exact refused
  change r.At t (complete :: reports) ∧ r.latest (l ++ (complete :: reports)) = t
  constructor
  · intro e member tick time
    rcases List.mem_cons.mp member with rfl | report
    · rcases completed with none_ | at_
      · rw [none_] at time
        cases time
      · exact Option.some.inj (time.symm.trans at_)
    · exact Option.some.inj (time.symm.trans (timed e report))
  · have some_ : reports ≠ [] := by simp [reports]
    rw [show l ++ (complete :: reports) = (l ++ [complete]) ++ reports by simp,
      latest_append, latest, latest_all_some _ _ _ timed some_, Nat.max_self]

theorem heldThen_v4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    {H : Whole.Hosts}
    (hrunC : DrawsRun H ct (counterOf c) (hostIds s.host) l q)
    (hH : HostIs H q (hostOf c e4 e6 g4 g6))
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hkept : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.wholeAnyIds4 H ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipBackUp
      (IpRelCore mem H c e4 e6 g4 g6 ct) s l h now := by
  have hrun := hrunC.runs
  set r := Whole.wholeAnyIds4 H ipChoices
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  obtain ⟨r', hrel_post⟩ :=
    reasm_release_spec mem (hostOf c e4 e6 g4 g6) s.reasm
      (q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  have hrel_ok := hrel_post.ok_eq
  have hrinv' := hrel_post.inv
  have hcnt_r' := hrel_post.count_eq
  have hdm_r' := hrel_post.data_max_eq
  have hhold_r' := hrel_post.holding_count
  let q_filt := hd.releasedState
  have hinv_r' : IpInv mem c e4 e6 g4 g6 { s with host := s.host, reasm := r' } q_filt :=
    { toIpInv0 := IpInvFrame.inv0_frame hd.hostInv [.reasmMemory, .reasmSlots, .reasmHolding, .reasmEarliest] []
        (by ip_frame_same [hrel_post.count_eq, hrel_post.data_max_eq])
        (by ip_frame_same)
        (by
          ip_frame_rest
          case reasm => exact hrinv'),
      holdNone := hhold_r' }
  have hinv6_filt : ReasmV6Inv (hostOf c e4 e6 g4 g6) q_filt.reasm := reasmV6Inv_filter hinv6 _
  have hlt_hold : s.reasm.holding < s.reasm.count := by rw [hd.holdingEq]; exact hd.idxLt
  obtain ⟨ss, bs, hsl⟩ := hd.heldInv.wf.memSlices
  have hss := hsl.slots_ref
  obtain ⟨hvl, hv4_sl, hcast_sl⟩ := hd.slotV4 ss hss
  have hidx_ok : Slice.index_usize ss hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
    rw [hx, hxv]
  have hslot_ok : reasm.Reassembly.slot mem s.reasm hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    unfold reasm.Reassembly.slot; rw [hss, bind_ok, hidx_ok]
  have hrel_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none =
      ok { s with host := s.host, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hrel_ok]
  have hrel_some_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) =
      ok { s with host := s.host, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hrel_ok]
  have hheld_ok :
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
        mem s = ok (some hd.u) := by
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
    have hnge_idx : ¬ (hd.idx >= s.reasm.count) := by have := hd.idxLt; scalar_tac
    simp only [hd.holdingEq, hnge_idx, ↓reduceIte, hss, bind_ok, hidx_ok, hd.unitOk, hv4_sl, hcast_sl, hd.heldOk]
  obtain ⟨ev_comp, u', hcomp⟩ :=
    hd.completed_step s.host.now.val
  have hstep_comp := hcomp.step
  have hcomp_bel := Whole.io_below (H' := H) hcomp.below
  have hcomp_abv := Whole.io_above (H' := H) hcomp.above
  have hcomp_up := Whole.io_up (H' := H) hcomp.up
  have hcomp_dwn := Whole.io_down (H' := H) hcomp.down
  have hcomp_tm := hcomp.time.imp (Whole.io_time (H' := H)) (Whole.io_time (H' := H))
  have hru_comp := hcomp.read
  obtain ⟨hrun_compC, hH_comp⟩ := runs_snoc_nr hrunC hH hstep_comp
    (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) hcomp_bel hcomp_abv)
    (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) hcomp_abv) (.still hcomp.silent4)
  have hrun_comp := hrun_compC.runs
  have hnow_comp : s.host.now.val = r.latest (l ++ [ev_comp]) := by
    rw [latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [latest_singleton_none _ _ htn]; simp
    · rw [latest_singleton_some _ _ _ hts, Nat.max_self]
  constructor
  · let ev_drop : Whole.Ev := .releaseHeld s.host.now.val hd.k (some (wire hd.unit.val, castOf hd.cast))
    have hstep_drop := hd.released_step s.host.now.val
    obtain ⟨hrun_dropC, hH_drop⟩ := runs_snoc_nr hrunC hH hstep_drop id id (.still rfl)
    have hrun_drop := hrun_dropC.runs
    have hkept_drop := kept_step (xs := [.released]) hrun_drop hkept
      (by simp [Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    have hat_ev : r.At (r.clock l now) [ev_drop] := by
      intro x hx t' ht'; simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev_drop, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'
      rw [← ht', hclk_eq]
    have hnow_drop : s.host.now.val = r.latest (l ++ [ev_drop]) := by
      rw [latest_append, latest_singleton_some _ _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
    obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := s.host, reasm := r' }) hrun
      (held_sound hrun hd.memQ hd.finished hd.hostInv.sound)
      { runs := hrun_dropC, host := hH_drop, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_drop, now_eq := hnow_drop }
      hat_ev (Or.inr hclk_eq.symm)
    exact ⟨{ s with host := s.host, reasm := r' }, es_c, hrel_none, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩
  · refine ⟨some hd.u, hheld_ok, fun x hx => ?_⟩
    injection hx with hx; subst hx
    constructor
    · have hkept_up := kept_step (xs := [.up (.record hd.u)]) hrun_comp hkept
        (by simp [Machines.Calls.tookBelow, hcomp_bel])
        (by simp [Machines.Calls.tookAbove, hcomp_abv])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, hcomp_up, readUp4_to_reading hd.u u' hru_comp])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hcomp_dwn])
      have hat_ev : r.At (r.clock l now) [ev_comp] := by
        intro y hy t' ht'
        simp only [List.mem_singleton] at hy; subst hy
        rcases hcomp_tm with htn | hts
        · rw [htn] at ht'; cases ht'
        · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
      obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := s.host, reasm := r' }) hrun
        (held_sound hrun hd.memQ hd.finished hd.hostInv.sound)
        { runs := hrun_compC, host := hH_comp, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_up, now_eq := hnow_comp }
        hat_ev (Or.inr hclk_eq.symm)
      exact ⟨{ s with host := s.host, reasm := r' }, es_c, hrel_none, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩
    · intro why hbu
      have hcases :
          (∃ pr dg which, hd.u = .Upward (.Transport pr dg) ∧
            (why = .Neither (.Upward (.Transport pr dg)) ∧ which = Refused.Protocol ∨
             why = .Refused ⟨dg⟩ ∧ which = Refused.Port)) ∨
          (∃ pr er, hd.u = .Upward (.Error pr er) ∧ why = .Neither (.Upward (.Error pr er))) := by
        cases hu_eq : hd.u with
        | ProbeDue _ _ => rw [hu_eq] at hru_comp; cases hru_comp
        | Upward up =>
          rw [hu_eq] at hbu
          cases up with
          | Transport pr dg =>
            left; rcases hbu with rfl | ⟨pr', dg', heq, rfl⟩
            · exact ⟨pr, dg, .Protocol, rfl, Or.inl ⟨rfl, rfl⟩⟩
            · injection heq with h1; injection h1 with _ h2; subst h2
              exact ⟨pr, dg, .Port, rfl, Or.inr ⟨rfl, rfl⟩⟩
          | Error pr er =>
            right; rcases hbu with rfl | ⟨_, _, heq, _⟩
            · exact ⟨pr, er, rfl, rfl⟩
            · cases heq
      rcases hcases with ⟨pr, dg, which, hu_eq, hwhich⟩ | ⟨pr, er, hu_eq, hwhy_eq⟩
      · obtain ⟨hdg_w, hdg_cast⟩ := hd.transportEq pr dg hu_eq
        have hhr_ok :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
              mem s why = ok (some which) := by
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
          rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [refusal_of, bind_ok]; rfl)
        have htick_eq : Host.tick mem s.host now = ok (s.host.now, s.host) := by
          rw [host_tick_spec]
          have hng : ¬ (callNow now > s.host.now) := fun hgt => by
            have h1 : s.host.now.val < (callNow now).val := hgt
            rw [callNow_val] at h1; omega
          simp [hng]
        have hslot_ok : reasm.Reassembly.slot mem s.reasm hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
          unfold reasm.Reassembly.slot; rw [hss, bind_ok, hidx_ok]
        obtain ⟨h', owe, left, drops, hrefused⟩ :=
          v4_refused_spec mem c e4 e6 g4 g6 { s with host := s.host, reasm := r' } q_filt hinv_r'
            s.host.now s.host.now.val hd.cast hd.unit which
        have hrf_ok := hrefused.run
        have hstep_rf := hrefused.step
        have hinv_rf := hrefused.inv
        have hnow_rf : h'.now.val = s.host.now.val := by
          have fixed : (callNow s.host.now).val ≤ s.host.now.val := by
            rw [callNow_val]
            exact Nat.min_le_left _ _
          rw [hrefused.clock, Nat.max_eq_right fixed]
          split <;> rfl
        have hrel_ok_full :
            Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) =
              ok { s with host := h', reasm := r' } := by
          unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
          simp only [hd.holdingEq, hlt_idx, ↓reduceIte, htick_eq, bind_ok]
          simp only [hslot_ok, bind_ok, hd.unitOk, hv4_sl, hcast_sl, hrel_ok]
          change (do let h ← v4.refused mem s.host s.host.now hd.cast hd.unit which; ok ({ s with host := h, reasm := r' } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) = _
          rw [hrf_ok, bind_tc_ok]
        let hb : Whole.HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
        let ev_rf : Whole.Ev := .handBack4 s.host.now.val (wire hd.unit.val) (castOf hd.cast) hb owe
        let q_fin : Whole.State := { left with owed := left.owed ++ owe }
        have retained := (IpLayerFrontFitting.outTooBig_runs hrefused.prefix_run drops rfl).2.2
        have same : q_fin.reasm = q_filt.reasm := by
          change left.reasm = q_filt.reasm
          rw [retained]
        have hinv6_fin := same.symm ▸ hinv6_filt
        let events := ev_comp :: (drops.map (Whole.Ev.outTooBig s.host.now.val) ++ [ev_rf])
        have run : DrawsRun H ct (counterOf c) (hostIds h') (l ++ events) q_fin ∧
            HostIs H q_fin (hostOf c e4 e6 g4 g6) := by
          rw [show l ++ events = (l ++ [ev_comp]) ++ (drops.map (Whole.Ev.outTooBig s.host.now.val) ++ [ev_rf]) by
            simp [events]]
          cases which <;> exact held_report_run hrun_compC hH_comp hrefused.prefix_run hstep_rf hrefused.ids id id
        obtain ⟨hrun_finC, hH_fin⟩ := run
        have hrun_fin := hrun_finC.runs
        have habv_rf : RfcFormIpReading.ipReading.above (Machines.Calls.ups h ++ [.record hd.u]) (.refusal why) =
            .handBack (wire hd.unit.val) (castOf hd.cast) hb := by
          rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [RfcFormIpReading.ipReading, ipWire_eq_wire, ipCastOf_eq, hdg_w, hdg_cast, hb]
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal why)]) hrun_fin hkept
          (by dsimp only [events]; rw [List.flatMap_cons]; rw [hcomp_bel]
              simp [List.flatMap_append, List.flatMap_map, flatMap_drops_quiet, Machines.Calls.tookBelow, ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by dsimp only [events]; rw [List.flatMap_cons]; rw [hcomp_abv]
              simp [List.flatMap_append, List.flatMap_map, flatMap_drops_quiet, Machines.Calls.tookAbove, ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, habv_rf])
          (by dsimp only [events]; rw [List.flatMap_cons]; rw [hcomp_up]
              simp [List.flatMap_append, List.flatMap_map, flatMap_drops_quiet, Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, readUp4_to_reading hd.u u' hru_comp])
          (by dsimp only [events]; rw [List.flatMap_cons]; rw [hcomp_dwn]
              simp [List.flatMap_append, List.flatMap_map, flatMap_drops_quiet, Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        obtain ⟨at_, latest⟩ := held_report_clock (back := ev_rf) drops hnow_comp.symm hcomp_tm rfl
        have hat_ev : r.At (r.clock l now) events := hclk_eq.symm ▸ at_
        have hnow_fin : h'.now.val = r.latest (l ++ events) := hnow_rf.trans latest.symm
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := h', reasm := r' }) hrun
          (held_sound hrun hd.memQ hd.finished hd.hostInv.sound)
          { runs := hrun_finC, host := hH_fin, inv := hinv_rf, v6_entries := hinv6_fin, kept := hkept_fin, now_eq := hnow_fin }
          hat_ev (Or.inr (by show h'.now.val = r.clock l now; rw [hnow_rf, hclk_eq]))
        exact ⟨some which, hhr_ok, { s with host := h', reasm := r' }, es_c, hrel_ok_full, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩
      · subst hwhy_eq
        have hhr_ok :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
              mem s (.Neither (.Upward (.Error pr er))) = ok none := by
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
          simp only [refusal_of, bind_ok]
        let ev_rf : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf er)
        have hstep_rf : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q_filt ev_rf q_filt :=
          rfl
        have hrun_finC : DrawsRun H ct (counterOf c) (hostIds s.host)
            (l ++ [ev_comp, ev_rf]) q_filt := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp]
          exact (runs_snoc_nr hrun_compC hH_comp hstep_rf id id (.still rfl)).1
        have hH_fin : HostIs H q_filt (hostOf c e4 e6 g4 g6) :=
          (runs_snoc_nr hrun_compC hH_comp hstep_rf id id (.still rfl)).2
        have hrun_fin := hrun_finC.runs
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr er))))]) hrun_fin hkept
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_bel]
              simp [Machines.Calls.tookBelow, ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_abv]
              simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_up]
              simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, readUp4_to_reading hd.u u' hru_comp])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_dwn]
              simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev_comp, ev_rf] := by
          intro y hy t' ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · rcases hcomp_tm with htn | hts
            · rw [htn] at ht'; cases ht'
            · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
          · simp [r, ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at ht'
        have hnow_fin : s.host.now.val = r.latest (l ++ [ev_comp, ev_rf]) := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp,
            latest_append, ← hnow_comp, latest_singleton_none _ _ rfl, Nat.max_zero]
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := s.host, reasm := r' }) hrun
          (held_sound hrun hd.memQ hd.finished hd.hostInv.sound)
          { runs := hrun_finC, host := hH_fin, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_fin, now_eq := hnow_fin }
          hat_ev (Or.inr hclk_eq.symm)
        exact ⟨none, hhr_ok, { s with host := s.host, reasm := r' }, es_c, hrel_some_none, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩

theorem held_v4_onTime
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {l0 es : List Whole.Ev}
    {H : Whole.Hosts}
    (hrun0 : IpLayerRuns.Runs H ipChoices l0 q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : IpLayerRuns.Runs H ipChoices (l0 ++ es) q) (hH : HostIs H q (hostOf c e4 e6 g4 g6))
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) (t : Nat)
    (hat : (Whole.wholeAnyIds4 H ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l0 es t t := by
  intro hrec
  obtain ⟨hlog, hno⟩ := not_overdue_of_recoverable_sound H l0 q0 hrun0 hsound0 t hrec
  obtain ⟨hlog', hno'⟩ := IpLayerRuns.onTime_extend hrun0 hrun hlog hno
    (fun e he => by
      cases hte : (Whole.wholeAnyIds4 H ipChoices).time e with
      | none => exact Or.inl rfl
      | some te => exact Or.inr (by rw [hat e he te hte]))
  let q_filt := hd.releasedState
  obtain ⟨ev_comp, _, hcomp⟩ := hd.completed_step t
  have hstep_comp := hcomp.step
  have below := Whole.io_below (H' := H) hcomp.below
  have above := Whole.io_above (H' := H) hcomp.above
  have htm_c := hcomp.time.imp (Whole.io_time (H' := H)) (Whole.io_time (H' := H))
  have hown_c : (Whole.wholeAnyIds4 H ipChoices).Own ev_comp := ⟨below, above⟩
  obtain ⟨hrun_comp, hH_comp⟩ := runsInit_snoc_nr hrun hH hstep_comp
    (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) hown_c.1 hown_c.2)
    (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) hown_c.2)
  obtain ⟨hlog2, hno2⟩ := IpLayerRuns.onTime_extend hrun hrun_comp hlog' hno'
    (es := [ev_comp]) (fun e he => by simp only [List.mem_singleton] at he; subst he; exact htm_c)
  obtain ⟨ext, hown, hfrom, hfin⟩ :=
    recoverable_of_not_overdue mem H c e4 e6 g4 g6 s _ q_filt hH_comp.now hrun_comp hd.hostInv hlog2 t
      hno2
  refine ⟨ev_comp :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h2
    · exact hown_c
    · exact hown e h2
  · intro e he t' ht'
    rcases List.mem_cons.mp he with rfl | h2
    · rcases htm_c with htn | hts
      · rw [htn] at ht'; cases ht'
      · rw [hts, Option.some.injEq] at ht'; omega
    · exact hfrom e h2 t' ht'

private theorem walkFrom_cfg6 (cfg : HostConfig) (q : Whole.State) (p : Bytes)
    (limit nh position field : Nat) (first : Bool) :
    walkFrom (q.cfg6 cfg) p limit nh position field first =
      walkFrom cfg p limit nh position field first := by
  have optionsRaw_eq : ∀ group hop fuel position finish,
      optionsRaw (q.cfg6 cfg) p group hop fuel position finish =
        optionsRaw cfg p group hop fuel position finish := by
    intro group hop fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro position finish
      simp only [optionsRaw, ih]
      rfl
  have options_eq : ∀ group hop fuel position finish,
      options (q.cfg6 cfg) p group hop fuel position finish =
        options cfg p group hop fuel position finish := by
    intro group hop fuel position finish
    simp only [options, optionsRaw_eq]
  have walk_eq : ∀ group fuel nh position field first,
      walk (q.cfg6 cfg) p limit group fuel nh position field first =
        walk cfg p limit group fuel nh position field first := by
    intro group fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro nh position field first
      simp only [walk, options_eq, ih]
      rfl
  exact walk_eq _ _ _ _ _ _

private theorem accepted6_cfg6 (cfg : HostConfig) (q : Whole.State) (p : Bytes)
    (protocol position : Nat) : Accepted6 (q.cfg6 cfg) p protocol position ↔
      Accepted6 cfg p protocol position := by
  unfold Accepted6
  rw [walkFrom_cfg6]
  rfl

theorem heldThen_v6_entries
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    {H : Whole.Hosts}
    (hrunC : DrawsRun H ct (counterOf c) (hostIds s.host) l q)
    (hH : HostIs H q (hostOf c e4 e6 g4 g6))
    (hkept : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.wholeAnyIds4 H ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldStoredData mem c e4 e6 g4 g6 s q)
    (remainder : ReasmV6Entries zeroOk (q.reasm.filter (fun e => decide (e.1 ≠ hd.k)))) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipBackUp
      (IpRelEntries mem H c e4 e6 g4 g6 ct zeroOk) s l h now := by
  have hrun := hrunC.runs
  set r := Whole.wholeAnyIds4 H ipChoices
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  obtain ⟨r', hrel_post⟩ :=
    reasm_release_spec mem (hostOf c e4 e6 g4 g6) s.reasm
      (q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  have hrel_ok := hrel_post.ok_eq
  have hrinv' := hrel_post.inv
  have hcnt_r' := hrel_post.count_eq
  have hdm_r' := hrel_post.data_max_eq
  have hhold_r' := hrel_post.holding_count
  let q_filt : Whole.State := { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  have hinv_r' : IpInv mem c e4 e6 g4 g6 { s with host := s.host, reasm := r' } q_filt :=
    { toIpInv0 := IpInvFrame.inv0_frame hd.hostInv [.reasmMemory, .reasmSlots, .reasmHolding, .reasmEarliest] []
        (by ip_frame_same [hrel_post.count_eq, hrel_post.data_max_eq])
        (by ip_frame_same)
        (by
          ip_frame_rest
          case reasm => exact hrinv'),
      holdNone := hhold_r' }
  have hinv6_filt : ReasmV6Entries zeroOk q_filt.reasm := remainder
  have hlt_hold : s.reasm.holding < s.reasm.count := by rw [hd.holdingEq]; exact hd.idxLt
  obtain ⟨ss, bs, hsl⟩ := hd.heldInv.wf.memSlices
  have hss := hsl.slots_ref
  obtain ⟨hvl, hv6_sl, hcast_sl⟩ := hd.slotV6 ss hss
  have hidx_ok : Slice.index_usize ss hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
    rw [hx, hxv]
  have hslot_ok : reasm.Reassembly.slot mem s.reasm hd.idx = ok (ss.val[hd.idx.val]'hvl) := by
    unfold reasm.Reassembly.slot; rw [hss, bind_ok, hidx_ok]
  have hheld_ok :
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
        mem s = ok (some hd.u) := by
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
    have hnge_idx : ¬ (hd.idx >= s.reasm.count) := by have := hd.idxLt; scalar_tac
    simp only [hd.holdingEq, hnge_idx, ↓reduceIte, hss, bind_ok, hidx_ok, hd.unitOk, hv6_sl, hcast_sl, hd.heldOk]
  -- Under `transportValidatedPmtu`, releasing a held IPv6 datagram leaves the
  -- host and its PMTU table unchanged.
  obtain ⟨ev_comp, u', hstep_comp, hcomp_bel, hcomp_abv, hcomp_up, hcomp_dwn, hcomp_tm,
      hcomp_silent, hru_comp, hstep_drop, htr6_opt⟩ :
      ∃ ev_comp u',
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev_comp q_filt ∧
        r.below ev_comp = [] ∧ r.above ev_comp = [] ∧ r.up ev_comp = [u'] ∧ r.down ev_comp = [] ∧
        (r.time ev_comp = none ∨ r.time ev_comp = some s.host.now.val) ∧ ev_comp.Silent4 ∧
        ReadUp6 hd.u u' ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.releaseHeld s.host.now.val hd.k) q_filt ∧
        (∀ pr' dg', hd.u = .Upward (.Transport pr' dg') →
          wire dg'.packet.val = wire hd.unit.val ∧ dg'.link = hd.cast ∧
          (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 g4 g6) (wire hd.unit.val) pr0 pos0) ∧
          limit6 (wire hd.unit.val) ≤ U32.max) := by
    obtain ⟨sv, dv, iv, hk6⟩ := hd.kV6
    rcases hd.outcome with ⟨pr, rec6, hrecv, hno58, hru, htr_eq⟩ |
      ⟨pos, out, pr, x, hacc58, hrecv, hru, hans, _⟩
    · refine ⟨.completeReasm6 hd.k (wire hd.unit.val) (hd.cast != .Unicast) (.transport pr rec6),
        .upward (.transport pr rec6), ?_, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, hru, ?_, ?_⟩
      · exact ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, hno58,
          fun position kept => (Whole.Accepted6.not_fragment hrecv.choose_spec.1 position kept).elim, by simp [q_filt, hd.heldEq]⟩
      · refine ⟨hd.heldEq, hd.r, hd.n, hd.z, q.paths, q.pmtu4, hd.memQ, hd.finished,
          by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], rfl⟩
      · intro pr' dg' hu_eq
        obtain ⟨hw, hc, hlim⟩ := htr_eq pr' dg' hu_eq
        obtain ⟨pos0, hacc0, _⟩ := hrecv
        exact ⟨hw, hc, ⟨pr, pos0, hacc0⟩, hlim⟩
    · have hout_ne_none : out ≠ .none := by
        intro h; rw [h] at hru
        cases hu : hd.u with
        | ProbeDue _ _ => rw [hu] at hru; cases hru
        | Upward up => rw [hu] at hru; cases up <;> cases hru
      have hup_eq : r.up (.completeReasmIcmp6 s.host.now.val hd.k (wire hd.unit.val) (hd.cast != .Unicast) out (.toUpperLayer pr x) []) = [.upward out] := by
        cases out with
        | none => exact absurd rfl hout_ne_none
        | transport _ _ | error _ _ => rfl
      refine ⟨.completeReasmIcmp6 s.host.now.val hd.k (wire hd.unit.val) (hd.cast != .Unicast) out (.toUpperLayer pr x) [],
        .upward out, ?_, rfl, rfl, hup_eq, rfl, Or.inr rfl, rfl, hru, ?_, ?_⟩
      · exact ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, pos,
          q.paths, q.sent6Frag,
          hacc58, hans q s.host.now.val q.paths q.sent6 q.sent6Frag,
          by simp [q_filt, hd.heldEq]⟩
      · refine ⟨hd.heldEq, hd.r, hd.n, hd.z, q.paths, q.pmtu4, hd.memQ, hd.finished,
          by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], rfl⟩
      · intro pr' dg' hu_eq
        exfalso
        rw [hu_eq] at hru
        cases out with
        | none => cases hru
        | error _ _ => cases hru
        | transport _ _ => cases hrecv
  have hrel_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none =
      ok { s with host := s.host, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hrel_ok]
  have hrel_some_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) =
      ok { s with host := s.host, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hrel_ok]
  obtain ⟨hrun_compC, hH_comp⟩ := runs_snoc_nr hrunC hH hstep_comp
    (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) hcomp_bel hcomp_abv)
    (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) hcomp_abv) (.still hcomp_silent)
  have hrun_comp := hrun_compC.runs
  have hnow_comp : s.host.now.val = r.latest (l ++ [ev_comp]) := by
    rw [latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [latest_singleton_none _ _ htn]; simp
    · rw [latest_singleton_some _ _ _ hts, Nat.max_self]
  constructor
  · let ev_drop : Whole.Ev := .releaseHeld s.host.now.val hd.k
    obtain ⟨hrun_dropC, hH_drop⟩ := runs_snoc_nr hrunC hH hstep_drop id id (.still rfl)
    have hrun_drop := hrun_dropC.runs
    have hkept_drop := kept_step (xs := [.released]) hrun_drop hkept
      (by simp [Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    have hat_ev : r.At (r.clock l now) [ev_drop] := by
      intro x hx t' ht'; simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev_drop, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'
      rw [← ht', hclk_eq]
    have hnow_drop : s.host.now.val = r.latest (l ++ [ev_drop]) := by
      rw [latest_append, latest_singleton_some _ _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
    obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := s.host, reasm := r' }) hrun
      (held_sound hrun hd.memQ hd.finished hd.hostInv.sound)
      { runs := hrun_dropC, host := hH_drop, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_drop, now_eq := hnow_drop }
      hat_ev (Or.inr hclk_eq.symm)
    exact ⟨{ s with host := s.host, reasm := r' }, es_c, hrel_none, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩
  · refine ⟨some hd.u, hheld_ok, fun x hx => ?_⟩
    injection hx with hx; subst hx
    constructor
    · have hkept_up := kept_step (xs := [.up (.record hd.u)]) hrun_comp hkept
        (by simp [Machines.Calls.tookBelow, r, hcomp_bel])
        (by simp [Machines.Calls.tookAbove, r, hcomp_abv])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, r, hcomp_up, readUp6_to_reading hd.u u' hru_comp])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, r, hcomp_dwn])
      have hat_ev : r.At (r.clock l now) [ev_comp] := by
        intro y hy t' ht'
        simp only [List.mem_singleton] at hy; subst hy
        rcases hcomp_tm with htn | hts
        · rw [htn] at ht'; cases ht'
        · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
      obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := s.host, reasm := r' }) hrun
        (held_sound hrun hd.memQ hd.finished hd.hostInv.sound)
        { runs := hrun_compC, host := hH_comp, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_up, now_eq := hnow_comp }
        hat_ev (Or.inr hclk_eq.symm)
      exact ⟨{ s with host := s.host, reasm := r' }, es_c, hrel_none, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩
    · intro why hbu
      have hcases :
          (∃ pr dg which, hd.u = .Upward (.Transport pr dg) ∧
            (why = .Neither (.Upward (.Transport pr dg)) ∧ which = Refused.Protocol ∨
             why = .Refused ⟨dg⟩ ∧ which = Refused.Port)) ∨
          (∃ pr er, hd.u = .Upward (.Error pr er) ∧ why = .Neither (.Upward (.Error pr er))) := by
        cases hu_eq : hd.u with
        | ProbeDue _ _ => rw [hu_eq] at hru_comp; cases hru_comp
        | Upward up =>
          rw [hu_eq] at hbu
          cases up with
          | Transport pr dg =>
            left; rcases hbu with rfl | ⟨pr', dg', heq, rfl⟩
            · exact ⟨pr, dg, .Protocol, rfl, Or.inl ⟨rfl, rfl⟩⟩
            · injection heq with h1; injection h1 with _ h2; subst h2
              exact ⟨pr, dg, .Port, rfl, Or.inr ⟨rfl, rfl⟩⟩
          | Error pr er =>
            right; rcases hbu with rfl | ⟨_, _, heq, _⟩
            · exact ⟨pr, er, rfl, rfl⟩
            · cases heq
      rcases hcases with ⟨pr, dg, which, hu_eq, hwhich⟩ | ⟨pr, er, hu_eq, hwhy_eq⟩
      · obtain ⟨hdg_w, hdg_cast, hacc0, hlim32⟩ := htr6_opt pr dg hu_eq
        have hrun_comp'C := hrun_compC
        have hrun_comp' := hrun_comp
        have hhr_ok :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
              mem s why = ok (some which) := by
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
          rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [refusal_of, bind_ok]; rfl)
        have htick_eq : Host.tick mem s.host now = ok (s.host.now, s.host) := by
          rw [host_tick_spec]
          have hng : ¬ (callNow now > s.host.now) := fun hgt => by
            have h1 : s.host.now.val < (callNow now).val := hgt
            rw [callNow_val] at h1; omega
          simp [hng]
        obtain ⟨h', owe, left, q_fin, drops, hrf⟩ :=
          v6_refused_spec mem c e4 e6 g4 g6 { s with host := s.host, reasm := r' } q_filt s.host.now
            hd.cast hd.unit which hinv_r' rfl hacc0
        have hrel_ok_full :
            Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) =
              ok { s with host := h', reasm := r' } := by
          unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
          simp only [hd.holdingEq, hlt_idx, ↓reduceIte, htick_eq, bind_ok]
          simp only [hslot_ok, bind_ok, hd.unitOk, hv6_sl, hcast_sl, hrel_ok]
          change (do let h ← v6.refused mem s.host s.host.now hd.cast hd.unit which; ok ({ s with host := h, reasm := r' } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) = _
          rw [hrf.refused_ok, bind_tc_ok]
        let hb : Whole.HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
        let ev_rf : Whole.Ev := .handBack6 s.host.now.val (wire hd.unit.val) (castOf hd.cast) hb owe
        have same := hostIds_idle hrf.core.ident4 (le_of_eq (congrArg UScalar.val hrf.core.now_eq.symm))
        have hinv6_fin := hrf.reasm.symm ▸ hinv6_filt
        let events := ev_comp :: (drops.map (Whole.Ev.outTooBig s.host.now.val) ++ [ev_rf])
        have run : DrawsRun H ct (counterOf c) (hostIds h') (l ++ events) q_fin ∧
            HostIs H q_fin (hostOf c e4 e6 g4 g6) := by
          rw [show l ++ events = (l ++ [ev_comp]) ++ (drops.map (Whole.Ev.outTooBig s.host.now.val) ++ [ev_rf]) by
            simp [events]]
          cases which <;> exact held_report_run hrun_comp'C hH_comp hrf.prefix_run hrf.step (.six hrf.step trivial same) id id
        obtain ⟨hrun_finC, hH_fin⟩ := run
        have hrun_fin := hrun_finC.runs
        have habv_rf : RfcFormIpReading.ipReading.above (Machines.Calls.ups h ++ [.record hd.u]) (.refusal why) =
            .handBack (wire hd.unit.val) (castOf hd.cast) hb := by
          rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [RfcFormIpReading.ipReading, ipWire_eq_wire, ipCastOf_eq, hdg_w, hdg_cast, hb]
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal why)]) hrun_fin hkept
          (by dsimp only [events]; rw [List.flatMap_cons]; dsimp only [r] at hcomp_bel; rw [hcomp_bel]
              simp [List.flatMap_append, List.flatMap_map, flatMap_drops_quiet, Machines.Calls.tookBelow, ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by dsimp only [events]; rw [List.flatMap_cons]; dsimp only [r] at hcomp_abv; rw [hcomp_abv]
              simp [List.flatMap_append, List.flatMap_map, flatMap_drops_quiet, Machines.Calls.tookAbove, ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, habv_rf])
          (by dsimp only [events]; rw [List.flatMap_cons]; dsimp only [r] at hcomp_up; rw [hcomp_up]
              simp [List.flatMap_append, List.flatMap_map, flatMap_drops_quiet, Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, readUp6_to_reading hd.u u' hru_comp])
          (by dsimp only [events]; rw [List.flatMap_cons]; dsimp only [r] at hcomp_dwn; rw [hcomp_dwn]
              simp [List.flatMap_append, List.flatMap_map, flatMap_drops_quiet, Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        have hnow_rf : h'.now.val = s.host.now.val := by
          have := hrf.core.now_eq; rw [this]
        have hnow_rf : h'.now.val = s.host.now.val := congrArg UScalar.val hrf.core.now_eq
        obtain ⟨at_, latest⟩ := held_report_clock (back := ev_rf) drops hnow_comp.symm hcomp_tm rfl
        have hat_ev : r.At (r.clock l now) events := hclk_eq.symm ▸ at_
        have hnow_fin : h'.now.val = r.latest (l ++ events) := hnow_rf.trans latest.symm
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := h', reasm := r' }) hrun
          (held_sound hrun hd.memQ hd.finished hd.hostInv.sound)
          { runs := hrun_finC, host := hH_fin, inv := hrf.inv, v6_entries := hinv6_fin, kept := hkept_fin, now_eq := hnow_fin }
          hat_ev (Or.inr (by show h'.now.val = r.clock l now; rw [hnow_rf, hclk_eq]))
        exact ⟨some which, hhr_ok, { s with host := h', reasm := r' }, es_c, hrel_ok_full, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩
      · subst hwhy_eq
        have hhr_ok :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
              mem s (.Neither (.Upward (.Error pr er))) = ok none := by
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
          simp only [refusal_of, bind_ok]
        let ev_rf : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf er)
        have hstep_rf : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q_filt ev_rf q_filt :=
          rfl
        have hrun_finC : DrawsRun H ct (counterOf c) (hostIds s.host)
            (l ++ [ev_comp, ev_rf]) q_filt := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp]
          exact (runs_snoc_nr hrun_compC hH_comp hstep_rf id id (.still rfl)).1
        have hH_fin : HostIs H q_filt (hostOf c e4 e6 g4 g6) :=
          (runs_snoc_nr hrun_compC hH_comp hstep_rf id id (.still rfl)).2
        have hrun_fin := hrun_finC.runs
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr er))))]) hrun_fin hkept
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_bel; rw [hcomp_bel]
              simp [Machines.Calls.tookBelow, ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_abv; rw [hcomp_abv]
              simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_up; rw [hcomp_up]
              simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, readUp6_to_reading hd.u u' hru_comp])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_dwn; rw [hcomp_dwn]
              simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev_comp, ev_rf] := by
          intro y hy t' ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · rcases hcomp_tm with htn | hts
            · rw [htn] at ht'; cases ht'
            · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
          · simp [r, ev_rf, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at ht'
        have hnow_fin : s.host.now.val = r.latest (l ++ [ev_comp, ev_rf]) := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp,
            latest_append, ← hnow_comp, latest_singleton_none _ _ rfl, Nat.max_zero]
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := s.host, reasm := r' }) hrun
          (held_sound hrun hd.memQ hd.finished hd.hostInv.sound)
          { runs := hrun_finC, host := hH_fin, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_fin, now_eq := hnow_fin }
          hat_ev (Or.inr hclk_eq.symm)
        exact ⟨none, hhr_ok, { s with host := s.host, reasm := r' }, es_c, hrel_some_none, ⟨q_c, hrel_c⟩, hat_c, hon_c⟩


/-- Native held delivery, release and refusal retain stored fragment facts.
The run and current host invariant are supplied by the actual caller. -/
theorem heldThen_v6_stored
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    {H : Whole.Hosts}
    (hrun : DrawsRun H ct (counterOf c) (hostIds s.host) l q)
    (hH : HostIs H q (hostOf c e4 e6 g4 g6))
    (hkept : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.wholeAnyIds4 H ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldStoredData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipBackUp
      (IpRelEntries mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)))) s l h now :=
  heldThen_v6_entries mem c e4 e6 g4 g6 _ now hrun hH hkept hnow_eq hnow_ge hd hd.reasm6Stored

theorem heldThen_v6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    {H : Whole.Hosts}
    (hrun : DrawsRun H ct (counterOf c) (hostIds s.host) l q)
    (hH : HostIs H q (hostOf c e4 e6 g4 g6))
    (hkept : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.wholeAnyIds4 H ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipBackUp
      (IpRelCore mem H c e4 e6 g4 g6 ct) s l h now :=
  heldThen_v6_entries mem c e4 e6 g4 g6 _ now hrun hH hkept hnow_eq hnow_ge hd.toV6HeldStoredData hd.reasm6Inv


theorem held_v6_onTime
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {l0 es : List Whole.Ev}
    {H : Whole.Hosts}
    (hrun0 : IpLayerRuns.Runs H ipChoices l0 q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : IpLayerRuns.Runs H ipChoices (l0 ++ es) q) (hH : HostIs H q (hostOf c e4 e6 g4 g6))
    (hd : V6HeldData mem c e4 e6 g4 g6 s q) (t : Nat) (ht : t = s.host.now.val)
    (hat : (Whole.wholeAnyIds4 H ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l0 es t t := by
  intro hrec
  obtain ⟨hlog, hno⟩ := not_overdue_of_recoverable_sound H l0 q0 hrun0 hsound0 t hrec
  obtain ⟨hlog', hno'⟩ := IpLayerRuns.onTime_extend hrun0 hrun hlog hno
    (fun e he => by
      cases hte : (Whole.wholeAnyIds4 H ipChoices).time e with
      | none => exact Or.inl rfl
      | some te => exact Or.inr (by rw [hat e he te hte]))
  obtain ⟨ev_comp, qN, hstep_comp, -, hinvN, hown_c, htm_c⟩ := V6HeldData.completed_step (H := H) hd t
  obtain ⟨hrun_comp, hH_comp⟩ := runsInit_snoc_nr hrun hH hstep_comp
    (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) hown_c.1 hown_c.2)
    (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) hown_c.2)
  obtain ⟨hlog2, hno2⟩ := IpLayerRuns.onTime_extend hrun hrun_comp hlog' hno'
    (es := [ev_comp]) (fun e he => by simp only [List.mem_singleton] at he; subst he; exact htm_c)
  obtain ⟨ext, hown, hfrom, hfin⟩ :=
    recoverable_of_not_overdue mem H c e4 e6 g4 g6 s _ qN hH_comp.now hrun_comp hinvN hlog2 t
      hno2
  refine ⟨ev_comp :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h2
    · exact hown_c
    · exact hown e h2
  · intro e he t' ht'
    rcases List.mem_cons.mp he with rfl | h2
    · rcases htm_c with htn | hts
      · rw [htn] at ht'; cases ht'
      · rw [hts, Option.some.injEq] at ht'; omega
    · exact hfrom e h2 t' ht'

end IpLayerTop
