import IpLayer.Lemmas.V6.Reasm.V6HeldData
import IpLayer.Step.V4.Reasm
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Top.Rfc.IpRelCore

/-! # IP layer top theorem against `rfc/ip` (`Whole.whole`)

This file: `heldThen_v4`, `held_v4_onTime`, `walkFrom_cfg6`, `accepted6_cfg6`, `heldThen_v6_entries`, `heldThen_v6_stored`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-! ## `HeldThen` helpers for `V4HeldData` and `V6HeldData` -/

theorem heldThen_v4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hkept : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipBackUp
      (IpRelCore mem c e4 e6 g4 g6) s l h now := by
  set r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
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
  obtain ⟨slots, released⟩ := hd.released_cache
  have releasedCache := released.run
  have cacheRead := released.cache
  have cacheFloor := released.floor
  have noChange := released.unchanged
  let q_filt := hd.releasedState
  have hinv_r' : IpInv mem c e4 e6 g4 g6 { host := { s.host with pmtu4 := slots }, reasm := r' } q_filt :=
    { memLaws := hd.hostInv.memLaws, cfgEq := hd.hostInv.cfgEq, cfgOk := hd.hostInv.cfgOk,
      pmax := hd.hostInv.pmax.frame rfl rfl rfl, addr4 := hd.hostInv.addr4, addr6 := hd.hostInv.addr6,
      groups4 := hd.hostInv.groups4, groups6 := hd.hostInv.groups6,
      last4 := hd.hostInv.last4, last4Redir := hd.hostInv.last4Redir, last6 := hd.hostInv.last6,
      reasm := hrinv', reasmV4Ok := hd.hostInv.reasmV4Ok, owed := hd.hostInv.owed,
      icmpCountHalf := hd.hostInv.icmpCountHalf, icmpSize := hd.hostInv.icmpSize,
      owedOk := hd.hostInv.owedOk, limit := hd.hostInv.limit, limit4 := hd.hostInv.limit4,
      limitNow := hd.hostInv.limitNow, paths := hd.hostInv.paths,
      sent4Atomic := hd.hostInv.sent4Atomic, heldNone := rfl, holdNone := hhold_r',
      defaults := hd.hostInv.defaults,
      frozen := ⟨hd.hostInv.frozen.1.trans (by rw [hcnt_r']), hd.hostInv.frozen.2.1,
        by show _ ≤ r'.data_max.val + 20; rw [hdm_r']; exact hd.hostInv.frozen.2.2⟩,
      sound := hd.hostInv.sound, v4Live := hd.hostInv.v4Live, pmtu := hd.hostInv.pmtu,
      pmtu4 := ⟨cacheRead.symm, cacheFloor⟩, acquiring4 := hd.hostInv.acquiring4 }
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
      ok { host := { s.host with pmtu4 := slots }, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hv4_sl, hcast_sl, releasedCache, hrel_ok]
  have hrel_some_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) =
      ok { host := { s.host with pmtu4 := slots }, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hv4_sl, hcast_sl, releasedCache, hrel_ok]
  have hheld_ok :
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
        mem s = ok (some hd.u) := by
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
    have hnge_idx : ¬ (hd.idx >= s.reasm.count) := by have := hd.idxLt; scalar_tac
    simp only [hd.holdingEq, hnge_idx, ↓reduceIte, hss, bind_ok, hidx_ok, hd.unitOk, hv4_sl, hcast_sl, hd.heldOk]
  obtain ⟨ev_comp, u', hcomp⟩ :=
    hd.completed_step s.host.now.val
  have hstep_comp := hcomp.step
  have hcomp_bel := hcomp.below
  have hcomp_abv := hcomp.above
  have hcomp_up := hcomp.up
  have hcomp_dwn := hcomp.down
  have hcomp_tm := hcomp.time
  have hru_comp := hcomp.read
  have hrun_comp := Machines.Rfc.Runs.snoc hrun hstep_comp
  have hnow_comp : s.host.now.val = r.latest (l ++ [ev_comp]) := by
    rw [latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [latest_singleton_none _ _ htn]; simp
    · rw [latest_singleton_some _ _ _ hts, Nat.max_self]
  constructor
  · let ev_drop : Whole.Ev := .releaseHeld s.host.now.val hd.k (some (wire hd.unit.val, castOf hd.cast))
    have hstep_drop := hd.released_step s.host.now.val
    have hrun_drop := Machines.Rfc.Runs.snoc hrun hstep_drop
    have hkept_drop := kept_step (xs := [.released]) hrun_drop hkept
      (by simp [Machines.Calls.tookBelow, ev_drop, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev_drop, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev_drop, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev_drop, Whole.whole, Machines.Rfc.ofSteps])
    have hat_ev : r.At (r.clock l now) [ev_drop] := by
      intro x hx t' ht'; simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev_drop, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'
      rw [← ht', hclk_eq]
    refine ⟨{ host := { s.host with pmtu4 := slots }, reasm := r' }, [ev_drop], hrel_none,
      ⟨q_filt, { runs := hrun_drop, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_drop, now_eq := ?_ }⟩, hat_ev,
      onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q q_filt hrun (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_drop hinv_r'.toIpInv0 _ hat_ev⟩
    · show s.host.now.val = r.latest (l ++ [ev_drop])
      rw [latest_append, latest_singleton_some _ _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
  · refine ⟨some hd.u, hheld_ok, fun x hx => ?_⟩
    injection hx with hx; subst hx
    constructor
    · have hkept_up := kept_step (xs := [.up (.record hd.u)]) hrun_comp hkept
        (by simp [Machines.Calls.tookBelow, r, hcomp_bel])
        (by simp [Machines.Calls.tookAbove, r, hcomp_abv])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, r, hcomp_up, readUp4_to_reading hd.u u' hru_comp])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, r, hcomp_dwn])
      have hat_ev : r.At (r.clock l now) [ev_comp] := by
        intro y hy t' ht'
        simp only [List.mem_singleton] at hy; subst hy
        rcases hcomp_tm with htn | hts
        · rw [htn] at ht'; cases ht'
        · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
      refine ⟨{ host := { s.host with pmtu4 := slots }, reasm := r' }, [ev_comp], hrel_none,
        ⟨q_filt, { runs := hrun_comp, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_up, now_eq := hnow_comp }⟩, hat_ev,
        onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q q_filt hrun
          (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_comp hinv_r'.toIpInv0 _ hat_ev⟩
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
        have noIcmp : v4Protocol (wire hd.unit.val) ≠ 1 := by
          rcases hd.outcome with ⟨notIcmp, _⟩ | ⟨_, _, _, _, ⟨pr', e, rfl, up⟩, _⟩
          · exact notIcmp
          · rw [hu_eq] at up; cases up
        have invBeforeRefuse : IpInv mem c e4 e6 g4 g6 { host := s.host, reasm := r' } q_filt := by
          simpa only [noChange noIcmp] using hinv_r'
        obtain ⟨h', owe, hrefused⟩ :=
          v4_refused_spec mem c e4 e6 g4 g6 { host := s.host, reasm := r' } q_filt invBeforeRefuse
            s.host.now s.host.now.val hd.cast hd.unit which
        have hrf_ok := hrefused.run
        have hstep_rf := hrefused.step
        have hinv_rf := hrefused.inv
        have hnow_rf := hrefused.now_kept
        have hrel_ok_full :
            Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) =
              ok { host := h', reasm := r' } := by
          unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
          simp only [hd.holdingEq, hlt_idx, ↓reduceIte, htick_eq, bind_ok]
          simp only [hslot_ok, bind_ok, hd.unitOk, hv4_sl, hcast_sl, hrel_ok]
          change (do let h ← v4.refused mem s.host s.host.now hd.cast hd.unit which; ok ({ host := h, reasm := r' } : Ip M A4 A6 R4 R6 Sl Re Ms Mb)) = _
          rw [hrf_ok, bind_tc_ok]
        let hb : Whole.HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
        let ev_rf : Whole.Ev := .handBack4 s.host.now.val (wire hd.unit.val) (castOf hd.cast) hb owe
        let q_fin : Whole.State := { q_filt with owed := q_filt.owed ++ owe }
        have hrun_fin : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
            (l ++ [ev_comp, ev_rf]) q_fin := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp]
          cases which <;> exact .snoc hrun_comp hstep_rf
        have habv_rf : RfcFormIpReading.ipReading.above (Machines.Calls.ups h ++ [.record hd.u]) (.refusal why) =
            .handBack (wire hd.unit.val) (castOf hd.cast) hb := by
          rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [RfcFormIpReading.ipReading, ipWire_eq_wire, ipCastOf_eq, hdg_w, hdg_cast, hb]
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal why)]) hrun_fin hkept
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_bel]
              simp [Machines.Calls.tookBelow, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_abv]
              simp [Machines.Calls.tookAbove, ev_rf, Whole.whole, Machines.Rfc.ofSteps, habv_rf])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_up]
              simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps, readUp4_to_reading hd.u u' hru_comp])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_dwn]
              simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev_comp, ev_rf] := by
          intro y hy t' ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · rcases hcomp_tm with htn | hts
            · rw [htn] at ht'; cases ht'
            · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
          · simp only [r, ev_rf, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
        refine ⟨some which, hhr_ok, { host := h', reasm := r' }, [ev_comp, ev_rf], hrel_ok_full,
          ⟨q_fin, { runs := hrun_fin, inv := hinv_rf, v6_entries := hinv6_filt, kept := hkept_fin, now_eq := ?_ }⟩, hat_ev,
          onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q q_fin hrun (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_fin hinv_rf.toIpInv0 _ hat_ev⟩
        · show h'.now.val = r.latest (l ++ [ev_comp, ev_rf])
          rw [hnow_rf, show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp,
            latest_append, ← hnow_comp, latest_singleton_some _ _ s.host.now.val rfl, Nat.max_self]
      · subst hwhy_eq
        have hhr_ok :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
              mem s (.Neither (.Upward (.Error pr er))) = ok none := by
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
          simp only [refusal_of, bind_ok]
        let ev_rf : Whole.Ev := .handBack4 s.host.now.val [] .unicast .noTransport []
        have hstep_rf : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q_filt ev_rf q_filt :=
          ⟨Or.inl rfl, by cases q_filt; simp⟩
        have hrun_fin : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
            (l ++ [ev_comp, ev_rf]) q_filt := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp]
          exact .snoc hrun_comp hstep_rf
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr er))))]) hrun_fin hkept
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_bel]
              simp [Machines.Calls.tookBelow, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_abv]
              simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_up]
              simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps, readUp4_to_reading hd.u u' hru_comp])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; rw [hcomp_dwn]
              simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev_comp, ev_rf] := by
          intro y hy t' ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · rcases hcomp_tm with htn | hts
            · rw [htn] at ht'; cases ht'
            · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
          · simp only [r, ev_rf, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
        refine ⟨none, hhr_ok, { host := { s.host with pmtu4 := slots }, reasm := r' }, [ev_comp, ev_rf], hrel_some_none,
          ⟨q_filt, { runs := hrun_fin, inv := hinv_r', v6_entries := hinv6_filt, kept := hkept_fin, now_eq := ?_ }⟩, hat_ev,
          onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q q_filt hrun (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_fin hinv_r'.toIpInv0 _ hat_ev⟩
        · show s.host.now.val = r.latest (l ++ [ev_comp, ev_rf])
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp,
            latest_append, ← hnow_comp, latest_singleton_some _ _ s.host.now.val rfl, Nat.max_self]

theorem held_v4_onTime
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q0 : Whole.State} {l0 es : List Whole.Ev}
    (hrun0 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l0 q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l0 ++ es) q)
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) (t : Nat)
    (hat : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l0 es t t := by
  intro hrec
  obtain ⟨hlog, hno⟩ := not_overdue_of_recoverable_sound c e4 e6 g4 g6 l0 q0 hrun0 hsound0 t hrec
  obtain ⟨hlog', hno'⟩ := IpLayerRuns.onTime_extend hrun0 hrun hlog hno
    (fun e he => by
      cases hte : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e with
      | none => exact Or.inl rfl
      | some te => exact Or.inr (by rw [hat e he te hte]))
  obtain ⟨slots, released⟩ := hd.released_cache
  have cacheRead := released.cache
  have floor := released.floor
  let q_filt := hd.releasedState
  let observed := { s with host.pmtu4 := slots }
  have observedInv : IpInv0 mem c e4 e6 g4 g6 observed q_filt :=
    { hd.hostInv with pmax := hd.hostInv.pmax.frame rfl rfl rfl, pmtu4 := ⟨cacheRead.symm, floor⟩ }
  obtain ⟨ev_comp, _, hcomp⟩ := hd.completed_step t
  have hstep_comp := hcomp.step
  have below := hcomp.below
  have above := hcomp.above
  have htm_c := hcomp.time
  have hown_c : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Own ev_comp := ⟨below, above⟩
  have hrun_comp := Machines.Rfc.Runs.snoc hrun hstep_comp
  obtain ⟨hlog2, hno2⟩ := IpLayerRuns.onTime_extend hrun hrun_comp hlog' hno'
    (es := [ev_comp]) (fun e he => by simp only [List.mem_singleton] at he; subst he; exact htm_c)
  obtain ⟨ext, hown, hfrom, hfin⟩ :=
    recoverable_of_not_overdue mem c e4 e6 g4 g6 observed _ q_filt hrun_comp observedInv hlog2 t hno2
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
  have options_eq : ∀ group hop fuel position finish,
      options (q.cfg6 cfg) p group hop fuel position finish =
        options cfg p group hop fuel position finish := by
    intro group hop fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro position finish
      simp only [options, ih]
      rfl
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
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hkept : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldStoredData mem c e4 e6 g4 g6 s q)
    (remainder : ReasmV6Entries zeroOk (q.reasm.filter (fun e => decide (e.1 ≠ hd.k)))) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipBackUp
      (IpRelEntries mem c e4 e6 g4 g6 zeroOk) s l h now := by
  set r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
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
  have hinv_r' : IpInv mem c e4 e6 g4 g6 { host := s.host, reasm := r' } q_filt :=
    { memLaws := hd.hostInv.memLaws, cfgEq := hd.hostInv.cfgEq, cfgOk := hd.hostInv.cfgOk,
      pmax := hd.hostInv.pmax.frame rfl rfl rfl, addr4 := hd.hostInv.addr4, addr6 := hd.hostInv.addr6,
      groups4 := hd.hostInv.groups4, groups6 := hd.hostInv.groups6,
      last4 := hd.hostInv.last4, last4Redir := hd.hostInv.last4Redir, last6 := hd.hostInv.last6,
      reasm := hrinv', reasmV4Ok := hd.hostInv.reasmV4Ok, owed := hd.hostInv.owed,
      icmpCountHalf := hd.hostInv.icmpCountHalf, icmpSize := hd.hostInv.icmpSize,
      owedOk := hd.hostInv.owedOk, limit := hd.hostInv.limit, limit4 := hd.hostInv.limit4,
      limitNow := hd.hostInv.limitNow, paths := hd.hostInv.paths,
      sent4Atomic := hd.hostInv.sent4Atomic, heldNone := rfl, holdNone := hhold_r',
      defaults := hd.hostInv.defaults,
      frozen := ⟨hd.hostInv.frozen.1.trans (by rw [hcnt_r']), hd.hostInv.frozen.2.1,
        by show _ ≤ r'.data_max.val + 20; rw [hdm_r']; exact hd.hostInv.frozen.2.2⟩,
      sound := hd.hostInv.sound, v4Live := hd.hostInv.v4Live, pmtu := hd.hostInv.pmtu,
      pmtu4 := hd.hostInv.pmtu4, acquiring4 := hd.hostInv.acquiring4 }
  have hinv6_filt : ReasmV6Entries zeroOk q_filt.reasm := remainder
  have hlt_hold : s.reasm.holding < s.reasm.count := by rw [hd.holdingEq]; exact hd.idxLt
  -- The records after the release: the PMTU records the entries `t` stand for.
  let qN : Std.Array Pmtu6 61#usize → Whole.State := fun t =>
    { q_filt with paths := { q.paths with paths := IpLayerPmtu.pmtuPaths t.val } }
  have hkp : ({ q.paths with paths := IpLayerPmtu.pmtuPaths s.host.pmtu6.val } : HostPaths) = q.paths := by
    have hpm : q.paths.paths = IpLayerPmtu.pmtuPaths s.host.pmtu6.val := hd.hostInv.pmtu.1
    rw [← hpm]
  have hqN_keep : qN s.host.pmtu6 = q_filt := by
    show ({ q_filt with paths := { q.paths with paths := IpLayerPmtu.pmtuPaths s.host.pmtu6.val } } :
      Whole.State) = q_filt
    rw [hkp]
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
  -- What the unit is: it decides what `v6.released` does to the PMTU entries, the event that
  -- hands it up, and the event that lets it go untaken; both events lower a path for a
  -- Packet Too Big (RFC 8201 4), at the host's clock.
  obtain ⟨t, hrelsd, htab, ev_comp, u', hstep_comp, hcomp_bel, hcomp_abv, hcomp_up, hcomp_dwn, hcomp_tm,
      hru_comp, hstep_drop, htr6_opt⟩ :
      ∃ t : Std.Array Pmtu6 61#usize,
        v6.released mem s.host hd.unit = ok { s.host with pmtu6 := t } ∧
        IpLayerPmtu.TableOk c.mtu.val t.val ∧
        ∃ ev_comp u',
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev_comp (qN t) ∧
        r.below ev_comp = [] ∧ r.above ev_comp = [] ∧ r.up ev_comp = [u'] ∧ r.down ev_comp = [] ∧
        (r.time ev_comp = none ∨ r.time ev_comp = some s.host.now.val) ∧
        ReadUp6 hd.u u' ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.releaseHeld s.host.now.val hd.k) (qN t) ∧
        (∀ pr' dg', hd.u = .Upward (.Transport pr' dg') →
          wire dg'.packet.val = wire hd.unit.val ∧ dg'.link = hd.cast ∧
          (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 g4 g6) (wire hd.unit.val) pr0 pos0) ∧
          limit6 (wire hd.unit.val) ≤ U32.max ∧ t = s.host.pmtu6) := by
    obtain ⟨sv, dv, iv, hk6⟩ := hd.kV6
    rcases hd.outcome with ⟨pr, rec6, hrecv, hno58, hru, htr_eq, hkeep⟩ |
      ⟨pos, out, pr, x, hacc58, hrecv, hru, hans, hrel6, hreads⟩
    · refine ⟨s.host.pmtu6, hkeep mem s.host, hd.hostInv.pmtu.2,
        .completeReasm6 hd.k (wire hd.unit.val) (hd.cast != .Unicast) (.transport pr rec6),
        .upward (.transport pr rec6), ?_, rfl, rfl, rfl, rfl, Or.inl rfl, hru, ?_, ?_⟩
      · rw [hqN_keep]
        exact ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, hno58, by simp [q_filt, hd.heldEq]⟩
      · rw [hqN_keep]
        refine ⟨hd.heldEq, hd.r, hd.n, hd.z, q.paths, q.pmtu4, hd.memQ, hd.finished, ?_,
          by simp [HeldReleasedCache4, hk6], rfl⟩
        rw [hk6]
        refine ⟨hd.body, hd.code, hd.reasmBody, hd.reasmEcn, Or.inr ⟨?_, rfl⟩⟩
        rintro ⟨_, _, _, _, p', hacc', _⟩
        rw [← hd.fullEq] at hacc'
        exact hno58 ⟨p', (accepted6_cfg6 _ q _ _ _).mp hacc'⟩
      · intro pr' dg' hu_eq
        obtain ⟨hw, hc, hlim⟩ := htr_eq pr' dg' hu_eq
        obtain ⟨pos0, hacc0, _⟩ := hrecv
        exact ⟨hw, hc, ⟨pr, pos0, hacc0⟩, hlim, rfl⟩
    · obtain ⟨t, hrelsd, htab, hpaths⟩ := hrel6 mem { host := s.host, reasm := r' } q_filt hinv_r'.toIpInv0
      have hout_ne_none : out ≠ .none := by
        intro h; rw [h] at hru
        cases hu : hd.u with
        | ProbeDue _ _ => rw [hu] at hru; cases hru
        | Upward up => rw [hu] at hru; cases up <;> cases hru
      have hup_eq : r.up (.completeReasmIcmp6 s.host.now.val hd.k (wire hd.unit.val) (hd.cast != .Unicast) out (.toUpperLayer pr x) []) = [.upward out] := by
        cases out with
        | none => exact absurd rfl hout_ne_none
        | transport _ _ | error _ _ => rfl
      have hst : ∀ sent6 : List (List UInt8 × List UInt8),
          (fun y : Icmp6Message => match y with
           | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths s.host.now.val
               (Whole.key6 q0) mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ sent6))
               { q.paths with paths := IpLayerPmtu.pmtuPaths t.val }
           | _ => ({ q.paths with paths := IpLayerPmtu.pmtuPaths t.val } : HostPaths) = q.paths) x := by
        intro sent6
        cases x with
        | packetTooBig mtu' q0 => exact hpaths _
        | _ => simp only at hpaths ⊢; rw [hpaths]; exact hkp
      refine ⟨t, hrelsd, htab,
        .completeReasmIcmp6 s.host.now.val hd.k (wire hd.unit.val) (hd.cast != .Unicast) out (.toUpperLayer pr x) [],
        .upward out, ?_, rfl, rfl, hup_eq, rfl, Or.inr rfl, hru, ?_, ?_⟩
      · exact ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, pos,
          { q.paths with paths := IpLayerPmtu.pmtuPaths t.val }, q.sent6Frag,
          hacc58, hans q s.host.now.val q.paths _ q.sent6 q.sent6Frag (hst q.sent6),
          by simp [qN, q_filt, hd.heldEq]⟩
      · refine ⟨hd.heldEq, hd.r, hd.n, hd.z, { q.paths with paths := IpLayerPmtu.pmtuPaths t.val },
          q.pmtu4, hd.memQ, hd.finished, ?_, by simp [HeldReleasedCache4, hk6], rfl⟩
        rw [hk6]
        refine ⟨hd.body, hd.code, hd.reasmBody, hd.reasmEcn, ?_⟩
        rw [← hd.fullEq]
        have hst' := hst q.sent6
        cases x with
        | packetTooBig mtu' q0 =>
          exact Or.inl ⟨mtu', q0, ⟨hd.notAbandoned, hd.notTooLong, pos, (accepted6_cfg6 _ q _ _ _).mpr hacc58, hreads.2, hreads.1⟩, hst'⟩
        | _ =>
          refine Or.inr ⟨?_, hst'⟩
          rintro ⟨_, _, _, _, p', hacc', _, hmean'⟩
          have hw1 := ((accepted6_cfg6 _ q _ _ _).mp hacc').2.2
          rw [hacc58.2.2] at hw1
          injection hw1 with _ hp
          subst hp
          rw [hreads.1] at hmean'
          cases hmean'
      · intro pr' dg' hu_eq
        exfalso
        rw [hu_eq] at hru
        cases out with
        | none => cases hru
        | error _ _ => cases hru
        | transport _ _ => cases hrecv
  have hinv_new : IpInv mem c e4 e6 g4 g6 { host := { s.host with pmtu6 := t }, reasm := r' } (qN t) :=
    ipInv_with_pmtu hinv_r' t htab
  have hinv6_new : ReasmV6Entries zeroOk (qN t).reasm := remainder
  have hrel_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none =
      ok { host := { s.host with pmtu6 := t }, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hv6_sl, hrelsd, hrel_ok]
  have hrel_some_none : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) =
      ok { host := { s.host with pmtu6 := t }, reasm := r' } := by
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
    simp only [hd.holdingEq, hlt_idx, ↓reduceIte, bind_ok, hslot_ok, hd.unitOk, hv6_sl, hrelsd, hrel_ok]
  have hrun_comp := Machines.Rfc.Runs.snoc hrun hstep_comp
  have hnow_comp : s.host.now.val = r.latest (l ++ [ev_comp]) := by
    rw [latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [latest_singleton_none _ _ htn]; simp
    · rw [latest_singleton_some _ _ _ hts, Nat.max_self]
  constructor
  · let ev_drop : Whole.Ev := .releaseHeld s.host.now.val hd.k
    have hrun_drop := Machines.Rfc.Runs.snoc hrun hstep_drop
    have hkept_drop := kept_step (xs := [.released]) hrun_drop hkept
      (by simp [Machines.Calls.tookBelow, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, Whole.whole, Machines.Rfc.ofSteps])
    have hat_ev : r.At (r.clock l now) [ev_drop] := by
      intro x hx t' ht'; simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev_drop, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'
      rw [← ht', hclk_eq]
    refine ⟨{ host := { s.host with pmtu6 := t }, reasm := r' }, [ev_drop], hrel_none,
      ⟨qN t, { runs := hrun_drop, inv := hinv_new, v6_entries := hinv6_new, kept := hkept_drop, now_eq := ?_ }⟩, hat_ev,
      onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q (qN t) hrun
        (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_drop hinv_new.toIpInv0 _ hat_ev⟩
    · show s.host.now.val = r.latest (l ++ [ev_drop])
      rw [latest_append, latest_singleton_some _ _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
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
      refine ⟨{ host := { s.host with pmtu6 := t }, reasm := r' }, [ev_comp], hrel_none,
        ⟨qN t, { runs := hrun_comp, inv := hinv_new, v6_entries := hinv6_new, kept := hkept_up, now_eq := hnow_comp }⟩, hat_ev,
        onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q (qN t) hrun
          (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_comp hinv_new.toIpInv0 _ hat_ev⟩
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
      · obtain ⟨hdg_w, hdg_cast, hacc0, hlim32, ht_eq⟩ := htr6_opt pr dg hu_eq
        have hrun_comp' := hrun_comp
        rw [ht_eq, hqN_keep] at hrun_comp'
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
        obtain ⟨h', owe, q_fin, hrf⟩ :=
          v6_refused_spec mem c e4 e6 g4 g6 { host := s.host, reasm := r' } q_filt s.host.now
            hd.cast hd.unit which hinv_r' rfl hacc0 hlim32
        have hrel_ok_full :
            Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) =
              ok { host := h', reasm := r' } := by
          unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
          simp only [hd.holdingEq, hlt_idx, ↓reduceIte, htick_eq, bind_ok]
          simp only [hslot_ok, bind_ok, hd.unitOk, hv6_sl, hcast_sl, hrel_ok]
          change (do let h ← v6.refused mem s.host s.host.now hd.cast hd.unit which; ok ({ host := h, reasm := r' } : Ip M A4 A6 R4 R6 Sl Re Ms Mb)) = _
          rw [hrf.refused_ok, bind_tc_ok]
        let hb : Whole.HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
        let ev_rf : Whole.Ev := .handBack6 s.host.now.val (wire hd.unit.val) (castOf hd.cast) hb owe
        have hrun_fin : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
            (l ++ [ev_comp, ev_rf]) q_fin := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp]
          cases which <;> exact .snoc hrun_comp' hrf.step
        have hinv6_fin := reasmV6Entries_of_step hrf.step (fun _ _ _ _ _ h => by cases h) hinv6_filt
        have habv_rf : RfcFormIpReading.ipReading.above (Machines.Calls.ups h ++ [.record hd.u]) (.refusal why) =
            .handBack (wire hd.unit.val) (castOf hd.cast) hb := by
          rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [RfcFormIpReading.ipReading, ipWire_eq_wire, ipCastOf_eq, hdg_w, hdg_cast, hb]
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal why)]) hrun_fin hkept
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_bel; rw [hcomp_bel]
              simp [Machines.Calls.tookBelow, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_abv; rw [hcomp_abv]
              simp [Machines.Calls.tookAbove, ev_rf, Whole.whole, Machines.Rfc.ofSteps, habv_rf])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_up; rw [hcomp_up]
              simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps, readUp6_to_reading hd.u u' hru_comp])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_dwn; rw [hcomp_dwn]
              simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps])
        have hnow_rf : h'.now.val = s.host.now.val := by
          have := hrf.core.now_eq; rw [this]
        have hat_ev : r.At (r.clock l now) [ev_comp, ev_rf] := by
          intro y hy t' ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · rcases hcomp_tm with htn | hts
            · rw [htn] at ht'; cases ht'
            · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
          · simp only [r, ev_rf, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
        refine ⟨some which, hhr_ok, { host := h', reasm := r' }, [ev_comp, ev_rf], hrel_ok_full,
          ⟨q_fin, { runs := hrun_fin, inv := hrf.inv, v6_entries := hinv6_fin, kept := hkept_fin, now_eq := ?_ }⟩, hat_ev,
          onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q q_fin hrun (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_fin hrf.inv.toIpInv0 _ hat_ev⟩
        · show h'.now.val = r.latest (l ++ [ev_comp, ev_rf])
          rw [hnow_rf, show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp,
            latest_append, ← hnow_comp, latest_singleton_some _ _ s.host.now.val rfl, Nat.max_self]
      · subst hwhy_eq
        have hhr_ok :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
              mem s (.Neither (.Upward (.Error pr er))) = ok none := by
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
          simp only [refusal_of, bind_ok]
        let ev_rf : Whole.Ev := .handBack4 s.host.now.val [] .unicast .noTransport []
        have hstep_rf : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices (qN t) ev_rf (qN t) :=
          ⟨Or.inl rfl, by rw [List.append_nil]⟩
        have hrun_fin : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
            (l ++ [ev_comp, ev_rf]) (qN t) := by
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp]
          exact .snoc hrun_comp hstep_rf
        have hkept_fin := kept_step (xs := [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr er))))]) hrun_fin hkept
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_bel; rw [hcomp_bel]
              simp [Machines.Calls.tookBelow, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_abv; rw [hcomp_abv]
              simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev_rf, Whole.whole, Machines.Rfc.ofSteps])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_up; rw [hcomp_up]
              simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps, readUp6_to_reading hd.u u' hru_comp])
          (by rw [List.flatMap_cons, List.flatMap_singleton]; dsimp only [r] at hcomp_dwn; rw [hcomp_dwn]
              simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                ev_rf, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev_comp, ev_rf] := by
          intro y hy t' ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · rcases hcomp_tm with htn | hts
            · rw [htn] at ht'; cases ht'
            · rw [hts, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
          · simp only [r, ev_rf, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; rw [← ht', hclk_eq]
        refine ⟨none, hhr_ok, { host := { s.host with pmtu6 := t }, reasm := r' }, [ev_comp, ev_rf], hrel_some_none,
          ⟨qN t, { runs := hrun_fin, inv := hinv_new, v6_entries := hinv6_new, kept := hkept_fin, now_eq := ?_ }⟩, hat_ev,
          onTime_of_runs_sound mem c e4 e6 g4 g6 _ l _ q (qN t) hrun (held_sound hrun hd.memQ hd.finished hd.hostInv.sound) hrun_fin hinv_new.toIpInv0 _ hat_ev⟩
        · show s.host.now.val = r.latest (l ++ [ev_comp, ev_rf])
          rw [show l ++ [ev_comp, ev_rf] = (l ++ [ev_comp]) ++ [ev_rf] by simp,
            latest_append, ← hnow_comp, latest_singleton_some _ _ s.host.now.val rfl, Nat.max_self]

#print axioms heldThen_v6_entries

/-- Native held delivery, release and refusal retain stored fragment facts.
The run and current host invariant are supplied by the actual caller. -/
theorem heldThen_v6_stored
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hkept : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldStoredData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipBackUp
      (IpRelEntries mem c e4 e6 g4 g6 (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)))) s l h now :=
  heldThen_v6_entries mem c e4 e6 g4 g6 _ now hrun hkept hnow_eq hnow_ge hd hd.reasm6Stored

theorem heldThen_v6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hkept : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldData mem c e4 e6 g4 g6 s q) :
    Machines.Calls.HeldThen
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipBackUp
      (IpRelCore mem c e4 e6 g4 g6) s l h now :=
  heldThen_v6_entries mem c e4 e6 g4 g6 _ now hrun hkept hnow_eq hnow_ge hd.toV6HeldStoredData hd.reasm6Inv

#print axioms heldThen_v6_stored

theorem held_v6_onTime
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q0 : Whole.State} {l0 es : List Whole.Ev}
    (hrun0 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l0 q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l0 ++ es) q)
    (hd : V6HeldData mem c e4 e6 g4 g6 s q) (t : Nat) (ht : t = s.host.now.val)
    (hat : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l0 es t t := by
  intro hrec
  obtain ⟨hlog, hno⟩ := not_overdue_of_recoverable_sound c e4 e6 g4 g6 l0 q0 hrun0 hsound0 t hrec
  obtain ⟨hlog', hno'⟩ := IpLayerRuns.onTime_extend hrun0 hrun hlog hno
    (fun e he => by
      cases hte : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e with
      | none => exact Or.inl rfl
      | some te => exact Or.inr (by rw [hat e he te hte]))
  let q_filt : Whole.State := { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  have hkp : ({ q.paths with paths := IpLayerPmtu.pmtuPaths s.host.pmtu6.val } : HostPaths) = q.paths := by
    have hpm : q.paths.paths = IpLayerPmtu.pmtuPaths s.host.pmtu6.val := hd.hostInv.pmtu.1
    rw [← hpm]
  obtain ⟨ev_comp, sN, qN, hstep_comp, hinvN, hown_c, htm_c⟩ :
      ∃ (ev_comp : Whole.Ev) (sN : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (qN : Whole.State),
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev_comp qN ∧
        IpInv0 mem c e4 e6 g4 g6 sN qN ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Own ev_comp ∧
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev_comp = none ∨
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev_comp = some t) := by
    rcases hd.outcome with ⟨pr, rec6, hrecv, hno58, _, _⟩ | ⟨pos, out, pr, x, hacc58, hrecv, _, hans, hrel6, _⟩
    · refine ⟨.completeReasm6 hd.k (wire hd.unit.val) (hd.cast != .Unicast) (.transport pr rec6), s, q_filt,
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, hno58,
          by simp [q_filt, hd.heldEq]⟩,
        hd.hostInv, ⟨rfl, rfl⟩, Or.inl rfl⟩
    · obtain ⟨tt, _, htab, hpaths⟩ := hrel6 mem s q_filt hd.hostInv
      have hst : (fun y : Icmp6Message => match y with
           | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths t
               (Whole.key6 q0) mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ q.sent6))
               { q.paths with paths := IpLayerPmtu.pmtuPaths tt.val }
           | _ => ({ q.paths with paths := IpLayerPmtu.pmtuPaths tt.val } : HostPaths) = q.paths) x := by
        subst ht
        cases x with
        | packetTooBig mtu' q0 => exact hpaths _
        | _ => simp only at hpaths ⊢; rw [hpaths]; exact hkp
      refine ⟨.completeReasmIcmp6 t hd.k (wire hd.unit.val) (hd.cast != .Unicast) out (.toUpperLayer pr x) [],
        { s with host := { s.host with pmtu6 := tt } },
        { q_filt with paths := { q_filt.paths with paths := IpLayerPmtu.pmtuPaths tt.val } },
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, pos,
          { q.paths with paths := IpLayerPmtu.pmtuPaths tt.val }, q.sent6Frag,
          hacc58, hans q t q.paths _ q.sent6 q.sent6Frag hst, by simp [q_filt, hd.heldEq]⟩,
        ipInv0_with_pmtu hd.hostInv tt htab, ⟨rfl, rfl⟩, Or.inr rfl⟩
  have hrun_comp := Machines.Rfc.Runs.snoc hrun hstep_comp
  obtain ⟨hlog2, hno2⟩ := IpLayerRuns.onTime_extend hrun hrun_comp hlog' hno'
    (es := [ev_comp]) (fun e he => by simp only [List.mem_singleton] at he; subst he; exact htm_c)
  obtain ⟨ext, hown, hfrom, hfin⟩ :=
    recoverable_of_not_overdue mem c e4 e6 g4 g6 sN _ qN hrun_comp hinvN hlog2 t hno2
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
