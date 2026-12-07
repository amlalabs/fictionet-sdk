import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Row.Deferred.ChooseRowsColdLoopRowDeferredFacts
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseRowsCold

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersProgress (offerTail offer_reset_facts offer_none_facts
  choose_len_loop1_eq_loop0 choose_len_facts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowDeferred

section Helpers

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem choose_len_row_deferred_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (o : Option Usize) (count ridx : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hfar : s.clock.val < seq.FAR.val)
    (hcl : Tcp.choose_len mem s now = ok (o, s1))
    (hprep : s1.prepared = Prepared.Row ridx) :
    ridx.val < count.val ∧
    s1.clock = effNow s now ∧
    (s1.deferred_mask ≠ 0#u8 → s1.deferred_at = effNow s now) ∧
    ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
      c.state ≠ .Closed ∧
      (effNow s now).val ≤ c.now.val ∧ SynSeated c := by
  simp only [TcpEffect.Tcp.choose_len_eq] at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    have hst_rows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    have hst_owed : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    have hs2_fields : s2.clock = effNow s now ∧ s2.owed_len = s.owed_len ∧
        (s2.deferred_mask ≠ 0#u8 → s2.deferred_at = effNow s now) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok count := by
      by_cases hdm : ((stepped s now).deferred_mask != 0#u8) = true
      · simp only [hdm, ↓reduceIte] at hs2
        obtain ⟨h1, h2, h3, h4⟩ := maybe_clear_deferred_fields_local mem hRows (stepped s now) s2
          (effNow s now) count (by rw [hst_rows]; exact hcnt) hs2
        exact ⟨h1.trans (stepped_clock s now), h2.trans hst_owed, fun hn => (h3 hn).1, h4⟩
      · have hdm_f : ((stepped s now).deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdm
        simp only [hdm_f, Bool.false_eq_true, ↓reduceIte] at hs2
        obtain rfl := ok_inj hs2
        have hdm0 : (stepped s now).deferred_mask = 0#u8 := by
          have : ¬ ((stepped s now).deferred_mask ≠ 0#u8) := fun h => hdm (bne_iff_ne.mpr h)
          exact Classical.not_not.mp this
        exact ⟨stepped_clock s now, hst_owed, fun hn => absurd hdm0 hn, by rw [hst_rows]; exact hcnt⟩
    obtain ⟨hs2_clk, _, hs2_da, hs2_cnt⟩ := hs2_fields
    by_cases how : s2.owed_len > 0#usize
    · simp only [how, ↓reduceIte, lift, bind_ok] at hcl
      by_cases hdo : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = true
      · simp only [hdo, ↓reduceIte] at hcl
        obtain ⟨⟨oc, s3⟩, hcold, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        simp only [TcpEffect.Tcp.choose_rows_cold_eq] at hcold
        rw [hs2_cnt, bind_ok] at hcold
        obtain ⟨at0, hat0, hcold⟩ := bind_ok_inv hcold
        have hat0_lt : 0 < count.val → at0.val < count.val := by
          intro hpos
          split at hat0
          · rename_i hlt; obtain rfl := ok_inj hat0; exact hlt
          · obtain rfl := ok_inj hat0; exact hpos
        cases oc with
        | none =>
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
          cases hts : o1.ts_present with
          | false =>
            simp only [hts, Bool.false_eq_true, ↓reduceIte] at hcl
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            cases hprep
          | true =>
            simp only [hts, ↓reduceIte] at hcl
            obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            cases hprep
        | some p =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          obtain rfl := Prepared.Row.inj hprep
          obtain ⟨hridx_lt, hclk3, hdm3, hda3, c, hc, hlive, hnow, hseat⟩ :=
            choose_rows_cold_loop_row_deferred_facts mem hRows count.val s2 s3
              (effNow s now) count at0 0#usize (some p) (by simp) hat0_lt
              (by
                have hlt := TcpLayerStepClock.effNow_lt_far s now hfar
                have hmax : U64.max = 18446744073709551615 := U64.max_eq
                have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
                rw [TcpLayerStepClock.clockAt_of_lt _ (by omega)]; exact hcold) p.1 p.2 rfl
          have heff_s2 : effNow s2 (effNow s now) = effNow s now :=
            effNow_self_of_clock_eq s2 (effNow s now) hs2_clk
          rw [heff_s2] at hclk3 hnow
          exact ⟨hridx_lt, hclk3, fun hne => hda3.trans (hs2_da (hdm3 ▸ hne)), c, hc, hlive, hnow, hseat⟩
      · have hdo_f : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = false := Bool.eq_false_iff.mpr hdo
        simp only [hdo_f, Bool.false_eq_true, ↓reduceIte] at hcl
        obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
        cases hts : o1.ts_present with
        | false =>
          simp only [hts, Bool.false_eq_true, ↓reduceIte] at hcl
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          cases hprep
        | true =>
          simp only [hts, ↓reduceIte] at hcl
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          cases hprep
    · simp only [how, ↓reduceIte, hs2_cnt, bind_ok] at hcl
      split at hcl
      · rename_i hpos
        obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
        obtain ⟨hridx_lt, hclk3, hdm3, hda3, c, hc, hlive, hnow, hseat⟩ :=
          choose_len_loop0_row_deferred_facts mem hRows count.val s2 s1 now count at0 at0 o
            hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl ridx hprep
        have heff_s2 : effNow s2 now = effNow s now :=
          effNow_of_clock_eq_effNow s s2 now hs2_clk
        rw [heff_s2] at hclk3 hnow
        exact ⟨hridx_lt, hclk3, fun hne => hda3.trans (hs2_da (hdm3 ▸ hne)), c, hc, hlive, hnow, hseat⟩
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
        cases hprep
  · have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hcnt, bind_ok] at hcl
    have hdm0 : s.deferred_mask = 0#u8 := by
      have h2 : (s.deferred_mask != 0#u8) = false := (Bool.or_eq_false_iff.mp hcond_f).2
      have : ¬ (s.deferred_mask ≠ 0#u8) := fun h => by rw [bne_iff_ne.mpr h] at h2; cases h2
      exact Classical.not_not.mp this
    split at hcl
    · rename_i hpos
      obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
      rw [choose_len_loop1_eq_loop0 mem s now count at0 at0 hslt hslt] at hcl
      obtain ⟨hridx_lt, hclk1, hdm1, _, c, hc, hlive, hnow, hseat⟩ :=
        choose_len_loop0_row_deferred_facts mem hRows count.val s s1 now count at0 at0 o
          hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl ridx hprep
      exact ⟨hridx_lt, hclk1, fun hne => absurd (hdm1.trans hdm0) hne, c, hc, hlive, hnow, hseat⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
      cases hprep

end Helpers

section Main

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- When `Layer.prepare` returns `ok (some hd, s')` with `s'.prepared = .Row at_`,
`s'` satisfies the slot, liveness, clock, and deferral preconditions of
`TcpLayerTopTimersReset.deferred_row_rel`. -/
theorem prepare_row_deferred_facts
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {at_ : Usize}
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_) :
    (s'.deferred_mask ≠ 0#u8 → s'.deferred_at = effNow s' now) ∧
    ∃ c, SlotSome mem s' at_ c ∧
      c.state ≠ .Closed ∧
      (effNow s' now).val ≤ c.now.val ∧ SynSeated c := by
  obtain ⟨_, _, hRows, _, _⟩ := rel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at prep
  simp only [TcpEffect.Tcp.layer_prepare_eq] at prep
  obtain ⟨⟨o, s1⟩, hcl, prep⟩ := bind_ok_inv prep; simp only [uncurry_apply_pair] at prep
  obtain ⟨_, hcnt1, _, _⟩ := choose_len_facts mem laws.rows s s1 now o count hcnt
    rel.clock_inv.clock_lt_far hcl
  cases o with
  | none => cases (Prod.mk.inj (ok_inj prep)).1
  | some len =>
    cases hp : s1.prepared with
    | Nothing => simp only [hp] at prep; cases (Prod.mk.inj (ok_inj prep)).1
    | Reset =>
      simp only [hp] at prep
      obtain ⟨_, _, prep⟩ := bind_ok_inv prep
      obtain ⟨_, _, prep⟩ := bind_ok_inv prep
      obtain ⟨_, _, prep⟩ := bind_ok_inv prep
      obtain ⟨_, hs_eq⟩ := Prod.mk.inj (ok_inj prep)
      subst hs_eq
      rw [hp] at selected
      cases selected
    | Row ridx =>
      simp only [hp] at prep
      obtain ⟨o_row, _, prep⟩ := bind_ok_inv prep
      cases o_row with
      | none => cases (Prod.mk.inj (ok_inj prep)).1
      | some row0 =>
        simp only [lift, bind_ok] at prep
        obtain ⟨⟨b_out, _, _⟩, hbo, prep⟩ := bind_ok_inv prep; simp only [uncurry_apply_pair] at prep
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        obtain ⟨_, _, prep⟩ := bind_ok_inv prep
        obtain ⟨_, hs_eq⟩ := Prod.mk.inj (ok_inj prep)
        have hs'_eq : s' = s1 := by rw [← hs_eq, ← hp, hb_eq]
        rw [hs'_eq] at selected ⊢
        rw [hp] at selected
        obtain rfl := Prepared.Row.inj selected
        obtain ⟨hridx_lt, hclk1, hda1, c, hc, hlive, hnow, hseat⟩ :=
          choose_len_row_deferred_facts mem laws.rows s s1 now (some len) count ridx hcnt
            rel.clock_inv.clock_lt_far hcl hp
        have heff1 : effNow s1 now = effNow s now :=
          effNow_of_clock_eq_effNow s s1 now hclk1
        rw [heff1]
        exact ⟨hda1, c, ⟨count, hcnt1, hridx_lt, hc⟩, hlive, hnow, hseat⟩

end Main

#print axioms prepare_row_deferred_facts
end TcpLayerTopTimersRowDeferred
