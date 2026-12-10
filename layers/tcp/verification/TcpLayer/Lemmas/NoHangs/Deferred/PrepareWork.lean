import TcpLayer.Lemmas.NoHangs.Deferred.OfferWork
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareChosen

/-! # `prepare` keeps `WorkLe`

`prepare_work_le`: what `prepare` leaves is `WorkLe` the state it started
from. Its walks are offers of well-formed rows (`offer_work_le`); a cold
walk's second offer of a row whose abort reset went onto the owed ring
writes the row back unchanged; clearing the deferral marks lowers
`retryBurst` (`clear_deferred_burst_lt`). The proof follows
`choose_len_retryBurst_le`, with `WorkLe` for `retryBurst`'s order. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersProgress TcpLayerTopTimersBurstHost
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem choose_rows_cold_loop_work_le
    (laws : TcpStorageLaws mem) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      s.clock.val < seq.FAR.val →
      TcpLayerTopTimersQuiet.UnvisitedQuietWf mem (runsLaw laws) s count at_ seen →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      WorkLe mem s1 s ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok count := by
  let lwE := runsLaw laws
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o hfuel hcnt _ _ _ hloop
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    exact ⟨WorkLe.refl mem _, hcnt⟩
  | succ fuel ih =>
    intro s s1 now count at_ seen o hfuel hcnt hat hfar huv hloop
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at hloop
    have far_of_frame : ∀ {t t' : Tcp M Bf Rn Rw Ow},
        TcpLayerColdWalk.OfferFrame (TcpLayerStepClock.clockAt now) t t' →
        t.clock.val < seq.FAR.val → t'.clock.val < seq.FAR.val := fun f ht => by
      have := f.clock_le
      have := TcpLayerStepClock.clockAt_val now
      have := TcpLayerStepClock.callTime_lt_far now
      omega
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      have hat' : at_.val < count.val := hat hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop
      simp only [uncurry_apply_pair] at hloop
      have hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
          BurstRowWf lwE s.clock row := fun row hr =>
        (huv at_ row hat' (by unfold cycDist; simp; omega) hr).burst
      obtain ⟨_, _, hclk2, hcnt2, hoth2, _⟩ :=
        offer_burst_le mem laws s s2 at_ count now o0 hcnt hat' hwf_at hoff
      have hw2 := offer_work_le mem laws s s2 at_ count now o0 hcnt hat' hwf_at hoff
      have hfr2 := TcpLayerColdWalk.offer_frame mem s at_ _ _ _ hoff
      cases o0 with
      | none =>
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        obtain ⟨hnext_lt, huv2⟩ := TcpLayerTopTimersQuiet.unvisitedQuietWf_step mem lwE hlt hat' hseen1v
          hat1v hclk2 (hoth2 rfl) huv
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have hloop' : Tcp.choose_rows_cold_loop mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 =
            ok (o, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        obtain ⟨hw3, hcnt3⟩ := ih s2 s1 now count nextAt seen1 o (by omega) hcnt2 (fun _ => hnext_lt)
          (far_of_frame hfr2 hfar) huv2 hloop'
        exact ⟨hw3.trans mem hw2, hcnt3⟩
      | some len =>
        cases hp : s2.prepared with
        | Nothing =>
          simp only [hp] at hloop
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          exact ⟨hw2, hcnt2⟩
        | Reset =>
          simp only [hp] at hloop
          obtain ⟨o00, b00, hr00, hm00⟩ := laws.rows.1 s.rows at_
          cases o00 with
          | none =>
            exfalso
            simp only [TcpEffect.Tcp.offer_eq] at hoff
            rw [hm00, bind_ok] at hoff
            simp only [uncurry_apply_pair] at hoff
            cases (Prod.mk.inj (ok_inj hoff)).1
          | some r =>
            have hq : TcpLayerTopTimersQuiet.QuietRowWf lwE s.clock r :=
              huv at_ r hat' (by unfold cycDist; simp; omega) hr00
            have heffFar : (effNow s now).val < seq.FAR.val := by
              rw [effNow_val]; have := TcpLayerStepClock.callTime_lt_far now; omega
            obtain ⟨r', hr', how', hnd', _, _, hoth', _⟩ :=
              TcpLayerColdWalk.offer_moved_reset mem laws.rows lwE s s2 at_ now len r hr00 hq heffFar hoff hp
            have heff2 : effNow ({ s2 with prepared := Prepared.Nothing } : Tcp M Bf Rn Rw Ow) now =
                effNow s now :=
              TcpLayerColdWalk.effNow_of_frame hfr2.nothing
            obtain ⟨back3, hmut3, hoff3, hc3, hread3⟩ := TcpLayerColdWalk.offer_quiet mem laws.rows
              ({ s2 with prepared := Prepared.Nothing } : Tcp M Bf Rn Rw Ow) at_ now r' hr' how'
              (fun ha => by rw [heff2]; exact hnd' ha)
            rw [hoff3, bind_ok] at hloop
            simp only [uncurry_apply_pair] at hloop
            let s2' : Tcp M Bf Rn Rw Ow := { s2 with prepared := Prepared.Nothing }
            let s3 : Tcp M Bf Rn Rw Ow := { s2' with rows := back3 (some r') }
            have hcnt3 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s3.rows = ok count :=
              hc3.trans hcnt2
            have hread_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s3.rows at_ =
                ok (some r') := (hread3 at_).trans hr'
            have hsame : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s3.rows j =
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2'.rows j := fun j _ => hread3 j
            have hb3 : retryBurst mem s3 ≤ retryBurst mem s2' := by
              have previous := burst_le_of_row_update mem (s := s2') (s' := s3)
                rfl (le_refl _) (le_refl _) hcnt2 hcnt3 hat' hr' hread_at hsame (rowBurstLe_refl s2.clock r')
              have mss := mssBudget_update mem (s := s2') (s' := s3) hcnt2 hcnt3 hat' hr' hread_at hsame
              have work := sumRows_update mem s2'.rows s3.rows
                (fun row => TcpLayerFlight.flightRetryWork row.flight) count at_ r' r' hcnt2 hcnt3 hat' hr'
                hread_at hsame
              exact retryBurst_le mem previous (by omega) (by unfold repairBudget; omega)
            have hc3le : coldOwes mem s3 ≤ coldOwes mem s2' :=
              coldOwes_back_le mem laws.rows (s := s2') hcnt2 hat' hmut3 rfl (le_refl _)
            have hw3 : WorkLe mem s3 s2 := WorkLe.of_step mem (s := s2) hb3 rfl (Or.inl hc3le)
            obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
            have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
            obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
            have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
            obtain ⟨hnext_lt, huv3⟩ := TcpLayerTopTimersQuiet.unvisitedQuietWf_step mem lwE hlt hat' hseen1v
              hat1v (s1 := s3) hclk2 (fun j hj => (hread3 j).trans (hoth' j hj)) huv
            let nextAt : Usize := if at1 = count then 0#usize else at1
            have hloop' : Tcp.choose_rows_cold_loop mem s3 (TcpLayerStepClock.clockAt now) count nextAt seen1 =
                ok (o, s1) := by
              dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
            obtain ⟨hw4, hcnt4⟩ := ih s3 s1 now count nextAt seen1 o (by omega) hcnt3
              (fun _ => hnext_lt) (by have := far_of_frame hfr2 hfar; exact this) huv3 hloop'
            exact ⟨(hw4.trans mem hw3).trans mem hw2, hcnt4⟩
        | Row ridx =>
          simp only [hp] at hloop
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          exact ⟨hw2, hcnt2⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨WorkLe.refl mem _, hcnt⟩

theorem choose_len_loop0_work_le
    (laws : TcpStorageLaws mem) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count start at_ : Usize)
      (o : Option Usize),
      start.val < count.val → at_.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start at_ ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      (∀ j row, j.val < count.val →
        cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count start at_ →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
        BurstRowWf (runsLaw laws) s.clock row) →
      Tcp.choose_len_loop0 mem (TcpLayerStepClock.clockAt now) s count start at_ = ok (o, s1) →
      WorkLe mem s1 s ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok count := by
  let lwE := runsLaw laws
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count start at_ o hs ha hfuel _ _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hs ha
    omega
  | succ fuel ih =>
    intro s s1 now count start at_ o hs ha hfuel hcnt huv hloop
    rw [TcpEffect.Tcp.choose_len_loop0_eq] at hloop
    obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop
    simp only [uncurry_apply_pair] at hloop
    have hrem_pos := TcpEffect.Tcp.chooseLenRem_pos hs ha
    have hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
        BurstRowWf lwE s.clock row := fun row hr =>
      huv at_ row ha (by unfold cycDist; simp; omega) hr
    obtain ⟨_, _, hclk2, hcnt2, hoth2, _⟩ :=
      offer_burst_le mem laws s s2 at_ count now o0 hcnt ha hwf_at hoff
    have hw2 := offer_work_le mem laws s s2 at_ count now o0 hcnt ha hwf_at hoff
    cases o0 with
    | some len =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨hw2, hcnt2⟩
    | none =>
      obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
      have hat1v : at1.val = at_.val + 1 := by
        have := add_ok at_ 1#usize at1 hat1; simpa using this
      obtain ⟨nextAt, hnextAt, hloop⟩ := bind_ok_inv hloop
      obtain ⟨hnext_lt, -, -, hrem_step, -⟩ := TcpEffect.Tcp.chooseLenStep_next hs ha hat1v hnextAt
      by_cases hdone : nextAt = start
      · simp only [hdone, ↓reduceIte] at hloop
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
        exact ⟨hw2, hcnt2⟩
      · simp only [hdone, ↓reduceIte] at hloop
        have hrem_next := hrem_step hdone
        have huv2 : ∀ j row, j.val < count.val →
            cycDist count.val nextAt.val j.val < TcpEffect.Tcp.chooseLenRem count start nextAt →
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some row) →
            BurstRowWf lwE s2.clock row := by
          intro j row hj hdist hrow2
          have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
            split at hnextAt
            · rename_i heq
              have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
              rw [← ok_inj hnextAt]; simp [h1]
            · rename_i hne1
              have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
              rw [← ok_inj hnextAt]; simp [h1, hat1v]
          have hne : j ≠ at_ := by
            intro heq; subst heq
            have hcd : cycDist count.val nextAt.val j.val = count.val - 1 := by
              unfold cycDist; rw [hnv]; split <;> (split <;> omega)
            have := TcpEffect.Tcp.chooseLenRem_add_seen hs ha
            omega
          have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) := by
            rw [← hoth2 rfl j hne]; exact hrow2
          have hne_v : j.val ≠ at_.val := fun hv => hne (UScalar.eq_of_val_eq hv)
          have ⟨_, hds⟩ := cycDist_step count.val at_.val nextAt.val j.val ha hj hne_v hnv
          exact burstRowWf_mono (huv j row hj (by omega) hrow0) hclk2
        obtain ⟨hw3, hcnt3⟩ :=
          ih s2 s1 now count start nextAt o hs hnext_lt (by omega) hcnt2 huv2 hloop
        exact ⟨hw3.trans mem hw2, hcnt3⟩

end TcpLayerNoHangs
