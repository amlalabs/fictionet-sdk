import TcpLayer.Lemmas.NoHangs.Prepare.Host.Offer
import TcpLayer.Lemmas.Timers.ColdWalk.ResetRound
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop

/-! # The walks of `choose_len` do not raise `nhSilent`

`choose_len_loop0_silent_le`: the walk over the rows from `turn` offers each
row once, until one answers; `choose_rows_cold_loop_silent_le`: the cold walk
(the head reply deferred) offers each row once, and a row whose abort reset
went onto the owed ring is offered once more, which answers nothing
(`ColdWalk.ResetRound`). Each offer reads a row the walk has not visited, so
`RowPre` of the rows at the walk's start carries to it (`UnvisitedPre`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopTimersProgress (cycDist cycDist_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The rows the cold walk has still to visit are `RowPre`. -/
def UnvisitedPre (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (count at_ seen : Usize) : Prop :=
  ∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
    RowPre (runsLaw laws) s.clock row

theorem unvisitedPre_step (laws : TcpStorageLaws mem)
    {s s1 : Tcp M Bf Rn Rw Ow} {count at_ at1 seen seen1 : Usize}
    (hlt : seen.val < count.val) (hat : at_.val < count.val)
    (hseen1 : seen1.val = seen.val + 1) (hat1 : at1.val = at_.val + 1)
    (hclk : s.clock.val ≤ s1.clock.val)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (huv : UnvisitedPre laws s count at_ seen) :
    let nextAt : Usize := if at1 = count then 0#usize else at1
    nextAt.val < count.val ∧ UnvisitedPre laws s1 count nextAt seen1 := by
  intro nextAt
  have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
    dsimp [nextAt]; split
    · rename_i heq; have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
      simp [h1]
    · rename_i hne1; have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
      simp [h1, hat1]
  refine ⟨by rw [hnv]; split <;> omega, fun j row hj hdist hrow1 => ?_⟩
  have hne : j ≠ at_ := by
    intro heq; subst heq
    have hcd : cycDist count.val nextAt.val j.val = count.val - 1 := by
      unfold cycDist; rw [hnv]; split <;> (split <;> omega)
    omega
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) := by
    rw [← hother j hne]; exact hrow1
  have hne_v : j.val ≠ at_.val := fun hv => hne (UScalar.eq_of_val_eq hv)
  have ⟨_, hds⟩ := cycDist_step count.val at_.val nextAt.val j.val hat hj hne_v hnv
  exact (huv j row hj (by omega) hrow0).mono hclk

/-- **The cold walk does not raise `nhSilent`.** -/
theorem choose_rows_cold_loop_silent_le (laws : TcpStorageLaws mem) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      s.clock.val < seq.FAR.val →
      UnvisitedPre laws s count at_ seen →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      nhSilent mem now s1 ≤ nhSilent mem now s ∧
        TcpLayerColdWalk.OfferFrame (TcpLayerStepClock.clockAt now) s s1 := by
  let lwE := runsLaw laws
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o hfuel hcnt _ _ _ hloop
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    exact ⟨le_refl _, TcpLayerColdWalk.OfferFrame.refl _ _⟩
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
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      have hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ =
          ok (some row) → RowPre lwE s.clock row := fun row hr =>
        huv at_ row hat' (by unfold cycDist; simp; omega) hr
      obtain ⟨hb2, hcnt2, hoth2⟩ := offer_silent_le laws s s2 at_ count now o0 hcnt hat' hwf_at hoff
      have hfr2 := TcpLayerColdWalk.offer_frame mem s at_ _ _ _ hoff
      cases o0 with
      | none =>
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        obtain ⟨hnext_lt, huv2⟩ := unvisitedPre_step laws hlt hat' hseen1v hat1v
          hfr2.clock_ge (hoth2 rfl) huv
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have hloop' : Tcp.choose_rows_cold_loop mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 =
            ok (o, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        obtain ⟨b3, f3⟩ := ih s2 s1 now count nextAt seen1 o (by omega) hcnt2 (fun _ => hnext_lt)
          (far_of_frame hfr2 hfar) huv2 hloop'
        exact ⟨b3.trans hb2, hfr2.trans f3⟩
      | some len =>
        cases hp : s2.prepared with
        | Nothing =>
          simp only [hp] at hloop; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          exact ⟨hb2, hfr2⟩
        | Row ridx =>
          simp only [hp] at hloop; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          exact ⟨hb2, hfr2⟩
        | Reset =>
          simp only [hp] at hloop
          obtain ⟨o00, b00, hr00, hm00⟩ := laws.rows.1 s.rows at_
          cases o00 with
          | none =>
            exfalso
            simp only [TcpEffect.Tcp.offer_eq] at hoff
            rw [hm00, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
            cases (Prod.mk.inj (ok_inj hoff)).1
          | some r =>
            have hq : TcpLayerTopTimersQuiet.QuietRowWf lwE s.clock r := (hwf_at r hr00).1
            have heffFar : (TcpLayerStepClock.effNow s now).val < seq.FAR.val := by
              rw [TcpLayerStepClock.effNow_val]; have := TcpLayerStepClock.callTime_lt_far now; omega
            obtain ⟨r', hr', how', hnd', _, _, hoth', _⟩ :=
              TcpLayerColdWalk.offer_moved_reset mem laws.rows lwE s s2 at_ now len r hr00 hq heffFar
                hoff hp
            have heff2 : TcpLayerStepClock.effNow ({ s2 with prepared := Prepared.Nothing } :
                Tcp M Bf Rn Rw Ow) now = TcpLayerStepClock.effNow s now :=
              TcpLayerColdWalk.effNow_of_frame hfr2.nothing
            obtain ⟨back3, _, hoff3, hc3, hread3⟩ := TcpLayerColdWalk.offer_quiet mem laws.rows
              ({ s2 with prepared := Prepared.Nothing } : Tcp M Bf Rn Rw Ow) at_ now r' hr' how'
              (fun ha => by rw [heff2]; exact hnd' ha)
            rw [hoff3, bind_ok] at hloop; simp only [uncurry_apply_pair] at hloop
            let s2' : Tcp M Bf Rn Rw Ow := { s2 with prepared := Prepared.Nothing }
            let s3 : Tcp M Bf Rn Rw Ow := { s2' with rows := back3 (some r') }
            have hcnt3 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s3.rows =
                ok count := hc3.trans hcnt2
            have hb3 : nhSilent mem now s3 = nhSilent mem now s2 :=
              nhSilent_eq_of_rows hc3 hread3 rfl rfl rfl rfl
            obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
            have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
            obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
            have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
            obtain ⟨hnext_lt, huv3⟩ := unvisitedPre_step laws hlt hat' hseen1v
              hat1v (s1 := s3) hfr2.clock_ge (fun j hj => (hread3 j).trans (hoth' j hj)) huv
            let nextAt : Usize := if at1 = count then 0#usize else at1
            have hloop' : Tcp.choose_rows_cold_loop mem s3 (TcpLayerStepClock.clockAt now) count nextAt
                seen1 = ok (o, s1) := by
              dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
            have hfr3 : TcpLayerColdWalk.OfferFrame (TcpLayerStepClock.clockAt now) s s3 :=
              TcpLayerColdWalk.OfferFrame.of_same hfr2.nothing rfl rfl rfl rfl rfl
            obtain ⟨hb4, f4⟩ := ih s3 s1 now count nextAt seen1 o (by omega) hcnt3
              (fun _ => hnext_lt) (far_of_frame hfr3 hfar) huv3 hloop'
            rw [hb3] at hb4
            exact ⟨hb4.trans hb2, hfr3.trans f4⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨le_refl _, TcpLayerColdWalk.OfferFrame.refl _ _⟩

/-- **The main walk does not raise `nhSilent`.** -/
theorem choose_len_loop0_silent_le (laws : TcpStorageLaws mem) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count start at_ : Usize)
      (o : Option Usize),
      start.val < count.val → at_.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start at_ ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      (∀ j row, j.val < count.val →
        cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count start at_ →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
        RowPre (runsLaw laws) s.clock row) →
      TcpEffect.Tcp.chooseLenWalk₀ mem (TcpLayerStepClock.clockAt now) s count start at_ = ok (o, s1) →
      nhSilent mem now s1 ≤ nhSilent mem now s := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count start at_ o hs ha hfuel _ _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hs ha
    omega
  | succ fuel ih =>
    intro s s1 now count start at_ o hs ha hfuel hcnt huv hloop
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hs ha] at hloop
    obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
    have hrem_pos := TcpEffect.Tcp.chooseLenRem_pos hs ha
    have hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ =
        ok (some row) → RowPre (runsLaw laws) s.clock row := fun row hr =>
      huv at_ row ha (by unfold cycDist; simp; omega) hr
    obtain ⟨hb2, hcnt2, hoth2⟩ := offer_silent_le laws s s2 at_ count now o0 hcnt ha hwf_at hoff
    have hfr2 := TcpLayerColdWalk.offer_frame mem s at_ _ _ _ hoff
    cases o0 with
    | some len =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact hb2
    | none =>
      obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
      have hat1v : at1.val = at_.val + 1 := by
        have := add_ok at_ 1#usize at1 hat1; simpa using this
      obtain ⟨nextAt, hnextAt, hloop⟩ := bind_ok_inv hloop
      obtain ⟨hnext_lt, -, -, hrem_step, -⟩ := TcpEffect.Tcp.chooseLenStep_next hs ha hat1v hnextAt
      by_cases hdone : nextAt = start
      · simp only [hdone, ↓reduceIte] at hloop
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
        exact hb2
      · simp only [hdone, ↓reduceIte] at hloop
        have hrem_next := hrem_step hdone
        have huv2 : ∀ j row, j.val < count.val →
            cycDist count.val nextAt.val j.val < TcpEffect.Tcp.chooseLenRem count start nextAt →
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some row) →
            RowPre (runsLaw laws) s2.clock row := by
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
          have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j =
              ok (some row) := by
            rw [← hoth2 rfl j hne]; exact hrow2
          have hne_v : j.val ≠ at_.val := fun hv => hne (UScalar.eq_of_val_eq hv)
          have ⟨_, hds⟩ := cycDist_step count.val at_.val nextAt.val j.val ha hj hne_v hnv
          exact (huv j row hj (by omega) hrow0).mono hfr2.clock_ge
        exact (ih s2 s1 now count start nextAt o hs hnext_lt (by omega) hcnt2 huv2 hloop).trans hb2

end TcpLayerNoHangs
