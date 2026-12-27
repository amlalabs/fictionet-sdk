import Pool
import CodecMeaning.Copy
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.ClearDeferredBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Congestion.IdleRestart
import TcpLayer.Effect.Congestion.CubicIdleRestart
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Output.Options
import TcpLayer.Lemmas.Timers.ColdWalk.ResetRound
import TcpLayer.Lemmas.Timers.Burst.Host.OfferBurstLe
import TcpLayer.Lemmas.Timers.Burst.Host.ClearDeferredMss

/-! # `choose_len` never raises `retryBurst`

`choose_rows_cold_loop_burst_le`, `choose_len_loop0_burst_le` and
`choose_len_retryBurst_le`: the cold-row walk and the two loops of `Tcp.choose_len`
keep the rows' planning flight well formed and never raise `retryBurst`; a returned
length comes with a reset or a prepared row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress

open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
section HostBurst

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem choose_rows_cold_loop_burst_le
    (laws : TcpStorageLaws mem) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      s.clock.val < seq.FAR.val →
      TcpLayerTopTimersQuiet.UnvisitedQuietWf mem (runsLaw laws) s count at_ seen →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      (RowsPlanningFlightWf laws s → RowsPlanningFlightWf laws s1) ∧
      retryBurst mem s1 ≤ retryBurst mem s ∧
      mssBudget mem s1 ≤ mssBudget mem s ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok count ∧
      (∀ ridx len, o = some (ridx, len) →
        ridx.val < count.val ∧
        ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len) := by
  let lwE := runsLaw laws
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o hfuel hcnt _ _ _ hloop
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    exact ⟨fun keep => keep, le_refl _, le_refl _, hcnt, fun _ _ hc => by cases hc⟩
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
      have hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
          BurstRowWf lwE s.clock row := fun row hr =>
        (huv at_ row hat' (by unfold cycDist; simp; omega) hr).burst
      obtain ⟨flight2, hb2, hm2, hclk2, hcnt2, hoth2, hsome2⟩ := offer_burst_le mem laws s s2 at_ count now o0 hcnt hat' hwf_at hoff
      have hfr2 := TcpLayerColdWalk.offer_frame mem s at_ _ _ _ hoff
      cases o0 with
      | none =>
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        obtain ⟨hnext_lt, huv2⟩ := TcpLayerTopTimersQuiet.unvisitedQuietWf_step mem lwE hlt hat' hseen1v hat1v
          hclk2 (hoth2 rfl) huv
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have hloop' : Tcp.choose_rows_cold_loop mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (o, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        obtain ⟨flight3, hb3, hm3, hcnt3, hp3⟩ := ih s2 s1 now count nextAt seen1 o (by omega) hcnt2 (fun _ => hnext_lt)
          (far_of_frame hfr2 hfar) huv2 hloop'
        exact ⟨flight3 ∘ flight2, le_trans hb3 hb2, le_trans hm3 hm2, hcnt3, hp3⟩
      | some len =>
        cases hp : s2.prepared with
        | Nothing =>
          simp only [hp] at hloop; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          exact ⟨flight2, hb2, hm2, hcnt2, fun _ _ hc => by cases hc⟩
        | Reset =>
          -- The row's abort reset went onto the ring; the walk offers the row once more,
          -- and that offer answers nothing (`ColdWalk.ResetRound`).
          simp only [hp] at hloop
          obtain ⟨o00, b00, hr00, hm00⟩ := laws.rows.1 s.rows at_
          cases o00 with
          | none =>
            exfalso
            simp only [TcpEffect.Tcp.offer_eq] at hoff
            rw [hm00, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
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
            rw [hoff3, bind_ok] at hloop; simp only [uncurry_apply_pair] at hloop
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
            have hm3 : mssBudget mem s3 ≤ mssBudget mem s2 := by
              have mss := mssBudget_update mem (s := s2') (s' := s3) hcnt2 hcnt3 hat' hr' hread_at hsame
              change mssBudget mem s3 ≤ mssBudget mem s2'
              omega
            have flight3 (keep : RowsPlanningFlightWf laws s2) : RowsPlanningFlightWf laws s3 :=
              TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep hmut3 rfl (keep at_ r')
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
            obtain ⟨flight4, hb4, hm4, hcnt4, hp4⟩ := ih s3 s1 now count nextAt seen1 o (by omega) hcnt3
              (fun _ => hnext_lt) (by have := far_of_frame hfr2 hfar; exact this) huv3 hloop'
            exact ⟨flight4 ∘ flight3 ∘ flight2,
              le_trans hb4 (le_trans (hb3 : retryBurst mem s3 ≤ retryBurst mem s2) hb2),
              le_trans hm4 (le_trans hm3 hm2), hcnt4, hp4⟩
        | Row ridx =>
          simp only [hp] at hloop; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          refine ⟨flight2, hb2, hm2, hcnt2, fun r l hpeq => ?_⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
          rcases hsome2 len rfl with hres | ⟨hrow_eq, c, hc, hready⟩
          · rw [hp] at hres; cases hres
          · rw [hp] at hrow_eq; obtain rfl := Prepared.Row.inj hrow_eq
            exact ⟨hat', c, hc, hready⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨fun keep => keep, le_refl _, le_refl _, hcnt, fun _ _ hc => by cases hc⟩

theorem choose_len_loop0_burst_le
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
      TcpEffect.Tcp.chooseLenWalk₀ mem (TcpLayerStepClock.clockAt now) s count start at_ = ok (o, s1) →
      (RowsPlanningFlightWf laws s → RowsPlanningFlightWf laws s1) ∧
      retryBurst mem s1 ≤ retryBurst mem s ∧
      mssBudget mem s1 ≤ mssBudget mem s ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok count ∧
      (∀ len, o = some len →
        s1.prepared = Prepared.Reset ∨
        ∃ ridx c, s1.prepared = Prepared.Row ridx ∧ ridx.val < count.val ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len) := by
  let lwE := runsLaw laws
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
    have hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
        BurstRowWf lwE s.clock row := fun row hr =>
      huv at_ row ha (by unfold cycDist; simp; omega) hr
    obtain ⟨flight2, hb2, hm2, hclk2, hcnt2, hoth2, hsome2⟩ := offer_burst_le mem laws s s2 at_ count now o0 hcnt ha hwf_at hoff
    cases o0 with
    | some len =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      refine ⟨flight2, hb2, hm2, hcnt2, fun l hlo => ?_⟩
      obtain rfl := Option.some.inj hlo
      rcases hsome2 len rfl with hres | ⟨hpr, c, hc, hready⟩
      · exact Or.inl hres
      · exact Or.inr ⟨at_, c, hpr, ha, hc, hready⟩
    | none =>
      obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
      have hat1v : at1.val = at_.val + 1 := by
        have := add_ok at_ 1#usize at1 hat1; simpa using this
      obtain ⟨nextAt, hnextAt, hloop⟩ := bind_ok_inv hloop
      obtain ⟨hnext_lt, -, -, hrem_step, -⟩ := TcpEffect.Tcp.chooseLenStep_next hs ha hat1v hnextAt
      by_cases hdone : nextAt = start
      · simp only [hdone, ↓reduceIte] at hloop
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
        exact ⟨flight2, hb2, hm2, hcnt2, fun _ hc => by cases hc⟩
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
        obtain ⟨flight3, hb3, hm3, hcnt3, hp3⟩ :=
          ih s2 s1 now count start nextAt o hs hnext_lt (by omega) hcnt2 huv2 hloop
        exact ⟨flight3 ∘ flight2, le_trans hb3 hb2, le_trans hm3 hm2, hcnt3, hp3⟩

private theorem choose_len_loop1_burst_le
    (laws : TcpStorageLaws mem)
    (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count start at_ : Usize)
    (o : Option Usize)
    (hs : start.val < count.val) (ha : at_.val < count.val)
    (hfuel : TcpEffect.Tcp.chooseLenRem count start at_ ≤ fuel)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (huv : ∀ j row, j.val < count.val →
      cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count start at_ →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      BurstRowWf (runsLaw laws) s.clock row)
    (hloop : TcpEffect.Tcp.chooseLenWalk₁ mem (TcpLayerStepClock.clockAt now) s count start at_ = ok (o, s1)) :
    (RowsPlanningFlightWf laws s → RowsPlanningFlightWf laws s1) ∧
    retryBurst mem s1 ≤ retryBurst mem s ∧
    mssBudget mem s1 ≤ mssBudget mem s ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok count ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      ∃ ridx c, s1.prepared = Prepared.Row ridx ∧ ridx.val < count.val ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
        PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len) := by
  rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 mem s now count start at_ hs ha] at hloop
  exact choose_len_loop0_burst_le mem laws fuel s s1 now count start at_ o hs ha hfuel hcnt huv hloop

theorem choose_len_retryBurst_le
    (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (n : Usize) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hdef_clk : s.deferred_mask ≠ 0#u8 → s.deferred_at.val ≤ s.clock.val)
    (hwf_all : ∀ i row, i.val < n.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      TcpLayerTopTimersQuiet.QuietRowWf (runsLaw laws) s.clock row)
    (hfar : s.clock.val < seq.FAR.val)
    (h : Tcp.choose_len mem s now = ok (o, s1)) :
    (RowsPlanningFlightWf laws s → RowsPlanningFlightWf laws s1) ∧
    retryBurst mem s1 ≤ retryBurst mem s ∧
    mssBudget mem s1 ≤ mssBudget mem s ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      ∃ ridx c, s1.prepared = Prepared.Row ridx ∧ ridx.val < n.val ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
        PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len) := by
  let hRows := laws.rows
  let lwE := runsLaw laws
  have huv_of_all : ∀ (sx : Tcp M Bf Rn Rw Ow) (at_ : Usize),
      (∀ i row, i.val < n.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sx.rows i = ok (some row) →
        TcpLayerTopTimersQuiet.QuietRowWf lwE sx.clock row) →
      TcpLayerTopTimersQuiet.UnvisitedQuietWf mem lwE sx n at_ 0#usize :=
    fun sx at_ hall j row hj _ hr => hall j row hj hr
  simp only [TcpEffect.Tcp.choose_len_eq] at h
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at h
  split at h
  · rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at h; simp only [uncurry_apply_pair] at h
    let eff := effNow s now
    let s_st := stepped s now
    have hclk_st : s_st.clock = eff := stepped_clock s now
    have hclk_ge : s.clock.val ≤ eff.val := by rw [effNow_val]; omega
    have hb_st : retryBurst mem s_st ≤ retryBurst mem s := by
      by_cases hgt : s.clock.val < Machines.callTime now
      · exact Nat.le_of_lt (retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hclk_st, effNow_val]; omega)))
      · have : s_st = s := by
          unfold s_st stepped
          have : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
            have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
            rwa [TcpLayerStepClock.clockAt_val] at hv)
          simp [this]
        rw [this]
    have steppedRows : s_st.rows = s.rows := by unfold s_st stepped; split <;> rfl
    have hcnt_st : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_st.rows = ok n := by
      rw [steppedRows]; exact hcnt
    have hm_st : mssBudget mem s_st ≤ mssBudget mem s := by
      unfold mssBudget; rw [steppedRows]
    have hwf_st : ∀ i row, i.val < n.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_st.rows i = ok (some row) →
        TcpLayerTopTimersQuiet.QuietRowWf lwE s_st.clock row := by
      intro i row hi hr
      rw [steppedRows] at hr
      exact TcpLayerTopTimersQuiet.quietRowWf_mono (hwf_all i row hi hr) (by rw [hclk_st]; exact hclk_ge)
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    have hst_far : s_st.clock.val < seq.FAR.val := by
      rw [hclk_st]; exact TcpLayerStepClock.effNow_lt_far s now hfar
    have hs2_props :
        (RowsPlanningFlightWf laws s_st → RowsPlanningFlightWf laws s2) ∧
        retryBurst mem s2 ≤ retryBurst mem s_st ∧
        mssBudget mem s2 ≤ mssBudget mem s_st ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok n ∧
        (∀ i row, i.val < n.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some row) →
          TcpLayerTopTimersQuiet.QuietRowWf lwE s2.clock row) ∧
        s2.clock.val < seq.FAR.val := by
      split at hs2
      · rename_i hdm
        simp only [TcpEffect.Tcp.maybe_clear_deferred_eq] at hs2
        split at hs2
        · rename_i hne_at
          have hdm_ne : s_st.deferred_mask ≠ 0#u8 := by simpa [bne_iff_ne] using hdm
          have hst_dm : s_st.deferred_mask = s.deferred_mask := by unfold s_st stepped; split <;> rfl
          have hst_da : s_st.deferred_at = s.deferred_at := by unfold s_st stepped; split <;> rfl
          have hne_v : s_st.deferred_at ≠ eff := by simpa [bne_iff_ne] using hne_at
          have hda_lt : s_st.deferred_at.val < s_st.clock.val := by
            have hle := hdef_clk (hst_dm ▸ hdm_ne)
            have hne_val : s_st.deferred_at.val ≠ s_st.clock.val := fun heq =>
              hne_v (UScalar.eq_of_val_eq (by rw [← hclk_st]; exact heq))
            rw [hst_da, hclk_st] at hne_val ⊢; omega
          have hb_cd := clear_deferred_burst_lt mem hRows s_st s2 n hcnt_st hdm_ne hda_lt hs2
          obtain ⟨t', ht', hc', hrows'⟩ := clear_deferred_spec mem hRows s_st (fun _ => ⟨n, hcnt_st⟩)
          rw [ht'] at hs2; obtain rfl := ok_inj hs2
          refine ⟨?_, Nat.le_of_lt (retryBurst_lt_of_burst mem hb_cd),
            (clear_deferred_mssBudget_eq mem hRows s_st t' n hcnt_st hc' hrows').le,
            hc'.trans hcnt_st, fun i row hi hr => ?_, ?_⟩
          · intro keep i row present
            obtain ⟨row0, prior, row_eq⟩ := (hrows' i row).1 present
            rw [row_eq]
            obtain ⟨_, _, shape⟩ := TcpLayerTopTimersDeferred.walkRow_eq _ row0
            rw [shape]
            exact (keep i row0 prior).kept rfl rfl rfl
          · have hclk_eq : (TcpLayerTopTimersDeferred.cleared s_st t').clock = s_st.clock := rfl
            rw [hclk_eq]
            obtain ⟨row0, hrow0, heq_r⟩ := (hrows' i row).1 ⟨n, hc'.trans hcnt_st, hi, hr⟩
            obtain ⟨_, _, _, hrow0'⟩ := hrow0
            rw [heq_r]
            exact TcpLayerTopTimersQuiet.walkRow_preserves_quiet_wf mem s_st.clock _ row0 (hwf_st i row0 hi hrow0')
          · exact hst_far
        · obtain rfl := ok_inj hs2; exact ⟨fun keep => keep, le_refl _, le_refl _, hcnt_st, hwf_st, hst_far⟩
      · obtain rfl := ok_inj hs2; exact ⟨fun keep => keep, le_refl _, le_refl _, hcnt_st, hwf_st, hst_far⟩
    obtain ⟨flightStep, hb2, hm2, hcnt2, hwf2, hfar2⟩ := hs2_props
    have flight2 (keep : RowsPlanningFlightWf laws s) :
        RowsPlanningFlightWf laws s2 :=
      flightStep (TcpLayerTopFrameRows.RowsPlanningFlightWf.of_rows_eq keep steppedRows)
    split at h
    · simp only [lift, bind_ok] at h
      split at h
      · obtain ⟨⟨o3, s3⟩, hc3, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        simp only [TcpEffect.Tcp.choose_rows_cold_eq] at hc3
        obtain ⟨count, hcount, hc3⟩ := bind_ok_inv hc3
        rw [hcnt2] at hcount; obtain rfl := ok_inj hcount
        obtain ⟨at_, hat_, hc3⟩ := bind_ok_inv hc3
        have hat_lt : 0 < n.val → at_.val < n.val := by
          intro hpos
          split at hat_
          · rename_i hlt; obtain rfl := ok_inj hat_; exact hlt
          · obtain rfl := ok_inj hat_; exact hpos
        have hc3' : Tcp.choose_rows_cold_loop mem s2 (TcpLayerStepClock.clockAt eff) n at_ 0#usize = ok (o3, s3) := by
          have hlt : eff.val < seq.FAR.val := TcpLayerStepClock.effNow_lt_far s now hfar
          have hmax : U64.max = 18446744073709551615 := U64.max_eq
          have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
          rw [TcpLayerStepClock.clockAt_of_lt _ (by omega)]; exact hc3
        obtain ⟨flight3, hb3, hm3, hcnt3, hp3⟩ := choose_rows_cold_loop_burst_le mem laws n.val s2 s3 eff n at_ 0#usize o3
          (by omega) hcnt2 (fun hlt => hat_lt (by omega)) hfar2 (huv_of_all s2 at_ hwf2) hc3'
        cases o3 with
        | none =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            exact ⟨fun keep => TcpLayerTopFrameRows.RowsPlanningFlightWf.of_rows_eq
              (flight3 (flight2 keep)) rfl, le_trans hb3 (le_trans hb2 hb_st),
              le_trans hm3 (le_trans hm2 hm_st), hcnt3, fun _ hc => by cases hc⟩
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            exact ⟨fun keep => TcpLayerTopFrameRows.RowsPlanningFlightWf.of_rows_eq
              (flight3 (flight2 keep)) rfl, le_trans hb3 (le_trans hb2 hb_st),
              le_trans hm3 (le_trans hm2 hm_st), hcnt3, fun _ _ => Or.inl rfl⟩
        | some p =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨hr_lt, c, hc, hready⟩ := hp3 p.1 p.2 rfl
          exact ⟨fun keep => TcpLayerTopFrameRows.RowsPlanningFlightWf.of_rows_eq
              (flight3 (flight2 keep)) rfl, le_trans hb3 (le_trans hb2 hb_st),
              le_trans hm3 (le_trans hm2 hm_st), hcnt3,
            fun len hlo => by obtain rfl := Option.some.inj hlo; exact Or.inr ⟨p.1, c, rfl, hr_lt, hc, hready⟩⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact ⟨fun keep => TcpLayerTopFrameRows.RowsPlanningFlightWf.of_rows_eq (flight2 keep) rfl,
          le_trans hb2 hb_st, le_trans hm2 hm_st, hcnt2, fun _ _ => Or.inl rfl⟩
    · obtain ⟨count, hcount, h⟩ := bind_ok_inv h
      rw [hcnt2] at hcount; obtain rfl := ok_inj hcount
      split at h
      · rename_i hpos
        obtain ⟨at_, hat_, h⟩ := bind_ok_inv h
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat_
        obtain ⟨flight3, hb3, hm3, hcnt3, hp3⟩ := choose_len_loop0_burst_le mem laws n.val s2 s1 now n at_ at_ o
          hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcnt2
          (fun j row hj _ hr => (hwf2 j row hj hr).burst) h
        exact ⟨fun keep => TcpLayerTopFrameRows.RowsPlanningFlightWf.of_rows_eq
              (flight3 (flight2 keep)) rfl, le_trans hb3 (le_trans hb2 hb_st),
              le_trans hm3 (le_trans hm2 hm_st), hcnt3, hp3⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact ⟨fun keep => TcpLayerTopFrameRows.RowsPlanningFlightWf.of_rows_eq (flight2 keep) rfl,
            le_trans hb2 hb_st, le_trans hm2 hm_st, hcnt2, fun _ hc => by cases hc⟩
  · obtain ⟨count, hcount, h⟩ := bind_ok_inv h
    rw [hcnt] at hcount; obtain rfl := ok_inj hcount
    split at h
    · rename_i hpos
      obtain ⟨at_, hat_, h⟩ := bind_ok_inv h
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat_
      exact choose_len_loop1_burst_le mem laws n.val s s1 now n at_ at_ o
        hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcnt
        (fun j row hj _ hr => (hwf_all j row hj hr).burst) h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨fun keep => keep, le_refl _, le_refl _, hcnt, fun _ hc => by cases hc⟩

end HostBurst

end TcpLayerTopTimersBurstHost
