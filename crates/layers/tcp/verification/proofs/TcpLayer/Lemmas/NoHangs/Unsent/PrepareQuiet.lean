import TcpLayer.Lemmas.NoHangs.Unsent.OfferQuiet
import TcpLayer.Lemmas.Timers.ColdWalk.ResetRound
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound

/-! # The row `prepare` chooses has no retransmission timeout due

`prepare_row_quiet`: when `prepare` (`crates/layers/tcp/src/lib.rs`,
`choose_len`) answers a row's segment, that row is marked deferred or its
retransmission timer lies past the host's clock. The walks over the rows
(`choose_len`'s two loops and the cold walk) offer rows they have not
visited before, each with its timers as the relation keeps them
(`UnvisitedQuietWf`, `QuietRowWf`), and the offer that prepares a row
leaves it so (`offer_some_quiet`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows TcpLayerTopTimersQuiet
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The row at `i` of `s` is marked deferred, or its retransmission timer lies past the clock. -/
def RowQuietAt (s : Tcp M Bf Rn Rw Ow) (i : Usize) : Prop :=
  ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some c) ∧
    ((c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      s.clock.val < c.incarnation.timers.retransmit.val)

/-- An offer that prepares a row prepares the row it was asked about. -/
theorem offer_row_at
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s s1 : Tcp M Bf Rn Rw Ow} {at_ ridx : Usize} {now : U64} {len : Usize}
    (h : Tcp.offer mem s at_ now = ok (some len, s1)) (hsel : s1.prepared = .Row ridx) :
    ridx = at_ := by
  rcases (offer_some_facts mem hRows s s1 at_ now len h).2.2 with hres | ⟨hrow, _⟩
  · rw [hres] at hsel; cases hsel
  · rw [hrow] at hsel; exact (Prepared.Row.inj hsel).symm

theorem choose_len_loop0_quiet
    (laws : TcpStorageLaws mem) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count start at_ : Usize)
      (o : Option Usize),
      start.val < count.val → at_.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start at_ ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      s.clock.val < seq.FAR.val →
      (∀ j row, j.val < count.val →
        cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count start at_ →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
        QuietRowWf (runsLaw laws) s.clock row) →
      TcpEffect.Tcp.chooseLenWalk₀ mem (TcpLayerStepClock.clockAt now) s count start at_ = ok (o, s1) →
      ∀ ridx len, o = some len → s1.prepared = .Row ridx → RowQuietAt mem s1 ridx := by
  let lwE := runsLaw laws
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count start at_ o hs ha hfuel _ _ _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hs ha
    omega
  | succ fuel ih =>
    intro s s1 now count start at_ o hs ha hfuel hcnt hfar huv hloop
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hs ha] at hloop
    obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
    have hrem_pos := TcpEffect.Tcp.chooseLenRem_pos hs ha
    cases o0 with
    | some len0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      intro ridx len _ hsel
      obtain rfl := offer_row_at mem laws.rows hoff hsel
      obtain ⟨o00, b00, hr00, hm00⟩ := laws.rows.1 s.rows ridx
      cases o00 with
      | none =>
        exfalso
        simp only [TcpEffect.Tcp.offer_eq] at hoff
        rw [hm00, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
        cases (Prod.mk.inj (ok_inj hoff)).1
      | some r =>
        exact offer_some_quiet mem laws.rows lwE s s2 ridx now len0 r hr00
          (huv ridx r ha (by unfold cycDist; simp; omega) hr00) hfar hoff hsel
    | none =>
      obtain ⟨hclk_ge, hclk_le, _, _, _, _, _, hoth2, _⟩ := offer_none_facts mem laws.rows s s2 at_ now hoff
      obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
      have hat1v : at1.val = at_.val + 1 := by
        have := add_ok at_ 1#usize at1 hat1; simpa using this
      obtain ⟨nextAt, hnextAt, hloop⟩ := bind_ok_inv hloop
      obtain ⟨hnext_lt, -, -, hrem_step, -⟩ := TcpEffect.Tcp.chooseLenStep_next hs ha hat1v hnextAt
      by_cases hdone : nextAt = start
      · simp only [hdone, ↓reduceIte] at hloop
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
        intro _ _ hc; cases hc
      · simp only [hdone, ↓reduceIte] at hloop
        have hrem_next := hrem_step hdone
        have huv2 : ∀ j row, j.val < count.val →
            cycDist count.val nextAt.val j.val < TcpEffect.Tcp.chooseLenRem count start nextAt →
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some row) →
            QuietRowWf lwE s2.clock row := by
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
            rw [← hoth2 j hne]; exact hrow2
          have hne_v : j.val ≠ at_.val := fun hv => hne (UScalar.eq_of_val_eq hv)
          have ⟨_, hds⟩ := cycDist_step count.val at_.val nextAt.val j.val ha hj hne_v hnv
          exact quietRowWf_mono (huv j row hj (by omega) hrow0) hclk_ge
        have hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok count := by
          have := (offer_none_facts mem laws.rows s s2 at_ now hoff).2.2.2.2.2.2.1
          rw [this]; exact hcnt
        have hfar2 : s2.clock.val < seq.FAR.val := by
          have := TcpLayerStepClock.callTime_lt_far now; omega
        exact ih s2 s1 now count start nextAt o hs hnext_lt (by omega) hcnt2 hfar2 huv2 hloop

theorem choose_rows_cold_loop_quiet
    (laws : TcpStorageLaws mem) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      s.clock.val < seq.FAR.val →
      UnvisitedQuietWf mem (runsLaw laws) s count at_ seen →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      ∀ ridx len, o = some (ridx, len) → RowQuietAt mem s1 ridx := by
  let lwE := runsLaw laws
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o hfuel _ _ _ _ hloop
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    intro _ _ hc; cases hc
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
      have hfr2 := TcpLayerColdWalk.offer_frame mem s at_ _ _ _ hoff
      cases o0 with
      | none =>
        obtain ⟨hclk2, _, _, _, _, _, hcnt2', hoth2, _⟩ := offer_none_facts mem laws.rows s s2 at_ now hoff
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        obtain ⟨hnext_lt, huv2⟩ := unvisitedQuietWf_step mem lwE hlt hat' hseen1v hat1v
          hclk2 hoth2 huv
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have hloop' : Tcp.choose_rows_cold_loop mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (o, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        exact ih s2 s1 now count nextAt seen1 o (by omega) (hcnt2'.trans hcnt) (fun _ => hnext_lt)
          (far_of_frame hfr2 hfar) huv2 hloop'
      | some len0 =>
        obtain ⟨o00, b00, hr00, hm00⟩ := laws.rows.1 s.rows at_
        cases o00 with
        | none =>
          exfalso
          simp only [TcpEffect.Tcp.offer_eq] at hoff
          rw [hm00, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
          cases (Prod.mk.inj (ok_inj hoff)).1
        | some r =>
          have hq : QuietRowWf lwE s.clock r :=
            huv at_ r hat' (by unfold cycDist; simp; omega) hr00
          cases hp : s2.prepared with
          | Nothing =>
            simp only [hp] at hloop; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
            intro _ _ hc; cases hc
          | Row ridx =>
            simp only [hp] at hloop
            obtain ⟨ho, hs⟩ := Prod.mk.inj (ok_inj hloop)
            intro ridx' len' hc
            rw [← hs]
            have hr : ridx = at_ := offer_row_at mem laws.rows hoff hp
            have e : ridx' = at_ := by
              rw [← ho] at hc; rw [← hr]; exact (Prod.mk.inj (Option.some.inj hc)).1.symm
            rw [e]
            exact offer_some_quiet mem laws.rows lwE s s2 at_ now len0 r hr00 hq hfar hoff (by rw [hp, hr])
          | Reset =>
            simp only [hp] at hloop
            have heffFar : (effNow s now).val < seq.FAR.val := by
              rw [effNow_val]; have := TcpLayerStepClock.callTime_lt_far now; omega
            obtain ⟨r', hr', how', hnd', _, _, hoth', hcnt2', _⟩ :=
              TcpLayerColdWalk.offer_moved_reset mem laws.rows lwE s s2 at_ now len0 r hr00 hq heffFar hoff hp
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
              hc3.trans (hcnt2'.trans hcnt)
            obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
            have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
            obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
            have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
            obtain ⟨hnext_lt, huv3⟩ := unvisitedQuietWf_step mem lwE hlt hat' hseen1v
              hat1v (s1 := s3) hfr2.clock_ge (fun j hj => (hread3 j).trans (hoth' j hj)) huv
            let nextAt : Usize := if at1 = count then 0#usize else at1
            have hloop' : Tcp.choose_rows_cold_loop mem s3 (TcpLayerStepClock.clockAt now) count nextAt seen1 =
                ok (o, s1) := by
              dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
            exact ih s3 s1 now count nextAt seen1 o (by omega) hcnt3
              (fun _ => hnext_lt) (by have := far_of_frame hfr2 hfar; exact this) huv3 hloop'
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      intro _ _ hc; cases hc

end TcpLayerNoHangs
