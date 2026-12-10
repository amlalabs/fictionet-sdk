import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.NoHangs.Deferred.ColdOwesOffer
import TcpLayer.Lemmas.NoHangs.Deferred.WorkLe

/-! # One offer keeps `WorkLe`

`offer_work_le`: an offer of a well-formed row does not raise
`retryBurst` (`offer_burst_le`), keeps the deferral mask, and raises
`coldOwes` only when `retryBurst` falls. Its plan step does not raise
`coldOwes` (`offerTail_coldOwes_le`); its tick leaves a row it ticks
unmarked, or marks it and so stops all its timers, which lowers the row's
`tickingCount`, a level of `retryBurst` (`rowBurstLt_of_marked`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstHost
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerNoHangs

/-- A row step that does not raise the row's burst and marks a live unmarked
row deferred lowers it: the mark zeroes `tickingCount`, at least 1 for a
row that is not CLOSED. -/
theorem rowBurstLt_of_marked {B E : Type} {clk : U64} {r r' : conn.Conn B E}
    (hle : rowBurstLe clk r r') (unmarked : coldBit r = 0) (live : r.incarnation.state ≠ .Closed)
    (marked : coldBit r' ≠ 0) : rowBurstLt clk r r' := by
  have m' : (r'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := marked
  have u' : ¬ ((r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) := fun hc => hc unmarked
  have h0 : tickingCount clk r' = 0 := by
    unfold tickingCount
    rw [ite_eq_left m']
  have h1 : 1 ≤ tickingCount clk r := by
    unfold tickingCount
    rw [ite_eq_right u']
    cases hs : r.incarnation.state
    all_goals first
      | exact absurd hs live
      | (simp only []; exact Nat.le_add_left _ _)
  rcases hle with h4 | ⟨h4e, h3 | ⟨h3e, _⟩⟩
  · exact Or.inl h4
  · exact Or.inr ⟨h4e, Or.inl h3⟩
  · omega

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- **An offer raises `coldOwes` only when `retryBurst` falls.** -/
theorem offer_coldOwes (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
      BurstRowWf (runsLaw laws) s.clock row)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (o, s1)) :
    coldOwes mem s1 ≤ coldOwes mem s ∨ retryBurst mem s1 < retryBurst mem s := by
  let hRows := laws.rows
  let lwE := runsLaw laws
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h
  simp only [uncurry_apply_pair] at h
  cases o0 with
  | none =>
    have hbn := hRows.2.2.2 s.rows at_ back0 hmut0
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    left
    change sumRows mem (back0 none) coldOwesBit ≤ sumRows mem s.rows coldOwesBit
    rw [hbn]
  | some row =>
    have hwf := hwf_at row hrow0
    by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwfar, ↓reduceIte] at h
      obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have heff_ge : s.clock.val ≤ eff.val := by
        split at heff
        · obtain rfl := ok_inj heff; exact le_refl _
        · rename_i hge; obtain rfl := ok_inj heff
          have : ¬ (TcpLayerStepClock.clockAt now).val < s.clock.val := hge
          omega
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨hc0, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        let s0 : Tcp M Bf Rn Rw Ow := { s with rows := back0 (some row) }
        have hcnt0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows = ok n :=
          hc0.trans hcnt
        have hrow_s0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ =
            ok (some row) := by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _
          rw [hread0 at_]; simp
        have hoth0 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j hj => by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _
          rw [hread0 j]; simp [hj]
        have hc_s0 : coldOwes mem s0 ≤ coldOwes mem s :=
          coldOwes_back_le mem hRows hcnt hat hmut0 rfl (le_refl _)
        have hb_s0 : retryBurst mem s0 ≤ retryBurst mem s := by
          have previous := burst_le_of_row_update mem (s := s) (s' := s0) rfl (le_refl _) (le_refl _)
            hcnt hcnt0 hat hrow0 hrow_s0 hoth0 (rowBurstLe_refl s.clock row)
          have mss := mssBudget_update mem (s := s) (s' := s0) hcnt hcnt0 hat hrow0 hrow_s0 hoth0
          have work := sumRows_update mem s.rows s0.rows
            (fun row => TcpLayerFlight.flightRetryWork row.flight) n at_ row row hcnt hcnt0 hat hrow0
            hrow_s0 hoth0
          exact retryBurst_le mem previous (by omega) (by unfold repairBudget; omega)
        -- The tick.
        obtain ⟨o1, back1, hrow1, hmut1⟩ := hRows.1 s0.rows at_
        rw [hrow_s0] at hrow1
        obtain rfl := ok_inj hrow1
        have h0 := h
        simp only [TcpEffect.Tcp.offer_after_tick_eq] at h0
        rw [hmut1, bind_ok] at h0
        simp only [uncurry_apply_pair] at h0
        obtain ⟨⟨⟨reported, advised⟩, row1⟩, htk, -⟩ := bind_ok_inv h0
        rw [TcpLayerTopTimersProgress.offer_after_tick_tail mem s0 at_ _ eff _ row1 back1 reported
          advised hmut1 htk] at h
        set self1 := TcpLayerTopTimersProgress.afterTick s0 back1 row1 reported advised eff
        obtain ⟨hclk1, hown1, hdm1, hda1, -, hc1, hoth1, hr1⟩ :=
          TcpLayerTopTimersProgress.afterTick_facts mem hRows s0 at_ eff row row1 back1 reported
            advised hmut1
        obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1 self1.rows at_
        rw [hmut2, bind_ok] at h
        simp only [uncurry_apply_pair] at h
        rw [hr1] at hrow2
        obtain rfl := ok_inj hrow2
        have hcnt1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self1.rows = ok n :=
          hc1.trans hcnt0
        have htail : coldOwes mem s1 ≤ coldOwes mem self1 :=
          offerTail_coldOwes_le mem hRows hcnt1 hat hmut2 h
        by_cases hnd : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
        · by_cases hmarked : coldBit row1 = 0
          · -- The tick left the row unmarked: it owes no deferred segment.
            left
            have hbit : coldOwesBit row1 ≤ coldOwesBit row := by
              have hz : ¬ ((row1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
                  row1.owes = true) := fun hc => hc.1 hmarked
              unfold coldOwesBit
              rw [ite_eq_right hz]
              exact Nat.zero_le _
            exact htail.trans ((coldOwes_update_le mem hcnt0 hcnt1 hat hrow_s0 hr1 hoth1 hbit).trans hc_s0)
          · -- The tick marked the row: its burst fell.
            right
            have hto := (tick_if_not_deferred_ticked _ _ _ _ eff row row1 _ hnd htk).1
            have hft : HasFourTuple row.state := by
              rcases TcpLayerTier1.offerWakeActive_iff.mp hwfar with finite | ⟨state, _⟩
              · by_contra absent
                have far : row.timers.wake = seq.FAR := by
                  cases hs : row.state <;> simp [HasFourTuple, hs] at absent
                  · exact hwf.closed_wake hs
                  · exact hwf.listen_wake hs
                exact (lt_irrefl seq.FAR) (far ▸ finite)
              · rcases state with timeWait | finWait2
                · rw [show row.state = .TimeWait from timeWait]; trivial
                · rw [show row.state = .FinWait2 from finWait2]; trivial
            have hlive : row.incarnation.state ≠ .Closed := by
              intro hc
              have : HasFourTuple row.incarnation.state := hft
              rw [hc] at this
              exact this
            obtain ⟨tickWf, _, _, _⟩ :=
              tick_preserves_ft_wf _ _ _ _ lwE s0.clock eff row row1 hwf hft heff_ge hto
            have hwf2 : BurstRowWf lwE self1.clock row1 := by rw [hclk1]; exact tickWf
            obtain ⟨_, hbTail, _⟩ :=
              offerTail_burst_le mem laws self1 s1 at_ n now o row1 back2 hcnt1 hat hmut2 hwf2 h
            have hbTick : retryBurst mem self1 < retryBurst mem s0 := by
              by_cases hgt : s0.clock.val < eff.val
              · exact retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hclk1]; exact hgt))
              · have hce : eff = s0.clock := UScalar.eq_of_val_eq (by omega)
                have hrb : rowBurstLe s0.clock row row1 := by
                  obtain ⟨_, _, _, _, _, _, _, hcfg, hbnd, _, hmin, hka_le, hidle, _, _⟩ := hwf.ft hft
                  rw [hce] at htk
                  exact tick_if_not_deferred_burst_le _ _ _ _ s0.clock row row1 _ hka_le hidle hcfg
                    hbnd hmin (hwf.rto_cap hft) htk
                have hlt := rowBurstLt_of_marked hrb (by unfold coldBit; exact hnd) hlive hmarked
                exact retryBurst_lt_of_burst mem (burst_lt_of_row_update mem (by rw [hclk1, hce])
                  (by unfold L5; rw [hdm1, hda1, hclk1, hce]) (by rw [hown1]) hcnt0 hcnt1 hat hrow_s0 hr1
                  hoth1 hlt)
            exact lt_of_le_of_lt hbTail (lt_of_lt_of_le hbTick hb_s0)
        · -- A marked row is not ticked.
          obtain ⟨_, rfl⟩ := tick_if_not_deferred_deferred _ _ _ _ eff row row1 _ hnd htk
          left
          exact htail.trans ((coldOwes_update_le mem hcnt0 hcnt1 hat hrow_s0 hr1 hoth1 (le_refl _)).trans
            hc_s0)
      · simp only [hle, ↓reduceIte] at h
        exact Or.inl (offerTail_coldOwes_le mem hRows hcnt hat hmut0 h)
    · simp only [hwfar, ↓reduceIte] at h
      exact Or.inl (offerTail_coldOwes_le mem hRows hcnt hat hmut0 h)

/-- **An offer of a well-formed row keeps `WorkLe`.** -/
theorem offer_work_le (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
      BurstRowWf (runsLaw laws) s.clock row)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (o, s1)) :
    WorkLe mem s1 s := by
  obtain ⟨_, hb, _⟩ := offer_burst_le mem laws s s1 at_ n now o hcnt hat hwf_at h
  exact WorkLe.of_step mem hb (TcpLayerColdWalk.offer_frame mem s at_ _ o s1 h).mask
    (offer_coldOwes mem laws s s1 at_ n now o hcnt hat hwf_at h)

end TcpLayerNoHangs
