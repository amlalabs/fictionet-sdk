import TcpLayer.Lemmas.NoHangs.Prepare.Host.OfferReset
import TcpLayer.Lemmas.NoHangs.Prepare.Plan.PlanRow
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts

/-! # The planning tail of an offer does not raise `nhSilent`

`offerTail_silent_le`: the step `Tcp.offer` and `Tcp.offer_after_tick` take
on a row at `now`: a row that owes nothing is written back; a row that owes
an abort reset has it moved to the owed ring (`offer_reset_silent_le`); a row
that owes a segment is planned once or, after an idle restart, twice
(`plan_row_silent_le`) with the clock moved to `now`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst
open TcpLayerScoreboard (ok_inj bind_ok_inv)
open TcpLayerTopInv (HasFourTuple)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A clock moved forward to at most `now` keeps `effAt now`. -/
theorem effAt_of_clock {now : U64} {s s' : Tcp M Bf Rn Rw Ow}
    (h1 : s.clock.val ≤ s'.clock.val)
    (h2 : s'.clock.val ≤ max (TcpLayerStepClock.clockAt now).val s.clock.val) :
    effAt now s' = effAt now s := by
  rw [effAt_eq, effAt_eq, TcpLayerStepClock.effNow_val, TcpLayerStepClock.effNow_val]
  rw [TcpLayerStepClock.clockAt_val] at h2
  omega

/-- The clock an offer plans at: `now` when past the host clock. -/
theorem plan_clock_bounds {now : U64} {s : Tcp M Bf Rn Rw Ow} {i eff : U64}
    (h : (if TcpLayerStepClock.clockAt now > s.clock then ok (TcpLayerStepClock.clockAt now,
        TcpLayerStepClock.clockAt now) else ok (s.clock, s.clock) : Result (U64 × U64)) = ok (i, eff)) :
    s.clock.val ≤ i.val ∧ i.val ≤ max (TcpLayerStepClock.clockAt now).val s.clock.val := by
  split at h
  · rename_i hgt
    obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h)
    have : s.clock.val < (TcpLayerStepClock.clockAt now).val := hgt
    omega
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h)
    omega

/-- The clock an offer plans at is the time the measure reads. -/
theorem plan_clock_eq {now : U64} {s : Tcp M Bf Rn Rw Ow} {i eff : U64}
    (h : (if TcpLayerStepClock.clockAt now > s.clock then ok (TcpLayerStepClock.clockAt now,
        TcpLayerStepClock.clockAt now) else ok (s.clock, s.clock) : Result (U64 × U64)) = ok (i, eff)) :
    effAt now s = eff.val := by
  rw [effAt_eq, TcpLayerStepClock.effNow_val, ← TcpLayerStepClock.clockAt_val]
  split at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
  · next later => exact max_eq_left (Nat.le_of_lt later)
  · next past => exact max_eq_right (Nat.not_lt.mp past)

/-- **The planning tail of an offer does not raise `nhSilent`.** -/
theorem offerTail_silent_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (row : conn.Conn Bf Rn) (back0 : Option (conn.Conn Bf Rn) → Rw)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hmut0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back0))
    (hready : SeatReady row) (floor : HasFourTuple row.incarnation.state → 1000 ≤ row.incarnation.rtt.rto.val)
    (h : TcpLayerTopTimersProgress.offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back0 =
      ok (o, s1)) :
    nhSilent mem now s1 ≤ nhSilent mem now s ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
      (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨o', back', hr', hm'⟩ := hRows.1 s.rows at_
    rw [hmut0] at hm'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hm')
    exact hr'
  /- Writing `row'` back at the slot. -/
  have writeBack : ∀ (row' : conn.Conn Bf Rn),
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back0 (some row')) = ok n ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row')) at_ =
        ok (some row') ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row')) j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro row'
    obtain ⟨hc, hread⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row'
    exact ⟨hc.trans hcnt, by rw [hread at_]; simp, fun j hj => by rw [hread j]; simp [hj]⟩
  have sameRow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro j
    by_cases hj : j = at_
    · subst hj; rw [(writeBack row).2.1, hrow0]
    · exact (writeBack row).2.2 j hj
  unfold TcpLayerTopTimersProgress.offerTail at h
  split at h
  · obtain ⟨⟨r_rst, b1_rst⟩, hrst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hrst_eq : r_rst = row.reset := by
      cases hr : row.reset <;> rw [hr] at hrst <;> exact (Prod.mk.inj (ok_inj hrst)).1.symm
    have hr1_eq : { row with reset := r_rst } = row := by rw [hrst_eq]
    cases b1_rst with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hr1_eq] at h
      have mid : nhSilent mem now { s with rows := back0 (some row) } = nhSilent mem now s :=
        nhSilent_eq_of_rows ((writeBack row).1.trans hcnt.symm) sameRow rfl rfl rfl rfl
      obtain ⟨le, cnt, oth⟩ := offer_reset_silent_le hRows _ s1 at_ now o n (writeBack row).1 hat h
      exact ⟨le.trans (le_of_eq mid), cnt, fun ho j hj => (oth ho j hj).trans (sameRow j)⟩
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i_clk, eff2⟩, hieff, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have clk := plan_clock_bounds hieff
      obtain ⟨⟨res, row3, b5⟩, hplan, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      rw [hr1_eq] at hplan
      obtain ⟨le1, seat3, state3, rtt3⟩ :=
        plan_row_silent_le _ _ _ _ eff2 s.key row row3 s.built b5 res hready floor hplan
      obtain ⟨⟨finalBuilt, row4, finalCode⟩, selected, h⟩ := bind_ok_inv h
      change (if res = PLAN_AGAIN then do
        let (code, next, built) ←
          plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row3 s.key s.micros b5 eff2
        ok (built, next, code)
      else ok (b5, row3, res)) = ok (finalBuilt, row4, finalCode) at selected
      simp only [uncurry_apply_pair] at h
      have le4 : ∀ m, rowSilent eff2.val m row4 ≤ rowSilent eff2.val m row := by
        by_cases retry : res = PLAN_AGAIN
        · rw [ite_eq_left retry] at selected
          obtain ⟨⟨code, row5, retryBuilt⟩, retried, selected⟩ := bind_ok_inv selected
          simp only [uncurry_apply_pair] at selected
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj selected)
          obtain ⟨le2, _⟩ := plan_row_silent_le _ _ _ _ eff2 s.key row3 row4 b5 retryBuilt finalCode
            seat3 (by rw [state3, rtt3]; exact floor) retried
          exact fun m => (le2 m).trans (le1 m)
        · rw [ite_eq_right retry] at selected
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj selected)
          exact le1
      obtain ⟨wc, wr, wo⟩ := writeBack row4
      have conclude : ∀ (s' : Tcp M Bf Rn Rw Ow), s'.rows = back0 (some row4) → s'.clock = i_clk →
          s'.owed_len = s.owed_len → s'.deferred_at = s.deferred_at →
          TcpEffect.chosenOwed s' = TcpEffect.chosenOwed s →
          nhSilent mem now s' ≤ nhSilent mem now s ∧
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n ∧
            (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
        intro s' hr hc ho ha hw
        rw [hr]
        refine ⟨?_, wc, wo⟩
        have heff : effAt now s' = effAt now s := by
          apply effAt_of_clock <;> rw [hc]
          · exact clk.1
          · exact clk.2
        exact nhSilent_le_of_row hcnt (by rw [hr]; exact wc) hat hrow0 (by rw [hr]; exact wr)
          (by rw [hr]; exact wo) heff ho ha hw (by rw [plan_clock_eq hieff]; exact le4 _)
      by_cases hasFrame : finalCode = 1#u8
      · simp only [hasFrame, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨len1, _, h⟩ := bind_ok_inv h
        obtain ⟨rfl, hs1⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨a, b, c⟩ := conclude s1 (by rw [← hs1]) (by rw [← hs1]) (by rw [← hs1])
          (by rw [← hs1]) (by rw [← hs1]; rfl)
        exact ⟨a, b, fun hc => by cases hc⟩
      · have noFrame : (finalCode != 1#u8) = true := by simp [hasFrame]
        simp only [noFrame, ↓reduceIte] at h
        obtain ⟨rfl, hs1⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨a, b, c⟩ := conclude s1 (by rw [← hs1]) (by rw [← hs1]) (by rw [← hs1])
          (by rw [← hs1]) (by rw [← hs1]; rfl)
        exact ⟨a, b, fun _ => c⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨le_of_eq (nhSilent_eq_of_rows ((writeBack row).1.trans hcnt.symm) sameRow rfl rfl rfl rfl),
      (writeBack row).1, fun _ j hj => (writeBack row).2.2 j hj⟩

end TcpLayerNoHangs
