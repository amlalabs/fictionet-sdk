import TcpLayer.Lemmas.Timers.Quiet.OfferNoneQuiet
import TcpLayer.Lemmas.Timers.Quiet.OfferAfterTickNonePreservesDeferred

/-! # The row an offer chooses has no retransmission timeout due

`offer_some_quiet`: when `Tcp.offer` (`layers/tcp/src/lib.rs`) prepares the
row it reads, a well formed row with its timers kept until then, the row it
leaves is marked deferred (`tick_if_not_deferred` passed it over, and
`plan_row` keeps the mark), or its retransmission timer lies past the
clock the offer leaves: a row whose wake was reached was ticked, and a
ticked row has no timer reached (`tick_quiet_timers`); a row not reached
waits for a wake no earlier than its retransmission timer; and `plan_row`
keeps the timer (`offer_replan_facts`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows TcpLayerTopTimersQuiet
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The plan step of an offer that prepares its row keeps the row's
retransmission timer and deferral mark, and leaves the clock at the time
the offer asked or the host's. -/
theorem offerTail_some_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (h : offerTail mem s at_ now row back = ok (some len, s1))
    (hsel : s1.prepared = .Row at_) :
    ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
      c.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
      (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      s1.clock = (if now > s.clock then now else s.clock) := by
  unfold offerTail at h
  split at h
  · obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hp := (offer_reset_facts_at mem hRows _ s1 at_ now (some len) h).2.2.2.1 len rfl
      rw [hp] at hsel; cases hsel
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i, eff⟩, hclk, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨res, c0, b1⟩, hpr, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨built, selected, flags⟩, hrp, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · cases (Prod.mk.inj (ok_inj h)).1
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        have hclkEq : i = (if now > s.clock then now else s.clock) := by
          split at hclk <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;>
            exact (Prod.mk.inj (ok_inj hclk)).1.symm
        obtain ⟨_, hread⟩ := hRows.2.1 s.rows at_ row back hmut selected
        refine ⟨selected, by rw [hread at_]; simp, ?_, ?_, hclkEq⟩
        · exact (offer_replan_facts mem s eff { row with reset := r } c0 selected b1 built
            res flags hpr hrp).1
        · have m0 := (plan_row_readback mem { row with reset := r } c0 s.key s.built b1 eff res hpr).2.1
          have m1 : selected.incarnation.cold_mask = c0.incarnation.cold_mask := by
            unfold offerReplan at hrp
            split at hrp
            · obtain ⟨⟨_, next, _⟩, second, hrp⟩ := bind_ok_inv hrp
              obtain ⟨_, hp2⟩ := Prod.mk.inj (ok_inj hrp)
              obtain ⟨rfl, _⟩ := Prod.mk.inj hp2
              exact (plan_row_readback mem c0 next s.key b1 _ eff _ second).2.1
            · obtain ⟨_, hp2⟩ := Prod.mk.inj (ok_inj hrp)
              obtain ⟨rfl, _⟩ := Prod.mk.inj hp2
              rfl
          rw [m1, m0]
  · cases (Prod.mk.inj (ok_inj h)).1

/-- **The row an offer prepares has no retransmission timeout due at the
clock it leaves, unless it is marked deferred.** -/
theorem offer_some_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize) (row : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hwf : QuietRowWf lwE s.clock row)
    (hfar : s.clock.val < seq.FAR.val)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (some len, s1))
    (hsel : s1.prepared = .Row at_) :
    ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
      ((c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
        s1.clock.val < c.incarnation.timers.retransmit.val) := by
  let eff := effNow s now
  have heff_v : eff.val = max s.clock.val (callTime now) := by rw [effNow_val, Nat.max_comm]
  have heffFar : eff.val < seq.FAR.val := TcpLayerStepClock.effNow_lt_far s now hfar
  have tailClock : (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now
      else s.clock) = eff := rfl
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  have hweq := hwf.wake_eq
  by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
  · simp only [hwfar, ↓reduceIte] at h
    obtain ⟨eff1, heff1, h⟩ := bind_ok_inv h
    have heff1_eq : eff1 = eff := by
      apply UScalar.eq_of_val_eq; rw [heff_v]
      split at heff1
      · rename_i hlt; obtain rfl := ok_inj heff1
        have : (TcpLayerStepClock.clockAt now).val < s.clock.val := hlt
        have := TcpLayerStepClock.clockAt_val now; omega
      · rename_i hge; obtain rfl := ok_inj heff1
        have : ¬ (TcpLayerStepClock.clockAt now).val < s.clock.val := hge
        have := TcpLayerStepClock.clockAt_val now; omega
    subst heff1_eq
    by_cases hle : row.incarnation.timers.wake <= eff
    · simp only [hle, ↓reduceIte] at h
      let s0 : Tcp M Bf Rn Rw Ow := { s with rows := back0 (some row) }
      obtain ⟨_, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
      have hrow_s0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ =
          ok (some row) := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _
        rw [hread0 at_]; simp
      obtain ⟨o1, back1, hrow1, hmut1⟩ := hRows.1 s0.rows at_
      rw [hrow_s0] at hrow1; obtain rfl := ok_inj hrow1
      have h0 := h
      simp only [TcpEffect.Tcp.offer_after_tick_eq] at h0
      rw [hmut1, bind_ok] at h0; simp only [uncurry_apply_pair] at h0
      obtain ⟨⟨⟨reported, advised⟩, row1⟩, htk, -⟩ := bind_ok_inv h0
      rw [offer_after_tick_tail mem s0 at_ _ eff _ row1 back1 reported advised hmut1 htk] at h
      let self1 := afterTick s0 back1 row1 reported advised eff
      obtain ⟨_, hread1⟩ := hRows.2.1 s0.rows at_ row back1 hmut1 row1
      have hrow_self1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows at_ =
          ok (some row1) := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back1 (some row1)) at_ = _
        rw [hread1 at_]; simp
      obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1 self1.rows at_
      rw [hrow_self1] at hrow2; obtain rfl := ok_inj hrow2
      rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
      obtain ⟨c, hc, hret, hcold, hclk⟩ :=
        offerTail_some_quiet mem hRows self1 s1 at_ (TcpLayerStepClock.clockAt now) len row1 back2 hmut2 h hsel
      refine ⟨c, hc, ?_⟩
      have hs1clk : s1.clock = eff := by
        rw [hclk]
        change (if TcpLayerStepClock.clockAt now > eff then TcpLayerStepClock.clockAt now else eff) = eff
        have : ¬ (TcpLayerStepClock.clockAt now > eff) := by
          intro hgt
          have hv : eff.val < (TcpLayerStepClock.clockAt now).val := hgt
          have := TcpLayerStepClock.clockAt_val now; omega
        simp [this]
      by_cases hdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
      · have hto := (tick_if_not_deferred_ticked _ _ _ _ eff row row1 _ hdef htk).1
        have hq1 : TickedQuiet mem eff row1 :=
          tick_quiet_timers _ _ _ _ lwE s.clock eff row row1 hwf
            (by rw [heff_v]; exact Nat.le_max_left _ _) hto
        right
        rw [hs1clk, hret]
        exact (hq1.2.1 heffFar).1
      · obtain ⟨_, same⟩ := tick_if_not_deferred_deferred _ _ _ _ eff row row1 _ hdef htk
        left
        rw [hcold, same]; exact hdef
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨c, hc, hret, _, hclk⟩ :=
        offerTail_some_quiet mem hRows s s1 at_ (TcpLayerStepClock.clockAt now) len row back0 hmut0 h hsel
      refine ⟨c, hc, Or.inr ?_⟩
      rw [hclk, tailClock, hret]
      have : ¬ row.incarnation.timers.wake.val ≤ eff.val := hle
      omega
  · simp only [hwfar, ↓reduceIte] at h
    have hw_far : row.incarnation.timers.wake.val = seq.FAR.val := by
      have hle : row.incarnation.timers.wake.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
      have : ¬ row.incarnation.timers.wake.val < seq.FAR.val :=
        fun finite => hwfar (TcpLayerTier1.offerWakeActive_of_finite finite)
      omega
    obtain ⟨c, hc, hret, _, hclk⟩ :=
      offerTail_some_quiet mem hRows s s1 at_ (TcpLayerStepClock.clockAt now) len row back0 hmut0 h hsel
    refine ⟨c, hc, Or.inr ?_⟩
    rw [hclk, tailClock, hret]
    omega

end TcpLayerNoHangs
