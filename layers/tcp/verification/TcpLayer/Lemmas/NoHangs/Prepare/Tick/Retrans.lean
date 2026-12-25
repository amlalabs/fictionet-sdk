import TcpLayer.Lemmas.NoHangs.Prepare.Tick.Rto
import TcpLayer.Effect.Output.Tick

/-! # The retransmission stage of `tick` does not raise a row's weight

`tick_retrans_weight`: the retransmission stage of `tick` at `now`
(`TickRetransRun`) leaves the row's weight at `now` no higher: the timer not
due leaves the row; a due timer runs the timeout (`retransmit_timeout_weight`);
an ECN timer hold released arms the timer again past `now` (8 less, and the
timeout's part of the cursor gone), or, when the retry it restores is due,
runs the timeout on it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- A step that keeps everything `fpBody` reads but the retransmission timer,
which it leaves not reached, does not raise `fpBody`. -/
theorem fpBody_le_of_retx {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (c : row' = { row with
      incarnation.timers.retransmit := row'.incarnation.timers.retransmit,
      incarnation.cold_mask := row'.incarnation.cold_mask, incarnation.ecn := row'.incarnation.ecn })
    (hrt : reachedAt row'.incarnation.timers.retransmit e = 0) :
    fpBody e false row' ≤ fpBody e false row := by
  have hc : cursorRto e false row' ≤ cursorRto e false row :=
    cursorRto_le_of_unreached (by rw [c]) (by rw [c]) hrt
  have hrest : fpBody e false row' - cursorRto e false row' =
      fpBody e false row - cursorRto e false row := by
    unfold fpBody
    rw [c]
    simp only [resendPart, repairPart, rowFlight, ackBit, kaBit, synUnsentBit, finUnsentBit]
    omega
  have h1 : cursorRto e false row' ≤ fpBody e false row' := by unfold fpBody; omega
  have h2 : cursorRto e false row ≤ fpBody e false row := by unfold fpBody; omega
  omega

theorem reachedAt_of_reached {t now : U64} (h : seq.reached t now = ok true) :
    reachedAt t now.val = 1 := by
  have hr := (TcpLayerTier1.reached_iff t now true h).1 rfl
  unfold reachedAt; simp only [ite_eq_left_iff, not_and, not_le]; omega

theorem reachedAt_of_not_reached {t now : U64} (h : seq.reached t now = ok false) :
    reachedAt t now.val = 0 := by
  have hr := TcpLayerTier1.reached_iff t now false h
  unfold reachedAt
  split
  · rename_i hc; exact absurd (hr.2 ⟨hc.2, hc.1⟩) (by decide)
  · rfl

/-- **The retransmission stage of `tick` does not raise a row's weight.** -/
theorem tick_retrans_weight {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (cached : row.timers.idle.val ≤ min (kaDeadline row) (utDeadline row))
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (h : TcpEffect.TickRetransRun iR iM eR eM row now row') :
    rowWeight now.val row' ≤ rowWeight now.val row ∧ (SeatReady row → SeatReady row') := by
  cases h with
  | not_due => exact ⟨le_refl _, id⟩
  | timeout due _ run =>
    exact retransmit_timeout_weight iR iM eR eM now row row' hcfg hbnd hmin hcap cached hnodef
      (reachedAt_of_reached due) run
  | ecn_hold_none due _ _ _ refresh =>
    obtain ⟨hm_eq, _⟩ := refresh_cold_mask_spec iR iM eR eM _ _ refresh
    have hrt : reachedAt row'.incarnation.timers.retransmit now.val = 0 := by
      rw [hm_eq]; exact reachedAt_far _
    refine ⟨?_, fun hs => hs.of_same (by rw [hm_eq]) (by rw [hm_eq]) (by rw [hm_eq])
      (Or.inr (by rw [hm_eq]))⟩
    refine weight_le_retx_drop (by rw [hm_eq]) (by rw [hm_eq]) (by rw [hm_eq])
      (le_of_eq (by rw [hm_eq]; rfl)) (le_of_eq (by rw [hm_eq]; rfl)) (le_of_eq (by rw [hm_eq]))
      (le_of_eq (by rw [hm_eq])) hrt (reachedAt_of_reached due) ?_
    exact le_trans (fpBody_le_of_retx (by rw [hm_eq]) hrt) (Nat.le_add_right _ _)
  | ecn_hold_deferred_wait due _ _ _ notDue refresh =>
    obtain ⟨hm_eq, _⟩ := refresh_cold_mask_spec iR iM eR eM _ _ refresh
    have hrt : reachedAt row'.incarnation.timers.retransmit now.val = 0 := by
      rw [hm_eq]; exact reachedAt_of_not_reached notDue
    refine ⟨?_, fun hs => hs.of_same (by rw [hm_eq]) (by rw [hm_eq]) (by rw [hm_eq])
      (Or.inr (by rw [hm_eq]))⟩
    refine weight_le_retx_drop (by rw [hm_eq]) (by rw [hm_eq]) (by rw [hm_eq])
      (le_of_eq (by rw [hm_eq]; rfl)) (le_of_eq (by rw [hm_eq]; rfl)) (le_of_eq (by rw [hm_eq]))
      (le_of_eq (by rw [hm_eq])) hrt (reachedAt_of_reached due) ?_
    exact le_trans (fpBody_le_of_retx (by rw [hm_eq]) hrt) (Nat.le_add_right _ _)
  | @ecn_hold_deferred_due rto dataEnd self3 _ due held _ _ retryDue _ refresh run =>
    obtain ⟨hm_eq, mark⟩ := refresh_cold_mask_spec iR iM eR eM _ _ refresh
    have hr3 : reachedAt self3.incarnation.timers.retransmit now.val = 1 := by
      rw [hm_eq]; exact reachedAt_of_reached retryDue
    have hr1 := reachedAt_of_reached due
    have mid : rowWeight now.val self3 ≤ rowWeight now.val row := by
      have hc : cursorRto now.val false self3 = cursorRto now.val false row := by
        rw [cursorRto_reached hr3, cursorRto_reached hr1, hm_eq]
        try rfl
      have hrest : fpBody now.val false self3 - cursorRto now.val false self3 =
          fpBody now.val false row - cursorRto now.val false row := by
        unfold fpBody
        rw [hm_eq]
        simp only [resendPart, repairPart, rowFlight, ackBit, kaBit, synUnsentBit, finUnsentBit]
        omega
      have h1 : cursorRto now.val false self3 ≤ fpBody now.val false self3 := by unfold fpBody; omega
      have h2 : cursorRto now.val false row ≤ fpBody now.val false row := by unfold fpBody; omega
      have hi : reachedAt self3.incarnation.timers.idle now.val =
          reachedAt row.incarnation.timers.idle now.val := by rw [hm_eq]
      have ha : reachedAt self3.incarnation.timers.ack now.val =
          reachedAt row.incarnation.timers.ack now.val := by rw [hm_eq]
      refine weight_le_parts (by rw [hm_eq]) (by rw [hm_eq]) (by rw [hm_eq])
        (by rw [hm_eq]; exact id) (le_of_eq (by rw [hm_eq]; rfl)) (le_of_eq (by rw [hm_eq]; rfl))
        (le_of_eq hi) (le_of_eq ha) (le_of_eq (hr3.trans hr1.symm)) (by omega)
    have seat3 : SeatReady row → SeatReady self3 := fun hs =>
      hs.of_same (by rw [hm_eq]) (by rw [hm_eq]) (by rw [hm_eq]) (Or.inr (by rw [hm_eq]))
    have hcfg3 : (RttProofs.config self3.incarnation.rtt_config).Valid := by rw [hm_eq]; exact hcfg
    have hbnd3 : (RttProofs.tcp self3.incarnation.rtt).Bounded := by rw [hm_eq]; exact hbnd
    have hmin3 : 1000 ≤ self3.incarnation.rtt_config.minimum.val := by rw [hm_eq]; exact hmin
    have hcap3 : ∀ cap, (RttProofs.config self3.rtt_config).maximum = some cap →
        self3.rtt.rto.val ≤ cap := by rw [hm_eq]; exact hcap
    have cached3 : self3.timers.idle.val ≤ min (kaDeadline self3) (utDeadline self3) := by
      have hmx : row.incarnation.send.max = row.incarnation.send.una := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at held; exact held.1
      have hnlt : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val := by
        rw [hmx]; exact Nat.lt_irrefl _
      rw [hm_eq]
      unfold utDeadline at cached ⊢
      unfold TcpEffect.tickEcnReleased
      simp only [hnlt, ↓reduceIte] at cached ⊢
      exact cached
    obtain ⟨w, sr⟩ := retransmit_timeout_weight iR iM eR eM now self3 row' hcfg3 hbnd3 hmin3 hcap3
      cached3 (mark.trans hnodef) hr3 run
    exact ⟨le_trans w mid, sr ∘ seat3⟩

end TcpLayerNoHangs
