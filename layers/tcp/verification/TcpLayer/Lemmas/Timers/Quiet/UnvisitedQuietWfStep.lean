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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Quiet.OfferAfterTickNonePreservesDeferred
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Lemmas.Timers.Quiet.OfferNonePreservesDeferred
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val max64_val sub0_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

/-- Per-row well-formedness for quietness after `Tcp.offer` returns `none`. -/
structure QuietRowWf {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (clk : U64) (row : conn.Conn Bf Rn) : Prop where
  burst : BurstRowWf lwE clk row
  live_no_reset : row.incarnation.state ≠ .Closed → row.reset = conn.Reset.None
  tw_only : row.incarnation.state ≠ .TimeWait → row.incarnation.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = false
  wake_eq : row.incarnation.timers.wake.val =
    min row.incarnation.timers.retransmit.val
      (min row.incarnation.timers.ack.val
        (min row.incarnation.timers.time_wait.val
          (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val)))
  idle_exact : IdleExact row
  send_mss_le : HasFourTuple row.incarnation.state → row.incarnation.state ≠ .SynSent → row.incarnation.agreed.send_mss.val ≤ 1460
  tw_buf_zero : row.incarnation.state = .TimeWait → row.send_buffer.len = 0#usize
  native_limits : HasFourTuple row.incarnation.state →
    row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 ∧
    row.incarnation.congestion.mss.val ≤ 65535 ∧
    row.incarnation.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 } ∧
    row.incarnation.rtt.rto.val ≤ 60000

theorem quietRowWf_mono {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {c1 c2 : U64} {row : conn.Conn Bf Rn}
    (hwf : QuietRowWf lwE c1 row) (hle : c1.val ≤ c2.val) :
    QuietRowWf lwE c2 row :=
  ⟨⟨hwf.burst.ka_ms_ok, hwf.burst.ut_ms_ok, hwf.burst.idle_off_iff, hwf.burst.idle_off_ka,
    hwf.burst.closed_wake, hwf.burst.listen_wake, hwf.burst.reopen_tw, hwf.burst.idle_exact, fun hft => by
      obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf.burst.ft hft
      exact ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, le_trans a10 hle, a11, a12, a13⟩,
    le_trans hwf.burst.now_le hle, hwf.burst.rto_cap⟩,
   hwf.live_no_reset, hwf.tw_only, hwf.wake_eq, hwf.idle_exact, hwf.send_mss_le, hwf.tw_buf_zero,
   hwf.native_limits⟩

theorem idle_due_false_gt {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row self1 : conn.Conn B E)
    (hnow_lt : now.val < seq.FAR.val)
    (hka_ms : row.incarnation.state ≠ .TimeWait → row.settings.keep_alive_ms = seq.FAR ∨ 1 ≤ row.settings.keep_alive_ms.val)
    (hidle_off : row.incarnation.idle = conn.Idle.Off → row.settings.keep_alive_ms = seq.FAR)
    (_hrto : 1000 ≤ row.incarnation.rtt.rto.val)
    (hiss : HasFourTuple row.incarnation.state →
      row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hie : IdleExact row)
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (false, self1)) :
    now.val < self1.incarnation.timers.idle.val ∧
    self1.incarnation.state = row.incarnation.state ∧
    self1.now = row.now ∧
    self1.owes = row.owes ∧
    self1.reset = row.reset ∧
    self1.incarnation.send = row.incarnation.send ∧
    self1.incarnation.rtt = row.incarnation.rtt ∧
    self1.incarnation.rtt_config = row.incarnation.rtt_config ∧
    self1.incarnation.agreed = row.incarnation.agreed ∧
    self1.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
    self1.incarnation.timers.ack = row.incarnation.timers.ack ∧
    self1.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
    self1.incarnation.timers.persist = row.incarnation.timers.persist ∧
    self1.reopen = row.reopen := by
  have harm_gt : ∀ (c1 c2 : conn.Conn B E),
      alive.Conn.arm_idle iR iM eR eM c1 = ok c2 →
      now.val < kaDeadline c1 → now.val < utDeadline c1 →
      c1.incarnation.state = row.incarnation.state → c1.now = row.now → c1.owes = row.owes → c1.reset = row.reset →
      c1.incarnation.send = row.incarnation.send → c1.incarnation.rtt = row.incarnation.rtt → c1.incarnation.rtt_config = row.incarnation.rtt_config → c1.incarnation.agreed = row.incarnation.agreed →
      c1.incarnation.timers.retransmit = row.incarnation.timers.retransmit → c1.incarnation.timers.ack = row.incarnation.timers.ack →
      c1.incarnation.timers.time_wait = row.incarnation.timers.time_wait → c1.incarnation.timers.persist = row.incarnation.timers.persist →
      c1.reopen = row.reopen →
      now.val < c2.incarnation.timers.idle.val ∧ c2.incarnation.state = row.incarnation.state ∧ c2.now = row.now ∧
      c2.owes = row.owes ∧ c2.reset = row.reset ∧ c2.incarnation.send = row.incarnation.send ∧ c2.incarnation.rtt = row.incarnation.rtt ∧
      c2.incarnation.rtt_config = row.incarnation.rtt_config ∧ c2.incarnation.agreed = row.incarnation.agreed ∧
      c2.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧ c2.incarnation.timers.ack = row.incarnation.timers.ack ∧
      c2.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧ c2.incarnation.timers.persist = row.incarnation.timers.persist ∧
      c2.reopen = row.reopen := by
    intro c1 c2 harm hka_gt hut_gt hs hn ho hr hsn hrtt hrc hag htr hta htt htp hreo
    have established : HasFourTuple c1.incarnation.state →
        c1.incarnation.send.iss.val ≤ c1.incarnation.send.una.val := by
      rw [hs, hsn]
      exact hiss
    obtain ⟨ka, ut, idle, _, arm, kaVal, utVal, idleVal, _⟩ :=
      TcpLayerTopTimersTickRow.arm_idle_spec iR iM eR eM c1 established
    have prepared := ok_inj (harm.symm.trans arm)
    subst c2
    rw [← kaDeadline_eq_keepAliveDeadline c1] at kaVal
    rw [← utDeadline_eq_userTimeoutDeadline c1 established] at utVal
    refine ⟨?_, hs, hn, ho, hr, hsn, hrtt, hrc, hag, htr, hta, htt, htp, hreo⟩
    change now.val < idle.val
    rw [idleVal, kaVal, utVal]
    exact lt_min hka_gt hut_gt
  have hka_step_gt : ∀ (c0 c1 : conn.Conn B E) (b4 : Bool),
      seq.reached row.incarnation.keep_alive_at now = ok b4 →
      (if b4 = true then alive.Conn.keep_alive_due iR iM eR eM c0 now else ok c0) = ok c1 →
      c0.incarnation.state = row.incarnation.state → c0.now = row.now → c0.owes = row.owes → c0.reset = row.reset →
      c0.incarnation.send = row.incarnation.send → c0.incarnation.rtt = row.incarnation.rtt → c0.incarnation.rtt_config = row.incarnation.rtt_config → c0.incarnation.agreed = row.incarnation.agreed →
      c0.incarnation.timers = row.incarnation.timers → c0.reopen = row.reopen →
      c0.settings.keep_alive_ms = row.settings.keep_alive_ms → c0.settings.user_timeout_ms = row.settings.user_timeout_ms →
      c0.incarnation.keep_alive_from = row.incarnation.keep_alive_from → c0.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed →
      c0.incarnation.probes_unanswered = row.incarnation.probes_unanswered → c0.incarnation.probe_answered = row.incarnation.probe_answered →
      c0.incarnation.last_heard = row.incarnation.last_heard →
      c0.incarnation.last_keep_alive = row.incarnation.last_keep_alive →
      QuietKeepAliveStep row c0 c1 now := by
    intro c0 c1 b4 hb4 hc1 hs hn ho hr hsn hrtt hrc hag htm hreo hkm hum hkf hko hpu hpa hlh hlka
    cases b4 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hc1
      obtain rfl := ok_inj hc1
      have hgt_ka : now.val < row.incarnation.keep_alive_at.val := by
        unfold seq.reached at hb4
        have hf := ok_inj hb4
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
        rcases hf with h1 | h2
        · omega
        · have hle : row.incarnation.keep_alive_at.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
          omega
      have hka_gt_c0 : now.val < kaDeadline c0 := by
        have hkeq : kaDeadline c0 = kaDeadline row := by
          unfold kaDeadline; rw [hkm, hs, hsn, hko, hkf, hpu, hrtt, hlka]
        rw [hkeq]
        cases hi : row.incarnation.idle with
        | Off =>
          unfold kaDeadline; simp [hidle_off hi, hnow_lt]
        | On => rw [← (hie.2.2 hi).1]; exact hgt_ka
      exact ⟨hka_gt_c0, hs, hn, ho, hr, hsn, hrtt, hrc, hag, htm, hreo, hkm, hum, hpu, hpa, hlh, rfl, by rw [hkf]⟩
    | true =>
      simp only [↓reduceIte] at hc1
      unfold alive.Conn.keep_alive_due at hc1
      obtain ⟨⟨s', _⟩, hss', hc1⟩ := bind_ok_inv hc1; simp only [uncurry_apply_pair] at hc1
      have hs'_e : s' = c0.incarnation.state := by
        cases h1 : c0.incarnation.state <;> rw [h1] at hss' <;> exact (Prod.mk.inj (ok_inj hss')).1.symm
      split at hc1
      · obtain rfl := ok_inj hc1
        refine ⟨by unfold kaDeadline; simp [hnow_lt],
          by rw [hs'_e, hs], hn, ho, hr, hsn, hrtt, hrc, hag, htm, hreo, hkm, hum, hpu, hpa, hlh, rfl, by rw [hkf]⟩
      · obtain rfl := ok_inj hc1
        have hka_gt : now.val < kaDeadline ({ c0 with incarnation.state := s', incarnation.keep_alive_from := now } : conn.Conn B E) := by
          by_cases htw : row.incarnation.state = .TimeWait
          · unfold kaDeadline; dsimp only; rw [hs'_e, hs, htw]; simp [hnow_lt]
          · open Classical in
            have hcore : ∀ (el : Bool) (lk : U64),
                now.val <
                  (if row.settings.keep_alive_ms = seq.FAR ∨ el = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una ∨
                      row.incarnation.keep_alive_owed = conn.KeepAlive.Owed
                   then seq.FAR.val
                   else
                     if lk = seq.FAR then
                       (if 0 < c0.incarnation.probes_unanswered.val then
                         max (min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                           (min (now.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                       else min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                     else max
                       (if 0 < c0.incarnation.probes_unanswered.val then
                         max (min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                           (min (now.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                       else min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                       (min (lk.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)) := by
              intro el lk
              split
              · exact hnow_lt
              · rename_i hcond
                have hkm_ne : row.settings.keep_alive_ms ≠ seq.FAR := fun h => hcond (Or.inl h)
                have hkm_pos : 1 ≤ row.settings.keep_alive_ms.val := by
                  rcases hka_ms htw with h1 | h1
                  · exact absurd h1 hkm_ne
                  · exact h1
                have hbp : now.val <
                    (if 0 < c0.incarnation.probes_unanswered.val then
                      max (min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                        (min (now.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                    else min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val) := by
                  split
                  · exact lt_of_lt_of_le (lt_min (by omega) hnow_lt) (le_max_left _ _)
                  · exact lt_min (by omega) hnow_lt
                split
                · exact hbp
                · exact lt_of_lt_of_le hbp (le_max_left _ _)
            unfold kaDeadline; dsimp only
            rw [hkm, hs'_e, hs, hsn, hko, hrtt]
            exact hcore _ _
        have hle_kf : row.incarnation.keep_alive_from.val ≤ now.val := by
          unfold seq.reached at hb4
          have ht := ok_inj hb4
          simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv, UScalar.lt_equiv] at ht
          cases hi : row.incarnation.idle with
          | Off => rw [(hie.2.1 hi).1] at ht; exact absurd ht.2 (lt_irrefl _)
          | On =>
            have hke := (hie.2.2 hi).1
            unfold kaDeadline at hke
            dsimp only at hke
            open Classical in
            have hcore : ∀ (el : Bool) (lk : U64),
                row.incarnation.keep_alive_at.val =
                  (if row.settings.keep_alive_ms = seq.FAR ∨ el = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una ∨
                      row.incarnation.keep_alive_owed = conn.KeepAlive.Owed
                   then seq.FAR.val
                   else
                     if lk = seq.FAR then
                       (if 0 < row.incarnation.probes_unanswered.val then
                         max (min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                           (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                       else min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                     else max
                       (if 0 < row.incarnation.probes_unanswered.val then
                         max (min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                           (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                       else min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                       (min (lk.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)) →
                row.incarnation.keep_alive_from.val ≤ now.val := by
              intro el lk hke'
              split at hke'
              · have := ht.2; omega
              · have hbp : min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val ≤
                    (if 0 < row.incarnation.probes_unanswered.val then
                      max (min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                        (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                    else min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val) := by
                  split
                  · exact Nat.le_max_left _ _
                  · exact le_refl _
                have h1 : min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val ≤
                    row.incarnation.keep_alive_at.val := by
                  split at hke'
                  · rw [hke']; exact hbp
                  · rw [hke']; exact le_trans hbp (Nat.le_max_left _ _)
                have := ht.1; have := ht.2; omega
            exact hcore _ _ hke
        exact ⟨hka_gt, by rw [hs'_e, hs], hn, ho, hr, hsn, hrtt, hrc, hag, htm, hreo, hkm, hum, hpu, hpa, hlh, rfl, hle_kf⟩
  unfold alive.Conn.idle_due at h
  obtain ⟨b_pa, hb_pa, h⟩ := bind_ok_inv h
  have hb_pa_eq : b_pa = (match row.incarnation.probe_answered with | .Yes => true | .No => false) := by
    cases h1 : row.incarnation.probe_answered <;> rw [h1] at hb_pa <;> exact (ok_inj hb_pa).symm
  obtain ⟨⟨s, b1⟩, hss, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs_eq : s = row.incarnation.state := by
    cases h1 : row.incarnation.state <;> rw [h1] at hss <;> exact (Prod.mk.inj (ok_inj hss)).1.symm
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  have hnow_ne_far : (now = seq.FAR) ↔ False := by
    constructor
    · intro heq; rw [heq] at hnow_lt; exact lt_irrefl _ hnow_lt
    · intro hf; exact hf.elim
  cases b3 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hgt : now.val < row.incarnation.timers.idle.val := by
      unfold seq.reached at hb3
      have hf := ok_inj hb3
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
      rcases hf with h1 | h2
      · omega
      · have hle : row.incarnation.timers.idle.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
        omega
    have hb2_f : b2 = false := by
      unfold seq.reached at hb2
      have hle_ut : row.incarnation.timers.idle.val ≤ row.incarnation.user_timeout_at.val := by rw [hie.1]; exact Nat.min_le_right _ _
      have h1 : ¬ (row.incarnation.user_timeout_at.val ≤ now.val) := by omega
      have := ok_inj hb2; simp [UScalar.le_equiv, h1] at this; exact this
    subst hb2_f
    simp only [hnow_ne_far, decide_false, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨hgt, hs_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    cases b2 with
    | true =>
      simp only [Bool.true_or, ↓reduceIte] at h
      split at h
      · rename_i hzw
        obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        have hka_p := hka_step_gt { row with incarnation.state := s, incarnation.outstanding_since := now } c1 b4 hb4 hc1
          hs_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hut_gt : now.val < utDeadline c1 := by
          unfold utDeadline
          rw [hka_p.user_timeout_ms, hka_p.state, hka_p.send, hka_p.probe_answered]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hzw
          rw [hb_pa_eq] at hzw
          split
          · exact hnow_lt
          · cases hst : row.incarnation.state with
            | Closed | Listen | TimeWait => exact hnow_lt
            | _ =>
              dsimp only
              split
              · exact hnow_lt
              · rename_i hno_zw
                exfalso; apply hno_zw
                refine ⟨hzw.1.1, ?_, hzw.2⟩
                cases hpa : row.incarnation.probe_answered with
                | No => rw [hpa] at hzw; simp at hzw
                | Yes => rfl
        exact harm_gt c1 c2 hc2 hka_p.deadline_gt hut_gt hka_p.state hka_p.now hka_p.owes hka_p.reset
          hka_p.send hka_p.rtt hka_p.rtt_config hka_p.agreed
          (by rw [hka_p.timers]) (by rw [hka_p.timers])
          (by rw [hka_p.timers]) (by rw [hka_p.timers])
          hka_p.reopen
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
    | false =>
      simp only [hnow_ne_far, decide_false, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨hka1, hs1, hn1, ho1, hr1, hsn1, hrtt1, hrc1, hag1, htm1, hreo1,
        hkm1, hum1, hpu1, hpa1, hlh1, hos1, hkf1⟩ := hka_step_gt { row with incarnation.state := s } c1 b4 hb4 hc1
        hs_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hgt_ut_row : now.val < row.incarnation.user_timeout_at.val := by
        unfold seq.reached at hb2
        have hf := ok_inj hb2
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
        rcases hf with h1 | h2
        · omega
        · have hle : row.incarnation.user_timeout_at.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
          omega
      have hut_gt : now.val < utDeadline c1 := by
        have hut_ge_row : utDeadline row ≤ utDeadline c1 := by
          unfold utDeadline
          rw [hum1, hs1, hsn1, hpa1, hos1, hkm1, hpu1, hlh1, hrtt1]
          split
          · exact le_refl _
          · cases row.incarnation.state with
            | Closed | Listen | TimeWait => exact le_refl _
            | _ =>
              dsimp only
              split
              · exact le_refl _
              · split
                · exact le_refl _
                · split
                  · omega
                  · exact le_refl _
        cases hi : row.incarnation.idle with
        | Off =>
          exfalso
          unfold seq.reached at hb3
          have ht := ok_inj hb3
          simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv] at ht
          have h1 := hie.1
          rw [(hie.2.1 hi).1, (hie.2.1 hi).2.1] at h1
          omega
        | On =>
          have hue := (hie.2.2 hi).2
          omega
      exact harm_gt c1 c2 hc2 hka1 hut_gt hs1 hn1 ho1 hr1 hsn1 hrtt1 hrc1 hag1
        (by rw [htm1]) (by rw [htm1]) (by rw [htm1]) (by rw [htm1]) hreo1

section QuietHost

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem plan_row_zero_quiet (eff eff2 : U64) (row1 row3 : conn.Conn Bf Rn)
    (key : Array U8 32#usize) (built built' : output.Built) (res : U8)
    (heff2_ge : eff.val ≤ eff2.val) (hq : TickedQuiet mem eff row1) (hbit0 : res = 0#u8)
    (hplan : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row1 key built eff2 = ok (res, row3, built')) :
    row3.owes = false ∧
      (eff.val < seq.FAR.val → eff.val < row3.incarnation.timers.wake.val) ∧
      (row3.incarnation.timers.ack ≠ seq.FAR → eff.val < row3.incarnation.timers.ack.val) := by
  obtain ⟨hack1, hwake1, hrto1, hmss1, _, hweq1⟩ := hq
  unfold plan_row at hplan
  obtain ⟨bsyn, hbsyn, hplan⟩ := bind_ok_inv hplan
  obtain ⟨row_p, hrow_p, hplan⟩ := bind_ok_inv hplan
  have hrp_f : row_p.incarnation.state = row1.incarnation.state ∧ row_p.now = row1.now ∧ row_p.incarnation.timers = row1.incarnation.timers ∧
      row_p.incarnation.agreed = row1.incarnation.agreed ∧ row_p.incarnation.rtt = row1.incarnation.rtt ∧ row_p.reset = row1.reset ∧
      (row1.incarnation.state ≠ .SynSent → row1.incarnation.state ≠ .SynReceived → row_p = row1) := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow_p
      obtain rfl := ok_inj hrow_p
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | true =>
      simp only [↓reduceIte] at hrow_p
      have hsyn_st : row1.incarnation.state = .SynSent ∨ row1.incarnation.state = .SynReceived := by
        unfold user.Conn.syn_unsent at hbsyn
        obtain ⟨b0, _, hbsyn⟩ := bind_ok_inv hbsyn
        split at hbsyn
        · obtain ⟨b1, hb1, hbsyn⟩ := bind_ok_inv hbsyn
          cases hst : row1.incarnation.state <;> rw [hst] at hb1 <;> obtain rfl := ok_inj hb1 <;>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbsyn
          · cases ok_inj hbsyn
          · cases ok_inj hbsyn
          · exact Or.inl rfl
          · exact Or.inr rfl
          all_goals cases ok_inj hbsyn
        · cases ok_inj hbsyn
      unfold seat_syn_iss at hrow_p
      obtain ⟨_, _, hrow_p⟩ := bind_ok_inv hrow_p
      obtain ⟨_, _, hrow_p⟩ := bind_ok_inv hrow_p
      obtain ⟨_, seating, stamp⟩ := bind_ok_inv hrow_p
      rw [← ok_inj stamp]
      unfold user.Conn.seat_iss at seating
      simp only [lift, bind_ok] at seating
      obtain ⟨_, _, hrow_p⟩ := bind_ok_inv seating
      split at hrow_p
      · obtain ⟨_, _, hrow_p⟩ := bind_ok_inv hrow_p
        obtain rfl := ok_inj hrow_p
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h1 h2 => by rcases hsyn_st with h | h <;> contradiction⟩
      · obtain rfl := ok_inj hrow_p
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h1 h2 => by rcases hsyn_st with h | h <;> contradiction⟩
  obtain ⟨p, hp, hplan⟩ := bind_ok_inv hplan
  cases p with
  | Segment pl =>
    dsimp only at hplan
    have hbuild_absurd : ∀ (c_b : conn.Conn Bf Rn) (i_now_p : U64),
        (do
          let o ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { c_b with now := i_now_p } pl
          match o with
          | none => ok (0#u8, { c_b with now := i_now_p }, built)
          | some b1 => ok (1#u8, { c_b with now := i_now_p }, b1)) = ok (res, row3, built') →
        False := by
      intro c_b i_now_p hdo
      obtain ⟨o_b, ho_b, hdo⟩ := bind_ok_inv hdo
      cases o_b with
      | some _ =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hdo)
        exact (by decide : (1#u8) ≠ 0#u8) hbit0
      | none =>
        have htxt : pl.text.val ≤ 1460 := plan_text_le_1460 _ _ _ _ row_p pl
          (fun hft hns hntw => by
            rw [hrp_f.2.2.2.1]
            exact hmss1 (hrp_f.1 ▸ hft) (hrp_f.1 ▸ hns) (hrp_f.1 ▸ hntw)) hp
        exact build_some_of_text_le _ _ _ _ { c_b with now := i_now_p } pl htxt ho_b
    by_cases hasText : pl.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at hplan
      let planned := row_p
      have unchanged : planned = row_p := rfl
      rw [← unchanged] at hplan
      have plannedTimers : planned.incarnation.timers = row_p.incarnation.timers := rfl
    case' pos =>
      rw [ite_eq_left hasText] at hplan
      obtain ⟨idle, _, hplan⟩ := bind_ok_inv hplan
      obtain ⟨rto, _, hplan⟩ := bind_ok_inv hplan
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at hplan
        let planned := row_p
        have unchanged : planned = row_p := rfl
        rw [← unchanged] at hplan
        have plannedTimers : planned.incarnation.timers = row_p.incarnation.timers := rfl
      case' pos =>
        rw [ite_eq_left idleDue] at hplan
        obtain ⟨⟨again, planned⟩, restart, hplan⟩ := bind_ok_inv hplan
        simp only [uncurry_apply_pair] at hplan
        by_cases retry : again = true
        case' pos =>
          rw [ite_eq_left retry] at hplan
          exact ((by rewrite [PLAN_AGAIN_eq]; decide : PLAN_AGAIN ≠ (0#u8 : U8))
            ((Prod.mk.inj (ok_inj hplan)).1.trans hbit0)).elim
        case' neg =>
          rw [ite_eq_right retry] at hplan
          have plannedTimers : planned.incarnation.timers = row_p.incarnation.timers := by
            unfold output.Conn.restart_after_idle at restart
            obtain ⟨_, _, restart⟩ := bind_ok_inv restart
            obtain ⟨_, _, restart⟩ := bind_ok_inv restart
            obtain ⟨⟨_, _⟩, _, restart⟩ := bind_ok_inv restart
            simp only [uncurry_apply_pair] at restart
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj restart)
            rfl
    all_goals
      split at hplan
      · simp only [lift, bind_ok] at hplan
        split at hplan
        · obtain ⟨⟨allow, row2⟩, hcr, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
          obtain ⟨al', r2', hcr', hcr_f, hcr_t⟩ :=
            TcpLayerRetransAllowed.retransmission_allowed_spec _ _ _ _ planned pl.flags eff2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans hcr'))
          cases allow with
          | true =>
            simp only [↓reduceIte] at hplan
            obtain ⟨i_now_p, _, hplan⟩ := bind_ok_inv hplan
            exact False.elim (hbuild_absurd row2 i_now_p hplan)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hplan
            have hr2_timers : row2.incarnation.timers = row_p.incarnation.timers := by
              obtain ⟨_, _, _, _, _, rfl⟩ := hcr_f rfl; exact plannedTimers
            obtain ⟨b_p, hb_p, hplan⟩ := bind_ok_inv hplan
            obtain ⟨t_p, ht_p, hplan⟩ := bind_ok_inv hplan
            obtain ⟨ack, hack, hfinal⟩ := bind_ok_inv hplan
            have hno_ack : ack = none := by
              cases ack with
              | none => rfl
              | some ack =>
                obtain ⟨i_ack, _, hfinal⟩ := bind_ok_inv hfinal
                obtain ⟨out, hout, hfinal⟩ := bind_ok_inv hfinal
                cases out with
                | none =>
                  have htext := plan_ack_text_zero _ _ _ _ _ ack hack
                  exact False.elim (build_some_of_text_le _ _ _ _
                    { row2 with now := i_ack, incarnation.timers := t_p } ack
                    (by rw [htext]; exact Nat.zero_le _) hout)
                | some built =>
                  simp only [lift, bind_ok] at hfinal
                  obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfinal)
                  exact False.elim ((by decide : (1#u8) ≠ 0#u8) hbit0)
            simp only [hno_ack] at hfinal
            cases b_p with
            | true =>
              simp only [↓reduceIte] at ht_p
              have hr3_eq : row3 = { row2 with owes := false, incarnation.timers := t_p } :=
                (Prod.mk.inj (Prod.mk.inj (ok_inj hfinal)).2).1.symm
              obtain ⟨htp_eq, htp_wake⟩ := timers_settle_wake _ t_p ht_p
              refine ⟨by rw [hr3_eq], fun hlt => ?_, fun hne => ?_⟩
              · obtain ⟨h1, h2, h3, h4, _⟩ := hwake1 hlt
                rw [hr3_eq]; dsimp only; rw [htp_wake]; dsimp only
                rw [hr2_timers, hrp_f.2.2.1]
                have hlt_e : eff.val < seq.FAR.val := hlt
                omega
              · rw [hr3_eq] at hne ⊢; dsimp only at hne ⊢
                rw [htp_eq] at hne ⊢; dsimp only at hne ⊢
                rw [hr2_timers, hrp_f.2.2.1] at hne ⊢
                exact hack1 hne
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at ht_p
              obtain rfl := ok_inj ht_p
              have hr3_eq : row3 = { row2 with owes := false } :=
                (Prod.mk.inj (Prod.mk.inj (ok_inj hfinal)).2).1.symm
              have hpers_gt : eff.val < seq.FAR.val → eff.val < row2.incarnation.timers.persist.val := by
                intro hlt
                unfold seq.reached at hb_p
                have hf := ok_inj hb_p
                have hle := TcpLayerTopTimersTickRow.u64_val_le_far row2.incarnation.timers.persist
                by_cases h1 : row2.incarnation.timers.persist.val ≤ eff2.val
                · by_cases h2 : row2.incarnation.timers.persist.val < seq.FAR.val
                  · simp [UScalar.le_equiv, UScalar.lt_equiv, h1, h2] at hf
                  · omega
                · omega
              refine ⟨by rw [hr3_eq], fun hlt => ?_, fun hne => ?_⟩
              · obtain ⟨h1, h2, h3, h4, _⟩ := hwake1 hlt
                have h5 := hpers_gt hlt
                rw [hr3_eq]; dsimp only; rw [hr2_timers, hrp_f.2.2.1, hweq1]
                rw [hr2_timers, hrp_f.2.2.1] at h5
                omega
              · rw [hr3_eq] at hne ⊢; dsimp only at hne ⊢
                rw [hr2_timers, hrp_f.2.2.1] at hne ⊢
                exact hack1 hne
        · obtain ⟨i_now_p, _, hplan⟩ := bind_ok_inv hplan
          exact False.elim (hbuild_absurd planned i_now_p hplan)
      · obtain ⟨i_now_p, _, hplan⟩ := bind_ok_inv hplan
        exact False.elim (hbuild_absurd planned i_now_p hplan)
  | Held =>
    obtain ⟨row_h, hhold, hplan⟩ := bind_ok_inv hplan
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
    have hft_p : HasFourTuple row_p.incarnation.state := by
      by_contra hn
      have hcl_li : row_p.incarnation.state = .Closed ∨ row_p.incarnation.state = .Listen := by
        cases hs : row_p.incarnation.state <;> simp [HasFourTuple, hs] at hn ⊢
      have ackOnly : TcpLayerPlan.AckOnly row_p.incarnation.state := by
        rcases hcl_li with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
      rw [TcpLayerPlan.plan_of_ackOnly _ _ _ _ ackOnly] at hp
      obtain ⟨o, _, hp⟩ := bind_ok_inv hp; rw [TcpLayerSegmentOrNothing.segment_or_nothing_eq] at hp; cases o <;> cases ok_inj hp
    have hhp := hold_quiet_timers
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      eff eff2 { row_p with owes := false } row3
      heff2_ge
      (by dsimp only; rw [hrp_f.2.2.2.2.1]; exact hrto1 (hrp_f.1 ▸ hft_p))
      (fun hne => by dsimp only at hne ⊢; rw [hrp_f.2.2.1] at hne ⊢; exact hack1 hne)
      (fun hlt => by
        obtain ⟨h1, h2, h3, h4, _⟩ := hwake1 hlt
        dsimp only; rw [hrp_f.2.2.1]; exact ⟨h1, h2, h3, h4⟩)
      hhold
    refine ⟨hhp.1, fun hlt => by exact hhp.2.1 hlt,
      fun hne => by exact hhp.2.2 hne⟩
  | Nothing =>
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
    have hwake_not_pers : eff.val < seq.FAR.val → eff.val < row_p.incarnation.timers.wake.val := by
      intro hlt
      obtain ⟨h1, h2, h3, h4, h5⟩ := hwake1 hlt
      rcases h5 with hp_gt | hpers
      · rw [hrp_f.2.2.1, hweq1]; omega
      · exfalso
        obtain ⟨_, _, hopen_st, u, hu, hu_pos⟩ := hpers
        have hrp_eq : row_p = row1 := hrp_f.2.2.2.2.2.2
          (by rcases hopen_st with h | h | h | h | h | h <;> rw [h] <;> intro hc <;> cases hc)
          (by rcases hopen_st with h | h | h | h | h | h <;> rw [h] <;> intro hc <;> cases hc)
        rw [hrp_eq] at hp
        exact TcpLayerTopTimersPlan.plan_ne_nothing_of_unsent_pos
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 u hopen_st hu hu_pos hp
    refine ⟨rfl,
      fun hlt => by dsimp only; exact hwake_not_pers hlt,
      fun hne => by dsimp only at hne ⊢; rw [hrp_f.2.2.1] at hne ⊢; exact hack1 hne⟩

/-- Unvisited-slot well-formedness loop invariant for `choose_len` quietness. -/
def UnvisitedQuietWf
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s : Tcp M Bf Rn Rw Ow) (count at_ seen : Usize) : Prop :=
  ∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
    QuietRowWf lwE s.clock row

theorem unvisitedQuietWf_step
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    {s s1 : Tcp M Bf Rn Rw Ow} {count at_ at1 seen seen1 : Usize}
    (hlt : seen.val < count.val) (hat : at_.val < count.val)
    (hseen1 : seen1.val = seen.val + 1) (hat1 : at1.val = at_.val + 1)
    (hclk : s.clock.val ≤ s1.clock.val)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (huv : UnvisitedQuietWf mem lwE s count at_ seen) :
    let nextAt : Usize := if at1 = count then 0#usize else at1
    nextAt.val < count.val ∧ UnvisitedQuietWf mem lwE s1 count nextAt seen1 := by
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
  have ⟨_, hds⟩ := cycDist_step_q count.val at_.val nextAt.val j.val hat hj hne_v hnv
  exact quietRowWf_mono (huv j row hj (by omega) hrow0) hclk

theorem walkRow_preserves_quiet_wf
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst}
    (clk : U64) (b : Bool) (r : conn.Conn Bf Rn) (hwf : QuietRowWf lwE clk r) :
    QuietRowWf lwE clk (TcpLayerTopTimersDeferred.walkRow b r) := by
  have burst := walkRow_preserves_wf clk b r hwf.burst
  cases b with
  | false => simpa only [TcpLayerTopTimersDeferred.walkRow, Bool.false_eq_true, ↓reduceIte] using hwf
  | true =>
    unfold TcpLayerTopTimersDeferred.walkRow at burst ⊢
    simp only [↓reduceIte] at burst ⊢
    unfold TcpLayerTopTimersDeferred.clrRow at burst ⊢
    by_cases deferred : ((r.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = true
    · simp only [deferred, ↓reduceIte] at burst ⊢
      exact ⟨burst, hwf.live_no_reset, hwf.tw_only, hwf.wake_eq, hwf.idle_exact,
        hwf.send_mss_le, hwf.tw_buf_zero, hwf.native_limits⟩
    · simpa only [deferred, Bool.false_eq_true, ↓reduceIte] using hwf

end QuietHost
end TcpLayerTopTimersQuiet
