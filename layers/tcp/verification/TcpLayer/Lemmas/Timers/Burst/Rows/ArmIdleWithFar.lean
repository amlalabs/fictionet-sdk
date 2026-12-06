import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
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
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.BackoffIdle
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Effect.Seq.Constants

/-! # `arm_idle` with its deadlines spelled out, for the burst measure

`arm_idle_spec_with_far` states the deadlines `arm_idle` sets, with `FAR` for a
timer that is off; `waiting_idle_rearm_owed` and `arm_idle_cache_bound` are what the
burst proofs read of it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open TcpLayerTopTimersBurstSent (sat_add_val timerReached_of_not timerReached_far timerReached_sat_add_pos)

namespace TcpLayerTopTimersBurstRows

/-! ## Helper arithmetic & timer lemmas -/

private theorem min64_val (a b c : U64) (h : seq.min64 a b = ok c) :
    c.val = min a.val b.val := by
  unfold seq.min64 at h
  split at h
  · rename_i hlt; obtain rfl := ok_inj h; have : a.val < b.val := hlt; omega
  · rename_i hge; obtain rfl := ok_inj h; have : ¬ a.val < b.val := hge; omega

private theorem max64_val (a b c : U64) (h : seq.max64 a b = ok c) :
    c.val = max a.val b.val := by
  unfold seq.max64 at h
  split at h
  · rename_i hlt; obtain rfl := ok_inj h; have : a.val < b.val := hlt; omega
  · rename_i hge; obtain rfl := ok_inj h; have : ¬ a.val < b.val := hge; omega

/-! ## 3. Exact `arm_idle` / `user_timeout_deadline` model (`IdleDeadlineOk`) -/

private theorem user_timeout_deadline_val {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (u : U64)
    (h : alive.Conn.user_timeout_deadline iR iM eR eM row = ok u) :
    u.val = utDeadline row := by
  have hfu : U64.max = seq.FAR.val := by
    rw [seq.FAR_val]; simp [U64.max, UScalar.max, U64.numBits]
  have hrest : ∀ (h_body : (if row.incarnation.send.max > row.incarnation.send.una then
          ok (core.num.U64.saturating_add row.incarnation.outstanding_since row.settings.user_timeout_ms)
        else
          if (row.settings.keep_alive_ms != seq.FAR && decide (row.incarnation.probes_unanswered ≥ 2#u8)) = true then do
            let by_idle ← lift (core.num.U64.saturating_add row.incarnation.last_heard row.settings.user_timeout_ms)
            let i ← conn.Conn.rto_ms iR iM eR eM row
            let by_rto ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from i)
            seq.max64 by_idle by_rto
          else ok seq.FAR) = ok u),
      u.val = if row.incarnation.send.una.val < row.incarnation.send.max.val then
          min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
        else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val then
          max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
            (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
        else seq.FAR.val := by
    intro h_body
    by_cases hgt : row.incarnation.send.una.val < row.incarnation.send.max.val
    · have hgt' : row.incarnation.send.max > row.incarnation.send.una := hgt
      simp only [hgt, hgt', ↓reduceIte] at h_body ⊢
      obtain rfl := ok_inj h_body; rw [sat_add_val, hfu]
    · have hngtv : ¬ (row.incarnation.send.max > row.incarnation.send.una) := hgt
      simp only [hgt, hngtv, ↓reduceIte] at h_body ⊢
      by_cases hka : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
      · have hka' : ((row.settings.keep_alive_ms != seq.FAR) && (row.incarnation.probes_unanswered >= 2#u8)) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact hka
        simp only [hka', ↓reduceIte, lift, bind_ok] at h_body
        split
        · obtain ⟨rto, hrto, h_body⟩ := bind_ok_inv h_body
          have hm := max64_val _ _ u h_body
          rw [hm, sat_add_val, sat_add_val, rto_ms_val iR iM eR eM row rto hrto, hfu]
        · exact absurd hka ‹_›
      · have hka' : ¬ (((row.settings.keep_alive_ms != seq.FAR) && (row.incarnation.probes_unanswered >= 2#u8)) = true) := by
          intro ht; apply hka; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ht; exact ht
        simp only [hka, hka', ↓reduceIte] at h_body ⊢
        obtain rfl := ok_inj h_body; rfl
  unfold alive.Conn.user_timeout_deadline at h
  unfold utDeadline
  by_cases hms : row.settings.user_timeout_ms = seq.FAR
  · simp only [hms, ↓reduceIte] at h ⊢; obtain rfl := ok_inj h; rfl
  · simp only [hms, ↓reduceIte] at h ⊢
    obtain ⟨b_cl, hcl, h⟩ := bind_ok_inv h
    have hcl_eq : b_cl = (match row.incarnation.state with | .Closed | .Listen | .TimeWait => true | _ => false) := by
      cases hs : row.incarnation.state <;> rw [hs] at hcl <;> exact (ok_inj hcl).symm
    subst hcl_eq
    cases hst : row.incarnation.state
    · simp only [hst, ↓reduceIte] at h ⊢; obtain rfl := ok_inj h; rfl
    · simp only [hst, ↓reduceIte] at h ⊢; obtain rfl := ok_inj h; rfl
    all_goals (
      first
      | (simp only [hst, ↓reduceIte] at h ⊢; obtain rfl := ok_inj h; rfl)
      | (simp only [hst, Bool.false_eq_true, ↓reduceIte] at h ⊢
         obtain ⟨b_ans, hans, h⟩ := bind_ok_inv h
         have hans_eq : b_ans = (match row.incarnation.probe_answered with | .Yes => true | .No => false) := by
           cases ha : row.incarnation.probe_answered <;> rw [ha] at hans <;> exact (ok_inj hans).symm
         rw [hans_eq] at h
         cases ha : row.incarnation.probe_answered with
         | No =>
           simp only [ha, reduceCtorEq, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
             and_false, false_and] at h ⊢
           exact hrest h
         | Yes =>
           simp only [ha, Bool.and_true, and_true] at h ⊢
           by_cases hwin : row.incarnation.send.window = 0#u64
           · simp only [hwin, true_and, decide_true, Bool.true_and] at h ⊢
             by_cases hgt : row.incarnation.send.iss.val < row.incarnation.send.una.val
             · have hgt' : row.incarnation.send.una > row.incarnation.send.iss := by simpa [UScalar.lt_equiv] using hgt
               simp only [hgt, hgt', decide_true, ↓reduceIte] at h ⊢
               obtain rfl := ok_inj h; rfl
             · have hngt' : ¬ (row.incarnation.send.una > row.incarnation.send.iss) := by simpa [UScalar.lt_equiv] using hgt
               simp only [hgt, hngt', decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
               exact hrest h
           · simp only [hwin, false_and, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
             exact hrest h))

theorem arm_idle_spec_with_far {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM row = ok row') :
    row'.incarnation.state = row.incarnation.state ∧
    row'.incarnation.cold_mask = row.incarnation.cold_mask ∧
    (row'.reopen = row.reopen ∧ row'.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
    row'.incarnation.probe_answered = row.incarnation.probe_answered ∧
    row'.reset = row.reset ∧
    row'.incarnation.isn = row.incarnation.isn ∧
    row'.incarnation.send = row.incarnation.send ∧
    row'.incarnation.resend = row.incarnation.resend ∧
    row'.incarnation.send_cold = row.incarnation.send_cold ∧
    row'.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed ∧
    row'.incarnation.ack_owed = row.incarnation.ack_owed ∧
    row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
    row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
    row'.incarnation.timers.ack = row.incarnation.timers.ack ∧
    row'.incarnation.keep_alive_at.val = kaDeadline row ∧
    row'.incarnation.user_timeout_at.val = utDeadline row ∧
    row'.incarnation.timers.idle.val = min (kaDeadline row) (utDeadline row) ∧
    row'.incarnation.rtt = row.incarnation.rtt ∧
    row'.incarnation.rtt_config = row.incarnation.rtt_config := by
  have hfu : U64.max = seq.FAR.val := by
    rw [seq.FAR_val]; simp [U64.max, UScalar.max, U64.numBits]
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨s, elig⟩, hss, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hst : s = row.incarnation.state ∧
      elig = (match row.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) := by
    cases hs : row.incarnation.state <;> rw [hs] at hss <;>
      exact ⟨(Prod.mk.inj (ok_inj hss)).1.symm, (Prod.mk.inj (ok_inj hss)).2.symm⟩
  obtain ⟨hs_eq, helig_eq⟩ := hst
  obtain ⟨ka0, hka0, h⟩ := bind_ok_inv h
  obtain ⟨bka, hbka, h⟩ := bind_ok_inv h
  obtain ⟨ka1, hka1, h⟩ := bind_ok_inv h
  obtain ⟨ut, hut, h⟩ := bind_ok_inv h
  obtain ⟨idle1, hidle1, h⟩ := bind_ok_inv h
  obtain ⟨t1, ht1, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  have ht1_f : t1.time_wait = row.incarnation.timers.time_wait ∧ t1.retransmit = row.incarnation.timers.retransmit ∧
      t1.ack = row.incarnation.timers.ack ∧ t1.idle = idle1 := by
    unfold conn.Timers.settle at ht1
    obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
    obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
    obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
    obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
    obtain rfl := ok_inj ht1
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hka1_val : ka1.val = kaDeadline row := by
    unfold kaDeadline
    have hbka_iff : bka = true ↔ row.incarnation.keep_alive_owed = conn.KeepAlive.Owed := by
      cases ho : row.incarnation.keep_alive_owed <;> rw [ho] at hbka <;> obtain rfl := ok_inj hbka <;> simp
    by_cases howed : row.incarnation.keep_alive_owed = conn.KeepAlive.Owed
    · have hb1 : bka = true := hbka_iff.2 howed
      simp only [hb1, ↓reduceIte] at hka1; obtain rfl := ok_inj hka1
      simp [howed]
    · have hb1 : bka = false := by
        cases h1 : bka with
        | false => rfl
        | true => exact absurd (hbka_iff.1 h1) howed
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hka1
      obtain rfl := ok_inj hka1
      split at hka0
      · rename_i hcond
        obtain rfl := ok_inj hka0
        have hskip' : row.settings.keep_alive_ms = seq.FAR ∨
            (match row.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false ∨
            row.incarnation.send.max ≠ row.incarnation.send.una ∨ row.incarnation.keep_alive_owed = conn.KeepAlive.Owed := by
          rw [← helig_eq]
          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
          rcases hcond with (h1 | h2) | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl (by cases elig with | false => rfl | true => exact absurd rfl h2))
          · exact Or.inr (Or.inr (Or.inl h3))
        cases state : row.incarnation.state <;> (try simp [state] at hskip' ⊢)
        all_goals
          intro finite empty notOwed
          rcases hskip' with far | flight | owed
          · exact (finite (congrArg UScalar.val far)).elim
          · exact (flight empty).elim
          · exact (notOwed owed).elim
      · rename_i hcond
        have hskip' : ¬ (row.settings.keep_alive_ms = seq.FAR ∨
            (match row.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false ∨
            row.incarnation.send.max ≠ row.incarnation.send.una ∨ row.incarnation.keep_alive_owed = conn.KeepAlive.Owed) := by
          rw [← helig_eq]; rintro (h1 | h2 | h3 | h4)
          · apply hcond; simp [h1]
          · apply hcond; simp [h2]
          · apply hcond; simp [h3]
          · exact howed h4
        simp only [lift, bind_ok] at hka0
        simp only [hskip', ↓reduceIte]
        by_cases hpr : row.incarnation.probes_unanswered > 0#u8
        · have hprv : 0 < row.incarnation.probes_unanswered.val := hpr
          simp only [hpr, hprv, ↓reduceIte] at hka0 ⊢
          obtain ⟨m, hinner, hka0⟩ := bind_ok_inv hka0
          obtain ⟨rto, hrto, hm0⟩ := bind_ok_inv hinner
          have hm := max64_val _ _ m hm0
          have hrto_v := rto_ms_val iR iM eR eM { row with incarnation.state := s } rto hrto
          by_cases hl : row.incarnation.last_keep_alive = seq.FAR
          · simp only [hl, ↓reduceIte] at hka0 ⊢
            obtain rfl := ok_inj hka0
            rw [hm, sat_add_val, sat_add_val, hrto_v, hfu]
            cases state : row.incarnation.state <;> (try simp [state] at hskip' ⊢) <;> (try simp [hskip'])
          · simp only [hl, ↓reduceIte, lift, bind_ok] at hka0 ⊢
            obtain ⟨rto2, hrto2, hka0⟩ := bind_ok_inv hka0
            have hrto2_v := rto_ms_val iR iM eR eM { row with incarnation.state := s } rto2 hrto2
            have hm2 := max64_val _ _ ka0 hka0
            rw [hm2, hm, sat_add_val, sat_add_val, sat_add_val, hrto_v, hrto2_v, hfu]
            cases state : row.incarnation.state <;> (try simp [state] at hskip' ⊢) <;> (try simp [hskip'])
        · have hprv : ¬ 0 < row.incarnation.probes_unanswered.val := hpr
          simp only [hpr, hprv, ↓reduceIte, bind_ok] at hka0 ⊢
          by_cases hl : row.incarnation.last_keep_alive = seq.FAR
          · simp only [hl, ↓reduceIte] at hka0 ⊢
            obtain rfl := ok_inj hka0
            rw [sat_add_val, hfu]
            cases state : row.incarnation.state <;> (try simp [state] at hskip' ⊢) <;> (try simp [hskip'])
          · simp only [hl, ↓reduceIte, lift, bind_ok] at hka0 ⊢
            obtain ⟨rto2, hrto2, hka0⟩ := bind_ok_inv hka0
            have hrto2_v := rto_ms_val iR iM eR eM { row with incarnation.state := s } rto2 hrto2
            have hm2 := max64_val _ _ ka0 hka0
            rw [hm2, sat_add_val, sat_add_val, hrto2_v, hfu]
            cases state : row.incarnation.state <;> (try simp [state] at hskip' ⊢) <;> (try simp [hskip'])
  have hut_val : ut.val = utDeadline row := by
    have hu := user_timeout_deadline_val iR iM eR eM { row with incarnation.state := s, incarnation.keep_alive_at := ka1 } ut hut
    subst hs_eq
    simpa [utDeadline] using hu
  have hidle_val : idle1.val = min (kaDeadline row) (utDeadline row) := by
    rw [min64_val _ _ _ hidle1, hka1_val, hut_val]
  exact ⟨hs_eq, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ht1_f.1, ht1_f.2.1, ht1_f.2.2.1, hka1_val, hut_val, by rw [ht1_f.2.2.2]; exact hidle_val, rfl, rfl⟩

/-- The rearm of `backoff_waiting_first` with the keep-alive owed exactly when its deadline,
with nothing owed, is reached: the idle timer stays past a clock it was past, and is reached
only if it was before. -/
theorem waiting_idle_rearm_owed {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (rtt : fictionet_core.rtt.Tcp) (retransmit now : U64)
    (ko : conn.KeepAlive)
    (old : row.timers.idle.val ≤ min (kaDeadline row) (utDeadline row))
    (grows : row.incarnation.rtt.rto.val ≤ rtt.rto.val)
    (hko : ko = conn.KeepAlive.Owed ↔
      (keepAliveDeadline ({ row with
          incarnation.rtt := rtt,
          incarnation.timers.retransmit := retransmit,
          incarnation.keep_alive_owed := conn.KeepAlive.No } : conn.Conn B E) ≤ now.val ∧
        keepAliveDeadline ({ row with
          incarnation.rtt := rtt,
          incarnation.timers.retransmit := retransmit,
          incarnation.keep_alive_owed := conn.KeepAlive.No } : conn.Conn B E) < seq.FAR.val))
    (run : alive.Conn.arm_idle iR iM eR eM
      { row with
        incarnation.rtt := rtt, incarnation.timers.retransmit := retransmit,
        incarnation.keep_alive_owed := ko } = ok after) :
    (now.val < seq.FAR.val → now.val < row.incarnation.timers.idle.val →
      now.val < after.incarnation.timers.idle.val) ∧
    timerReached after.incarnation.timers.idle now ≤ timerReached row.incarnation.timers.idle now := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, exactIdle, _, _⟩ :=
    arm_idle_spec_with_far iR iM eR eM _ after run
  have utLater : utDeadline row ≤ utDeadline ({ row with
      incarnation.rtt := rtt,
      incarnation.timers.retransmit := retransmit,
      incarnation.keep_alive_owed := ko } : conn.Conn B E) :=
    (idleDeadlines_mono_rto row rtt retransmit grows).2
  have kaCases : kaDeadline ({ row with
        incarnation.rtt := rtt,
        incarnation.timers.retransmit := retransmit,
        incarnation.keep_alive_owed := ko } : conn.Conn B E) = seq.FAR.val ∨
      ¬ (kaDeadline ({ row with
        incarnation.rtt := rtt,
        incarnation.timers.retransmit := retransmit,
        incarnation.keep_alive_owed := ko } : conn.Conn B E) ≤ now.val ∧
        kaDeadline ({ row with
        incarnation.rtt := rtt,
        incarnation.timers.retransmit := retransmit,
        incarnation.keep_alive_owed := ko } : conn.Conn B E) < seq.FAR.val) := by
    cases ko with
    | Owed =>
      left
      unfold kaDeadline
      simp
    | No =>
      right
      rw [TcpLayerTopTimersBurstHost.kaDeadline_eq_keepAliveDeadline]
      intro h
      have := hko.mpr h
      cases this
  have rowUt : row.incarnation.timers.idle.val ≤ utDeadline row := le_trans old (min_le_right _ _)
  rw [exactIdle]
  refine ⟨fun nonFar before => ?_, ?_⟩
  · rcases kaCases with h | h <;> omega
  · unfold timerReached
    split
    · rename_i reached
      have hB : row.incarnation.timers.idle.val < seq.FAR.val ∧
          row.incarnation.timers.idle.val ≤ now.val := by
        rcases kaCases with h | h <;> constructor <;> omega
      rw [ite_eq_left hB]
    · exact Nat.zero_le _

theorem arm_idle_cache_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (run : alive.Conn.arm_idle iR iM eR eM row = ok after) :
    after.timers.idle.val ≤ min (kaDeadline after) (utDeadline after) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, idleRead, _, _⟩ :=
    arm_idle_spec_with_far iR iM eR eM row after run
  obtain ⟨ka, ut, idle, wake, actual, _, _, _, _, _⟩ :=
    TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM row
  have same := ok_inj (run.symm.trans actual)
  rw [same] at idleRead ⊢
  change idle.val ≤ min (kaDeadline row) (utDeadline row)
  exact le_of_eq idleRead

end TcpLayerTopTimersBurstRows
