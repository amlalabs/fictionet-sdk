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
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstRows

/-!
# Phase 4 (`TcpLayerTopTimersBurstRows`): Single-row `burst` lemmas for `tick`, `plan_row`, `sent`, `offer`, and `choose_len`

Proves the per-row lexicographic `burst` monotonicity and strict decrease
theorems connecting `TcpLayerTopTimersBurst`'s 6-level `burst` measure to the
actual row operations called inside `Tcp.choose_len`, `Tcp.offer`,
`Tcp.write_chosen`, and `Tcp.unsent_chosen`:
- `check_fast_retrans_burst_le` (`arrive.Conn.check_fast_retrans_r1_r2`)
- `plan_row_burst_le` (`plan_row`: `seat_syn_iss` + `plan` + `build` / `hold`)
- `tick_burst_le` & `tick_if_not_deferred_burst_le` (`output.Conn.tick`)
- `sent_burst_lt` (`output.Conn.sent` on any `Plan` returned by `output.Conn.plan`)
-/

/-! ## Helper arithmetic & timer lemmas -/

private theorem sat_add_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  rw [core.num.U64.saturating_add_val_eq, Nat.min_comm]
  simp [U64.max]

private theorem timerReached_of_not (t clk : U64) (h : ¬ (t.val < seq.FAR.val ∧ t.val ≤ clk.val)) :
    timerReached t clk = 0 := by
  unfold timerReached; simp [h]

private theorem timerReached_far (clk : U64) : timerReached seq.FAR clk = 0 := by
  unfold timerReached; simp

private theorem timerReached_sat_add_pos (now d : U64) (hd : 0 < d.val) :
    timerReached (core.num.U64.saturating_add now d) now = 0 := by
  apply timerReached_of_not
  rw [sat_add_val, seq.FAR_val]
  have hmax : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
  intro ⟨h1, h2⟩
  omega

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

private theorem arm_idle_cache_bound {B E : Type}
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

/-! ## 4. `output.Conn.tick` and `tick_if_not_deferred` preserve `rowBurstLe` -/

theorem close_row_ticking_zero {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (clk : U64) (row row' : conn.Conn B E)
    (h : arrive.Conn.close_row iR iM eR eM row = ok row') :
    probeAnsBit row' ≤ probeAnsBit row ∧
    tickingCount clk row' = 0 ∧
    resetBit row' = resetBit row ∧
    (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
    row'.incarnation.state = conn.State.Closed ∧
    row'.incarnation.timers = conn.Timers.NONE := by
  obtain ⟨rs, row1, _, hcl, hrow1, hcm0, _, hftw, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM row
  rw [hcl] at h; obtain rfl := ok_inj h
  refine ⟨?_, ?_, ?_, hcm0, by rw [hrow1], by rw [hrow1]⟩
  · rw [hrow1]; unfold probeAnsBit; simp only [hftw, Bool.false_eq_true, ↓reduceIte]
    cases row.reopen.from_tw <;> simp
  · rw [hrow1] at hcm0 ⊢; unfold tickingCount; simp [hcm0, conn.Timers.NONE, timerReached_far]
  · rw [hrow1]; rfl

private theorem idle_due_burst {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (closed : Bool)
    (hnow : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (closed, row')) :
    probeAnsBit row' ≤ probeAnsBit row ∧
    (closed = true →
      tickingCount now row' = 0 ∧
      (timerReached row.incarnation.timers.idle now = 1 ∨ row.incarnation.state ≠ conn.State.Closed) ∧
      resetBit row' = resetBit row) ∧
    (closed = false →
      probeAnsBit row' = probeAnsBit row ∧
      row'.incarnation.rtt = row.incarnation.rtt ∧ row'.incarnation.rtt_config = row.incarnation.rtt_config ∧
      row'.incarnation.cold_mask = row.incarnation.cold_mask ∧ row'.incarnation.state = row.incarnation.state ∧
      (row'.reopen = row.reopen ∧ row'.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
      row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
      row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
      row'.incarnation.timers.ack = row.incarnation.timers.ack ∧
      timerReached row'.incarnation.timers.idle now = 0 ∧
      (timerReached row.incarnation.timers.idle now = 0 → row' = row) ∧
      row'.timers.idle.val ≤ min (kaDeadline row') (utDeadline row')) := by
  unfold alive.Conn.idle_due at h
  obtain ⟨b_pa, hb_pa, h⟩ := bind_ok_inv h
  have hb_pa_iff : b_pa = true ↔ row.incarnation.probe_answered = conn.Answered.Yes := by
    cases ha : row.incarnation.probe_answered <;> rw [ha] at hb_pa <;> obtain rfl := ok_inj hb_pa <;> simp
  obtain ⟨⟨s, b1⟩, hsb1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hst : s = row.incarnation.state ∧
      b1 = (match row.incarnation.state with | .Closed | .Listen | .TimeWait => true | _ => false) := by
    cases hs : row.incarnation.state <;> rw [hs] at hsb1 <;>
      exact ⟨(Prod.mk.inj (ok_inj hsb1)).1.symm, (Prod.mk.inj (ok_inj hsb1)).2.symm⟩
  obtain ⟨hs_eq, hb1_eq⟩ := hst
  subst hs_eq
  obtain ⟨i_el, _, h⟩ := bind_ok_inv h
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  have hb2_iff := reached_iff row.incarnation.user_timeout_at now b2 hb2
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  have hb3_iff := reached_iff row.incarnation.timers.idle now b3 hb3
  -- Shared continuation when user timeout triggers (`b2 || ut_at_far = true`).
  have hut_branch : ∀
      (htrig : (b2 || ((((((now = seq.FAR) && (row.settings.user_timeout_ms < seq.FAR)) && (¬ b1)) &&
        (¬ (((row.incarnation.send.window = 0#u64) && b_pa) && (row.incarnation.send.una > row.incarnation.send.iss)))) &&
        (row.incarnation.send.max > row.incarnation.send.una)) && (i_el >= row.settings.user_timeout_ms))) = true)
      (hbody : (if ((row.incarnation.send.window = 0#u64) && b_pa) && (row.incarnation.send.una > row.incarnation.send.iss) then (do
          let b4 ← seq.reached row.incarnation.keep_alive_at now
          let self1 ← (if b4 then alive.Conn.keep_alive_due iR iM eR eM
              { row with incarnation.state := row.incarnation.state, incarnation.outstanding_since := now } now
            else ok { row with incarnation.state := row.incarnation.state, incarnation.outstanding_since := now })
          let self2 ← alive.Conn.arm_idle iR iM eR eM self1
          ok (false, self2))
        else (do
          let cr ← (if row.incarnation.send.max > row.incarnation.send.una then ok conn.CloseReport.UserTimeout
            else ok conn.CloseReport.Aborted)
          let r ← ring.Ring.clear iR iM row.send_buffer
          let r1 ← ring.Ring.clear iR iM row.recv_buffer
          let r2 ← assemble.Runs.clear eR eM row.early
          let r3 ← assemble.Runs.clear eR eM row.sacked
          let self1 ← arrive.Conn.close_row iR iM eR eM
            { row with
              incarnation.state := row.incarnation.state, send_buffer := r,
              recv_buffer := r1, early := r2,
              reports := { row.reports with close := cr, pending := true }, sacked := r3 }
          ok (true, self1))) = ok (closed, row')),
      probeAnsBit row' ≤ probeAnsBit row ∧
      (closed = true →
        tickingCount now row' = 0 ∧
        (timerReached row.incarnation.timers.idle now = 1 ∨ row.incarnation.state ≠ conn.State.Closed) ∧
        resetBit row' = resetBit row) ∧
      (closed = false →
        probeAnsBit row' = probeAnsBit row ∧
        row'.incarnation.rtt = row.incarnation.rtt ∧ row'.incarnation.rtt_config = row.incarnation.rtt_config ∧
        row'.incarnation.cold_mask = row.incarnation.cold_mask ∧ row'.incarnation.state = row.incarnation.state ∧
      (row'.reopen = row.reopen ∧ row'.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
        row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
        row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
        row'.incarnation.timers.ack = row.incarnation.timers.ack ∧
        timerReached row'.incarnation.timers.idle now = 0 ∧
        (timerReached row.incarnation.timers.idle now = 0 → row' = row) ∧
      row'.timers.idle.val ≤ min (kaDeadline row') (utDeadline row')) := by
    intro htrig hbody
    split at hbody
    · rename_i hzwp
      have hzwp' : row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
          row.incarnation.send.iss.val < row.incarnation.send.una.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, hb_pa_iff, UScalar.lt_equiv] at hzwp
        exact ⟨hzwp.1.1, hzwp.1.2, hzwp.2⟩
      have hb2_true : b2 = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htrig
        rcases htrig with h1 | ⟨⟨⟨⟨⟨_, _⟩, _⟩, hnot⟩, _⟩, _⟩
        · exact h1
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hzwp
          exact absurd hzwp hnot
      have hut_r : row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val :=
        hb2_iff.1 hb2_true
      have ht1 : timerReached row.incarnation.timers.idle now = 1 := by
        have hm := hidle.1; unfold timerReached; simp; omega
      obtain ⟨b4, hb4, hbody⟩ := bind_ok_inv hbody
      have hb4_iff := reached_iff row.incarnation.keep_alive_at now b4 hb4
      obtain ⟨self1, hself1, hbody⟩ := bind_ok_inv hbody
      obtain ⟨self2, harm, hbody⟩ := bind_ok_inv hbody
      rcases Prod.mk.inj (ok_inj hbody) with ⟨rfl, rfl⟩
      have hka_res : self1.incarnation.state = row.incarnation.state ∧ self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
          (self1.reopen = row.reopen ∧ self1.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧ self1.incarnation.probe_answered = row.incarnation.probe_answered ∧
          self1.incarnation.timers = row.incarnation.timers ∧ self1.incarnation.send = row.incarnation.send ∧
          self1.settings.user_timeout_ms = row.settings.user_timeout_ms ∧
          self1.incarnation.rtt = row.incarnation.rtt ∧ self1.incarnation.rtt_config = row.incarnation.rtt_config ∧
          (b4 = true → kaDeadline self1 = seq.FAR.val) ∧
          (b4 = false → kaDeadline self1 = kaDeadline row) := by
        cases b4 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hself1
          obtain rfl := ok_inj hself1
          exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, (fun hc => by cases hc), (fun _ => rfl)⟩
        | true =>
          simp only [↓reduceIte] at hself1
          unfold alive.Conn.keep_alive_due at hself1
          obtain ⟨⟨s', elig⟩, hel_eq, hself1⟩ := bind_ok_inv hself1; simp only [uncurry_apply_pair] at hself1
          have hel : s' = row.incarnation.state ∧
              elig = (match row.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) := by
            cases hs : row.incarnation.state <;> rw [hs] at hel_eq <;>
              exact ⟨(Prod.mk.inj (ok_inj hel_eq)).1.symm, (Prod.mk.inj (ok_inj hel_eq)).2.symm⟩
          obtain ⟨hs'_eq, helig_eq⟩ := hel
          subst hs'_eq
          by_cases hcond : elig && (row.incarnation.send.max = row.incarnation.send.una)
          · simp only [hcond, ↓reduceIte] at hself1
            obtain rfl := ok_inj hself1
            exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
              (fun _ => by simp [kaDeadline]), (fun hc => by cases hc)⟩
          · simp only [hcond, ↓reduceIte] at hself1
            obtain rfl := ok_inj hself1
            refine ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => ?_), (fun hc => by cases hc)⟩
            unfold kaDeadline
            have hdisj : elig = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una := by
              cases he : elig with
              | false => exact Or.inl rfl
              | true => right; intro hm; apply hcond; simp [he, hm]
            rcases hdisj with h1 | h2
            · have ineligible := helig_eq.symm.trans h1
              cases state : row.incarnation.state <;> simp [state] at ineligible ⊢
            · simp [h2]
      obtain ⟨a1, a2, a3, a4, _, _, _, _, _, _, _, a12, a13, a14, _, _, a17, a18, a19⟩ :=
        arm_idle_spec_with_far iR iM eR eM self1 self2 harm
      have hut_far : utDeadline self1 = seq.FAR.val := by
        unfold utDeadline
        by_cases hms : self1.settings.user_timeout_ms = seq.FAR
        · simp [hms]
        · simp only [hms, ↓reduceIte]
          have hz1 : self1.incarnation.send.window = 0#u64 ∧ self1.incarnation.probe_answered = conn.Answered.Yes ∧
              self1.incarnation.send.iss.val < self1.incarnation.send.una.val := by
            rw [hka_res.2.2.2.2.2.1, hka_res.2.2.2.1]; exact hzwp'
          cases self1.incarnation.state <;> simp [hz1]
      have hidle_zero : timerReached self2.incarnation.timers.idle now = 0 := by
        apply timerReached_of_not
        rw [a17, hut_far]
        cases hb4_v : b4 with
        | true =>
          rw [hka_res.2.2.2.2.2.2.2.2.2.1 hb4_v, Nat.min_self]; omega
        | false =>
          rw [hka_res.2.2.2.2.2.2.2.2.2.2 hb4_v]
          have hnot_ka : ¬ (row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val) := by
            intro h1; have := hb4_iff.2 h1; rw [hb4_v] at this; cases this
          have hle_ka := hidle.2.1
          intro ⟨hlt1, hle1⟩
          have h1 : kaDeadline row < seq.FAR.val := by omega
          have h2 : kaDeadline row ≤ now.val := by omega
          exact hnot_ka ⟨by omega, by omega⟩
      have hpa_eq : probeAnsBit self2 = probeAnsBit row := by
        unfold probeAnsBit; rw [a3.1, hka_res.2.2.1.1, a4, hka_res.2.2.2.1]
      exact ⟨le_of_eq hpa_eq, (fun hc => by cases hc), (fun _ =>
        ⟨hpa_eq, a18.trans hka_res.2.2.2.2.2.2.2.1, a19.trans hka_res.2.2.2.2.2.2.2.2.1,
         a2.trans hka_res.2.1, a1.trans hka_res.1, ⟨a3.1.trans hka_res.2.2.1.1, a3.2.trans hka_res.2.2.1.2⟩,
         a12.trans (by rw [hka_res.2.2.2.2.1]), a13.trans (by rw [hka_res.2.2.2.2.1]),
         a14.trans (by rw [hka_res.2.2.2.2.1]), hidle_zero, (fun h0 => by omega), arm_idle_cache_bound iR iM eR eM _ _ harm⟩)⟩
    · obtain ⟨_, _, hbody⟩ := bind_ok_inv hbody
      obtain ⟨r, _, hbody⟩ := bind_ok_inv hbody
      obtain ⟨r1, _, hbody⟩ := bind_ok_inv hbody
      obtain ⟨r2, _, hbody⟩ := bind_ok_inv hbody
      obtain ⟨r3, _, hbody⟩ := bind_ok_inv hbody
      obtain ⟨self1, hclose, hbody⟩ := bind_ok_inv hbody
      rcases Prod.mk.inj (ok_inj hbody) with ⟨rfl, rfl⟩
      obtain ⟨c1, c2, c3, _, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ self1 hclose
      have hdisj : timerReached row.incarnation.timers.idle now = 1 ∨ row.incarnation.state ≠ conn.State.Closed := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htrig
        rcases htrig with hb2t | ⟨⟨⟨⟨⟨_, _⟩, hnb1⟩, _⟩, _⟩, _⟩
        · left
          have hut_r := hb2_iff.1 hb2t
          have hm := hidle.1; unfold timerReached; simp; omega
        · right; intro hcl; rw [hb1_eq, hcl] at hnb1; exact hnb1 rfl
      exact ⟨c1, (fun _ => ⟨c2, hdisj, c3⟩), (fun hc => by cases hc)⟩
  -- Shared continuation when `b3 = true` and `b2 || ut_at_far = false`.
  have hka_branch : ∀
      (hb3t : b3 = true)
      (hntrig : ¬ ((b2 || ((((((now = seq.FAR) && (row.settings.user_timeout_ms < seq.FAR)) && (¬ b1)) &&
        (¬ (((row.incarnation.send.window = 0#u64) && b_pa) && (row.incarnation.send.una > row.incarnation.send.iss)))) &&
        (row.incarnation.send.max > row.incarnation.send.una)) && (i_el >= row.settings.user_timeout_ms))) = true))
      (hbody : (do
          let b4 ← seq.reached row.incarnation.keep_alive_at now
          let self1 ← if b4 then alive.Conn.keep_alive_due iR iM eR eM { row with incarnation.state := row.incarnation.state } now
            else ok { row with incarnation.state := row.incarnation.state }
          let self2 ← alive.Conn.arm_idle iR iM eR eM self1
          ok (false, self2)) = ok (closed, row')),
      probeAnsBit row' ≤ probeAnsBit row ∧
      (closed = true →
        tickingCount now row' = 0 ∧
        (timerReached row.incarnation.timers.idle now = 1 ∨ row.incarnation.state ≠ conn.State.Closed) ∧
        resetBit row' = resetBit row) ∧
      (closed = false →
        probeAnsBit row' = probeAnsBit row ∧
        row'.incarnation.rtt = row.incarnation.rtt ∧ row'.incarnation.rtt_config = row.incarnation.rtt_config ∧
        row'.incarnation.cold_mask = row.incarnation.cold_mask ∧ row'.incarnation.state = row.incarnation.state ∧
      (row'.reopen = row.reopen ∧ row'.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
        row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
        row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
        row'.incarnation.timers.ack = row.incarnation.timers.ack ∧
        timerReached row'.incarnation.timers.idle now = 0 ∧
        (timerReached row.incarnation.timers.idle now = 0 → row' = row) ∧
      row'.timers.idle.val ≤ min (kaDeadline row') (utDeadline row')) := by
    intro hb3t hntrig hbody
    have hidle_reached : row.incarnation.timers.idle.val ≤ now.val ∧ row.incarnation.timers.idle.val < seq.FAR.val :=
      hb3_iff.1 hb3t
    have ht1 : timerReached row.incarnation.timers.idle now = 1 := by
      unfold timerReached; simp [hidle_reached.1, hidle_reached.2]
    have hnot_ut : ¬ (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) := by
      intro h1; apply hntrig; simp [hb2_iff.2 h1]
    have hka_reached : row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val := by
      have hm := hidle.1; omega
    obtain ⟨b4, hb4, hbody⟩ := bind_ok_inv hbody
    have hb4_true : b4 = true := (reached_iff row.incarnation.keep_alive_at now b4 hb4).2 hka_reached
    subst hb4_true
    simp only [↓reduceIte] at hbody
    obtain ⟨self1, hka_due, hbody⟩ := bind_ok_inv hbody
    obtain ⟨self2, harm, hbody⟩ := bind_ok_inv hbody
    rcases Prod.mk.inj (ok_inj hbody) with ⟨rfl, rfl⟩
    unfold alive.Conn.keep_alive_due at hka_due
    obtain ⟨⟨s', elig⟩, hel_eq, hka_due⟩ := bind_ok_inv hka_due; simp only [uncurry_apply_pair] at hka_due
    have hel : s' = row.incarnation.state ∧
        elig = (match row.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) := by
      cases hs : row.incarnation.state <;> rw [hs] at hel_eq <;>
        exact ⟨(Prod.mk.inj (ok_inj hel_eq)).1.symm, (Prod.mk.inj (ok_inj hel_eq)).2.symm⟩
    obtain ⟨hs'_eq, helig_eq⟩ := hel
    subst hs'_eq
    have hka1_props : self1.incarnation.state = row.incarnation.state ∧ self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
        (self1.reopen = row.reopen ∧ self1.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧ self1.incarnation.probe_answered = row.incarnation.probe_answered ∧
        self1.incarnation.timers = row.incarnation.timers ∧ self1.incarnation.rtt = row.incarnation.rtt ∧ self1.incarnation.rtt_config = row.incarnation.rtt_config ∧
        kaDeadline self1 = seq.FAR.val ∧
        utDeadline row ≤ utDeadline self1 := by
      by_cases hcond : elig && (row.incarnation.send.max = row.incarnation.send.una)
      · simp only [hcond, ↓reduceIte] at hka_due
        obtain rfl := ok_inj hka_due
        exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, by simp [kaDeadline],
          by unfold utDeadline; exact le_refl _⟩
      · simp only [hcond, ↓reduceIte] at hka_due
        obtain rfl := ok_inj hka_due
        refine ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · unfold kaDeadline
          have hdisj : elig = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una := by
            cases he : elig with
            | false => exact Or.inl rfl
            | true => right; intro hm; apply hcond; simp [he, hm]
          rcases hdisj with h1 | h2
          · have ineligible := helig_eq.symm.trans h1
            cases state : row.incarnation.state <;> simp [state] at ineligible ⊢
          · simp [h2]
        · unfold utDeadline
          by_cases hms : row.settings.user_timeout_ms = seq.FAR
          · simp [hms]
          · simp only [hms, ↓reduceIte]
            cases hst_r : row.incarnation.state
            · exact le_refl _
            · exact le_refl _
            all_goals (
              first
              | exact le_refl _
              | (by_cases h1 : row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
                    row.incarnation.send.iss.val < row.incarnation.send.una.val
                 · simp [h1]
                 · simp only [h1, ↓reduceIte]
                   by_cases h2 : row.incarnation.send.una.val < row.incarnation.send.max.val
                   · simp [h2]
                   · simp only [h2, ↓reduceIte]
                     split
                     · omega
                     · exact le_refl _))
    obtain ⟨a1, a2, a3, a4, _, _, _, _, _, _, _, a12, a13, a14, _, _, a17, a18, a19⟩ :=
      arm_idle_spec_with_far iR iM eR eM self1 self2 harm
    have hidle_zero : timerReached self2.incarnation.timers.idle now = 0 := by
      apply timerReached_of_not
      rw [a17, hka1_props.2.2.2.2.2.2.2.1]
      have hle_ut : row.incarnation.user_timeout_at.val ≤ utDeadline self1 :=
        le_trans hidle.2.2.1 hka1_props.2.2.2.2.2.2.2.2
      intro ⟨hlt1, hle1⟩
      have h1 : utDeadline self1 < seq.FAR.val := by omega
      have h2 : utDeadline self1 ≤ now.val := by omega
      exact hnot_ut ⟨by omega, by omega⟩
    have hpa_eq : probeAnsBit self2 = probeAnsBit row := by
      unfold probeAnsBit; rw [a3.1, hka1_props.2.2.1.1, a4, hka1_props.2.2.2.1]
    exact ⟨le_of_eq hpa_eq, (fun hc => by cases hc), (fun _ =>
      ⟨hpa_eq, a18.trans hka1_props.2.2.2.2.2.1, a19.trans hka1_props.2.2.2.2.2.2.1,
       a2.trans hka1_props.2.1, a1.trans hka1_props.1, ⟨a3.1.trans hka1_props.2.2.1.1, a3.2.trans hka1_props.2.2.1.2⟩,
       a12.trans (by rw [hka1_props.2.2.2.2.1]), a13.trans (by rw [hka1_props.2.2.2.2.1]),
       a14.trans (by rw [hka1_props.2.2.2.2.1]), hidle_zero, (fun h0 => by omega), arm_idle_cache_bound iR iM eR eM _ _ harm⟩)⟩
  cases hb3v : b3 with
  | true =>
    simp only [hb3v, ↓reduceIte] at h
    split at h
    · rename_i htrig; exact hut_branch htrig h
    · rename_i hntrig; exact hka_branch hb3v hntrig h
  | false =>
    simp only [hb3v, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i htrig
      exact hut_branch htrig h
    · rcases Prod.mk.inj (ok_inj h) with ⟨rfl, rfl⟩
      have ht0 : timerReached row.incarnation.timers.idle now = 0 :=
        timerReached_of_not _ _ (fun ⟨h1, h2⟩ => by have := hb3_iff.2 ⟨h2, h1⟩; rw [hb3v] at this; cases this)
      exact ⟨le_refl _, (fun hc => by cases hc),
        (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, ht0, (fun _ => rfl),
          hidle.1 ▸ min_le_min hidle.2.1 hidle.2.2.1⟩)⟩

private theorem retransmit_timeout_burst {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (cached : row.timers.idle.val ≤ min (kaDeadline row) (utDeadline row))
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok row') :
    probeAnsBit row' < probeAnsBit row ∨
    (probeAnsBit row' ≤ probeAnsBit row ∧
     ((tickingCount now row' = 0 ∧ (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
       row'.incarnation.state = conn.State.Closed ∧ row'.incarnation.timers = conn.Timers.NONE) ∨
      (row.incarnation.state = conn.State.SynReceived ∧ row'.incarnation.state = conn.State.Listen ∧
       (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
       row'.incarnation.timers = conn.Timers.NONE))) ∨
    (probeAnsBit row' = probeAnsBit row ∧
     row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val ∧
     row'.incarnation.state = row.incarnation.state ∧
     (row'.reopen = row.reopen ∧ row'.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
     row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
     timerReached row'.incarnation.timers.idle now ≤ timerReached row.incarnation.timers.idle now ∧
     row'.incarnation.timers.ack = row.incarnation.timers.ack ∧
     timerReached row'.incarnation.timers.retransmit now = 0) := by
  let before := TcpLayerTopTimersTickRto.clearLimitedTransmit row
  have cleared : conn.Conn.clear_limited_transmit iR iM eR eM row = ok before :=
    TcpLayerTopTimersTickRto.clearLimitedTransmit_run iR iM eR eM row
  have deferred : (before.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
    TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred row
  have expiry_floor {config : fictionet_core.rtt.TcpConfig} {est afterExpiry : fictionet_core.rtt.Tcp}
      {syn : Bool} (valid : (RttProofs.config config).Valid)
      (bounded : (RttProofs.tcp est).Bounded) (floor : 1000 ≤ config.minimum.val)
      (expired : fictionet_core.rtt.Tcp.expire config est syn = ok afterExpiry) :
      1000 ≤ afterExpiry.rto.val := by
    have estimate := RttProofs.tcp_expire_spec config est syn valid bounded
    rw [expired] at estimate
    have readback : RttProofs.tcp afterExpiry =
        RttSpec.FiniteTcp.expire ⟨RttProofs.config config, valid⟩ (RttProofs.tcp est) syn := by
      simpa using estimate
    rw [RttFacts.expire_eq] at readback
    change 1000 ≤ (RttProofs.tcp afterExpiry).rto
    rw [readback]
    dsimp only
    have floorStable : 1000 ≤ (RttProofs.config config).minimum := floor
    have clockLimit : 1000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
    cases cap : (RttProofs.config config).maximum with
    | none => simp only [cap]; omega
    | some value =>
      simp only [cap]
      have lower : (RttProofs.config config).minimum ≤ value := by
        have limits := valid.2.2
        simp [cap] at limits
        exact limits.1.trans limits.2.2
      omega
  have expiry_grows {after : fictionet_core.rtt.Tcp} {syn : Bool}
      (expired : fictionet_core.rtt.Tcp.expire row.rtt_config row.rtt syn = ok after) :
      row.rtt.rto.val ≤ after.rto.val := by
    have run := RttProofs.tcp_expire_spec row.rtt_config row.rtt syn hcfg hbnd
    rw [expired] at run
    have exactRtt : RttProofs.tcp after =
        RttSpec.FiniteTcp.expire ⟨RttProofs.config row.rtt_config, hcfg⟩ (RttProofs.tcp row.rtt) syn := by
      simpa using run
    have clock : row.rtt.rto.val ≤ RttSpec.clockLimit := hbnd.1
    change (RttProofs.tcp row.rtt).rto ≤ (RttProofs.tcp after).rto
    rw [exactRtt, RttFacts.expire_eq]
    dsimp only
    have backoff : (RttProofs.tcp row.rtt).rto ≤
        max (RttProofs.config row.rtt_config).minimum (2 * (RttProofs.tcp row.rtt).rto) := by
      apply le_trans _ (le_max_right _ _)
      rw [Nat.two_mul]
      exact Nat.le_add_right _ _
    cases maximum : (RttProofs.config row.rtt_config).maximum with
    | none => exact le_min clock backoff
    | some cap => exact le_min clock (le_min (hcap cap maximum) backoff)
  unfold output.Conn.retransmit_timeout at h
  rw [cleared, bind_ok] at h
  obtain ⟨since, _, h⟩ := bind_ok_inv h
  obtain ⟨elapsed, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨settings, r2⟩, select, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have settingsRead : settings = row.settings := by
    split at select <;> exact (Prod.mk.inj (ok_inj select)).1.symm
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨count, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨b1, advised, advOwed, settingsNow, reportsNow⟩, advice, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have adviceRead : (b1.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧ settingsNow = settings := by
    split at advice
    · obtain ⟨⟨mask, b, s, reports⟩, marked, tail⟩ := bind_ok_inv advice
      have same := ok_inj tail
      have sameMask : b1 = mask := ((Prod.mk.inj same).1).symm
      have sameSettings : settingsNow = s := (congrArg (fun v => v.2.2.2.1) same).symm
      rw [sameMask, sameSettings]
      split at marked
      · have h := ok_inj marked
        rw [← (Prod.mk.inj h).1]
        exact ⟨deferred, (congrArg (fun v => v.2.2.1) h).symm⟩
      · simp only [lift, bind_ok] at marked
        obtain ⟨_, _, marked⟩ := bind_ok_inv marked
        obtain ⟨_, _, marked⟩ := bind_ok_inv marked
        have h := ok_inj marked
        rw [← (Prod.mk.inj h).1]
        exact ⟨(or_cold_rx_deferred before.incarnation.cold_mask).trans deferred,
          (congrArg (fun v => v.2.2.1) h).symm⟩
    · have h := ok_inj advice
      rw [← (Prod.mk.inj h).1]
      exact ⟨deferred, (congrArg (fun v => v.2.2.2.1) h).symm⟩
  obtain ⟨hb1, settingsNowRead⟩ := adviceRead
  have sameSettings := settingsNowRead.trans settingsRead
  split at h
  · obtain ⟨⟨s, b3⟩, hsb3, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hst : s = row.incarnation.state ∧ b3 = (match row.incarnation.state with | .SynReceived => true | _ => false) := by
      cases hs : row.incarnation.state <;> rw [show before.incarnation.state = _ from hs] at hsb3 <;>
        exact ⟨(Prod.mk.inj (ok_inj hsb3)).1.symm, (Prod.mk.inj (ok_inj hsb3)).2.symm⟩
    obtain ⟨hs_eq, hb3_eq⟩ := hst
    subst hs_eq
    obtain ⟨hasSaved, savedRun, h⟩ := bind_ok_inv h
    split at h
    · rename_i hrtw
      have savedFlag : hasSaved = true := by simp only [Bool.and_eq_true] at hrtw; exact hrtw.2
      have hftw : row.reopen.from_tw = true := by
        simp only [Bool.and_eq_true] at hrtw; exact hrtw.1.2
      have actualSaved : ∃ saved, row.reopen.saved = some saved := by
        subst hasSaved
        unfold conn.ReopenState.has_saved at savedRun
        change (match row.reopen.saved with | none => _ | some _ => _) = _ at savedRun
        cases present : row.reopen.saved with
        | none => simp [present] at savedRun
        | some sv => exact ⟨sv, rfl⟩
      obtain ⟨saved, present⟩ := actualSaved
      let restoring : conn.Conn B E := { before with
        incarnation.state := row.incarnation.state,
        incarnation.cold_mask := b1,
        incarnation.retrans.retransmissions := count,
        incarnation.retrans.r1_advised := advised,
        incarnation.retrans.negative_advice_owed := advOwed,
        settings := settingsNow,
        reports := reportsNow }
      obtain ⟨mask, hspec, _⟩ :=
        TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM restoring saved present
      unfold arrive.Conn.restore_time_wait_at at h
      erw [hspec, bind_ok] at h
      obtain ⟨b4, _, h⟩ := bind_ok_inv h
      let restored : conn.Conn B E :=
        { TcpLayerTopTimersTickRto.timeWaitRestoreRow restoring saved with
          incarnation.cold_mask := mask, changed := true }
      have hpa_lt : probeAnsBit restored < probeAnsBit row := by
        unfold restored probeAnsBit TcpLayerTopTimersTickRto.timeWaitRestoreRow
        simp only [conn.ReopenState.NONE, hftw, Bool.false_eq_true, ↓reduceIte]
        cases saved.probe_answered <;> cases row.incarnation.probe_answered <;> decide
      split at h
      · obtain ⟨c1, _, _, _, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ row' h
        exact Or.inl (Nat.lt_of_le_of_lt c1 hpa_lt)
      · obtain rfl := ok_inj h
        exact Or.inl hpa_lt
    · obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
      have hb4_eq : b4 = (match row.incarnation.state with | .SynReceived => true | _ => false) := by
        cases hs : row.incarnation.state <;> rw [show before.incarnation.state = _ from hs] at hb4 <;> exact (ok_inj hb4).symm
      obtain ⟨⟨o, b5⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · rename_i hlsn
        have hsr : row.incarnation.state = conn.State.SynReceived := by
          simp only [Bool.and_eq_true] at hlsn
          rw [hb4_eq] at hlsn
          cases hs : row.incarnation.state <;> simp [hs] at hlsn
          rfl
        obtain ⟨rs, row1, _, hspec, hrow1, hcm0, _, hftw, _⟩ :=
          TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM _
        rw [hspec] at h; obtain rfl := ok_inj h
        right; left
        refine ⟨?_, Or.inr ⟨hsr, by rw [hrow1], hcm0, by rw [hrow1]⟩⟩
        rw [hrow1]; unfold probeAnsBit; simp only [hftw, Bool.false_eq_true, ↓reduceIte]
        have sameProbe : before.incarnation.probe_answered = row.incarnation.probe_answered := rfl
        rw [sameProbe]
        cases row.reopen.from_tw <;> simp
      · obtain ⟨r1, _, h⟩ := bind_ok_inv h
        obtain ⟨r3, _, h⟩ := bind_ok_inv h
        obtain ⟨r4, _, h⟩ := bind_ok_inv h
        obtain ⟨r5, _, h⟩ := bind_ok_inv h
        obtain ⟨c1, c2, _, c4, c5, c6⟩ := close_row_ticking_zero iR iM eR eM now _ row' h
        exact Or.inr (Or.inl ⟨c1, Or.inl ⟨c2, c4, c5, c6⟩⟩)
  · split at h
    · obtain ⟨ecn, _, h⟩ := bind_ok_inv h
      obtain ⟨estimate, expired, h⟩ := bind_ok_inv h
      obtain ⟨rto, readRto, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok, sameSettings] at h
      let marked : conn.Conn B E := { before with
        incarnation.cold_mask := b1
        incarnation.retrans.retransmissions := count
        incarnation.retrans.r1_advised := advised
        incarnation.retrans.negative_advice_owed := advOwed
        incarnation.ecn.reduced_until := ecn
        incarnation.congestion.recover := before.incarnation.send.una
        reports := reportsNow }
      let deadline := core.num.U64.saturating_add now rto
      let backed : conn.Conn B E :=
        { marked with
          incarnation.rtt := estimate, incarnation.timers.retransmit := deadline,
          incarnation.keep_alive_owed := conn.KeepAlive.No }
      have floor := expiry_floor hcfg hbnd hmin expired
      have positive := rto_ms_pos iR iM eR eM _ rto floor readRto
      have retry := timerReached_sat_add_pos now rto positive
      change (do
        let active ← alive.Conn.idle_on iR iM eR eM backed
        if active then do
          let s1 ← alive.Conn.arm_idle iR iM eR eM backed
          let b1 ← seq.reached s1.incarnation.keep_alive_at now
          if b1 then do
            let s2 ← alive.Conn.keep_alive_due iR iM eR eM s1 now
            alive.Conn.arm_idle iR iM eR eM s2
          else ok s1
        else ok backed) = ok row' at h
      obtain ⟨active, _, finish⟩ := bind_ok_inv h
      cases active with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at finish
        obtain rfl := ok_inj finish
        exact Or.inr (Or.inr ⟨rfl, hb1, rfl, ⟨rfl, rfl⟩, rfl, le_refl _, rfl, retry⟩)
      | true =>
        simp only [↓reduceIte] at finish
        obtain ⟨ko, hko, armed⟩ :=
          TcpLayerTopTimersBackoffIdle.backoff_idle_tail iR iM eR eM backed row' now rfl finish
        have grows : marked.rtt.rto.val ≤ estimate.rto.val := expiry_grows expired
        have cached' : marked.timers.idle.val ≤ min (kaDeadline marked) (utDeadline marked) := cached
        have idle := (waiting_idle_rearm_owed iR iM eR eM marked row' estimate deadline now ko
          cached' grows hko armed).2
        obtain ⟨state, cold, reopen, probe, _, _, _, _, _, _, _, tw, retransmit, ack, _, _, _, _, _⟩ :=
          arm_idle_spec_with_far iR iM eR eM _ row' armed
        exact Or.inr (Or.inr ⟨by unfold probeAnsBit; rw [reopen.1, probe], by rw [cold]; exact hb1,
          state, reopen, tw, idle, ack, by rw [retransmit]; exact retry⟩)
    · obtain ⟨r1, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨i1, i2⟩, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨a, c, b3, c1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨self1, href, h⟩ := bind_ok_inv h
      obtain ⟨hm_eq, hcm_def⟩ := refresh_cold_mask_spec iR iM eR eM _ self1 href
      obtain ⟨t, ht, h⟩ := bind_ok_inv h
      obtain ⟨i3, _, h⟩ := bind_ok_inv h
      obtain ⟨i4, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain rfl := ok_inj h
      have ht_ge : 1000 ≤ t.rto.val := expiry_floor
        (config := self1.incarnation.rtt_config) (est := self1.incarnation.rtt)
        (by rw [hm_eq]; exact hcfg) (by rw [hm_eq]; exact hbnd) (by rw [hm_eq]; exact hmin) ht
      have hi5_pos : 0 < i5.val := rto_ms_pos iR iM eR eM _ i5 ht_ge hi5
      exact Or.inr (Or.inr ⟨by unfold probeAnsBit; rw [hm_eq], hcm_def.trans hb1, by rw [hm_eq], ⟨by rw [hm_eq], by rw [hm_eq]⟩,
        by rw [hm_eq], by rw [hm_eq], by rw [hm_eq],
        timerReached_sat_add_pos now i5 hi5_pos⟩)

theorem tick_body_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now i_now : U64) (row row' : conn.Conn B E) (tw_due : Bool)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hka_le : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (htw_iff : tw_due = true ↔ row.incarnation.state = .TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true)))
    (h : (if tw_due then
            arrive.Conn.close_row iR iM eR eM
              { row with owes := true, now := i_now, reports := { row.reports with close := conn.CloseReport.Normal, pending := true } }
          else do
            let (b1, self1) ← alive.Conn.idle_due iR iM eR eM { row with owes := true, now := i_now } now
            if b1 then ok self1
            else do
              let b2 ← seq.reached self1.incarnation.timers.retransmit now
              let self2 ← if b2 then
                  if (decide (self1.incarnation.send.max = self1.incarnation.send.una) &&
                      self1.incarnation.ecn.timer_hold) = true then do
                    let (fh, pending) ← match self1.incarnation.retrans.first_handoff with
                      | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
                      | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
                    let deadline ← if pending then do
                        let rto ← conn.Conn.rto_ms iR iM eR eM
                          { self1 with
                                       incarnation.retrans.first_handoff := fh,
                                       incarnation.ecn.timer_hold := false }
                        ok (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto)
                      else ok seq.FAR
                    let due ← seq.reached deadline now
                    let reduced ← if (decide (¬ pending = true) || due) = true
                      then self1.incarnation.send.data_end else ok self1.incarnation.ecn.reduced_until
                    let ready ← conn.Conn.refresh_cold_mask iR iM eR eM
                      { self1 with
                                   incarnation.timers.retransmit := deadline,
                                   incarnation.retrans.first_handoff := fh,
                                   incarnation.ecn := { self1.incarnation.ecn with reduced_until := reduced, timer_hold := false } }
                    if due then output.Conn.retransmit_timeout iR iM eR eM ready now else ok ready
                  else output.Conn.retransmit_timeout iR iM eR eM self1 now
                else ok self1
              let b3 ← seq.reached self2.incarnation.timers.ack now
              let (b4, i1) ← if b3 then ok (true, seq.FAR) else ok (self2.incarnation.ack_owed, self2.incarnation.timers.ack)
              let b5 ← seq.reached self2.incarnation.timers.persist now
              let i2 ← conn.Conn.unsent iR iM eR eM { self2 with incarnation.ack_owed := b4, incarnation.timers := { self2.incarnation.timers with ack := i1 } }
              let (s, b6) ← match self2.incarnation.state with
                | conn.State.Closed => ok (conn.State.Closed, false)
                | conn.State.Listen => ok (conn.State.Listen, false)
                | conn.State.SynSent => ok (conn.State.SynSent, true)
                | conn.State.SynReceived => ok (conn.State.SynReceived, true)
                | conn.State.Established => ok (conn.State.Established, false)
                | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                | conn.State.Closing => ok (conn.State.Closing, false)
                | conn.State.LastAck => ok (conn.State.LastAck, false)
                | conn.State.TimeWait => ok (conn.State.TimeWait, false)
              let i3 ← if b5 && (((i2 = 0#u64) || (self2.incarnation.send.max != self2.incarnation.send.una)) || b6)
                then ok seq.FAR else ok self2.incarnation.timers.persist
              let t ← conn.Timers.settle { self2.incarnation.timers with persist := i3, ack := i1 }
              ok { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t }) = ok row') :
    rowBurstLe now row row' := by
  cases tw_due with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨c1, c2, _, _, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ row' h
    have c1' : probeAnsBit row' ≤ probeAnsBit row := c1
    by_cases hlt : probeAnsBit row' < probeAnsBit row
    · exact Or.inl hlt
    have heq : probeAnsBit row' = probeAnsBit row := by omega
    have hpos : 0 < tickingCount now row := by
      obtain ⟨hst, htw | ⟨hfar, htwf⟩⟩ := htw_iff.1 rfl
      · unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, ↓reduceIte]
        have : timerReached row.incarnation.timers.time_wait now = 1 := by unfold timerReached; simp [htw.1, htw.2]
        omega
      · unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, hst, ↓reduceIte]
        omega
    exact Or.inr ⟨heq, Or.inl (by omega)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨b1, self1⟩, hidle_due, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨id_p, id_cl, id_nc⟩ := idle_due_burst iR iM eR eM now { row with owes := true, now := i_now }
      self1 b1 hka_le hidle hidle_due
    have id_p' : probeAnsBit self1 ≤ probeAnsBit row := id_p
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain rfl := ok_inj h
      obtain ⟨hc0, hdisj, _⟩ := id_cl rfl
      by_cases hlt : probeAnsBit self1 < probeAnsBit row
      · exact Or.inl hlt
      have heq : probeAnsBit self1 = probeAnsBit row := by omega
      have hpos : 0 < tickingCount now row := by
        unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, ↓reduceIte]
        rcases hdisj with ht1 | hne
        · have : timerReached row.incarnation.timers.idle now = 1 := ht1; omega
        · have hne' : row.incarnation.state ≠ conn.State.Closed := hne
          cases hs : row.incarnation.state with
          | Closed => exact absurd hs hne'
          | _ => dsimp only; omega
      exact Or.inr ⟨heq, Or.inl (by omega)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨id_peq, s1_rtt, s1_rcfg, s1_cm, s1_st, s1_reo, s1_tw, s1_ret, s1_ack, s1_id0, s1_eq, s1_cached⟩ := id_nc rfl
      have id_peq' : probeAnsBit self1 = probeAnsBit row := id_peq
      obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
      obtain ⟨self2, hself2, h⟩ := bind_ok_inv h
      obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
      obtain ⟨⟨b4, i1⟩, hb4, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨b5, _, h⟩ := bind_ok_inv h
      obtain ⟨i2, _, h⟩ := bind_ok_inv h
      have hst2 : ∃ s b6, (match self2.incarnation.state with
          | .Closed => ok (conn.State.Closed, false)
          | .Listen => ok (conn.State.Listen, false)
          | .SynSent => ok (conn.State.SynSent, true)
          | .SynReceived => ok (conn.State.SynReceived, true)
          | .Established => ok (conn.State.Established, false)
          | .FinWait1 => ok (conn.State.FinWait1, false)
          | .FinWait2 => ok (conn.State.FinWait2, false)
          | .CloseWait => ok (conn.State.CloseWait, false)
          | .Closing => ok (conn.State.Closing, false)
          | .LastAck => ok (conn.State.LastAck, false)
          | .TimeWait => ok (conn.State.TimeWait, false)) = ok (s, b6) ∧ s = self2.incarnation.state := by
        cases self2.incarnation.state <;> exact ⟨_, _, rfl, rfl⟩
      obtain ⟨s, b6, hss2, hs2_eq⟩ := hst2
      rw [hss2, bind_ok] at h; simp only [uncurry_apply_pair] at h
      obtain ⟨i3, _, h⟩ := bind_ok_inv h
      obtain ⟨t, ht, h⟩ := bind_ok_inv h
      obtain rfl := ok_inj h
      have ht_f : t.time_wait = self2.incarnation.timers.time_wait ∧ t.idle = self2.incarnation.timers.idle ∧
          t.retransmit = self2.incarnation.timers.retransmit ∧ t.ack = i1 := by
        unfold conn.Timers.settle at ht
        obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain rfl := ok_inj ht
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hi1_le : timerReached i1 now ≤ timerReached self2.incarnation.timers.ack now ∧
          (b3 = true → timerReached i1 now = 0 ∧ timerReached self2.incarnation.timers.ack now = 1) ∧
          (b3 = false → i1 = self2.incarnation.timers.ack ∧ b4 = self2.incarnation.ack_owed) := by
        cases b3 with
        | true =>
          simp only [↓reduceIte] at hb4
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb4)
          have hr := (reached_iff self2.incarnation.timers.ack now true hb3).1 rfl
          have ht1 : timerReached self2.incarnation.timers.ack now = 1 := by unfold timerReached; simp [hr.1, hr.2]
          exact ⟨by rw [timerReached_far]; exact Nat.zero_le _,
            fun _ => ⟨timerReached_far now, ht1⟩, fun hc => by cases hc⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hb4
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb4)
          exact ⟨le_refl _, (fun hc => by cases hc), (fun _ => ⟨rfl, rfl⟩)⟩
      -- Analyze `b2` (retransmit) and `timerReached row.incarnation.timers.idle now`
      have hself2_props :
          probeAnsBit self2 < probeAnsBit self1 ∨
          (probeAnsBit self2 ≤ probeAnsBit self1 ∧
           (((self2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
             self2.incarnation.state = .Closed ∧ self2.incarnation.timers = conn.Timers.NONE ∧
             timerReached row.incarnation.timers.retransmit now = 1) ∨
            (row.incarnation.state = .SynReceived ∧ self2.incarnation.state = .Listen ∧
             (self2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
             self2.incarnation.timers = conn.Timers.NONE ∧
             timerReached row.incarnation.timers.retransmit now = 1))) ∨
          (probeAnsBit self2 = probeAnsBit self1 ∧
           (self2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
           self2.incarnation.state = row.incarnation.state ∧
           (self2.reopen = row.reopen ∧ self2.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
           self2.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
           timerReached self2.incarnation.timers.idle now = 0 ∧
           self2.incarnation.timers.ack = row.incarnation.timers.ack ∧
           timerReached self2.incarnation.timers.retransmit now ≤ timerReached row.incarnation.timers.retransmit now ∧
           (b2 = true → timerReached self2.incarnation.timers.retransmit now = 0 ∧ timerReached row.incarnation.timers.retransmit now = 1) ∧
           (b2 = false → self2 = self1)) := by
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hself2
          obtain rfl := ok_inj hself2
          exact Or.inr (Or.inr ⟨rfl, by rw [s1_cm]; exact hnodef, s1_st, s1_reo, s1_tw, s1_id0, s1_ack,
            by rw [s1_ret], (fun hc => by cases hc), (fun _ => rfl)⟩)
        | true =>
          simp only [↓reduceIte] at hself2
          have hret1 : timerReached row.incarnation.timers.retransmit now = 1 := by
            have hr := (reached_iff self1.incarnation.timers.retransmit now true hb2).1 rfl
            rw [s1_ret] at hr; unfold timerReached; simp [hr.1, hr.2]
          by_cases held : (decide (self1.incarnation.send.max = self1.incarnation.send.una) &&
              self1.incarnation.ecn.timer_hold) = true
          swap
          · simp only [held, ↓reduceIte] at hself2
            have hs1_cfg : (RttProofs.config self1.incarnation.rtt_config).Valid ∧
                (RttProofs.tcp self1.incarnation.rtt).Bounded ∧ 1000 ≤ self1.incarnation.rtt_config.minimum.val := by
              rw [s1_rtt, s1_rcfg]; exact ⟨hcfg, hbnd, hmin⟩
            have hs1_cap (cap : Nat)
                (configured : (RttProofs.config self1.rtt_config).maximum = some cap) :
                self1.rtt.rto.val ≤ cap := by
              change (RttProofs.config self1.incarnation.rtt_config).maximum = some cap at configured
              change self1.incarnation.rtt.rto.val ≤ cap
              rw [s1_rcfg] at configured
              rw [s1_rtt]
              exact hcap cap configured
            rcases retransmit_timeout_burst iR iM eR eM now self1 self2
                hs1_cfg.1 hs1_cfg.2.1 hs1_cfg.2.2 hs1_cap s1_cached hself2 with
              hlt | ⟨hle, ⟨_, hcm0, hcl0, htim0⟩ | ⟨hsr, hlsn, hcm0, htim0⟩⟩ |
                ⟨rp, rcm, rst, rreo, rtw, rid, rack, rret0⟩
            · exact Or.inl hlt
            · exact Or.inr (Or.inl ⟨hle, Or.inl ⟨hcm0, hcl0, htim0, hret1⟩⟩)
            · exact Or.inr (Or.inl ⟨hle, Or.inr ⟨s1_st.symm.trans hsr, hlsn, hcm0, htim0, hret1⟩⟩)
            · exact Or.inr (Or.inr ⟨rp, by rw [rcm, s1_cm]; exact hnodef, rst.trans s1_st, ⟨rreo.1.trans s1_reo.1, rreo.2.trans s1_reo.2⟩,
                rtw.trans s1_tw, Nat.eq_zero_of_le_zero (s1_id0 ▸ rid), rack.trans s1_ack,
                by rw [rret0]; exact Nat.zero_le _, (fun _ => ⟨rret0, hret1⟩), (fun hc => by cases hc)⟩)
          · -- The hold release restores a retained deadline and runs it when due.
            simp only [held, ↓reduceIte] at hself2
            obtain ⟨⟨fh, pending⟩, _, hself2⟩ := bind_ok_inv hself2
            simp only [uncurry_apply_pair] at hself2
            obtain ⟨deadline, _, hself2⟩ := bind_ok_inv hself2
            obtain ⟨due, hdue, hself2⟩ := bind_ok_inv hself2
            obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
            obtain ⟨ready, hready, hself2⟩ := bind_ok_inv hself2
            obtain ⟨hm_eq, hcm⟩ := refresh_cold_mask_spec iR iM eR eM _ ready hready
            have readyDeadline : ready.incarnation.timers.retransmit = deadline := by rw [hm_eq]
            have readyDue : seq.reached ready.incarnation.timers.retransmit now = ok due := by
              rwa [readyDeadline]
            cases due with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hself2
              obtain rfl := ok_inj hself2
              have waiting : timerReached ready.incarnation.timers.retransmit now = 0 := by
                apply timerReached_of_not
                intro hr
                have := (reached_iff _ now false readyDue).2 ⟨hr.2, hr.1⟩
                cases this
              exact Or.inr (Or.inr ⟨by unfold probeAnsBit; rw [hm_eq], by rw [hcm, s1_cm]; exact hnodef,
                by rw [hm_eq]; exact s1_st, by rw [hm_eq]; exact s1_reo,
                by rw [hm_eq]; exact s1_tw, by rw [hm_eq]; exact s1_id0,
                by rw [hm_eq]; exact s1_ack, by rw [waiting]; exact Nat.zero_le _,
                (fun _ => ⟨waiting, hret1⟩), (fun hc => by cases hc)⟩)
            | true =>
              simp only [↓reduceIte] at hself2
              have hr_cfg : (RttProofs.config ready.incarnation.rtt_config).Valid ∧
                  (RttProofs.tcp ready.incarnation.rtt).Bounded ∧
                  1000 ≤ ready.incarnation.rtt_config.minimum.val := by
                rw [hm_eq]; exact ⟨s1_rcfg ▸ hcfg, s1_rtt ▸ hbnd, s1_rcfg ▸ hmin⟩
              have hr_cap (cap : Nat)
                  (configured : (RttProofs.config ready.rtt_config).maximum = some cap) :
                  ready.rtt.rto.val ≤ cap := by
                change (RttProofs.config ready.incarnation.rtt_config).maximum = some cap at configured
                change ready.incarnation.rtt.rto.val ≤ cap
                rw [hm_eq] at configured ⊢
                change (RttProofs.config self1.incarnation.rtt_config).maximum = some cap at configured
                change self1.incarnation.rtt.rto.val ≤ cap
                rw [s1_rcfg] at configured
                rw [s1_rtt]
                exact hcap cap configured
              have hr_cached : ready.timers.idle.val ≤ min (kaDeadline ready) (utDeadline ready) := by
                rw [hm_eq]; exact s1_cached
              rcases retransmit_timeout_burst iR iM eR eM now ready self2
                  hr_cfg.1 hr_cfg.2.1 hr_cfg.2.2 hr_cap hr_cached hself2 with
                hlt | ⟨hle, ⟨_, hcm0, hcl0, htim0⟩ | ⟨hsr, hlsn, hcm0, htim0⟩⟩ |
                  ⟨rp, rcm, rst, rreo, rtw, rid, rack, rret0⟩
              · have hp : probeAnsBit ready = probeAnsBit self1 := by unfold probeAnsBit; rw [hm_eq]
                exact Or.inl (hp ▸ hlt)
              · have hp : probeAnsBit ready = probeAnsBit self1 := by unfold probeAnsBit; rw [hm_eq]
                exact Or.inr (Or.inl ⟨hp ▸ hle, Or.inl ⟨hcm0, hcl0, htim0, hret1⟩⟩)
              · have hp : probeAnsBit ready = probeAnsBit self1 := by unfold probeAnsBit; rw [hm_eq]
                have hrs : ready.incarnation.state = self1.incarnation.state := by rw [hm_eq]
                exact Or.inr (Or.inl ⟨hp ▸ hle,
                  Or.inr ⟨s1_st.symm.trans (hrs.symm.trans hsr), hlsn, hcm0, htim0, hret1⟩⟩)
              · have hp : probeAnsBit ready = probeAnsBit self1 := by unfold probeAnsBit; rw [hm_eq]
                have hrs : ready.incarnation.state = self1.incarnation.state := by rw [hm_eq]
                have hrr : ready.reopen = self1.reopen ∧
                    ready.incarnation.tw_at_far = self1.incarnation.tw_at_far := by rw [hm_eq]; exact ⟨rfl, rfl⟩
                have hrtw : ready.incarnation.timers.time_wait = self1.incarnation.timers.time_wait := by
                  rw [hm_eq]
                have hrid : ready.incarnation.timers.idle = self1.incarnation.timers.idle := by rw [hm_eq]
                have hrack : ready.incarnation.timers.ack = self1.incarnation.timers.ack := by rw [hm_eq]
                exact Or.inr (Or.inr ⟨rp.trans hp, by rw [rcm, hcm, s1_cm]; exact hnodef,
                  rst.trans (hrs.trans s1_st),
                  ⟨rreo.1.trans (hrr.1.trans s1_reo.1), rreo.2.trans (hrr.2.trans s1_reo.2)⟩,
                  rtw.trans (hrtw.trans s1_tw), Nat.eq_zero_of_le_zero (by have bound := rid; rw [hrid, s1_id0] at bound; exact bound),
                  rack.trans (hrack.trans s1_ack),
                  by rw [rret0]; exact Nat.zero_le _, (fun _ => ⟨rret0, hret1⟩), (fun hc => by cases hc)⟩)
      -- Combine `self2` and `ack` (`b3`)
      rcases hself2_props with hpa_lt | ⟨hpa_le, hcl2 | hlsn2⟩ |
          ⟨hp2, hcm2, hst2_eq, hreo2, htw2, hid2, hack2, hret2_le, hret2_t, hret2_f⟩
      · exact Or.inl (by change probeAnsBit self2 < probeAnsBit row; rw [← id_peq']; exact hpa_lt)
      · obtain ⟨hcm2, hst2_cl, htim2, hret1⟩ := hcl2
        have hpa_le' : probeAnsBit self2 ≤ probeAnsBit row := le_trans hpa_le (le_of_eq id_peq')
        by_cases hlt : probeAnsBit self2 < probeAnsBit row
        · exact Or.inl hlt
        have heq : probeAnsBit { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t } = probeAnsBit row := by
          change probeAnsBit self2 = probeAnsBit row; omega
        have htc_out : tickingCount now { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t } = 0 := by
          unfold tickingCount
          simp only [hcm2, ne_eq, not_true_eq_false, ↓reduceIte, hs2_eq, hst2_cl,
            ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2, htim2, conn.Timers.NONE, timerReached_far]
          have : timerReached i1 now = 0 := by
            have := hi1_le.1; rw [htim2, conn.Timers.NONE, timerReached_far] at this; omega
          simp [this]
        have hpos : 0 < tickingCount now row := by
          unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, ↓reduceIte]; omega
        exact Or.inr ⟨heq, Or.inl (htc_out.symm ▸ hpos)⟩
      · obtain ⟨hsr, hlsn, hcm2, htim2, hret1⟩ := hlsn2
        have hpa_le' : probeAnsBit self2 ≤ probeAnsBit row := le_trans hpa_le (le_of_eq id_peq')
        by_cases hlt : probeAnsBit self2 < probeAnsBit row
        · exact Or.inl hlt
        have heq : probeAnsBit { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t } = probeAnsBit row := by
          change probeAnsBit self2 = probeAnsBit row; omega
        have htc_out : tickingCount now { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t } = 1 := by
          unfold tickingCount
          simp only [hcm2, ne_eq, not_true_eq_false, ↓reduceIte, hs2_eq, hlsn,
            ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2, htim2, conn.Timers.NONE, timerReached_far]
          have : timerReached i1 now = 0 := by
            have := hi1_le.1; rw [htim2, conn.Timers.NONE, timerReached_far] at this; omega
          simp [this]
        have hge2 : 2 ≤ tickingCount now row := by
          unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, hsr, ↓reduceIte]; omega
        exact Or.inr ⟨heq, Or.inl (htc_out.symm ▸ Nat.lt_of_succ_le hge2)⟩
      · by_cases hany : timerReached row.incarnation.timers.idle now = 1 ∨ b2 = true ∨ b3 = true
        · have hlt_tc : tickingCount now { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t } <
              tickingCount now row := by
            unfold tickingCount
            simp only [hnodef, hcm2, ne_eq, not_true_eq_false, ↓reduceIte,
              hs2_eq, hst2_eq, hreo2.2, ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2, htw2, hid2]
            have ha_le : timerReached i1 now ≤ timerReached row.incarnation.timers.ack now := by
              rw [← hack2]; exact hi1_le.1
            rcases hany with hid1 | hb2t | hb3t
            · omega
            · obtain ⟨hr0, hr1⟩ := hret2_t hb2t; omega
            · obtain ⟨ha0, ha1⟩ := hi1_le.2.1 hb3t; rw [hack2] at ha1; omega
          exact Or.inr ⟨hp2.trans id_peq', Or.inl hlt_tc⟩
        · push Not at hany
          obtain ⟨hid_ne1, hb2f, hb3f⟩ := hany
          have hid0 : timerReached row.incarnation.timers.idle now = 0 := by
            have := timerReached_le row.incarnation.timers.idle now; omega
          have hb2f' : b2 = false := by
            cases b2 with | false => rfl | true => exact absurd rfl hb2f
          have hb3f' : b3 = false := by
            cases b3 with | false => rfl | true => exact absurd rfl hb3f
          have hs1_r : self1 = { row with owes := true, now := i_now } := s1_eq hid0
          have hs2_r : self2 = self1 := hret2_f hb2f'
          obtain ⟨hi1_eq, hb4_eq⟩ := hi1_le.2.2 hb3f'
          refine Or.inr ⟨hp2.trans id_peq', Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩⟩
          · unfold tickingCount
            simp only [hnodef, hcm2, ne_eq, not_true_eq_false, ↓reduceIte,
              hs2_eq, hst2_eq, hreo2.2, ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2,
              htw2, hid2, hi1_eq, hack2, hs2_r, hs1_r, hid0]
          · unfold resetBit; rw [hs2_r, hs1_r]
          · simp only [rowSendProgress, synUnsentBit, resendRank, hs2_eq, hb4_eq, hs2_r, hs1_r]; exact le_refl _

end TcpLayerTopTimersBurstRows
