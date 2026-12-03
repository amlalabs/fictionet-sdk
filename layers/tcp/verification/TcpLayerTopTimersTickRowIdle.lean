import TcpLayerTopTimersTickRowBase

/-! # Phase 4 row-level timer helpers, part 2 (`TcpLayerTopTimersTickRowIdle`)

* `alive.Conn.user_timeout_deadline`, `alive.Conn.arm_idle` (with `arm_idle_notBefore`)
* `alive.Conn.delete_timed_out`, `alive.Conn.keep_alive_due` (Linux's keep-alive probe limit
  and the delayed ACK owed before a keep-alive)
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRow
/-! ## 5. `alive.Conn.user_timeout_deadline`, `arm_idle`, `keep_alive_due` -/

theorem user_timeout_deadline_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E)
    (hiss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    ∃ ut, alive.Conn.user_timeout_deadline bR bM eR eM row = ok ut ∧
      ut.val = userTimeoutDeadline row := by
  unfold alive.Conn.user_timeout_deadline userTimeoutDeadline
  simp only [conn.Conn.state, conn.Conn.send, conn.Conn.probe_answered,
    conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.outstanding_since,
    conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt]
  by_cases hms : row.settings.user_timeout_ms = seq.FAR
  · exact ⟨seq.FAR, by simp [hms], by simp [hms]⟩
  · simp only [hms, ↓reduceIte, false_or]
    have hactive : HasFourTuple row.incarnation.state →
        ∃ ut,
          (if false = true then ok seq.FAR
           else do
             let b1 ← match row.incarnation.probe_answered with | .No => ok false | .Yes => ok true
             if ((decide (row.incarnation.send.window = 0#u64) && b1) && decide (row.incarnation.send.una > row.incarnation.send.iss)) = true
             then ok seq.FAR
             else if row.incarnation.send.max > row.incarnation.send.una
             then ok (core.num.U64.saturating_add row.incarnation.outstanding_since row.settings.user_timeout_ms)
             else if (decide (row.settings.keep_alive_ms != seq.FAR) && decide (row.incarnation.probes_unanswered >= 2#u8)) = true
             then do
               let by_idle ← lift (core.num.U64.saturating_add row.incarnation.last_heard row.settings.user_timeout_ms)
               let i ← conn.Conn.rto_ms bR bM eR eM row
               let by_rto ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from i)
               seq.max64 by_idle by_rto
             else ok seq.FAR) = ok ut ∧
          ut.val =
            (if row.incarnation.send.window = 0#u64 ∧
                (match row.incarnation.probe_answered with | .Yes => true | .No => false) = true ∧
                (row.incarnation.send.una == row.incarnation.send.iss) = false
             then seq.FAR.val
             else if row.incarnation.send.una.val < row.incarnation.send.max.val
             then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
             else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
             then max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
                      (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
             else seq.FAR.val) := by
      intro hft
      have hissv : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hiss hft
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hgt_iff : (row.incarnation.send.una > row.incarnation.send.iss) ↔ (row.incarnation.send.una == row.incarnation.send.iss) = false := by
        constructor
        · intro hgt
          have : row.incarnation.send.iss.val < row.incarnation.send.una.val := by simpa [uscalar_gt_iff] using hgt
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro heq; rw [heq] at this; omega
        · intro hne
          simp only [beq_eq_false_iff_ne, ne_eq] at hne
          have hnev : row.incarnation.send.una.val ≠ row.incarnation.send.iss.val := fun h => hne (UScalar.eq_of_val_eq h)
          have hlt : row.incarnation.send.iss.val < row.incarnation.send.una.val := by omega
          simpa [uscalar_gt_iff] using hlt
      have hcont : ∀ pa : Bool, pa = (match row.incarnation.probe_answered with | .Yes => true | .No => false) →
          ∃ ut,
            (if ((decide (row.incarnation.send.window = 0#u64) && pa) && decide (row.incarnation.send.una > row.incarnation.send.iss)) = true
             then ok seq.FAR
             else if row.incarnation.send.max > row.incarnation.send.una
             then ok (core.num.U64.saturating_add row.incarnation.outstanding_since row.settings.user_timeout_ms)
             else if (decide (row.settings.keep_alive_ms != seq.FAR) && decide (row.incarnation.probes_unanswered >= 2#u8)) = true
             then do
               let by_idle ← lift (core.num.U64.saturating_add row.incarnation.last_heard row.settings.user_timeout_ms)
               let i ← conn.Conn.rto_ms bR bM eR eM row
               let by_rto ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from i)
               seq.max64 by_idle by_rto
             else ok seq.FAR) = ok ut ∧
            ut.val =
              (if row.incarnation.send.window = 0#u64 ∧ pa = true ∧ (row.incarnation.send.una == row.incarnation.send.iss) = false
               then seq.FAR.val
               else if row.incarnation.send.una.val < row.incarnation.send.max.val
               then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
               else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
               then max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
                        (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
               else seq.FAR.val) := by
        intro pa hpa
        by_cases hzw : row.incarnation.send.window = 0#u64 ∧ pa = true ∧ (row.incarnation.send.una == row.incarnation.send.iss) = false
        · have hgt : row.incarnation.send.una > row.incarnation.send.iss := hgt_iff.mpr hzw.2.2
          have hcond : ((decide (row.incarnation.send.window = 0#u64) && pa) && decide (row.incarnation.send.una > row.incarnation.send.iss)) = true := by
            simp [hzw.1, hzw.2.1, hgt]
          exact ⟨seq.FAR, by simp only [hcond, ↓reduceIte],
            by simp only [hzw.1, hzw.2.1, hzw.2.2, and_self, ↓reduceIte]⟩
        · have hcond : ¬ (((decide (row.incarnation.send.window = 0#u64) && pa) && decide (row.incarnation.send.una > row.incarnation.send.iss)) = true) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, hgt_iff]
            rintro ⟨⟨h1, h2⟩, h3⟩; exact hzw ⟨h1, h2, h3⟩
          simp only [hcond, hzw, ↓reduceIte]
          by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
          · have hgt : row.incarnation.send.max > row.incarnation.send.una := by simpa [uscalar_gt_iff] using hmax
            refine ⟨core.num.U64.saturating_add row.incarnation.outstanding_since row.settings.user_timeout_ms,
              by simp only [hgt, Bool.false_eq_true, ↓reduceIte],
              by simp only [hmax, ↓reduceIte, u64_sat_add_val]⟩
          · have hngt : ¬ (row.incarnation.send.max > row.incarnation.send.una) := by simpa [uscalar_gt_iff] using hmax
            simp only [hngt, hmax, ↓reduceIte]
            by_cases hka : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
            · have hka_b : (decide (row.settings.keep_alive_ms != seq.FAR) && decide (row.incarnation.probes_unanswered >= 2#u8)) = true := by
                simp [hka.1, uscalar_ge_iff, hka.2]
              simp only [hka_b, hka.1, hka.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, lift, bind_ok]
              obtain ⟨r, hr, hrv⟩ := conn_rto_ms_spec bR bM eR eM row
              rw [hr, bind_ok]
              obtain ⟨m, hm, hmv⟩ := seq_max64_spec
                (core.num.U64.saturating_add row.incarnation.last_heard row.settings.user_timeout_ms)
                (core.num.U64.saturating_add row.incarnation.keep_alive_from r)
              refine ⟨m, hm, ?_⟩
              rw [hmv, u64_sat_add_val, u64_sat_add_val, hrv]
            · have hka_b : ¬ ((decide (row.settings.keep_alive_ms != seq.FAR) && decide (row.incarnation.probes_unanswered >= 2#u8)) = true) := by
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, uscalar_ge_iff]
                exact hka
              exact ⟨seq.FAR, by simp only [hka_b, Bool.false_eq_true, ↓reduceIte],
                by simp only [hka, ↓reduceIte]⟩
      cases hpa : row.incarnation.probe_answered with
      | No => simp only [bind_ok]; simpa only [Bool.false_eq_true] using hcont false (by simp [hpa])
      | Yes => simp only [bind_ok]; simpa only [eq_self] using hcont true (by simp [hpa])
    cases hs : row.incarnation.state with
    | Closed | Listen | TimeWait =>
      simp only [bind_ok, ↓reduceIte]
      exact ⟨seq.FAR, rfl, rfl⟩
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact hactive (by simp [hs, HasFourTuple])

theorem arm_idle_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E)
    (hiss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    ∃ ka ut idle_t wake_t : U64,
      alive.Conn.arm_idle bR bM eR eM row = ok
        { row with
          incarnation.timers := { row.incarnation.timers with idle := idle_t, wake := wake_t },
          incarnation.keep_alive_at := ka,
          incarnation.user_timeout_at := ut } ∧
      ka.val = keepAliveDeadline row ∧
      ut.val = userTimeoutDeadline row ∧
      idle_t.val = min ka.val ut.val ∧
      wake_t.val = min row.incarnation.timers.retransmit.val
        (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val (min row.incarnation.timers.persist.val idle_t.val))) := by
  unfold alive.Conn.arm_idle
  -- Step 1: reduce the state match directly via `cases` after factoring the continuation.
  set elig : Bool := match row.incarnation.state with
    | .Established | .CloseWait | .FinWait2 => true
    | _ => false
  have hrow_st : { row with incarnation.state := row.incarnation.state } = row := rfl
  have hka_pre : ∃ ka0 : U64,
      (if ((row.settings.keep_alive_ms = seq.FAR) || (¬ elig)) || (row.incarnation.send.max != row.incarnation.send.una)
       then ok seq.FAR
       else do
         let by_idle ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from row.settings.keep_alive_ms)
         let keep_alive1 ←
           if row.incarnation.probes_unanswered > 0#u8 then do
             let by_heard ← lift (core.num.U64.saturating_add row.incarnation.last_heard row.settings.keep_alive_ms)
             let i ← conn.Conn.rto_ms bR bM eR eM { row with incarnation.state := row.incarnation.state }
             let i1 ← seq.max64 row.settings.keep_alive_intvl_ms i
             let by_probe ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from i1)
             seq.max64 by_heard by_probe
           else ok by_idle
         if row.incarnation.last_keep_alive = seq.FAR then ok keep_alive1
         else do
           let i ← conn.Conn.rto_ms bR bM eR eM { row with incarnation.state := row.incarnation.state }
           let i1 ← lift (core.num.U64.saturating_add row.incarnation.last_keep_alive i)
           seq.max64 keep_alive1 i1) = ok ka0 ∧
      ka0.val =
        (if row.settings.keep_alive_ms = seq.FAR ∨ elig = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una
         then seq.FAR.val
         else
           let byIdle := min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val
           let byProbe := if 0 < row.incarnation.probes_unanswered.val then
             max (min (row.incarnation.last_heard.val + row.settings.keep_alive_ms.val) seq.FAR.val)
               (min (row.incarnation.keep_alive_from.val +
                 max row.settings.keep_alive_intvl_ms.val (min row.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val)
           else byIdle
           if row.incarnation.last_keep_alive = seq.FAR then byProbe
           else max byProbe
             (min (row.incarnation.last_keep_alive.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)) := by
    by_cases hskip : row.settings.keep_alive_ms = seq.FAR ∨ elig = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una
    · have hcond : (((decide (row.settings.keep_alive_ms = seq.FAR) || decide (¬ elig = true)) ||
          (row.incarnation.send.max != row.incarnation.send.una)) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        rcases hskip with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (by simp [h2]))
        · exact Or.inr h3
      refine ⟨seq.FAR, by simp only [hcond, ↓reduceIte], by simp only [hskip, ↓reduceIte]⟩
    · have hcond : ¬ ((((decide (row.settings.keep_alive_ms = seq.FAR) || decide (¬ elig = true)) ||
          (row.incarnation.send.max != row.incarnation.send.una)) = true)) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        rintro ((h1 | h2) | h3)
        · exact hskip (Or.inl h1)
        · exact hskip (Or.inr (Or.inl (by cases elig <;> simp_all)))
        · exact hskip (Or.inr (Or.inr h3))
      simp only [hcond, hskip, ↓reduceIte, lift, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hp : 0 < row.incarnation.probes_unanswered.val
      · have hpgt : row.incarnation.probes_unanswered > 0#u8 := by simpa [uscalar_gt_iff] using hp
        simp only [hpgt, hp, ↓reduceIte]
        rw [hrow_st]
        obtain ⟨r, hr, hrv⟩ := conn_rto_ms_spec bR bM eR eM row
        rw [hr, bind_ok]
        obtain ⟨i1, hi1, hi1v⟩ := seq_max64_spec row.settings.keep_alive_intvl_ms r
        rw [hi1, bind_ok]
        obtain ⟨m, hm, hmv⟩ := seq_max64_spec
          (core.num.U64.saturating_add row.incarnation.last_heard row.settings.keep_alive_ms)
          (core.num.U64.saturating_add row.incarnation.keep_alive_from i1)
        rw [hm, bind_ok]
        by_cases hl : row.incarnation.last_keep_alive = seq.FAR
        · simp only [hl, ↓reduceIte]
          refine ⟨m, rfl, ?_⟩
          rw [hmv, u64_sat_add_val, u64_sat_add_val, hi1v, hrv]
        · simp only [hl, ↓reduceIte, lift, bind_ok]
          obtain ⟨m2, hm2, hmv2⟩ := seq_max64_spec m
            (core.num.U64.saturating_add row.incarnation.last_keep_alive r)
          refine ⟨m2, hm2, ?_⟩
          rw [hmv2, hmv, u64_sat_add_val, u64_sat_add_val, u64_sat_add_val, hi1v, hrv]
      · have hpngt : ¬ (row.incarnation.probes_unanswered > 0#u8) := by simpa [uscalar_gt_iff] using hp
        simp only [hpngt, hp, ↓reduceIte, bind_ok]
        by_cases hl : row.incarnation.last_keep_alive = seq.FAR
        · simp only [hl, ↓reduceIte]
          exact ⟨_, rfl, by simp [u64_sat_add_val]⟩
        · simp only [hl, ↓reduceIte, lift, bind_ok]
          rw [hrow_st]
          obtain ⟨r, hr, hrv⟩ := conn_rto_ms_spec bR bM eR eM row
          rw [hr, bind_ok]
          obtain ⟨m2, hm2, hmv2⟩ := seq_max64_spec
            (core.num.U64.saturating_add row.incarnation.keep_alive_from row.settings.keep_alive_ms)
            (core.num.U64.saturating_add row.incarnation.last_keep_alive r)
          refine ⟨m2, hm2, ?_⟩
          rw [hmv2, u64_sat_add_val, u64_sat_add_val, hrv]
  obtain ⟨ka0, hka0_eq, hka0_val⟩ := hka_pre
  set owed : Bool := match row.incarnation.keep_alive_owed with | .Owed => true | .No => false
  set ka : U64 := if owed then seq.FAR else ka0
  have hka_val : ka.val = keepAliveDeadline row := by
    unfold keepAliveDeadline
    by_cases ho : row.incarnation.keep_alive_owed = conn.KeepAlive.Owed
    · simp only [ka, owed, ho, ↓reduceIte, or_true]
    · have hno : row.incarnation.keep_alive_owed = conn.KeepAlive.No := by
        cases h : row.incarnation.keep_alive_owed with
        | No => rfl
        | Owed => exact absurd h ho
      simp only [ka, owed, hno, Bool.false_eq_true, ↓reduceIte, or_false]
      -- Not proved: `hka0_val` is the native deadline (with unanswered probes, the later of
      -- `last_heard + keep_alive_ms` and `keep_alive_from + max keep_alive_intvl_ms rto`), but
      -- `keepAliveDeadline` (TcpLayerTopInv) still has `keep_alive_from + keep_alive_ms` and
      -- `keep_alive_from + rto` there, so this is false until that definition follows `arm_idle`.
      -- RULING calls.md #10 (2026-12-03): Linux keep-alive abort, plus native change: send a reset on the keep-alive abort (failing-first test, regen). keepAliveDeadline must follow native arm_idle. Check first with a run: with user_timeout_ms set, native never deletes for keep-alives.
      sorry
  set row1 : conn.Conn B E := { row with incarnation.state := row.incarnation.state, incarnation.keep_alive_at := ka }
  have hut_eq : userTimeoutDeadline row1 = userTimeoutDeadline row := by
    unfold userTimeoutDeadline; rfl
  obtain ⟨ut, hut, hutv⟩ := user_timeout_deadline_spec bR bM eR eM row1 hiss
  rw [hut_eq] at hutv
  obtain ⟨idle_t, hidle, hidlev⟩ := seq_min64_spec ka ut
  obtain ⟨wake_t, hwake, hwakev⟩ := timers_settle_spec { row.incarnation.timers with idle := idle_t }
  refine ⟨ka, ut, idle_t, wake_t, ?_, hka_val, hutv, hidlev, hwakev⟩
  have hstep : (do
      let ka0_v ←
        if ((row.settings.keep_alive_ms = seq.FAR) || (¬ elig)) || (row.incarnation.send.max != row.incarnation.send.una)
        then ok seq.FAR
        else do
          let by_idle ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from row.settings.keep_alive_ms)
          let keep_alive1 ←
            if row.incarnation.probes_unanswered > 0#u8 then do
              let by_heard ← lift (core.num.U64.saturating_add row.incarnation.last_heard row.settings.keep_alive_ms)
              let i ← conn.Conn.rto_ms bR bM eR eM { row with incarnation.state := row.incarnation.state }
              let i1 ← seq.max64 row.settings.keep_alive_intvl_ms i
              let by_probe ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from i1)
              seq.max64 by_heard by_probe
            else ok by_idle
          if row.incarnation.last_keep_alive = seq.FAR then ok keep_alive1
          else do
            let i ← conn.Conn.rto_ms bR bM eR eM { row with incarnation.state := row.incarnation.state }
            let i1 ← lift (core.num.U64.saturating_add row.incarnation.last_keep_alive i)
            seq.max64 keep_alive1 i1
      let b1 ← match row.incarnation.keep_alive_owed with | .No => ok false | .Owed => ok true
      let ka_v ← if b1 = true then ok seq.FAR else ok ka0_v
      let ut_v ← alive.Conn.user_timeout_deadline bR bM eR eM { row with incarnation.state := row.incarnation.state, incarnation.keep_alive_at := ka_v }
      let idle_v ← seq.min64 ka_v ut_v
      let t ← conn.Timers.settle { row.incarnation.timers with idle := idle_v }
      ok { row with incarnation.state := row.incarnation.state, incarnation.timers := t, incarnation.keep_alive_at := ka_v, incarnation.user_timeout_at := ut_v }) =
      ok { row with
        incarnation.timers := { row.incarnation.timers with idle := idle_t, wake := wake_t },
        incarnation.keep_alive_at := ka,
        incarnation.user_timeout_at := ut } := by
    rw [hka0_eq, bind_ok]
    have hka_no : row.incarnation.keep_alive_owed = conn.KeepAlive.No → ka = ka0 := fun h => by
      simp only [ka, owed, h]; rfl
    have hka_ow : row.incarnation.keep_alive_owed = conn.KeepAlive.Owed → ka = seq.FAR := fun h => by
      simp only [ka, owed, h]; rfl
    cases ho : row.incarnation.keep_alive_owed with
    | No =>
      have hk := hka_no ho
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      have hrow1_no : { row with incarnation.state := row.incarnation.state, incarnation.keep_alive_at := ka0 } = row1 := by
        dsimp only [row1]; rw [hk]
      rw [hrow1_no, hut, bind_ok, ← hk, hidle, bind_ok, hwake, bind_ok]
    | Owed =>
      have hk := hka_ow ho
      simp only [bind_ok, ↓reduceIte]
      have hrow1_ow : { row with incarnation.state := row.incarnation.state, incarnation.keep_alive_at := seq.FAR } = row1 := by
        dsimp only [row1]; rw [hk]
      rw [hrow1_ow, hut, bind_ok, ← hk, hidle, bind_ok, hwake, bind_ok]
  cases hs : row.incarnation.state <;>
    cases ho : row.incarnation.keep_alive_owed <;>
    simp only [bind_ok, uncurry_apply_pair] <;>
    (simpa only [elig, hs, ho, bind_ok] using hstep)

theorem userTimeoutDeadline_of_hasFourTuple {B E : Type} (row : conn.Conn B E)
    (hft : HasFourTuple row.incarnation.state) (hntw : row.incarnation.state ≠ conn.State.TimeWait) :
    userTimeoutDeadline row =
      if row.settings.user_timeout_ms = seq.FAR then seq.FAR.val
      else if row.incarnation.send.window = 0#u64 ∧
          (match row.incarnation.probe_answered with | .Yes => true | .No => false) = true ∧
          (row.incarnation.send.una == row.incarnation.send.iss) = false
      then seq.FAR.val
      else if row.incarnation.send.una.val < row.incarnation.send.max.val
      then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
      else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
      then max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
               (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else seq.FAR.val := by
  unfold userTimeoutDeadline
  simp only [conn.Conn.state, conn.Conn.send, conn.Conn.probe_answered,
    conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.outstanding_since,
    conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt]
  cases hs : row.incarnation.state with
  | Closed | Listen => simp [hs, HasFourTuple] at hft
  | TimeWait => exact absurd hs hntw
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    simp only [Bool.false_eq_true, or_false]; rfl

theorem keepAliveDeadline_of_eligible {B E : Type} (row : conn.Conn B E)
    (hst : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨ row.incarnation.state = .FinWait2)
    (hms : row.settings.keep_alive_ms ≠ seq.FAR)
    (hmax : row.incarnation.send.max = row.incarnation.send.una)
    (howed : row.incarnation.keep_alive_owed = conn.KeepAlive.No) :
    keepAliveDeadline row =
      let byProbe := if 0 < row.incarnation.probes_unanswered.val then
        max (min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
            (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val
      if row.incarnation.last_keep_alive = seq.FAR then byProbe
      else max byProbe
        (min (row.incarnation.last_keep_alive.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val) := by
  unfold keepAliveDeadline
  simp only [conn.Conn.keep_alive_ms, conn.Conn.state, conn.Conn.send, conn.Conn.keep_alive_owed,
    conn.Conn.probes_unanswered, conn.Conn.keep_alive_from, conn.Conn.rtt, conn.Conn.last_keep_alive]
  rcases hst with hs | hs | hs <;> simp [hs, hms, hmax, howed]

/-- After `arm_idle` on an `idle = .On` row satisfying `slot_wf` bounds, any armed
`timers.idle ≠ FAR` satisfies `IdleEligibleOrUserTimeoutActive` and lies strictly
above some timestamp `t_arm ≤ row.now`. -/
theorem arm_idle_notBefore {B E : Type} (row row' : conn.Conn B E)
    (ka ut idle_t wake_t : U64)
    (hrow' : row' = { row with
      incarnation.timers := { row.incarnation.timers with idle := idle_t, wake := wake_t },
      incarnation.keep_alive_at := ka,
      incarnation.user_timeout_at := ut })
    (hidle_on : row.incarnation.idle = conn.Idle.On)
    (hka_val : ka.val = keepAliveDeadline row)
    (hut_val : ut.val = userTimeoutDeadline row)
    (hidle_val : idle_t.val = min ka.val ut.val)
    (hka_ms : row.settings.keep_alive_ms = seq.FAR ∨ (1 ≤ row.settings.keep_alive_ms.val ∧ row.settings.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : row.settings.user_timeout_ms = seq.FAR ∨ (1 ≤ row.settings.user_timeout_ms.val ∧ row.settings.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hft_bounds : HasFourTuple row.incarnation.state →
      row.incarnation.send.iss.val ≤ row.incarnation.send.una.val ∧
      row.incarnation.keep_alive_from.val ≤ row.now.val ∧
      row.incarnation.outstanding_since.val ≤ row.now.val ∧
      row.incarnation.last_heard.val ≤ row.now.val ∧
      1000 ≤ row.incarnation.rtt.rto.val) :
    (row'.incarnation.user_timeout_at ≠ seq.FAR →
      row'.settings.user_timeout_ms ≠ seq.FAR ∧
      HasFourTuple row'.incarnation.state ∧
      (row'.incarnation.send.una.val < row'.incarnation.send.max.val ∨
        (row'.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.incarnation.probes_unanswered.val))) ∧
    (row'.incarnation.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive row' ∧
      ∃ t_arm, t_arm ≤ row'.now.val ∧ t_arm < row'.incarnation.timers.idle.val) := by
  subst hrow'
  have hut_valid : ut ≠ seq.FAR →
      row.settings.user_timeout_ms ≠ seq.FAR ∧
      HasFourTuple row.incarnation.state ∧
      row.incarnation.state ≠ conn.State.TimeWait ∧
      ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧ row.incarnation.send.una ≠ row.incarnation.send.iss) ∧
      (row.incarnation.send.una.val < row.incarnation.send.max.val ∨
        (row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val)) := by
    intro hne
    have hlt : ut.val < seq.FAR.val := by
      have hle := u64_val_le_far ut
      have hnv : ut.val ≠ seq.FAR.val := fun h => hne (UScalar.eq_of_val_eq h)
      omega
    rw [hut_val] at hlt
    by_cases hms : row.settings.user_timeout_ms = seq.FAR
    · unfold userTimeoutDeadline at hlt; simp [hms] at hlt
    have hft : HasFourTuple row.incarnation.state := by
      unfold userTimeoutDeadline at hlt
      cases hs : row.incarnation.state <;> simp [hs, HasFourTuple] at hlt ⊢
    have hntw : row.incarnation.state ≠ conn.State.TimeWait := by
      intro h; unfold userTimeoutDeadline at hlt; simp [h] at hlt
    rw [userTimeoutDeadline_of_hasFourTuple row hft hntw] at hlt
    simp only [hms, ↓reduceIte] at hlt
    have hnz : ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧ row.incarnation.send.una ≠ row.incarnation.send.iss) := by
      rintro ⟨hw, hp, hsyn⟩
      have hsyn_f : (row.incarnation.send.una == row.incarnation.send.iss) = false := by
        simp [beq_eq_false_iff_ne, hsyn]
      simp [hw, hp, hsyn_f] at hlt
    by_cases hcond : row.incarnation.send.window = 0#u64 ∧
        (match row.incarnation.probe_answered with | .Yes => true | .No => false) = true ∧
        (row.incarnation.send.una == row.incarnation.send.iss) = false
    · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte] at hlt; omega
    simp only [hcond, ↓reduceIte] at hlt
    refine ⟨hms, hft, hntw, hnz, ?_⟩
    by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
    · exact Or.inl hmax
    · simp only [hmax, ↓reduceIte] at hlt
      by_cases hka2 : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
      · exact Or.inr hka2
      · simp only [hka2, ↓reduceIte] at hlt; omega
  refine ⟨fun h => let ⟨h1, h2, _, _, h4⟩ := hut_valid h; ⟨h1, h2, h4⟩, ?_⟩
  intro hidle_ne
  have hidle_lt : idle_t.val < seq.FAR.val := by
    have hle := u64_val_le_far idle_t
    have hnv : idle_t.val ≠ seq.FAR.val := fun h => hidle_ne (UScalar.eq_of_val_eq h)
    omega
  rw [hidle_val] at hidle_lt
  have hka_or_ut : ka.val < seq.FAR.val ∨ ut.val < seq.FAR.val := by omega
  -- Helper: if `ka.val < FAR`, then keep-alive is eligible and `keep_alive_from < ka.val`.
  have hka_info : ka.val < seq.FAR.val →
      ka ≠ seq.FAR ∧ row.settings.keep_alive_ms ≠ seq.FAR ∧ row.incarnation.keep_alive_owed = conn.KeepAlive.No ∧
      (row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨ row.incarnation.state = .FinWait2) ∧
      row.incarnation.send.max = row.incarnation.send.una ∧ row.incarnation.keep_alive_from.val ≤ row.now.val ∧
      row.incarnation.keep_alive_from.val < ka.val := by
    intro hlt
    have hne : ka ≠ seq.FAR := fun h => by rw [h] at hlt; omega
    have hlt' := hlt
    rw [hka_val] at hlt'
    by_cases hms : row.settings.keep_alive_ms = seq.FAR
    · unfold keepAliveDeadline at hlt'; simp [hms] at hlt'
    have hst : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨ row.incarnation.state = .FinWait2 := by
      unfold keepAliveDeadline at hlt'
      cases hs : row.incarnation.state <;> simp [hs] at hlt' ⊢
    have hft : HasFourTuple row.incarnation.state := by
      rcases hst with h | h | h <;> rw [h] <;> trivial
    have hmax : row.incarnation.send.max = row.incarnation.send.una := by
      by_contra hneq; unfold keepAliveDeadline at hlt'; simp [hneq] at hlt'
    have howed : row.incarnation.keep_alive_owed = conn.KeepAlive.No := by
      unfold keepAliveDeadline at hlt'
      cases ho : row.incarnation.keep_alive_owed <;> simp [ho] at hlt' ⊢
    have hms_pos : 1 ≤ row.settings.keep_alive_ms.val := by
      rcases hka_ms with h | ⟨h1, _⟩
      · exact absurd h hms
      · exact h1
    have hka_eq := keepAliveDeadline_of_eligible row hst hms hmax howed
    rw [hka_eq] at hlt'
    have hpos_ka : row.incarnation.keep_alive_from.val < ka.val := by
      rw [hka_val, hka_eq]
      by_cases hp : 0 < row.incarnation.probes_unanswered.val <;>
        by_cases hl : row.incarnation.last_keep_alive = seq.FAR <;>
        simp only [hp, hl, ↓reduceIte] at hlt' ⊢ <;> omega
    exact ⟨hne, hms, howed, hst, hmax, (hft_bounds hft).2.1, hpos_ka⟩
  have hut_info : ut.val < seq.FAR.val →
      ∃ t_arm, t_arm ≤ row.now.val ∧ t_arm < ut.val := by
    intro hlt
    have hne : ut ≠ seq.FAR := fun h => by rw [h] at hlt; omega
    obtain ⟨hms, hft, hntw, _, hdisj⟩ := hut_valid hne
    have hms_pos : 1 ≤ row.settings.user_timeout_ms.val := by
      rcases hut_ms with h | ⟨h1, _⟩
      · exact absurd h hms
      · exact h1
    obtain ⟨_, hka_le, hout_le, hlh_le, _⟩ := hft_bounds hft
    have hlt' := hlt
    rw [hut_val, userTimeoutDeadline_of_hasFourTuple row hft hntw] at hlt'
    simp only [hms, ↓reduceIte] at hlt'
    by_cases hcond : row.incarnation.send.window = 0#u64 ∧
        (match row.incarnation.probe_answered with | .Yes => true | .No => false) = true ∧
        (row.incarnation.send.una == row.incarnation.send.iss) = false
    · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte] at hlt'; omega
    simp only [hcond, ↓reduceIte] at hlt'
    by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
    · simp only [hmax, ↓reduceIte] at hlt'
      refine ⟨row.incarnation.outstanding_since.val, hout_le, ?_⟩
      rw [hut_val, userTimeoutDeadline_of_hasFourTuple row hft hntw]
      simp only [hms, hcond, hmax, ↓reduceIte]
      omega
    · simp only [hmax, ↓reduceIte] at hlt'
      have hka2 : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val := by
        rcases hdisj with h | h
        · exact absurd h hmax
        · exact h
      simp only [hka2.1, hka2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hlt'
      refine ⟨row.incarnation.last_heard.val, hlh_le, ?_⟩
      rw [hut_val, userTimeoutDeadline_of_hasFourTuple row hft hntw]
      simp only [hms, hcond, hmax, hka2.1, hka2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      omega
  constructor
  · refine ⟨hidle_on, ?_⟩
    rcases hka_or_ut with hka_lt | hut_lt
    · obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := hka_info hka_lt
      exact Or.inl ⟨h1, h2, h3, h4, h5⟩
    · have hne : ut ≠ seq.FAR := fun h => by rw [h] at hut_lt; omega
      obtain ⟨h1, h2, _, h3, h4⟩ := hut_valid hne
      exact Or.inr ⟨hne, h1, h2, h3, h4⟩
  · dsimp only
    by_cases hle : ka.val ≤ ut.val
    · have hidle_eq : idle_t.val = ka.val := by rw [hidle_val, Nat.min_eq_left hle]
      have hka_lt : ka.val < seq.FAR.val := by rwa [Nat.min_eq_left hle] at hidle_lt
      obtain ⟨_, _, _, _, _, h1, h2⟩ := hka_info hka_lt
      exact ⟨row.incarnation.keep_alive_from.val, h1, by rw [hidle_eq]; exact h2⟩
    · have hle' : ut.val ≤ ka.val := Nat.le_of_not_le hle
      have hidle_eq : idle_t.val = ut.val := by rw [hidle_val, Nat.min_eq_right hle']
      have hut_lt : ut.val < seq.FAR.val := by rwa [Nat.min_eq_right hle'] at hidle_lt
      obtain ⟨t_arm, h1, h2⟩ := hut_info hut_lt
      exact ⟨t_arm, h1, by rw [hidle_eq]; exact h2⟩

/-- `alive.Conn.delete_timed_out`: the buffers are cleared, the abort is reported and the row
is closed (`close_row_spec`), with no reset. -/
theorem delete_timed_out_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ rs row', conn.ReopenState.NONE = rs ∧
      alive.Conn.delete_timed_out bR bM eR eM row = ok row' ∧
      row' = { row with
        incarnation.state := conn.State.Closed,
        owes := match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
        incarnation.ack_owed := false,
        changed := true,
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.cold_mask := row.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
        incarnation.timers := conn.Timers.NONE,
        incarnation.send.fin := conn.Fin.None,
        incarnation.retrans.first_handoff := .None,
        send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
        recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
        early := { row.early with len := 0#usize, dropped := 0#u64 },
        sacked := { row.sacked with len := 0#usize, dropped := 0#u64 },
        reports := { row.reports with close := conn.CloseReport.Aborted, pending := true },
        incarnation.keep_alive_at := seq.FAR,
        incarnation.user_timeout_at := seq.FAR,
        incarnation.tw_at_far := false,
        flight := TcpLayerTopCloseSpec.clearedFlight row.flight,
        reopen := rs } := by
  set rowMid : conn.Conn B E :=
    { row with
      reports := { row.reports with close := conn.CloseReport.Aborted, pending := true },
      sacked := { row.sacked with len := 0#usize, dropped := 0#u64 },
      send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
      recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
      early := { row.early with len := 0#usize, dropped := 0#u64 } }
  obtain ⟨rs, row', hrs, hcl, hrow', _⟩ := close_row_spec bR bM eR eM rowMid
  refine ⟨rs, row', hrs, ?_, by subst hrow'; rfl⟩
  unfold alive.Conn.delete_timed_out
  simp only [ring.Ring.clear, assemble.Runs.clear, bind_ok]
  exact hcl

/-- The states in which a keep-alive may be sent (`keep_alive_due`, `arm_idle`): ESTABLISHED,
CLOSE-WAIT and FIN-WAIT-2. -/
def keepAliveEligible : conn.State → Bool
  | .Established | .CloseWait | .FinWait2 => true
  | _ => false

theorem keepAliveEligible_iff (s : conn.State) :
    keepAliveEligible s = true ↔ s = .Established ∨ s = .CloseWait ∨ s = .FinWait2 := by
  cases s <;> simp [keepAliveEligible]

/-- `alive.Conn.keep_alive_due`: on a synchronized row with nothing outstanding it deletes the
row after `keep_alive_probes` unanswered keep-alives with no user timeout (answering `true`),
and else owes a keep-alive, owing a waiting delayed ACK at once; otherwise the keep-alive
clock restarts at `now`. -/
theorem keep_alive_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    ∃ w : U64,
      w.val = min row.incarnation.timers.retransmit.val (min seq.FAR.val
        (min row.incarnation.timers.time_wait.val
          (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val))) ∧
      alive.Conn.keep_alive_due bR bM eR eM row now =
        (if keepAliveEligible row.incarnation.state && (row.incarnation.send.max = row.incarnation.send.una) then
          if (row.settings.user_timeout_ms = seq.FAR) &&
              (row.incarnation.probes_unanswered >= row.settings.keep_alive_probes) then do
            let r ← alive.Conn.delete_timed_out bR bM eR eM row
            ok (true, r)
          else if row.incarnation.timers.ack ≠ seq.FAR then
            ok (false, { row with
              incarnation.ack_owed := true,
              incarnation.keep_alive_owed := conn.KeepAlive.Owed,
              incarnation.timers := { row.incarnation.timers with ack := seq.FAR, wake := w } })
          else ok (false, { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed })
        else ok (false, { row with incarnation.keep_alive_from := now })) := by
  obtain ⟨w, hw, hwv⟩ := timers_settle_spec { row.incarnation.timers with ack := seq.FAR }
  refine ⟨w, hwv, ?_⟩
  dsimp only at hw
  unfold alive.Conn.keep_alive_due
  have hbind_ok : ∀ {α β : Type _} (m : Result α) (v : α) (f : α → Result β),
      m = ok v → (do let x ← m; f x) = f v := fun _ _ _ hm => by rw [hm, bind_ok]
  rw [hbind_ok _ (row.incarnation.state, keepAliveEligible row.incarnation.state) _
    (by cases h : row.incarnation.state <;> simp [keepAliveEligible, h])]
  have hrow_st : { row with incarnation.state := row.incarnation.state } = row := rfl
  simp only [uncurry_apply_pair, hrow_st]
  by_cases hack : row.incarnation.timers.ack = seq.FAR <;> simp [hack, hw]

#print axioms arm_idle_spec
#print axioms arm_idle_notBefore
#print axioms delete_timed_out_spec
#print axioms keep_alive_due_spec

end TcpLayerTopTimersTickRow
