import TcpLayerTopTimersTickRowIdle
import TcpLayerTopTimersUserTimeout
import TcpLayerTopTimersCloseRfc

/-! # Phase 4 row-level timer helpers (`TcpLayerTopTimersTickRow`)

Exact specifications and invariant/RFC bridges for the row-level subroutines
called by `output.Conn.tick` and `output.Conn.plan_row`. Parts 1 and 2
(`TcpLayerTopTimersTickRowBase`, `TcpLayerTopTimersTickRowIdle`) hold the
`seq` helpers, `settle`, `refresh_cold_mask`, the buffer clears, `close_row`,
`time_wait_due`, `user_timeout_deadline`, `arm_idle`, `delete_timed_out` and
`keep_alive_due`; this file holds:
* `alive.Conn.idle_due` (both `closed = false` preserving invariants and `closed = true`
  producing `TimerCloseCond` + `CloseOk` for `.idleUserTimeout` and `.idleKeepAlive`,
  the latter both through the user timeout and through Linux's keep-alive probe limit)
* `arrive.Conn.check_retrans_r1_r2` (R1/R2 check on retransmission planning)
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond)
open TcpLayerTopTimersUserTimeout (userTimeoutExpiredAt_eq_true_of
  userTimeoutExpiredAt_eq_false_of_none_timeout
  userTimeoutExpiredAt_eq_false_of_none_outstanding
  userTimeoutExpiredAt_eq_false_of_probes_answered
  userTimeoutExpiredAt_eq_false_of_lt)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRow
/-! ## 6. `alive.Conn.idle_due` (totality, field equations, and RFC bridge) -/

/-- The `now = seq.FAR` user-timeout expiry branch in `alive.Conn.idle_due` (`#375`). -/
def idleUtAtFar {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  now = seq.FAR ∧
  row.settings.user_timeout_ms.val < seq.FAR.val ∧
  HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ conn.State.TimeWait ∧
  ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
     row.incarnation.send.iss.val < row.incarnation.send.una.val) ∧
  row.incarnation.send.una.val < row.incarnation.send.max.val ∧
  row.settings.user_timeout_ms.val ≤ now.val - row.incarnation.outstanding_since.val

/-- Exact specification of `alive.Conn.idle_due` when `NotBeforeInv.idle_deadlines_exact`
holds on `row` (making the dead `window = 0 ∧ probe_answered = Yes ∧ una > iss` branch
unreachable). -/
theorem idle_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hidle_exact :
      row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
      (row.incarnation.idle = conn.Idle.Off →
        row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR) ∧
      (row.incarnation.idle = conn.Idle.On →
        row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
        row.incarnation.user_timeout_at.val = userTimeoutDeadline row)) :
    ∃ closed row',
      alive.Conn.idle_due bR bM eR eM row now = ok (closed, row') ∧
      (closed = true →
        ((row.incarnation.idle = conn.Idle.On ∧
          row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val ∧
          row.incarnation.user_timeout_at.val = userTimeoutDeadline row ∧
          row.settings.user_timeout_ms ≠ seq.FAR ∧
          HasFourTuple row.incarnation.state ∧
          row.incarnation.state ≠ conn.State.TimeWait ∧
          ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
             row.incarnation.send.una ≠ row.incarnation.send.iss)) ∨
         idleUtAtFar row now ∨
         (row.incarnation.idle = conn.Idle.On ∧
           row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val ∧
           (row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨
             row.incarnation.state = .FinWait2) ∧
           row.incarnation.send.max = row.incarnation.send.una ∧
           row.settings.user_timeout_ms = seq.FAR ∧
           row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val)) ∧
        (∃ rs, conn.ReopenState.NONE = rs ∧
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
            reports := { row.reports with
              close := if row.incarnation.send.una.val < row.incarnation.send.max.val
                then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted,
              pending := true },
            incarnation.keep_alive_at := seq.FAR,
            incarnation.user_timeout_at := seq.FAR,
            incarnation.tw_at_far := false,
            flight := TcpLayerTopCloseSpec.clearedFlight row.flight,
            reopen := rs })) ∧
      (closed = false →
        (¬ (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) ∧
         ¬ idleUtAtFar row now) ∧
        ((¬ (row.incarnation.timers.idle.val ≤ now.val ∧ row.incarnation.timers.idle.val < seq.FAR.val) ∧ row' = row) ∨
         (row.incarnation.idle = conn.Idle.On ∧
          ∃ row1 ka ut idle_t wake_t,
            (row1 = row ∨
             (row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val ∧
              ((row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨ row.incarnation.state = .FinWait2) ∧
                row.incarnation.send.max = row.incarnation.send.una ∧
                ¬ (row.settings.user_timeout_ms = seq.FAR ∧
                  row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val) ∧
                (row.incarnation.timers.ack = seq.FAR ∧
                  row1 = { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } ∨
                 ∃ w : U64, row.incarnation.timers.ack ≠ seq.FAR ∧
                  row1 = { row with
                    incarnation.ack_owed := true,
                    incarnation.keep_alive_owed := conn.KeepAlive.Owed,
                    incarnation.timers := { row.incarnation.timers with ack := seq.FAR, wake := w } }) ∨
               row1 = { row with incarnation.keep_alive_from := now }))) ∧
            row' = { row1 with
              incarnation.timers := { row1.incarnation.timers with idle := idle_t, wake := wake_t },
              incarnation.keep_alive_at := ka,
              incarnation.user_timeout_at := ut } ∧
            ka.val = keepAliveDeadline row1 ∧
            ut.val = userTimeoutDeadline row1 ∧
            idle_t.val = min ka.val ut.val ∧
            wake_t.val = min row1.incarnation.timers.retransmit.val
              (min row1.incarnation.timers.ack.val (min row1.incarnation.timers.time_wait.val
                (min row1.incarnation.timers.persist.val idle_t.val)))))) := by
  unfold alive.Conn.idle_due
  set pa : Bool := match row.incarnation.probe_answered with | .No => false | .Yes => true
  set inact : Bool := match row.incarnation.state with | .Closed | .Listen | .TimeWait => true | _ => false
  have hbind_ok : ∀ {α β : Type _} (m : Result α) (v : α) (f : α → Result β),
      m = ok v → (do let x ← m; f x) = f v := fun _ _ _ hm => by rw [hm, bind_ok]
  rw [hbind_ok _ pa _ (by cases h : row.incarnation.probe_answered <;> simp [pa, h])]
  rw [hbind_ok _ (row.incarnation.state, inact) _ (by cases h : row.incarnation.state <;> simp [inact, h])]
  simp only [uncurry_apply_pair]
  obtain ⟨el, hel, helv⟩ := seq_sub0_spec now row.incarnation.outstanding_since
  rw [hel, bind_ok, seq_reached_eq, bind_ok, seq_reached_eq, bind_ok]
  have hrow_st : { row with incarnation.state := row.incarnation.state } = row := rfl
  have hb_iff : pa = true ↔ row.incarnation.probe_answered = conn.Answered.Yes := by
    cases h : row.incarnation.probe_answered <;> simp [pa, h]
  have hb1_iff : ¬ (inact = true) ↔ HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ conn.State.TimeWait := by
    cases h : row.incarnation.state <;> simp [inact, h, HasFourTuple]
  have hutFar_iff :
      ((((((decide (now = seq.FAR) && decide (row.settings.user_timeout_ms < seq.FAR)) &&
          decide (¬ inact = true)) &&
          decide (¬ (((decide (row.incarnation.send.window = 0#u64) && pa) &&
            decide (row.incarnation.send.una > row.incarnation.send.iss)) = true))) &&
          decide (row.incarnation.send.max > row.incarnation.send.una)) &&
          decide (el ≥ row.settings.user_timeout_ms)) = true) ↔ idleUtAtFar row now := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, idleUtAtFar, UScalar.lt_equiv, uscalar_gt_iff,
      uscalar_ge_iff, helv, hb_iff, hb1_iff]
    tauto
  have hclose : ((row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row now) →
      ∃ closed row',
        (if ((decide (row.incarnation.send.window = 0#u64) && pa) && decide (row.incarnation.send.una > row.incarnation.send.iss)) = true then (do
          let b4 ← seq.reached row.incarnation.keep_alive_at now
          if b4 then do
            let (b5, self1) ← alive.Conn.keep_alive_due bR bM eR eM
              { row with incarnation.state := row.incarnation.state, incarnation.outstanding_since := now } now
            if b5 then ok (true, self1)
            else do
              let self2 ← alive.Conn.arm_idle bR bM eR eM self1
              ok (false, self2)
          else do
            let self1 ← alive.Conn.arm_idle bR bM eR eM
              { row with incarnation.state := row.incarnation.state, incarnation.outstanding_since := now }
            ok (false, self1))
        else (do
          let cr ← (if row.incarnation.send.max > row.incarnation.send.una then ok conn.CloseReport.UserTimeout
            else ok conn.CloseReport.Aborted)
          let r ← ring.Ring.clear bR bM row.send_buffer
          let r1 ← ring.Ring.clear bR bM row.recv_buffer
          let r2 ← assemble.Runs.clear eR eM row.early
          let r3 ← assemble.Runs.clear eR eM row.sacked
          let self1 ← arrive.Conn.close_row bR bM eR eM
            { row with
              incarnation.state := row.incarnation.state
              send_buffer := r
              recv_buffer := r1
              early := r2
              reports := { row.reports with close := cr, pending := true }
              sacked := r3 }
          ok (true, self1))) = ok (closed, row') ∧
        (closed = true →
          ((row.incarnation.idle = conn.Idle.On ∧
            row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val ∧
            row.incarnation.user_timeout_at.val = userTimeoutDeadline row ∧
            row.settings.user_timeout_ms ≠ seq.FAR ∧
            HasFourTuple row.incarnation.state ∧
            row.incarnation.state ≠ conn.State.TimeWait ∧
            ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
               row.incarnation.send.una ≠ row.incarnation.send.iss)) ∨
           idleUtAtFar row now ∨
           (row.incarnation.idle = conn.Idle.On ∧
             row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val ∧
             (row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨
               row.incarnation.state = .FinWait2) ∧
             row.incarnation.send.max = row.incarnation.send.una ∧
             row.settings.user_timeout_ms = seq.FAR ∧
             row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val)) ∧
          (∃ rs, conn.ReopenState.NONE = rs ∧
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
              reports := { row.reports with
                close := if row.incarnation.send.una.val < row.incarnation.send.max.val
                  then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted,
                pending := true },
              incarnation.keep_alive_at := seq.FAR,
              incarnation.user_timeout_at := seq.FAR,
              incarnation.tw_at_far := false,
              flight := TcpLayerTopCloseSpec.clearedFlight row.flight,
              reopen := rs })) ∧
        (closed = false → False) := by
    intro htrig
    have hpost_and_dead :
        ((row.incarnation.idle = conn.Idle.On ∧
          row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val ∧
          row.incarnation.user_timeout_at.val = userTimeoutDeadline row ∧
          row.settings.user_timeout_ms ≠ seq.FAR ∧
          HasFourTuple row.incarnation.state ∧
          row.incarnation.state ≠ conn.State.TimeWait ∧
          ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
             row.incarnation.send.una ≠ row.incarnation.send.iss)) ∨
         idleUtAtFar row now) ∧
        ¬ (((decide (row.incarnation.send.window = 0#u64) && pa) && decide (row.incarnation.send.una > row.incarnation.send.iss)) = true) := by
      rcases htrig with hut_r | hfar
      · have hidle_on : row.incarnation.idle = conn.Idle.On := by
          cases ho : row.incarnation.idle with
          | On => rfl
          | Off =>
            obtain ⟨_, hut⟩ := hidle_exact.2.1 ho
            rw [hut] at hut_r; omega
        obtain ⟨_, hut_eq⟩ := hidle_exact.2.2 hidle_on
        have hut_lt : userTimeoutDeadline row < seq.FAR.val := by rw [← hut_eq]; exact hut_r.2
        have hms_ne : row.settings.user_timeout_ms ≠ seq.FAR := by
          intro h; unfold userTimeoutDeadline at hut_lt; simp [h] at hut_lt
        have hft : HasFourTuple row.incarnation.state := by
          unfold userTimeoutDeadline at hut_lt
          cases hs' : row.incarnation.state <;> simp [hs', HasFourTuple] at hut_lt ⊢
        have hntw : row.incarnation.state ≠ conn.State.TimeWait := by
          intro h; unfold userTimeoutDeadline at hut_lt; simp [h] at hut_lt
        have hnz : ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
            row.incarnation.send.una ≠ row.incarnation.send.iss) := by
          rintro ⟨hw, hp, hsyn⟩
          rw [userTimeoutDeadline_of_hasFourTuple row hft hntw] at hut_lt
          have hsyn_f : (row.incarnation.send.una == row.incarnation.send.iss) = false := by
            simp [beq_eq_false_iff_ne, hsyn]
          simp [hms_ne, hw, hp, hsyn_f] at hut_lt
        refine ⟨Or.inl ⟨hidle_on, hut_r.1, hut_r.2, hut_eq, hms_ne, hft, hntw, hnz⟩, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, hb_iff, uscalar_gt_iff]
        rintro ⟨⟨hw, hp⟩, hlt⟩
        exact hnz ⟨hw, hp, fun heq => by rw [heq] at hlt; omega⟩
      · refine ⟨Or.inr hfar, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, hb_iff, uscalar_gt_iff]
        rintro ⟨⟨hw, hp⟩, hlt⟩
        exact hfar.2.2.2.2.1 ⟨hw, hp, hlt⟩
    obtain ⟨hpost, hdead⟩ := hpost_and_dead
    set cr : conn.CloseReport :=
      if row.incarnation.send.una.val < row.incarnation.send.max.val
      then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted
    have hcr_eq : (if row.incarnation.send.max > row.incarnation.send.una
        then ok conn.CloseReport.UserTimeout else ok conn.CloseReport.Aborted) = ok cr := by
      by_cases h : row.incarnation.send.una.val < row.incarnation.send.max.val
      · have hgt : row.incarnation.send.max > row.incarnation.send.una := by simpa [uscalar_gt_iff] using h
        simp [cr, h, hgt]
      · have hngt : ¬ (row.incarnation.send.max > row.incarnation.send.una) := by simpa [uscalar_gt_iff] using h
        simp [cr, h, hngt]
    set rowMid : conn.Conn B E :=
      { row with
        send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
        recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
        early := { row.early with len := 0#usize, dropped := 0#u64 },
        reports := { row.reports with close := cr, pending := true },
        sacked := { row.sacked with len := 0#usize, dropped := 0#u64 } }
    obtain ⟨rs, row', hrs_eq, hcl_eq, hrow'_eq, _, _, _, _⟩ := close_row_spec bR bM eR eM rowMid
    refine ⟨true, row', ?_, (fun _ => ⟨hpost.elim Or.inl (fun h => Or.inr (Or.inl h)), rs, hrs_eq, hrow'_eq⟩),
      (fun h => by cases h)⟩
    simp only [hdead, Bool.false_eq_true, ↓reduceIte, hcr_eq, bind_ok,
      ring.Ring.clear, assemble.Runs.clear]
    exact by change (do let self1 ← arrive.Conn.close_row bR bM eR eM rowMid; ok (true, self1)) = ok (true, row')
             rw [hcl_eq, bind_ok]
  by_cases hidle_r : row.incarnation.timers.idle.val ≤ now.val ∧ row.incarnation.timers.idle.val < seq.FAR.val
  · simp only [decide_eq_true hidle_r, ↓reduceIte]
    by_cases hut_any : (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) ∨
        idleUtAtFar row now
    · have hcond_t : (decide (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) ||
          ((((((decide (now = seq.FAR) && decide (row.settings.user_timeout_ms < seq.FAR)) &&
            decide (¬ inact = true)) &&
            decide (¬ (((decide (row.incarnation.send.window = 0#u64) && pa) &&
              decide (row.incarnation.send.una > row.incarnation.send.iss)) = true))) &&
            decide (row.incarnation.send.max > row.incarnation.send.una)) &&
            decide (el ≥ row.settings.user_timeout_ms)))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, hutFar_iff]; exact hut_any
      simp only [hcond_t, ↓reduceIte]
      obtain ⟨cl, r', h1, h2, h3⟩ := hclose hut_any
      exact ⟨cl, r', h1, h2, fun hf => False.elim (h3 hf)⟩
    · have hcond_f : ¬ ((decide (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) ||
          ((((((decide (now = seq.FAR) && decide (row.settings.user_timeout_ms < seq.FAR)) &&
            decide (¬ inact = true)) &&
            decide (¬ (((decide (row.incarnation.send.window = 0#u64) && pa) &&
              decide (row.incarnation.send.una > row.incarnation.send.iss)) = true))) &&
            decide (row.incarnation.send.max > row.incarnation.send.una)) &&
            decide (el ≥ row.settings.user_timeout_ms)))) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, hutFar_iff]; exact hut_any
      simp only [hcond_f, ↓reduceIte]
      have hidle_on : row.incarnation.idle = conn.Idle.On := by
        cases ho : row.incarnation.idle with
        | On => rfl
        | Off =>
          obtain ⟨hka, hut⟩ := hidle_exact.2.1 ho
          have := hidle_exact.1
          rw [hka, hut] at this
          omega
      have hut_nr : ¬ (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) :=
        fun h => hut_any (Or.inl h)
      have hfar_nr : ¬ idleUtAtFar row now := fun h => hut_any (Or.inr h)
      rw [seq_reached_eq, bind_ok]
      by_cases hka_r : row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val
      · simp only [decide_eq_true hka_r, ↓reduceIte, hrow_st, Bool.false_eq_true, bind_ok]
        obtain ⟨w, -, hkad⟩ := keep_alive_due_spec bR bM eR eM row now
        rw [hkad]
        -- The keep-alive closes the row (`delete_timed_out`) or leaves `row1`, which `arm_idle` rearms.
        have hrearm : ∀ row1 : conn.Conn B E,
            (row1 = row ∨
             (row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val ∧
              ((row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨ row.incarnation.state = .FinWait2) ∧
                row.incarnation.send.max = row.incarnation.send.una ∧
                ¬ (row.settings.user_timeout_ms = seq.FAR ∧
                  row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val) ∧
                (row.incarnation.timers.ack = seq.FAR ∧
                  row1 = { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } ∨
                 ∃ w : U64, row.incarnation.timers.ack ≠ seq.FAR ∧
                  row1 = { row with
                    incarnation.ack_owed := true,
                    incarnation.keep_alive_owed := conn.KeepAlive.Owed,
                    incarnation.timers := { row.incarnation.timers with ack := seq.FAR, wake := w } }) ∨
               row1 = { row with incarnation.keep_alive_from := now }))) →
            (HasFourTuple row1.incarnation.state → row1.incarnation.send.iss.val ≤ row1.incarnation.send.una.val) →
            ∃ row', (do
                let (b5, self1) ← (ok (false, row1) : Result (Bool × conn.Conn B E))
                if b5 then ok (true, self1)
                else do
                  let self2 ← alive.Conn.arm_idle bR bM eR eM self1
                  ok (false, self2)) = ok (false, row') ∧
              (
                (¬ (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) ∧
                 ¬ idleUtAtFar row now) ∧
                ((¬ (row.incarnation.timers.idle.val ≤ now.val ∧ row.incarnation.timers.idle.val < seq.FAR.val) ∧ row' = row) ∨
                 (row.incarnation.idle = conn.Idle.On ∧
                  ∃ row1 ka ut idle_t wake_t,
                    (row1 = row ∨
                     (row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val ∧
                      ((row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨ row.incarnation.state = .FinWait2) ∧
                        row.incarnation.send.max = row.incarnation.send.una ∧
                        ¬ (row.settings.user_timeout_ms = seq.FAR ∧
                          row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val) ∧
                        (row.incarnation.timers.ack = seq.FAR ∧
                          row1 = { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } ∨
                         ∃ w : U64, row.incarnation.timers.ack ≠ seq.FAR ∧
                          row1 = { row with
                            incarnation.ack_owed := true,
                            incarnation.keep_alive_owed := conn.KeepAlive.Owed,
                            incarnation.timers := { row.incarnation.timers with ack := seq.FAR, wake := w } }) ∨
                       row1 = { row with incarnation.keep_alive_from := now }))) ∧
                    row' = { row1 with
                      incarnation.timers := { row1.incarnation.timers with idle := idle_t, wake := wake_t },
                      incarnation.keep_alive_at := ka,
                      incarnation.user_timeout_at := ut } ∧
                    ka.val = keepAliveDeadline row1 ∧
                    ut.val = userTimeoutDeadline row1 ∧
                    idle_t.val = min ka.val ut.val ∧
                    wake_t.val = min row1.incarnation.timers.retransmit.val
                      (min row1.incarnation.timers.ack.val (min row1.incarnation.timers.time_wait.val
                        (min row1.incarnation.timers.persist.val idle_t.val)))))) := by
          intro row1 hrow1 hiss1
          obtain ⟨ka, ut, idle_t, wake_t, harm, hka1, hut1, hidle1, hwake1⟩ :=
            arm_idle_spec bR bM eR eM row1 hiss1
          exact ⟨_, by simp [harm],
            ⟨⟨hut_nr, hfar_nr⟩, Or.inr ⟨hidle_on, row1, ka, ut, idle_t, wake_t, hrow1, rfl, hka1, hut1, hidle1, hwake1⟩⟩⟩
        by_cases hcond : keepAliveEligible row.incarnation.state = true ∧
            row.incarnation.send.max = row.incarnation.send.una
        · have hst := (keepAliveEligible_iff _).mp hcond.1
          have hcond_t : (keepAliveEligible row.incarnation.state &&
              decide (row.incarnation.send.max = row.incarnation.send.una)) = true := by
            simp [hcond.1, hcond.2]
          rw [ite_eq_left hcond_t]
          by_cases hdel : row.settings.user_timeout_ms = seq.FAR ∧
              row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val
          · have hdel_t : ((decide (row.settings.user_timeout_ms = seq.FAR)) &&
                (row.incarnation.probes_unanswered >= row.settings.keep_alive_probes)) = true := by
              simp [hdel.1, uscalar_ge_iff, hdel.2]
            rw [ite_eq_left hdel_t]
            obtain ⟨rs, row', hrs, hdt, hrow'⟩ := delete_timed_out_spec bR bM eR eM row
            rw [hdt, bind_ok]
            have hcr : (if row.incarnation.send.una.val < row.incarnation.send.max.val
                then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted) = conn.CloseReport.Aborted := by
              simp [hcond.2]
            refine ⟨true, row', by simp, fun _ => ⟨Or.inr (Or.inr ⟨hidle_on, hka_r.1, hka_r.2, hst, hcond.2, hdel⟩),
              rs, hrs, by rw [hrow', hcr]; cases row.reset <;> rfl⟩, fun h => by cases h⟩
          · have hdel_f : ¬ (((decide (row.settings.user_timeout_ms = seq.FAR)) &&
                (row.incarnation.probes_unanswered >= row.settings.keep_alive_probes)) = true) := by
              simpa [uscalar_ge_iff] using hdel
            rw [ite_eq_right hdel_f]
            by_cases hack : row.incarnation.timers.ack = seq.FAR
            · rw [ite_eq_right (show ¬ (row.incarnation.timers.ack ≠ seq.FAR) from fun h => h hack)]
              obtain ⟨r', h1, h3⟩ := hrearm _ (Or.inr ⟨hka_r.1, hka_r.2, Or.inl ⟨hst, hcond.2, hdel, Or.inl ⟨hack, rfl⟩⟩⟩) hiss
              exact ⟨false, r', h1, ⟨fun h => absurd h (by decide), fun _ => h3⟩⟩
            · rw [ite_eq_left (show row.incarnation.timers.ack ≠ seq.FAR from hack)]
              obtain ⟨r', h1, h3⟩ := hrearm _ (Or.inr ⟨hka_r.1, hka_r.2, Or.inl ⟨hst, hcond.2, hdel, Or.inr ⟨w, hack, rfl⟩⟩⟩) hiss
              exact ⟨false, r', h1, ⟨fun h => absurd h (by decide), fun _ => h3⟩⟩
        · have hcond_f : ¬ ((keepAliveEligible row.incarnation.state &&
              decide (row.incarnation.send.max = row.incarnation.send.una)) = true) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hcond
          rw [ite_eq_right hcond_f]
          obtain ⟨r', h1, h3⟩ := hrearm _ (Or.inr ⟨hka_r.1, hka_r.2, Or.inr rfl⟩) hiss
          exact ⟨false, r', h1, ⟨fun h => absurd h (by decide), fun _ => h3⟩⟩
      · simp only [decide_eq_false hka_r, Bool.false_eq_true, ↓reduceIte, hrow_st, bind_ok]
        obtain ⟨ka, ut, idle_t, wake_t, harm, hka1, hut1, hidle1, hwake1⟩ :=
          arm_idle_spec bR bM eR eM row hiss
        rw [harm, bind_ok]
        exact ⟨false, _, rfl, (fun h => by cases h), (fun _ =>
          ⟨⟨hut_nr, hfar_nr⟩, Or.inr ⟨hidle_on, row, ka, ut, idle_t, wake_t, Or.inl rfl, rfl, hka1, hut1, hidle1, hwake1⟩⟩)⟩
  · simp only [decide_eq_false hidle_r, Bool.false_eq_true, ↓reduceIte]
    by_cases hut_any : (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) ∨
        idleUtAtFar row now
    · have hcond_t : (decide (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) ||
          ((((((decide (now = seq.FAR) && decide (row.settings.user_timeout_ms < seq.FAR)) &&
            decide (¬ inact = true)) &&
            decide (¬ (((decide (row.incarnation.send.window = 0#u64) && pa) &&
              decide (row.incarnation.send.una > row.incarnation.send.iss)) = true))) &&
            decide (row.incarnation.send.max > row.incarnation.send.una)) &&
            decide (el ≥ row.settings.user_timeout_ms)))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, hutFar_iff]; exact hut_any
      simp only [hcond_t, ↓reduceIte]
      obtain ⟨cl, r', h1, h2, h3⟩ := hclose hut_any
      exact ⟨cl, r', h1, h2, fun hf => False.elim (h3 hf)⟩
    · have hcond_f : ¬ ((decide (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) ||
          ((((((decide (now = seq.FAR) && decide (row.settings.user_timeout_ms < seq.FAR)) &&
            decide (¬ inact = true)) &&
            decide (¬ (((decide (row.incarnation.send.window = 0#u64) && pa) &&
              decide (row.incarnation.send.una > row.incarnation.send.iss)) = true))) &&
            decide (row.incarnation.send.max > row.incarnation.send.una)) &&
            decide (el ≥ row.settings.user_timeout_ms)))) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, hutFar_iff]; exact hut_any
      simp only [hcond_f, ↓reduceIte, hrow_st]
      exact ⟨false, row, rfl, (fun h => by cases h), (fun _ =>
        ⟨⟨fun h => hut_any (Or.inl h), fun h => hut_any (Or.inr h)⟩, Or.inl ⟨hidle_r, rfl⟩⟩)⟩

/-! ## 7. RFC helpers for `earliestOutstanding` and `idle_due` -/

theorem mem_withPrefixAux_snd {acc l : List Event} {pe : List Event × Event}
    (h : pe ∈ withPrefixAux acc l) : pe.2 ∈ l := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux] at h
  | cons x xs ih =>
    simp only [withPrefixAux, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (ih h')

theorem sndStep_iss_none (a : Agreed) (st : SndState) (pe : List Event × Event)
    (hiss : st.iss = none)
    (hnsyn : ∀ x, pe.2 = .sent x → x.seg.isSyn = false) :
    (sndStep a st pe).iss = none := by
  unfold sndStep
  cases he : pe.2 with
  | sent x =>
    have hns := hnsyn x he
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp [h1, hiss]
    · simp [h1, hiss, hns]
  | received r =>
    dsimp only; rw [hiss]
    split <;> simp [hiss]
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact hiss

theorem sndState_iss_none_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).iss = none := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      st.iss = none →
      (∀ pe ∈ xs, ∀ x, pe.2 = .sent x → x.seg.isSyn = false) →
      (xs.foldl (sndStep a) st).iss = none := by
    intro xs
    induction xs with
    | nil => intro st hst _; exact hst
    | cons pe rest ih =>
      intro st hst hall
      simp only [List.foldl_cons]
      exact ih (sndStep a st pe)
        (sndStep_iss_none a st pe hst (hall pe List.mem_cons_self))
        (fun q hq => hall q (List.mem_cons_of_mem pe hq))
  unfold sndState
  apply hfold (withPrefix p) SndState.init rfl
  intro pe hpe x hx
  by_contra hsyn
  have hsyn_t : x.seg.isSyn = true := by cases h' : x.seg.isSyn <;> simp_all
  have hmem_p : Event.sent x ∈ p := by
    have := mem_withPrefixAux_snd hpe
    rwa [hx] at this
  have hmem_tx : x ∈ txs p := List.mem_filterMap.mpr ⟨.sent x, hmem_p, rfl⟩
  have hmem_syn : x.seg ∈ ourSyns p := by
    unfold ourSyns
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hmem_tx, rfl⟩, hsyn_t⟩
  rw [h] at hmem_syn
  cases hmem_syn

private theorem uint32_ofNat_ne_of_lt_sub {a b : Nat} (hlt : a < b) (hdiff : b - a < 2 ^ 32) :
    UInt32.ofNat a ≠ UInt32.ofNat b := by
  intro heq
  have hval : a % 2 ^ 32 = b % 2 ^ 32 := by
    have := congrArg UInt32.toNat heq
    simpa [UInt32.toNat_ofNat] using this
  have hsub_mod : (b - a) % 2 ^ 32 = 0 := by omega
  omega

theorem earliestOutstanding_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.incarnation.state)
    (hiss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (huna : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hdiff : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826) :
    earliestOutstanding inc.agreed inc.proto =
      if row.incarnation.send.una.val < row.incarnation.send.max.val
      then some (UInt32.ofNat row.incarnation.send.una.val) else none := by
  unfold earliestOutstanding
  by_cases hlt : row.incarnation.send.una.val < row.incarnation.send.max.val
  · simp only [hlt, ↓reduceIte]
    have hsent : row.incarnation.send.iss.val < row.incarnation.send.max.val := by omega
    have hss := hrm.snd_sync hft hsent
    have hne : UInt32.ofNat row.incarnation.send.una.val ≠ UInt32.ofNat row.incarnation.send.max.val :=
      uint32_ofNat_ne_of_lt_sub hlt (by omega)
    rw [hss.1, hss.2.1, hss.2.2.1]
    simp [hne]
  · simp only [hlt, ↓reduceIte]
    have heq : row.incarnation.send.una.val = row.incarnation.send.max.val := by omega
    by_cases him : row.incarnation.send.iss.val < row.incarnation.send.max.val
    · have hss := hrm.snd_sync hft him
      rw [hss.1, hss.2.1, hss.2.2.1, heq]
      simp
    · have hmeq : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
      have hnosyn := hrm.unsent_syn_no_syns hft hmeq
      have hiss_n := sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnosyn.1
      rw [hiss_n]; simp

/-- When `idle_due` returns `closed = false` (so `user_timeout_at` was not reached),
`userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false` (provided
`now < FAR` or `outstanding_since + user_timeout_ms ≠ FAR`). -/
theorem userTimeoutExpiredAt_eq_false_of_not_reached {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.incarnation.state)
    (hnot_tw : row.incarnation.state ≠ conn.State.TimeWait)
    (hiss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (huna : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hdiff : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hidle_off : row.incarnation.idle = conn.Idle.Off ↔
      (row.settings.keep_alive_ms = seq.FAR ∧ row.settings.user_timeout_ms = seq.FAR))
    (hut_exact : row.incarnation.idle = conn.Idle.On → row.incarnation.user_timeout_at.val = userTimeoutDeadline row)
    (hout_sync : row.incarnation.idle = conn.Idle.On → row.incarnation.send.una.val < row.incarnation.send.max.val →
      row.incarnation.outstanding_since = row.incarnation.retrans.una_since)
    (hnr : ¬ (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val))
    (hfar_guard : now = seq.FAR → row.settings.user_timeout_ms ≠ seq.FAR →
      row.incarnation.send.una.val < row.incarnation.send.max.val →
      row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val ≠ seq.FAR.val) :
    userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false := by
  by_cases hms : row.settings.user_timeout_ms = seq.FAR
  · apply userTimeoutExpiredAt_eq_false_of_none_timeout
    have hset := hrm.settings_sync.2.2.2.1
    rw [show row.user_timeout_ms = seq.FAR from hms] at hset; simpa using hset
  by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
  · by_cases hpa : probesAnswered inc.agreed inc.proto = true
    · exact userTimeoutExpiredAt_eq_false_of_probes_answered _ _ _ hpa
    · have hpa_f : probesAnswered inc.agreed inc.proto = false := by
        cases h' : probesAnswered inc.agreed inc.proto <;> simp_all
      have hidle_on : row.incarnation.idle = conn.Idle.On := by
        cases ho : row.incarnation.idle with
        | On => rfl
        | Off => exact absurd (hidle_off.mp ho).2 hms
      have hnot_zw : ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes) := by
        intro hzw
        have := ((hrm.alive_sync hft).2.2.1 hnot_tw).mp hzw
        rw [hpa_f] at this; cases this
      have hut_eq : row.incarnation.user_timeout_at.val =
          min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val := by
        rw [hut_exact hidle_on, userTimeoutDeadline_of_hasFourTuple row hft hnot_tw]
        by_cases hw : row.incarnation.send.window = 0#u64
        · have hpn : row.incarnation.probe_answered = conn.Answered.No := by
            cases h' : row.incarnation.probe_answered
            · rfl
            · exact absurd ⟨hw, h'⟩ hnot_zw
          simp [hms, hw, hpn, hmax]
        · simp [hms, hw, hmax]
      have hlt : now.val < row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val := by
        have hnow_le : now.val ≤ seq.FAR.val := u64_val_le_far now
        by_cases hlt_far : row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val < seq.FAR.val
        · rw [hut_eq] at hnr; omega
        · by_cases hnow_eq : now = seq.FAR
          · have hneq := hfar_guard hnow_eq hms hmax
            omega
          · have hnow_lt : now.val < seq.FAR.val := by
              have : now.val ≠ seq.FAR.val := fun h => hnow_eq (UScalar.eq_of_val_eq h)
              omega
            omega
      have hset := hrm.settings_sync.2.2.2.1
      simp only [conn.Conn.user_timeout_ms, hms, ↓reduceIte] at hset
      have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
      simp only [hmax, ↓reduceIte] at heo
      have hst := (hrm.retrans_sync hft hmax).1
      have hos := hout_sync hidle_on hmax
      rw [← hos] at hst
      exact userTimeoutExpiredAt_eq_false_of_lt inc.agreed (entries inc.log) now.val
        row.settings.user_timeout_ms.val row.incarnation.outstanding_since.val (UInt32.ofNat row.incarnation.send.una.val)
        hset heo hst hlt
  · apply userTimeoutExpiredAt_eq_false_of_none_outstanding
    have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
    simp only [hmax, ↓reduceIte] at heo
    exact heo

/-- When `idle_due` returns `closed = true`, both `CloseOk` and `TimerCloseCond`
hold for `.idleUserTimeout` (if `una < max`) or `.idleKeepAlive` (if `una = max`). -/
theorem idle_due_true_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hidle_on : row.incarnation.idle = conn.Idle.On)
    (hut_le : row.incarnation.user_timeout_at.val ≤ now.val)
    (hut_lt : row.incarnation.user_timeout_at.val < seq.FAR.val)
    (hut_eq : row.incarnation.user_timeout_at.val = userTimeoutDeadline row)
    (hms_ne : row.settings.user_timeout_ms ≠ seq.FAR)
    (hft : HasFourTuple row.incarnation.state)
    (hiss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (huna : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hdiff : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hnot_tw : row.incarnation.state ≠ conn.State.TimeWait)
    (hout_sync : row.incarnation.idle = conn.Idle.On → row.incarnation.send.una.val < row.incarnation.send.max.val →
      row.incarnation.outstanding_since = row.incarnation.retrans.una_since)
    (hsyn_no_pa : row.incarnation.send.una = row.incarnation.send.iss → probesAnswered inc.agreed inc.proto = false) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val
      (if row.incarnation.send.una.val < row.incarnation.send.max.val
       then TimerCloseKind.idleUserTimeout else TimerCloseKind.idleKeepAlive) := by
  have htw_f : timeWait inc.agreed inc.proto = false := by
    have hst := (hrm.state_sync hft).1
    cases hs : row.incarnation.state <;> simp [hs, HasFourTuple] at hft hnot_tw hst <;> exact hst
  refine ⟨htw_f, ?_⟩
  have hut_dl0 : userTimeoutDeadline row < seq.FAR.val := by rw [← hut_eq]; exact hut_lt
  have hnz' : ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
      row.incarnation.send.una ≠ row.incarnation.send.iss) := by
    rintro ⟨hw, hp, hsyn⟩
    have hsyn_f : (row.incarnation.send.una == row.incarnation.send.iss) = false := by
      simp [beq_eq_false_iff_ne, hsyn]
    have h := hut_dl0
    rw [userTimeoutDeadline_of_hasFourTuple row hft hnot_tw] at h
    simp [hms_ne, hw, hp, hsyn_f] at h
  have hdl_eq : userTimeoutDeadline row =
      if row.incarnation.send.una.val < row.incarnation.send.max.val
      then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
      else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
      then max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
               (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else seq.FAR.val := by
    rw [userTimeoutDeadline_of_hasFourTuple row hft hnot_tw]
    by_cases hw : row.incarnation.send.window = 0#u64
    · cases hp : row.incarnation.probe_answered
      · simp [hms_ne, hw, hp]
      · have hsyn : row.incarnation.send.una = row.incarnation.send.iss :=
          Classical.byContradiction fun h => hnz' ⟨hw, hp, h⟩
        simp [hms_ne, hw, hp, hsyn]
    · simp [hms_ne, hw]
  have hut_dl : (
      if row.incarnation.send.una.val < row.incarnation.send.max.val
      then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
      else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
      then max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
               (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else seq.FAR.val) < seq.FAR.val := hdl_eq ▸ hut_dl0
  by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
  · simp only [hmax, ↓reduceIte] at hut_dl ⊢
    have hpa_f : probesAnswered inc.agreed inc.proto = false := by
      by_cases hsyn : row.incarnation.send.una = row.incarnation.send.iss
      · exact hsyn_no_pa hsyn
      · cases hpa : probesAnswered inc.agreed inc.proto with
        | false => rfl
        | true =>
          obtain ⟨hw, hp⟩ := ((hrm.alive_sync hft).2.2.1 hnot_tw).mpr hpa
          have hsyn_f : (row.incarnation.send.una == row.incarnation.send.iss) = false := by
            simp [beq_eq_false_iff_ne, hsyn]
          change row.incarnation.probe_answered = .Yes at hp
          exact absurd ⟨hw, hp, hsyn⟩ hnz'
    have hset := hrm.settings_sync.2.2.2.1
    simp only [conn.Conn.user_timeout_ms, hms_ne, ↓reduceIte] at hset
    have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
    simp only [hmax, ↓reduceIte] at heo
    have hst := (hrm.retrans_sync hft hmax).1
    have hos := hout_sync hidle_on hmax
    rw [← hos] at hst
    have hle : row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val ≤ now.val := by
      have : row.incarnation.user_timeout_at.val =
          min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val := by
        rw [hut_eq, hdl_eq]
        simp only [hmax, ↓reduceIte]
      omega
    exact userTimeoutExpiredAt_eq_true_of inc.agreed (entries inc.log) now.val
      row.settings.user_timeout_ms.val row.incarnation.outstanding_since.val (UInt32.ofNat row.incarnation.send.una.val)
      hpa_f hset heo hst hle
  · simp only [hmax, ↓reduceIte] at hut_dl ⊢
    have hka2 : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val := by
      by_contra hc; simp only [hc, ↓reduceIte] at hut_dl; omega
    have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
    simp only [hmax, ↓reduceIte] at heo
    have hka_on : (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true := by
      have hset := hrm.settings_sync.2.2.2.2.1
      rw [hset]; simp [conn.Conn.keep_alive_ms, hka2.1]
    have hprobes : 2 ≤ keepAlivesUnanswered inc.agreed inc.proto := by
      have hcounts := (hrm.alive_sync hft).1
      simp only [conn.Conn.probes_unanswered] at hcounts
      omega
    refine ⟨heo, hka_on, hprobes, ?_⟩
    intro tk htk
    have htk_le : tk ≤ row.incarnation.keep_alive_from.val :=
      ((hrm.alive_sync hft).2.1 hidle_on).2.2 tk htk
    have hrto_le : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
        (row.incarnation.rtt.rto.val : Rat) := (hrm.rto_sync hft).1
    have hby_rto : min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val ≤
        row.incarnation.user_timeout_at.val := by
      rw [hut_eq, hdl_eq]
      simp only [hmax, hka2.1, hka2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact le_max_right _ _
    have hsum_le : row.incarnation.keep_alive_from.val + row.incarnation.rtt.rto.val ≤ now.val := by omega
    have hnat_rat : ((tk : Rat) + (row.incarnation.rtt.rto.val : Rat)) ≤ (now.val : Rat) := by
      exact_mod_cast (show tk + row.incarnation.rtt.rto.val ≤ now.val by omega)
    linarith

/-- When `idle_due` deletes the row for unanswered keep-alives (`keep_alive_due` reaching
`keep_alive_probes`, the third `closed = true` case of `idle_due_spec`), both `CloseOk` and
`TimerCloseCond` hold for `.idleKeepAlive`, given at least two unanswered keep-alives. -/
theorem keep_alive_delete_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hidle_on : row.incarnation.idle = conn.Idle.On)
    (hka_le : row.incarnation.keep_alive_at.val ≤ now.val)
    (hka_lt : row.incarnation.keep_alive_at.val < seq.FAR.val)
    (hka_eq : row.incarnation.keep_alive_at.val = keepAliveDeadline row)
    (hst : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨
      row.incarnation.state = .FinWait2)
    (hmax : row.incarnation.send.max = row.incarnation.send.una)
    (hiss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hprobes : 2 ≤ row.incarnation.probes_unanswered.val) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val TimerCloseKind.idleKeepAlive := by
  have hft : HasFourTuple row.incarnation.state := by
    rcases hst with h | h | h <;> simp [h, HasFourTuple]
  have hnot_tw : row.incarnation.state ≠ conn.State.TimeWait := by
    rcases hst with h | h | h <;> simp [h]
  have htw_f : timeWait inc.agreed inc.proto = false := by
    have hst' := (hrm.state_sync hft).1
    cases hs : row.incarnation.state <;> simp [hs, HasFourTuple] at hft hnot_tw hst' <;> exact hst'
  refine ⟨htw_f, ?_⟩
  have heo := earliestOutstanding_of_row hrm hft hiss (by rw [hmax]) (by rw [hmax]; omega)
  have hmax' : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val := by rw [hmax]; omega
  simp only [hmax', ↓reduceIte] at heo
  have hkd : keepAliveDeadline row < seq.FAR.val := by rw [← hka_eq]; exact hka_lt
  have hms : row.settings.keep_alive_ms ≠ seq.FAR := by
    intro h; unfold keepAliveDeadline at hkd; simp [conn.Conn.keep_alive_ms, h] at hkd
  have howed : row.incarnation.keep_alive_owed = conn.KeepAlive.No := by
    cases ho : row.incarnation.keep_alive_owed with
    | No => rfl
    | Owed => unfold keepAliveDeadline at hkd; simp [conn.Conn.keep_alive_owed, ho] at hkd
  have hka_on : (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true := by
    have hset := hrm.settings_sync.2.2.2.2.1
    rw [hset]; simp [conn.Conn.keep_alive_ms, hms]
  have hprobes' : 2 ≤ keepAlivesUnanswered inc.agreed inc.proto := by
    have hcounts := (hrm.alive_sync hft).1
    simp only [conn.Conn.probes_unanswered] at hcounts
    omega
  refine ⟨heo, hka_on, hprobes', ?_⟩
  intro tk htk
  have htk_le : tk ≤ row.incarnation.keep_alive_from.val :=
    ((hrm.alive_sync hft).2.1 hidle_on).2.2 tk htk
  have hrto_le : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
      (row.incarnation.rtt.rto.val : Rat) := (hrm.rto_sync hft).1
  have hval := keepAliveDeadline_of_eligible row hst hms hmax howed
  have hpos : 0 < row.incarnation.probes_unanswered.val := by omega
  simp only [hpos, ↓reduceIte] at hval
  have hby_rto : min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val ≤
      row.incarnation.keep_alive_at.val := by
    rw [hka_eq, hval]
    split
    · exact le_max_right _ _
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hsum_le : row.incarnation.keep_alive_from.val + row.incarnation.rtt.rto.val ≤ now.val := by omega
  have hnat_rat : ((tk : Rat) + (row.incarnation.rtt.rto.val : Rat)) ≤ (now.val : Rat) := by
    exact_mod_cast (show tk + row.incarnation.rtt.rto.val ≤ now.val by omega)
  linarith

/-! ## 8. `arrive.Conn.check_retrans_r1_r2` -/

theorem check_retrans_r1_r2_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    let syn : Bool := decide (row.incarnation.send.una = row.incarnation.send.iss)
    let zwp : Bool := !syn && (row.incarnation.send.window == 0#u64)
    let zwpAnswered : Prop :=
      row.incarnation.send.una ≠ row.incarnation.send.iss ∧ row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
    let since : U64 := if zwp then row.incarnation.retrans.probe_since else row.incarnation.retrans.retry_since
    let r2 : U64 := if syn then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms
    let blocked := ¬ zwpAnswered ∧ ¬ (zwp = true ∧ since = seq.FAR) ∧
      r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
      conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val
    ∃ allow row',
      arrive.Conn.check_retrans_r1_r2 bR bM eR eM row now = ok (allow, row') ∧
      (allow = false → blocked ∧ row' = { row with incarnation.resend := conn.Resend.No }) ∧
      (allow = true → row' = row ∧ ¬ blocked) := by
  dsimp only
  set since : U64 :=
    if (!decide (row.incarnation.send.una = row.incarnation.send.iss) && (row.incarnation.send.window == 0#u64)) = true
    then row.incarnation.retrans.probe_since else row.incarnation.retrans.retry_since
  set r2 : U64 := if decide (row.incarnation.send.una = row.incarnation.send.iss) = true
    then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms
  have hsince_eq : (if (decide (row.incarnation.send.una ≠ row.incarnation.send.iss) &&
      decide (row.incarnation.send.window = 0#u64)) = true
      then ok row.incarnation.retrans.probe_since else ok row.incarnation.retrans.retry_since) = ok since := by
    by_cases syn : row.incarnation.send.una = row.incarnation.send.iss <;>
      by_cases window : row.incarnation.send.window = 0#u64 <;> simp [since, syn, window]
  have hr2_eq : (if row.incarnation.send.una = row.incarnation.send.iss
      then ok (row.settings, row.incarnation.retrans.r2_syn_ms)
      else ok (row.settings, row.settings.r2_ms)) = ok (row.settings, r2) := by
    by_cases syn : row.incarnation.send.una = row.incarnation.send.iss <;> simp [r2, syn]
  unfold arrive.Conn.check_retrans_r1_r2
  by_cases below : row.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS
  · exact ⟨true, row, by simp [below], Bool.noConfusion,
      fun _ => ⟨rfl, fun hit => (Nat.not_lt_of_le below) hit.2.2.2.2⟩⟩
  rw [ite_eq_right below]
  have count : conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val := by
    exact Nat.lt_of_not_le below
  by_cases answered : row.incarnation.send.una ≠ row.incarnation.send.iss ∧ row.incarnation.send.window = 0#u64 ∧
      row.incarnation.probe_answered = .Yes
  · refine ⟨true, row, ?_, Bool.noConfusion,
      fun _ => ⟨rfl, fun hit => hit.1 answered⟩⟩
    have guard : (decide (row.incarnation.send.una ≠ row.incarnation.send.iss) &&
        decide (row.incarnation.send.window = 0#u64)) = true := by
      simp [answered.1, answered.2.1]
    simp only [answered.2.2, bind_ok, uncurry_apply_pair, Bool.and_true, guard, ite_true]
    rw [← answered.2.2]
  cases probe : row.incarnation.probe_answered <;> simp only [bind_ok, uncurry_apply_pair]
  case' No => simp only [Bool.and_false, Bool.false_eq_true, ite_false]
  case' Yes =>
    have notExempt : ¬ ((decide (row.incarnation.send.una ≠ row.incarnation.send.iss) &&
        decide (row.incarnation.send.window = 0#u64)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact fun h => answered ⟨h.1, h.2, probe⟩
    rw [Bool.and_true, ite_eq_right notExempt]
  all_goals
    rw [hsince_eq, bind_ok]
    by_cases stopped : (!decide (row.incarnation.send.una = row.incarnation.send.iss) &&
        (row.incarnation.send.window == 0#u64)) = true ∧ since = seq.FAR
    · have z : row.incarnation.send.una ≠ row.incarnation.send.iss ∧
          row.incarnation.send.window = 0#u64 := by simpa using stopped.1
      exact ⟨true, row, by simp [z.1, z.2, stopped.2, ← probe], Bool.noConfusion,
        fun _ => ⟨rfl, fun hit => hit.2.1 stopped⟩⟩
    have go : ¬ (((decide (row.incarnation.send.una ≠ row.incarnation.send.iss) &&
        decide (row.incarnation.send.window = 0#u64)) && decide (since = seq.FAR)) = true) := by
      intro g
      simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      exact stopped ⟨by simp [g.1.1, g.1.2], g.2⟩
    rw [ite_eq_right go]
    obtain ⟨elapsed, elapsedRead, elapsedValue⟩ := seq_sub0_spec now since
    rw [elapsedRead, bind_ok, hr2_eq, bind_ok]
    simp only [uncurry_apply_pair]
    by_cases due : r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val
    · have ready : (decide (r2 < seq.FAR) && decide (elapsed >= r2)) = true := by
        simp [UScalar.lt_equiv, uscalar_ge_iff, elapsedValue, due.1, due.2]
      exact ⟨false, { row with incarnation.resend := .No }, by rw [ite_eq_left ready, ← probe],
        fun _ => ⟨⟨by simpa only [probe] using answered, stopped, due.1, due.2, count⟩,
          by rw [← probe]⟩, Bool.noConfusion⟩
    · have notReady : ¬ ((decide (r2 < seq.FAR) && decide (elapsed >= r2)) = true) := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
          elapsedValue] using due
      exact ⟨true, row, by rw [ite_eq_right notReady, ← probe], Bool.noConfusion,
        fun _ => ⟨rfl, fun hit => due ⟨hit.2.2.1, hit.2.2.2.1⟩⟩⟩

#print axioms idle_due_spec
#print axioms userTimeoutExpiredAt_eq_false_of_not_reached
#print axioms idle_due_true_rfc
#print axioms check_retrans_r1_r2_spec
#print axioms keep_alive_delete_rfc

end TcpLayerTopTimersTickRow
