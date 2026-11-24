import TcpLayerTopTimersRetransmit

/-! # Phase 4 `output.Conn.tick` specification (`TcpLayerTopTimersTickRto`)

Full branch decomposition of `output.Conn.tick` and `tick_if_not_deferred`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRto

/-! ## 5. `output.Conn.tick` and `tick_if_not_deferred` -/

/-- Exact branch decomposition of `output.Conn.tick`:
1. Early return (neither `timers.wake` reached nor `time_wait_due`): only `now := max row.now now`.
2. `time_wait_due = true`: closes row via `close_row` with `CloseReport.Normal`, `pending = true`.
3. `idle_due` closes (`closed = true`): returns the closed row from `idle_due`.
4. Non-closing tick: runs `idle_due` (`closed = false`), optional `retransmit_timeout` (when
   `una < max`) or ECN-hold clear (when `una = max`), optional `ack_owed := true` (`timers.ack := FAR`),
   optional `timers.persist := FAR`, and `Timers.settle`. -/
theorem output_tick_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hcfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbounded : (RttProofs.tcp row.rtt).Bounded)
    (hrto_lo : 1000 ≤ row.rtt.rto.val) (hrto_hi : row.rtt.rto.val ≤ 60000)
    (hidle_exact :
      row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row)) :
    let now' : U64 := if row.now.val < now.val then now else row.now
    let row0 : conn.Conn B E := { row with now := now' }
    let twDue : Prop := row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.reopen.tw_at_far = true))
    let wakeDue : Prop := row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val
    ∃ row',
      output.Conn.tick bR bM eR eM row now = ok row' ∧
      (¬ wakeDue ∧ ¬ twDue → row' = row0) ∧
      (twDue →
        arrive.Conn.close_row bR bM eR eM
          { row0 with
            owes := true,
            reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } } = ok row') ∧
      ((wakeDue ∧ ¬ twDue) →
        ∃ closed row1,
          alive.Conn.idle_due bR bM eR eM { row0 with owes := true } now = ok (closed, row1) ∧
          (closed = true → row' = row1) ∧
          (closed = false →
            ∃ row2,
              (if row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val then
                if row1.send.una.val < row1.send.max.val then
                  output.Conn.retransmit_timeout bR bM eR eM row1 now = ok row2
                else
                  conn.Conn.refresh_cold_mask bR bM eR eM
                    { row1 with
                      timers := { row1.timers with retransmit := seq.FAR },
                      ecn := { row1.ecn with timer_hold := false } } = ok row2
               else row2 = row1) ∧
              ∃ (ack_owed' : Bool) (ack_t' persist_t' wake_t' : U64),
                (if row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val
                 then ack_owed' = true ∧ ack_t' = seq.FAR
                 else ack_owed' = row2.ack_owed ∧ ack_t' = row2.timers.ack) ∧
                (if (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) ∧
                    (row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
                     row2.send.next ≠ row2.send.una ∨
                     row2.state = .SynSent ∨ row2.state = .SynReceived)
                 then persist_t' = seq.FAR
                 else persist_t' = row2.timers.persist) ∧
                wake_t'.val = min row2.timers.retransmit.val
                  (min ack_t'.val (min row2.timers.time_wait.val
                    (min persist_t'.val row2.timers.idle.val))) ∧
                row' = { row2 with
                  ack_owed := ack_owed',
                  timers := { row2.timers with ack := ack_t', persist := persist_t', wake := wake_t' } })) := by
  dsimp only
  unfold output.Conn.tick
  set now' : U64 := if row.now.val < now.val then now else row.now
  have hnow_eq : (if now > row.now then ok now else ok row.now) = ok now' := by
    by_cases h : row.now.val < now.val
    · have hgt : now > row.now := by simpa [uscalar_gt_iff] using h
      simp [now', h, hgt]
    · have hngt : ¬ (now > row.now) := by simpa [uscalar_gt_iff] using h
      simp [now', h, hngt]
  rw [hnow_eq, bind_ok]
  set row0 : conn.Conn B E := { row with now := now' }
  obtain ⟨tw_b, htw_eq, htw_iff⟩ := time_wait_due_spec bR bM eR eM row0 now
  rw [htw_eq, bind_ok]
  rw [seq_reached_eq, bind_ok]
  set twDue : Prop := row.state = conn.State.TimeWait ∧
    ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
     (now = seq.FAR ∧ row.reopen.tw_at_far = true))
  have htw_iff' : tw_b = true ↔ twDue := htw_iff
  set wakeDue : Prop := row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val
  -- Helper for the active body when `wakeDue ∨ twDue`.
  have hbody_tw : twDue →
      ∃ row', arrive.Conn.close_row bR bM eR eM
        { row0 with
          owes := true,
          reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } } = ok row' := by
    intro _
    obtain ⟨_, row', _, hcl, _, _, _, _, _⟩ := close_row_spec bR bM eR eM
      { row0 with
        owes := true,
        reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } }
    exact ⟨row', hcl⟩
  have hbody_not_tw :
      ∃ closed row1,
        alive.Conn.idle_due bR bM eR eM { row0 with owes := true } now = ok (closed, row1) ∧
        (closed = false →
          ∃ row2,
            (if row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val then
              if row1.send.una.val < row1.send.max.val then
                output.Conn.retransmit_timeout bR bM eR eM row1 now = ok row2
              else
                conn.Conn.refresh_cold_mask bR bM eR eM
                  { row1 with
                    timers := { row1.timers with retransmit := seq.FAR },
                    ecn := { row1.ecn with timer_hold := false } } = ok row2
             else row2 = row1) ∧
            ∃ (ack_owed' : Bool) (ack_t' persist_t' wake_t' : U64) (row' : conn.Conn B E),
              (do
                let b3 ← seq.reached row2.timers.ack now
                let (b4, i1) ← if b3 = true then ok (true, seq.FAR) else ok (row2.ack_owed, row2.timers.ack)
                let b5 ← seq.reached row2.timers.persist now
                let i2 ← conn.Conn.unsent bR bM eR eM
                  { row2 with ack_owed := b4, timers := { row2.timers with ack := i1 } }
                let (s, b6) ← match row2.state with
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
                  | .TimeWait => ok (conn.State.TimeWait, false)
                let i3 ← if (b5 && (((i2 = 0#u64) || (row2.send.next != row2.send.una)) || b6)) = true
                  then ok seq.FAR else ok row2.timers.persist
                let t ← conn.Timers.settle { row2.timers with persist := i3, ack := i1 }
                ok { row2 with state := s, ack_owed := b4, timers := t }) = ok row' ∧
              (if row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val
               then ack_owed' = true ∧ ack_t' = seq.FAR
               else ack_owed' = row2.ack_owed ∧ ack_t' = row2.timers.ack) ∧
              (if (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) ∧
                  (row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
                   row2.send.next ≠ row2.send.una ∨
                   row2.state = .SynSent ∨ row2.state = .SynReceived)
               then persist_t' = seq.FAR
               else persist_t' = row2.timers.persist) ∧
              wake_t'.val = min row2.timers.retransmit.val
                (min ack_t'.val (min row2.timers.time_wait.val
                  (min persist_t'.val row2.timers.idle.val))) ∧
              row' = { row2 with
                ack_owed := ack_owed',
                timers := { row2.timers with ack := ack_t', persist := persist_t', wake := wake_t' } }) := by
    have hidle_ex0 :
        ({ row0 with owes := true } : conn.Conn B E).timers.idle.val =
          min ({ row0 with owes := true } : conn.Conn B E).keep_alive_at.val
              ({ row0 with owes := true } : conn.Conn B E).user_timeout_at.val ∧
        (({ row0 with owes := true } : conn.Conn B E).idle = conn.Idle.Off →
          ({ row0 with owes := true } : conn.Conn B E).keep_alive_at = seq.FAR ∧
          ({ row0 with owes := true } : conn.Conn B E).user_timeout_at = seq.FAR) ∧
        (({ row0 with owes := true } : conn.Conn B E).idle = conn.Idle.On →
          ({ row0 with owes := true } : conn.Conn B E).keep_alive_at.val =
            keepAliveDeadline { row0 with owes := true } ∧
          ({ row0 with owes := true } : conn.Conn B E).user_timeout_at.val =
            userTimeoutDeadline { row0 with owes := true }) := by
      simpa [row0, keepAliveDeadline, userTimeoutDeadline] using hidle_exact
    obtain ⟨closed, row1, hidle_eq, _, hidle_f⟩ :=
      idle_due_spec bR bM eR eM { row0 with owes := true } now hiss hidle_ex0
    refine ⟨closed, row1, hidle_eq, fun hcl_f => ?_⟩
    obtain ⟨_, hrow1_shape⟩ := hidle_f hcl_f
    -- `row1` keeps `send`, `congestion`, `rtt_config`, `rtt` unchanged from `row`!
    have hrow1_send : row1.send = row.send := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hrow1_cong : row1.congestion = row.congestion := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hrow1_cfg : row1.rtt_config = row.rtt_config := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hrow1_rtt : row1.rtt = row.rtt := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hrow2 : ∃ row2,
        (if row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val then
          if row1.send.una.val < row1.send.max.val then
            output.Conn.retransmit_timeout bR bM eR eM row1 now = ok row2
          else
            conn.Conn.refresh_cold_mask bR bM eR eM
              { row1 with
                timers := { row1.timers with retransmit := seq.FAR },
                ecn := { row1.ecn with timer_hold := false } } = ok row2
         else row2 = row1) := by
      by_cases hret : row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val
      · simp only [hret, and_self, ↓reduceIte]
        by_cases hmax : row1.send.una.val < row1.send.max.val
        · simp only [hmax, ↓reduceIte]
          obtain ⟨row2, hr2, _, _⟩ := retransmit_timeout_spec bR bM eR eM row1 now
            (by rw [hrow1_send]; exact huna) (by rw [hrow1_send]; exact hdiff)
            (by rw [hrow1_cong]; exact hmss) (by rw [hrow1_cfg]; exact hcfg)
            (by rw [hrow1_cfg]; exact hvalid) (by rw [hrow1_rtt]; exact hbounded)
            (by rw [hrow1_rtt]; exact hrto_lo) (by rw [hrow1_rtt]; exact hrto_hi)
          exact ⟨row2, hr2⟩
        · simp only [hmax, ↓reduceIte]
          obtain ⟨mask, hmask, _⟩ := refresh_cold_mask_spec bR bM eR eM
            { row1 with
                timers := { row1.timers with retransmit := seq.FAR },
                ecn := { row1.ecn with timer_hold := false } }
          exact ⟨_, hmask⟩
      · exact ⟨row1, by simp [hret]⟩
    obtain ⟨row2, hrow2_spec⟩ := hrow2
    refine ⟨row2, hrow2_spec, ?_⟩
    set ack_owed' : Bool :=
      if row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val then true else row2.ack_owed
    set ack_t' : U64 :=
      if row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val then seq.FAR else row2.timers.ack
    set persist_t' : U64 :=
      if (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) ∧
         (row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
          row2.send.next ≠ row2.send.una ∨
          row2.state = .SynSent ∨ row2.state = .SynReceived)
      then seq.FAR else row2.timers.persist
    obtain ⟨wake_t', hwake, hwakev⟩ := timers_settle_spec
      { row2.timers with persist := persist_t', ack := ack_t' }
    refine ⟨ack_owed', ack_t', persist_t', wake_t',
      { row2 with
        ack_owed := ack_owed',
        timers := { row2.timers with ack := ack_t', persist := persist_t', wake := wake_t' } },
      ?_, ?_, ?_, hwakev, rfl⟩
    · rw [seq_reached_eq, bind_ok]
      have hack_step :
          (if decide (row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val) = true
           then ok (true, seq.FAR) else ok (row2.ack_owed, row2.timers.ack)) =
          ok (ack_owed', ack_t') := by
        by_cases h : row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val <;>
          simp [ack_owed', ack_t', h]
      rw [hack_step, bind_ok, seq_reached_eq, bind_ok]
      obtain ⟨u, hu, huv⟩ := conn_unsent_spec bR bM eR eM
        { row2 with ack_owed := ack_owed', timers := { row2.timers with ack := ack_t' } }
      rw [hu, bind_ok]
      set isSyn : Bool := match row2.state with | .SynSent | .SynReceived => true | _ => false
      have hst_m : (match row2.state with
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
          | .TimeWait => ok (conn.State.TimeWait, false)) = ok (row2.state, isSyn) := by
        cases row2.state <;> rfl
      rw [hst_m, bind_ok]
      have hpers_step :
          (if (decide (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) &&
               (((decide (u = 0#u64) || (row2.send.next != row2.send.una)) || isSyn))) = true
           then ok seq.FAR else ok row2.timers.persist) = ok persist_t' := by
        have hu0 : (u = 0#u64) ↔ row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 := by
          constructor
          · intro h; rw [h] at huv; simpa using huv.symm
          · intro h; apply UScalar.eq_of_val_eq; simpa [huv] using h
        have hsyn_iff : isSyn = true ↔ (row2.state = .SynSent ∨ row2.state = .SynReceived) := by
          dsimp only [isSyn]; cases row2.state <;> simp
        by_cases hc : (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) ∧
            (row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
             row2.send.next ≠ row2.send.una ∨
             row2.state = .SynSent ∨ row2.state = .SynReceived)
        · have hb : (decide (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) &&
              ((decide (u = 0#u64) || (row2.send.next != row2.send.una)) || isSyn)) = true := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
              hu0, hsyn_iff]
            refine ⟨hc.1, ?_⟩
            rcases hc.2 with h1 | h2 | h3 | h4
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr h4)
          simp [hb, persist_t', hc]
        · have hb : ¬ ((decide (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) &&
              ((decide (u = 0#u64) || (row2.send.next != row2.send.una)) || isSyn)) = true) := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
              hu0, hsyn_iff]
            rintro ⟨h1, (h2 | h3) | (h4 | h5)⟩
            · exact hc ⟨h1, Or.inl h2⟩
            · exact hc ⟨h1, Or.inr (Or.inl h3)⟩
            · exact hc ⟨h1, Or.inr (Or.inr (Or.inl h4))⟩
            · exact hc ⟨h1, Or.inr (Or.inr (Or.inr h5))⟩
          simp [hb, persist_t', hc]
      rw [hpers_step, bind_ok, hwake, bind_ok]
      rfl
    · by_cases h : row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val <;>
        simp [ack_owed', ack_t', h]
    · by_cases h : (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) ∧
          (row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
           row2.send.next ≠ row2.send.una ∨
           row2.state = .SynSent ∨ row2.state = .SynReceived) <;>
        simp [persist_t', h]
  -- Dispatch the 4 cases of `(wakeDue, twDue)`.
  by_cases hw : wakeDue
  · simp only [hw, decide_true, ↓reduceIte]
    by_cases htw : twDue
    · have htwt := htw_iff'.mpr htw
      simp only [htwt, ↓reduceIte]
      obtain ⟨row', hcl⟩ := hbody_tw htw
      exact ⟨row', hcl, fun h => absurd hw h.1, fun _ => hcl, fun h => absurd htw h.2⟩
    · have htwf : tw_b = false := by
        cases h : tw_b with
        | false => rfl
        | true => exact absurd (htw_iff'.mp h) htw
      simp only [htwf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨closed, row1, hidle_eq, hcont⟩ := hbody_not_tw
      rw [hidle_eq, bind_ok]
      cases closed with
      | true =>
        simp only [↓reduceIte]
        exact ⟨row1, rfl, fun h => absurd hw h.1, fun h => absurd h htw,
          fun _ => ⟨true, row1, hidle_eq, fun _ => rfl, fun h => by cases h⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨row2, hrow2_spec, ack_owed', ack_t', persist_t', wake_t', row', htail, hack_s, hpers_s, hwake_s, hrow'_s⟩ :=
          hcont rfl
        rw [seq_reached_eq, bind_ok]
        have hstep2 :
            (if decide (row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val) = true
             then
               if row1.send.max > row1.send.una
               then output.Conn.retransmit_timeout bR bM eR eM row1 now
               else conn.Conn.refresh_cold_mask bR bM eR eM
                 { row1 with
                     timers := { row1.timers with retransmit := seq.FAR },
                     ecn := { row1.ecn with timer_hold := false } }
             else ok row1) = ok row2 := by
          by_cases hret : row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val
          · simp only [hret, and_self, decide_true, ↓reduceIte] at hrow2_spec ⊢
            by_cases hmax : row1.send.una.val < row1.send.max.val
            · have hgt : row1.send.max > row1.send.una := by simpa [uscalar_gt_iff] using hmax
              simp only [hmax, ↓reduceIte] at hrow2_spec
              simpa [hgt] using hrow2_spec
            · have hngt : ¬ (row1.send.max > row1.send.una) := by simpa [uscalar_gt_iff] using hmax
              simp only [hmax, ↓reduceIte] at hrow2_spec
              simpa [hngt] using hrow2_spec
          · simp only [hret, decide_eq_false_iff_not.mpr hret, Bool.false_eq_true, ↓reduceIte] at hrow2_spec ⊢
            rw [hrow2_spec]
        rw [hstep2, bind_ok]
        exact ⟨row', htail, fun h => absurd hw h.1, fun h => absurd h htw,
          fun _ => ⟨false, row1, hidle_eq, (fun h => by cases h),
            (fun _ => ⟨row2, hrow2_spec, ack_owed', ack_t', persist_t', wake_t',
              hack_s, hpers_s, hwake_s, hrow'_s⟩)⟩⟩
  · simp only [decide_eq_false_iff_not.mpr hw, Bool.false_eq_true, ↓reduceIte]
    by_cases htw : twDue
    · have htwt := htw_iff'.mpr htw
      simp only [htwt, ↓reduceIte]
      obtain ⟨row', hcl⟩ := hbody_tw htw
      exact ⟨row', hcl, fun h => absurd htw h.2, fun _ => hcl, fun h => absurd h.1 hw⟩
    · have htwf : tw_b = false := by
        cases h : tw_b with
        | false => rfl
        | true => exact absurd (htw_iff'.mp h) htw
      simp only [htwf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨row0, rfl, fun _ => rfl, fun h => absurd h htw, fun h => absurd h.1 hw⟩

theorem tick_if_not_deferred_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (htick : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
      ∃ row1, output.Conn.tick bR bM eR eM row now = ok row1) :
    ((row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      tick_if_not_deferred bR bM eR eM row now = ok ((false, false), row)) ∧
    ((row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
      ∃ row1, output.Conn.tick bR bM eR eM row now = ok row1 ∧
        tick_if_not_deferred bR bM eR eM row now =
          ok ((row1.reports.pending, row1.retrans.negative_advice_owed), row1)) := by
  have hval : (row.cold_mask &&& conn.COLD_DEFERRED).val =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := rfl
  constructor
  · intro hne
    unfold tick_if_not_deferred
    simp only [lift, bind_ok]
    have hne_u8 : row.cold_mask &&& conn.COLD_DEFERRED ≠ 0#u8 := by
      intro h; apply hne; rw [← hval, h]; rfl
    simp [hne_u8]
  · intro hzero
    obtain ⟨row1, htick_eq⟩ := htick hzero
    refine ⟨row1, htick_eq, ?_⟩
    unfold tick_if_not_deferred
    simp only [lift, bind_ok]
    have hzero_u8 : row.cold_mask &&& conn.COLD_DEFERRED = 0#u8 :=
      UScalar.eq_of_val_eq (by simpa [hval] using hzero)
    simp [hzero_u8, htick_eq]

#print axioms output_tick_spec
#print axioms tick_if_not_deferred_spec

end TcpLayerTopTimersTickRto
