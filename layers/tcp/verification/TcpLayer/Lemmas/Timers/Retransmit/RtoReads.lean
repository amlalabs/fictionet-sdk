import FictionetLayerTcp
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.Constants

/-! # What the retransmission timeout reads, stated on the row before it

`retransmit_timeout_effect` states the reads of `Conn::retransmit_timeout`
on the row after `clear_limited_transmit` (`since`, `counted`, `r1Reached`,
`r2Due`, `advised`). The tick proofs state the same reads on the row the
tick hands it: the count after this timeout (`rtoExpiryCount`), the R1 and
R2 conditions, and the row with the R1 marks. The lemmas here say the two
agree.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersTickRto

variable {B E : Type}

/-- The Limited Transmit state reset at the start of a retransmission timeout. -/
abbrev clearLimitedTransmit {B E : Type} (row : conn.Conn B E) : conn.Conn B E :=
  let limited := (row.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8
  { row with
    incarnation.cold_mask := if limited then row.incarnation.cold_mask &&& ~~~ conn.COLD_LIMITED else row.incarnation.cold_mask
    incarnation.send_cold := { row.send_cold with
      limited_sent := if limited then 0#u64 else row.send_cold.limited_sent
      limited_credit := if limited then 0#u8 else row.send_cold.limited_credit } }

theorem clearLimitedTransmit_run {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    conn.Conn.clear_limited_transmit bR bM eR eM row = ok (clearLimitedTransmit row) := by
  rewrite [conn.Conn.clear_limited_transmit_eq]; unfold clearLimitedTransmit
  simp only [lift, bind_ok]
  split <;> simp_all

theorem clearLimitedTransmit_deferred {B E : Type} (row : conn.Conn B E) :
    ((clearLimitedTransmit row).incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  unfold clearLimitedTransmit
  dsimp only
  split
  · rw [UScalar.val_and, Nat.and_assoc]
    congr 1
    rewrite [conn.COLD_LIMITED_eq, conn.COLD_DEFERRED_eq]
    decide
  · rfl

/-- The count immediately after this RTO, before either retry threshold is checked. -/
def rtoExpiryCount (row : conn.Conn B E) : U8 :=
  let zwp := decide (row.send.una ≠ row.send.iss) && decide (row.send.window = 0#u64)
  let since := if zwp then row.retrans.probe_since else row.retrans.retry_since
  let answered := match row.incarnation.probe_answered with | .Yes => true | .No => false
  if (decide (since < seq.FAR) && decide (¬ (zwp && answered) = true)) = true then
    core.num.U8.saturating_add row.retrans.retransmissions 1#u8
  else row.retrans.retransmissions

theorem rtoExpiryCount_of_eligible (row : conn.Conn B E)
    (finite : (if !decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)
      then row.retrans.probe_since else row.retrans.retry_since).val < seq.FAR.val)
    (unanswered : ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
      row.incarnation.probe_answered = .Yes)) :
    rtoExpiryCount row = core.num.U8.saturating_add row.retrans.retransmissions 1#u8 := by
  unfold rtoExpiryCount
  by_cases syn : row.send.una = row.send.iss <;>
    by_cases window : row.send.window = 0#u64 <;>
    cases probe : row.incarnation.probe_answered <;>
    simp_all [UScalar.lt_equiv]

open TcpLayerRetransmitTimeout

/-- The row shared by all timeout outcomes, after cancelling selective repair
and clearing limited-transmit bookkeeping. -/
abbrev retransmitCleared (row : conn.Conn B E) : conn.Conn B E :=
  clearLimitedTransmit (retransmitCancelled row)

theorem retransmitCleared_run (row : conn.Conn B E)
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) :
    conn.Conn.clear_limited_transmit iR iM eR eM (retransmitCancelled row) =
      ok (retransmitCleared row) :=
  clearLimitedTransmit_run iR iM eR eM (retransmitCancelled row)

theorem retransmitCleared_deferred (row : conn.Conn B E) :
    ((retransmitCleared row).cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
  clearLimitedTransmit_deferred (retransmitCancelled row)

/-- When the retries started, read on the row before `clear_limited_transmit`. -/
theorem since_clear (row : conn.Conn B E) :
    since (clearLimitedTransmit row) =
      (if !decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)
        then row.retrans.probe_since else row.retrans.retry_since) := by
  unfold since zeroWindow
  by_cases syn : row.send.una = row.send.iss <;>
    by_cases window : row.send.window = 0#u64 <;> simp [syn, window]

/-- The retransmissions counted with this timeout are `rtoExpiryCount`. -/
theorem counted_clear (row : conn.Conn B E) :
    counted (clearLimitedTransmit row) = rtoExpiryCount row := by
  unfold counted probeAnswered answered rtoExpiryCount
  rw [since_clear]
  unfold zeroWindow
  by_cases syn : row.send.una = row.send.iss <;>
    by_cases window : row.send.window = 0#u64 <;>
    cases probe : row.incarnation.probe_answered <;> simp [syn, window]

/-- R1 is reached at this timeout exactly when the tick proofs' R1 condition holds. -/
theorem r1Reached_clear (row : conn.Conn B E) :
    r1Reached (clearLimitedTransmit row) = true ↔
      ((if !decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)
          then row.retrans.probe_since else row.retrans.retry_since).val < seq.FAR.val ∧
        conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧
        ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
          row.incarnation.probe_answered = conn.Answered.Yes)) := by
  unfold r1Reached probeAnswered answered
  rw [since_clear, counted_clear]
  unfold zeroWindow
  by_cases syn : row.send.una = row.send.iss <;>
    by_cases window : row.send.window = 0#u64 <;>
    cases probe : row.incarnation.probe_answered <;>
    simp [syn, window, UScalar.lt_equiv, UScalar.le_equiv]

/-- R2 is reached at this timeout, `el` after the retries started, exactly
when the tick proofs' R2 condition holds. -/
theorem r2Due_clear (row : conn.Conn B E) (now el : U64)
    (elapsed : el.val = now.val - (since (clearLimitedTransmit row)).val) :
    r2Due (clearLimitedTransmit row) el = true ↔
      (let syn : Bool := decide (row.send.una = row.send.iss)
       let zwp : Bool := !syn && (row.send.window == 0#u64)
       let zwpAnswered : Prop :=
         row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
           row.incarnation.probe_answered = conn.Answered.Yes
       let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
       let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
       since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
         r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAnswered) := by
  rw [since_clear] at elapsed
  unfold r2Due probeAnswered answered r2Limit
  rw [since_clear, counted_clear]
  unfold zeroWindow
  by_cases syn : row.send.una = row.send.iss <;>
    by_cases window : row.send.window = 0#u64 <;>
    cases probe : row.incarnation.probe_answered <;>
    simp [syn, window, UScalar.lt_equiv, UScalar.le_equiv, elapsed] at elapsed ⊢

open Classical in
/-- The row every outcome goes on with is the tick proofs' row with the R1
marks. -/
theorem advised_clear (row : conn.Conn B E) :
    advised (clearLimitedTransmit row) =
      (let syn : Bool := decide (row.send.una = row.send.iss)
       let zwp : Bool := !syn && (row.send.window == 0#u64)
       let zwpAnswered : Prop :=
         row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
           row.incarnation.probe_answered = conn.Answered.Yes
       let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
       let r1Hit : Prop := since.val < seq.FAR.val ∧
         conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAnswered
       if r1Hit then
         { clearLimitedTransmit row with
           incarnation.cold_mask := if row.retrans.r1_advised
             then (clearLimitedTransmit row).incarnation.cold_mask
             else (clearLimitedTransmit row).incarnation.cold_mask ||| conn.COLD_RX,
           incarnation.retrans := { row.retrans with
             retransmissions := rtoExpiryCount row
             r1_advised := true
             negative_advice_owed := true },
           reports :=
             match row.retrans.r1_advised, row.settings.reports with
             | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
             | _, _ => row.reports }
       else { clearLimitedTransmit row with
         incarnation.retrans := { row.retrans with retransmissions := rtoExpiryCount row } }) := by
  dsimp only
  have reach := r1Reached_clear row
  unfold advised coldMask r1Advised adviceOwed r1Reports firstR1 reportsOn
  rw [counted_clear]
  by_cases hit : (if !decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)
          then row.retrans.probe_since else row.retrans.retry_since).val < seq.FAR.val ∧
        conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧
        ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
          row.incarnation.probe_answered = conn.Answered.Yes)
  · have reached := reach.mpr hit
    rw [ite_eq_left hit]
    cases advisedBefore : row.retrans.r1_advised <;> cases on : row.settings.reports <;>
      simp [reached]
  · have notReached : r1Reached (clearLimitedTransmit row) = false := by
      cases h : r1Reached (clearLimitedTransmit row)
      · rfl
      · exact absurd (reach.mp h) hit
    rw [ite_eq_right hit]
    simp [notReached]

end TcpLayerTopTimersTickRto
