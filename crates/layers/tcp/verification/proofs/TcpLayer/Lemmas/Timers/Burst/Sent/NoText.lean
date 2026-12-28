import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cold.Kept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.ColdSyn
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Retrans.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tail
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix

/-! # A send without text: the cold send fields and the ECN echo it keeps -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row sent : conn.Conn B E} {plan : output.Plan}

/-- What a send without text keeps: only text moves the timestamp octets, their clock, the credit
of Limited Transmit and the ECN echo. -/
structure NoTextKept (row sent : conn.Conn B E) : Prop where
  ts_bytes : sent.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes
  ts_bytes_at : sent.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at
  prev_loss_end : sent.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end
  credit : sent.incarnation.send_cold.limited_credit = row.incarnation.send_cold.limited_credit
  ece_owed : sent.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed
  timer_hold : sent.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold

private theorem NoTextKept.trans {a b c : conn.Conn B E} (ab : NoTextKept a b)
    (bc : NoTextKept b c) : NoTextKept a c where
  ts_bytes := bc.ts_bytes.trans ab.ts_bytes
  ts_bytes_at := bc.ts_bytes_at.trans ab.ts_bytes_at
  prev_loss_end := bc.prev_loss_end.trans ab.prev_loss_end
  credit := bc.credit.trans ab.credit
  ece_owed := bc.ece_owed.trans ab.ece_owed
  timer_hold := bc.timer_hold.trans ab.timer_hold

private theorem retrans_kept {self : conn.Conn B E} {endSeq now : U64} {changed changed_ : Bool}
    (noText : plan.text = 0#u64)
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed_) :
    NoTextKept row sent := by
  have hold := sent_retrans_hold run
  have none : ¬ plan.text > 0#u64 := by rw [noText]; decide
  cases run with
  | skip _ | empty _ _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, hold⟩
  | text_hot text _ _ _ | text_cold text _ _ _ _ => exact absurd text none

private theorem control_kept {prevMax endSeq now : U64} (noText : plan.text = 0#u64)
    (noLoss : row.incarnation.send_cold.prev_loss_end = 0#u64)
    (run : TcpEffect.SentSynFinColdRun iR iM eR eM row plan prevMax endSeq now sent) :
    NoTextKept row sent := by
  cases run with
  | skip _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cold _ _ _ ran =>
    obtain ⟨ece, hold, bytes, clock, loss⟩ := sent_cold_noText noText noLoss ran
    exact ⟨bytes, clock, loss, sent_cold_noText_credit noText (sent_cold_limited ran), ece, hold⟩

/-- **A send without text** (`Conn::sent`) from a row with no previous loss end keeps the
timestamp octets and their clock, the empty loss end, the credit of Limited Transmit, the ECN echo
owed and the ECN hold on the timer. -/
theorem sent_noText (now : U64) (built : output.Built) (noText : built.plan.text = 0#u64)
    (noLoss : row.incarnation.send_cold.prev_loss_end = 0#u64)
    (run : output.Conn.sent iR iM eR eM row built now = ok sent) : NoTextKept row sent := by
  apply sent_walk_prefix iR iM eR eM now row sent built run
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _ _ cursor _ _ _ _ _ _ _ _ _ _ _ _ _ _
    retransRun controlRun tailRun cold1
  have cold5 : self5.incarnation.send_cold = { self1.incarnation.send_cold with
      first_syn_ack := self5.incarnation.send_cold.first_syn_ack } := by
    rw [shape5, shape4, shape3, shape2]
  have ecn5 : self5.incarnation.ecn = { row.incarnation.ecn with
      reduced_until := self5.incarnation.ecn.reduced_until } := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have to5 : NoTextKept row self5 :=
    { ts_bytes := by rw [cold5]; exact cursor.2.2.2.1
      ts_bytes_at := by rw [cold5]; exact cursor.2.2.2.2.1
      prev_loss_end := by rw [cold5]; exact cursor.2.2.2.2.2
      credit := by rw [cold5]; exact cold1.2.2.1
      ece_owed := by rw [ecn5]
      timer_hold := by rw [ecn5] }
  have to6 := to5.trans (retrans_kept noText retransRun)
  have to7 := to6.trans (control_kept noText (to6.prev_loss_end.trans noLoss) controlRun)
  have tail := sent_tail_frame tailRun
  exact to7.trans ⟨by rw [tail], by rw [tail], by rw [tail], by rw [tail], by rw [tail], by rw [tail]⟩

end TcpLayerTopTimersBurstSent
