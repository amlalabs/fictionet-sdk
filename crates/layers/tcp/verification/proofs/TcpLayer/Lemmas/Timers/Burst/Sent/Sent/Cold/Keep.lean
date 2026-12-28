import TcpLayer.Effect.Seq.Max64
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cold.Kept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tail
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix

/-! # `Conn::sent` on the cold send fields and the cold mask

`ColdKeep` says how the largest segment, Limited Transmit's count and credit, the partial-ACK mark
and the kept bits of the cold mask may move in one send. Every stage of `Conn::sent` moves them
so: `sent_retrans_keep` for the retry block, `sent_rest_keep` for the stages after it, and
`sent_keep` for the whole send. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}

/-- The largest segment and the count of Limited Transmit's text do not fall, its credit does not
rise, and the partial-ACK mark and the `keptMask` bits stay. -/
structure ColdKeep (old new : conn.Conn B E) : Prop where
  largest : old.incarnation.send_cold.largest_flight_segment.val ≤
    new.incarnation.send_cold.largest_flight_segment.val
  limited : old.incarnation.send_cold.limited_sent.val ≤ new.incarnation.send_cold.limited_sent.val
  credit : new.incarnation.send_cold.limited_credit.val ≤
    old.incarnation.send_cold.limited_credit.val
  ep_partial : new.incarnation.send_cold.ep_partial = old.incarnation.send_cold.ep_partial
  mask : new.incarnation.cold_mask &&& keptMask = old.incarnation.cold_mask &&& keptMask

theorem ColdKeep.trans {a b c : conn.Conn B E} (ab : ColdKeep a b) (bc : ColdKeep b c) :
    ColdKeep a c :=
  ⟨Nat.le_trans ab.largest bc.largest, Nat.le_trans ab.limited bc.limited,
    Nat.le_trans bc.credit ab.credit, bc.ep_partial.trans ab.ep_partial, bc.mask.trans ab.mask⟩

theorem ColdKeep.of_same {old new : conn.Conn B E}
    (cold : new.incarnation.send_cold = old.incarnation.send_cold)
    (mask : new.incarnation.cold_mask = old.incarnation.cold_mask) : ColdKeep old new :=
  ⟨Nat.le_of_eq (by rw [cold]), Nat.le_of_eq (by rw [cold]), Nat.le_of_eq (by rw [cold]),
    by rw [cold], by rw [mask]⟩

variable {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {old self5 self6 self7 row sent : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64}
  {idle changed changed' : Bool}

/-- `sent_cold` moves the cold send fields as `ColdKeep` says. -/
theorem sent_cold_keep
    (run : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok sent) :
    ColdKeep row sent := by
  have writes := sent_cold_send_cold run
  have limited := limited_run_le (sent_cold_limited run)
  exact ⟨Nat.le_of_eq (congrArg (·.largest_flight_segment.val) writes).symm, limited.1, limited.2,
    congrArg (·.ep_partial) writes, sent_cold_mask run⟩

private theorem largest_keep {largest : U64}
    (run : seq.max64 row.incarnation.send_cold.largest_flight_segment plan.text = ok largest) :
    ColdKeep row (TcpEffect.sentWithLargest row largest) :=
  ⟨by rw [TcpEffect.max64_val run]; exact Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _,
    rfl, rfl⟩

/-- The retry block of `Conn::sent` moves the cold send fields as `ColdKeep` says. -/
theorem sent_retrans_keep
    (run : TcpEffect.SentRetransRun iR iM eR eM old self5 plan endSeq now changed self6 changed') :
    ColdKeep self5 self6 := by
  cases run with
  | skip _ => exact .of_same rfl rfl
  | empty _ _ _ => exact .of_same rfl rfl
  | text_hot _ _ largest _ => exact (largest_keep largest).trans (.of_same rfl rfl)
  | text_cold _ _ largest _ ran =>
    exact ((largest_keep largest).trans (sent_cold_keep ran)).trans (.of_same rfl rfl)

/-- The stages of `Conn::sent` after the retry block move the cold send fields as `ColdKeep`
says. -/
theorem sent_rest_keep
    (controlRun : TcpEffect.SentSynFinColdRun iR iM eR eM self6 plan prevMax endSeq now self7)
    (tailRun : TcpEffect.SentTailRun iR iM eR eM self7 plan now idle changed sent) :
    ColdKeep self6 sent := by
  have control : ColdKeep self6 self7 := by
    cases controlRun with
    | cold _ _ _ ran => exact sent_cold_keep ran
    | skip _ => exact .of_same rfl rfl
  have tail := sent_tail_frame tailRun
  exact control.trans (.of_same (congrArg (·.incarnation.send_cold) tail)
    (congrArg (·.incarnation.cold_mask) tail))

/-- A segment with text leaves the retry block with a largest segment of at least that text. -/
theorem sent_retrans_largest
    (run : TcpEffect.SentRetransRun iR iM eR eM old self5 plan endSeq now changed self6 changed')
    (text : 0 < plan.text.val) :
    plan.text.val ≤ self6.incarnation.send_cold.largest_flight_segment.val := by
  have waits : plan.text > 0#u64 := by scalar_tac
  cases run with
  | skip none =>
    have needs := (TcpEffect.sentNeedsRetrans_iff old self5 plan endSeq).mpr (.inl waits)
    rw [none] at needs
    cases needs
  | empty _ noText _ => exact absurd waits noText
  | text_hot _ _ largest _ =>
    change plan.text.val ≤ _
    rw [TcpEffect.max64_val largest]
    exact Nat.le_max_right _ _
  | text_cold _ _ largest _ ran =>
    refine Nat.le_trans ?_ (sent_cold_keep ran).largest
    rw [TcpEffect.max64_val largest]
    exact Nat.le_max_right _ _

variable (iR iM eR eM)

/-- `Conn::sent` moves the cold send fields as `ColdKeep` says. -/
theorem sent_keep (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) : ColdKeep old sent := by
  apply sent_walk_prefix_karn iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked
    retransRun controlRun tailRun cold1 _karn keep _cwnd5
  have cold5 : self5.incarnation.send_cold = { self1.incarnation.send_cold with
      first_syn_ack := self5.incarnation.send_cold.first_syn_ack } := by
    rw [shape5, shape4, shape3, shape2]
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have start : ColdKeep old self5 :=
    ⟨Nat.le_of_eq (congrArg UScalar.val
        ((congrArg (·.largest_flight_segment) cold5).trans cold1.1)).symm,
      Nat.le_of_eq (congrArg UScalar.val
        ((congrArg (·.limited_sent) cold5).trans cold1.2.1)).symm,
      Nat.le_of_eq (congrArg UScalar.val
        ((congrArg (·.limited_credit) cold5).trans cold1.2.2.1)),
      (congrArg (·.ep_partial) cold5).trans keep.2.2.2.2.2.2.2.2,
      by rw [mask5]⟩
  exact (start.trans (sent_retrans_keep retransRun)).trans (sent_rest_keep controlRun tailRun)

end TcpLayerTopTimersBurstSent
