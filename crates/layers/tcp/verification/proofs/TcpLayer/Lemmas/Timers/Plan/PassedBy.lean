import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.StampHeld
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Lemmas.Timers.Plan.PlanFirstTotal
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal

/-! # A plan that passes by what waits

The planner tries new text and the FIN before it asks the peer (`plan_ask`). So an answer `Held`, and a probe below
SND.UNA, both say that nothing of what waits could go (`PassedBy`). With nothing in
flight such an answer comes from `plan_new` (`passed_of_new`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj sub0_val)
open TcpLayerTopInv (HasFourTuple)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row : conn.Conn B E} {out : output.Planned} {plan : output.Plan}

/-- The planner holds what waits, or asks the peer with a segment below SND.UNA. -/
inductive PassedBy (row : conn.Conn B E) : output.Planned → Prop
  | held : PassedBy row .Held
  | ask {plan : output.Plan} (below : plan.seq.val < row.incarnation.send.una.val)
      (ordered : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
      (within : row.incarnation.send.una.val ≤ row.incarnation.send.max.val) : PassedBy row (.Segment plan)

theorem PassedBy.not_from_una (passed : PassedBy row (.Segment plan))
    (le : row.incarnation.send.una.val ≤ plan.seq.val) : False := by
  cases passed with
  | ask below _ _ => exact absurd le (Nat.not_le.mpr below)

theorem PassedBy.not_next (passed : PassedBy row (.Segment plan)) (at_ : plan.seq = row.incarnation.send.next) :
    False := by
  cases passed with
  | ask below ordered _ => rw [at_] at below; exact absurd ordered (Nat.not_le.mpr below)

theorem PassedBy.not_ack (passed : PassedBy row out) {ack : Option output.Plan}
    (run : output.Conn.plan_ack iR iM eR eM row = ok ack) (seg : output.segment_or_nothing ack = ok out) : False := by
  cases passed with
  | held => exact TcpEffect.segment_or_nothing_not_held seg
  | ask below _ within =>
    obtain rfl := TcpEffect.segment_or_nothing_segment.mp seg
    cases (TcpEffect.plan_ack_effect iR iM eR eM row _).mp run with
    | owed _ _ =>
      rcases TcpEffect.emptySeqOf_cases row.incarnation.send with ⟨una, -⟩ | max_
      · exact below.ne (congrArg UScalar.val una)
      · exact (within.trans (congrArg UScalar.val max_).ge).not_gt below

theorem PassedBy.not_syn (passed : PassedBy row out) {flags : U8} {syn : Option output.Plan}
    (run : output.Conn.plan_syn iR iM eR eM row flags = ok syn) (seg : output.segment_or_nothing syn = ok out) :
    False := by
  cases (TcpEffect.plan_syn_effect iR iM eR eM row flags _).mp run with
  | ack _ ack => exact passed.not_ack ack seg
  | syn atIss =>
    obtain rfl := ok_inj ((TcpEffect.segment_or_nothing_segment.mpr rfl).symm.trans seg)
    exact passed.not_next atIss.symm

theorem PassedBy.not_limited (passed : PassedBy row (.Segment plan)) {unsent : U64}
    (run : output.Conn.plan_limited_transmit iR iM eR eM row unsent = ok (some plan)) : False := by
  cases (TcpEffect.plan_limited_transmit_effect iR iM eR eM row unsent _).mp run
  exact passed.not_next rfl

/-- What waits is passed by only once the SYN is acknowledged, and before TIME-WAIT. -/
theorem PassedBy.states (passed : PassedBy row out) (run : output.Conn.plan iR iM eR eM row = ok out) :
    HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ .SynSent ∧ row.incarnation.state ≠ .SynReceived ∧
      row.incarnation.state ≠ .TimeWait := by
  cases (TcpEffect.plan_effect iR iM eR eM row _).mp run with
  | ack _ ack seg => exact (passed.not_ack ack seg).elim
  | syn _ syn seg => exact (passed.not_syn syn seg).elim
  | synReceived _ run =>
    cases (TcpEffect.plan_syn_received_effect _ _ _ _ _ _).mp run with
    | syn _ syn seg => exact (passed.not_syn syn seg).elim
    | fin => exact (passed.not_next rfl).elim
    | ack _ _ ack seg => exact (passed.not_ack ack seg).elim
  | opened state _ =>
    rcases state with e | e | e | e | e | e <;> rw [e] <;> exact ⟨trivial, nofun, nofun, nofun⟩

/-- With nothing in flight a retransmission carries no text, and starts at SND.UNA or above. -/
private theorem resend_empty (una : row.incarnation.send.una = row.incarnation.send.max) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    {plan : output.Plan} (run : output.Conn.plan_resend iR iM eR eM row = ok (some plan)) :
    plan.text.val = 0 ∧ row.incarnation.send.una.val ≤ plan.seq.val := by
  have una := congrArg UScalar.val una
  cases (TcpEffect.plan_resend_effect iR iM eR eM row _).mp run with
  | lost _ lost =>
    have go : ∀ out, TcpEffect.PlanLostRun iR iM eR eM row out → out = some plan →
        plan.text.val = 0 ∧ row.incarnation.send.una.val ≤ plan.seq.val := by
      intro out run same
      match run with
      | .no_hole .. | .blocked .. => cases same
      | .planned (from_ok := start) (edge_ok := edge) (hole_ok := hole) (has_hole := some_) .. =>
        exfalso
        obtain ⟨last, lastRun, lastLe⟩ := lost_edge_total eR eM law row sack mss (by omega)
        obtain rfl := ok_inj (lastRun.symm.trans edge)
        obtain ⟨from_, to_, holeRun, bounds⟩ := first_hole_total eR eM law row.sacked _ last sack.len_le
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (holeRun.symm.trans hole))
        have := bounds (Nat.lt_of_not_le some_)
        have := TcpEffect.max64_val start
        have := Nat.lt_of_not_le some_
        omega
    exact go _ ((TcpEffect.plan_lost_effect iR iM eR eM row _).mp lost) rfl
  | first _ first =>
    have go : ∀ out, TcpEffect.PlanFirstRun iR iM eR eM row out → out = some plan →
        plan.text.val = 0 ∧ row.incarnation.send.una.val ≤ plan.seq.val := by
      intro out run same
      match run with
      | .dropped .. => cases same
      | .probe (probe := probe) .. =>
        exfalso
        unfold TcpEffect.planFirstZeroWinProbe at probe
        simp only [Bool.and_eq_true, decide_eq_true_eq] at probe
        have sent : row.incarnation.send.una.val < row.incarnation.send.max.val := probe.1.1.1.2
        omega
      | .planned (from_ok := start) (hole_ok := hole) (span := span) (min1_ok := first) (min2_ok := second)
          (again_ok := again) .. =>
        cases same
        rw [(TcpEffect.plan_again_fields iR iM eR eM again).1, (TcpEffect.plan_again_fields iR iM eR eM again).2]
        have first := TcpEffect.min64_val first
        have second := TcpEffect.min64_val second
        cases span with
        | hole has _ _ _ _ =>
          exfalso
          unfold TcpEffect.planFirstHasHole at has
          simp only [Bool.and_eq_true, decide_eq_true_eq] at has
          obtain ⟨from_, to_, holeRun, bounds⟩ := first_hole_total eR eM law row.sacked _ _ sack.len_le
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (holeRun.symm.trans hole))
          have := bounds has.2
          have := TcpEffect.max64_val start
          have : from_.val < to_.val := has.2
          omega
        | no_hole _ sent avail =>
          have := sub0_val sent
          have := TcpEffect.min64_val avail
          omega
    exact go _ ((TcpEffect.plan_first_effect iR iM eR eM row _).mp first) rfl

/-- With nothing in flight no retransmission is held back. -/
theorem resend_not_held (una : row.incarnation.send.una = row.incarnation.send.max) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535) {plan : output.Plan}
    (run : output.Conn.plan_resend iR iM eR eM row = ok (some plan))
    (held : output.Conn.stamp_held iR iM eR eM row plan = ok true) : False := by
  have := TcpEffect.stamp_held_text_positive iR iM eR eM held
  have := (resend_empty una law sack mss run).1
  omega

/-- With nothing in flight no segment that is sent again for a smaller path is held back. -/
theorem path_retry_not_held (una : row.incarnation.send.una = row.incarnation.send.max)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val) {plan : output.Plan}
    (run : output.Conn.plan_path_retry iR iM eR eM row = ok (some plan))
    (held : output.Conn.stamp_held iR iM eR eM row plan = ok true) : False := by
  have una := congrArg UScalar.val una
  have positive := TcpEffect.stamp_held_text_positive iR iM eR eM held
  obtain ⟨_, _, start, _, last, _⟩ := TcpLayerFlight.plan_path_retry_retry_bounds run positive
  omega

private theorem open_passed {P : Prop} {out : output.Planned} (una : row.incarnation.send.una = row.incarnation.send.max)
    (new_ : output.Conn.plan_no_resend iR iM eR eM row = ok out → P) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val) (passed : PassedBy row out)
    (run : output.Conn.plan_open iR iM eR eM row = ok out) : P := by
  cases (TcpEffect.plan_open_effect iR iM eR eM row _).mp run with
  | syn _ syn seg => exact (passed.not_syn syn seg).elim
  | fresh _ _ _ run => exact new_ run
  | pathRetry _ _ _ retry _ => exact (passed.not_from_una (TcpLayerFlight.plan_path_retry_some_pure retry).2.1).elim
  | pathRetryAck _ _ _ _ _ ack => exact (passed.not_ack ack (TcpEffect.segment_or_nothing_segment.mpr rfl)).elim
  | pathRetryHeld _ _ _ retry capped _ => exact (path_retry_not_held una retryEnd retry capped).elim
  | owed _ _ run =>
    cases (TcpEffect.plan_owed_effect iR iM eR eM row _).mp run with
    | none _ run => exact new_ run
    | direct selected _ => exact (passed.not_from_una (resend_empty una law sack mss selected).2).elim
    | held selected capped _ => exact (resend_not_held una law sack mss selected capped).elim
    | held_ack _ _ ack => exact (passed.not_ack ack (TcpEffect.segment_or_nothing_segment.mpr rfl)).elim

/-- With nothing in flight the planner passes by what waits only where `plan_new` does. -/
theorem passed_of_new {P : Prop} {out : output.Planned} (una : row.incarnation.send.una = row.incarnation.send.max)
    (new_ : output.Conn.plan_no_resend iR iM eR eM row = ok out → P) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val) (passed : PassedBy row out)
    (run : output.Conn.plan iR iM eR eM row = ok out) : P := by
  cases (TcpEffect.plan_effect iR iM eR eM row _).mp run with
  | ack _ ack seg => exact (passed.not_ack ack seg).elim
  | syn _ syn seg => exact (passed.not_syn syn seg).elim
  | synReceived _ run =>
    cases (TcpEffect.plan_syn_received_effect _ _ _ _ _ _).mp run with
    | syn _ syn seg => exact (passed.not_syn syn seg).elim
    | fin => exact (passed.not_next rfl).elim
    | ack _ _ ack seg => exact (passed.not_ack ack seg).elim
  | opened _ run => exact open_passed una new_ law sack mss retryEnd passed run

end TcpLayerTopTimersPlan
