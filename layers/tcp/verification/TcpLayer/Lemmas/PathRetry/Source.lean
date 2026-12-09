import TcpLayer.Inv.PathRetry.Frame
import TcpLayer.Lemmas.PathRetry.Timing
import TcpLayer.Effect.Flight.HasRetry

/-! # A path retry planned from the prepared row

`Tcp::prepare` plans from a copy `src` of the row that differs only in the
congestion window, the controller and the clock. `PlanSource` names what the
copy shares with the row; with it a `plan_path_retry` plan of the copy has
the row's `RowPathRetry` behind every position it sends again. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The planner ran `plan_path_retry` on `src`, a copy of `row` with the same
flight table, send positions and agreed options, and it gave `plan`. -/
structure PlanSource (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row src : conn.Conn B E) (plan : output.Plan) : Prop where
  tracked : src.flight = row.flight
  send : src.incarnation.send = row.incarnation.send
  agreed : src.incarnation.agreed = row.incarnation.agreed
  recover : src.incarnation.congestion.recover = row.incarnation.congestion.recover
  running : flight.Flight.has_retry src.flight = ok true
  chosen : output.Conn.plan_path_retry bR bM eR eM src = ok (some plan)

/-- A planned path retry leaves SND.NXT at SND.MAX and starts at an
outstanding position. -/
theorem PlanSource.span {row src : conn.Conn B E} {plan : output.Plan}
    (source : PlanSource bR bM eR eM row src plan) :
    row.send.next = row.send.max ∧ row.send.una.val ≤ plan.seq.val ∧
      plan.seq.val < row.send.max.val ∧ plan.seq.val + plan.text.val ≤ row.send.max.val := by
  obtain ⟨atMax, _, una, _, _, max, payload⟩ :=
    TcpLayerFlight.plan_path_retry_some_pure source.chosen
  rw [source.send] at atMax una max
  refine ⟨atMax, una, ?_, max⟩
  cases payload with
  | data positive _ _ =>
    change plan.seq.val < row.incarnation.send.max.val
    omega
  | fin _ _ _ _ _ before _ _ =>
    rw [source.send] at before
    exact before

/-- While SND.UNA is at or below `recover` the repair starts at SND.UNA
(RFC 6675 section 5.1: after a timeout the first segment goes first). -/
theorem PlanSource.at_una {row src : conn.Conn B E} {plan : output.Plan}
    (source : PlanSource bR bM eR eM row src plan)
    (inRecovery : row.incarnation.send.una ≤ row.incarnation.congestion.recover) :
    plan.seq = row.incarnation.send.una := by
  have order := TcpLayerFlight.plan_path_retry_post_rto_order source.chosen
    (by rw [source.send, source.recover]; exact inRecovery)
  rw [source.send] at order
  exact order

/-- The retry of the row is running. -/
theorem PlanSource.active {row src : conn.Conn B E} {plan : output.Plan}
    (source : PlanSource bR bM eR eM row src plan) : row.flight.retry_end ≠ 0#u64 := by
  have running := source.running
  rw [TcpEffect.flight_has_retry_eq, source.tracked] at running
  intro stopped
  rw [stopped] at running
  rw [Result.ok.injEq] at running
  exact absurd running (by decide)

/-- Every position of the planned retry, data or FIN, meets the path-MTU arm
against the row's log. -/
theorem PlanSource.arm {law : PoolProofs.Lawful eR eM} {row src : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)} {plan : output.Plan} {textBound : Nat}
    (source : PlanSource bR bM eR eM row src plan)
    (retry : RowPathRetry law row agreed tr)
    (wf : FlightWf law row.flight row.send.iss.val row.send.una.val row.send.max.val textBound)
    (maxInRange : row.send.max.val < seq.LIMIT.val)
    {pos : Nat} (low : plan.seq.val ≤ pos)
    (high : pos < plan.seq.val + plan.text.val ∨
      (plan.flags.val.testBit 0 = true ∧
        ∃ at_ : U64, row.send.fin = .Sent at_ ∧ at_.val = pos)) :
    PathRetryArm agreed tr (UInt32.ofNat pos) := by
  have una : src.send.una = row.send.una := congrArg conn.Sending.una source.send
  have max : src.send.max = row.send.max := congrArg conn.Sending.max source.send
  have iss : src.send.iss = row.send.iss := congrArg conn.Sending.iss source.send
  have fin : src.incarnation.send.fin = row.incarnation.send.fin :=
    congrArg conn.Sending.fin source.send
  have mss : src.agreed.send_mss = row.agreed.send_mss :=
    congrArg conn.Agreed.send_mss source.agreed
  have retrySrc : RowPathRetry law src agreed tr := retry.of_row source.tracked una max fin mss
  have wfSrc : FlightWf law src.flight src.send.iss.val src.send.una.val src.send.max.val
      textBound := by
    rw [source.tracked, iss, una, max]
    exact wf
  have active : src.flight.retry_end ≠ 0#u64 := by
    rw [source.tracked]
    exact source.active
  refine path_retry_plan_arm retrySrc wfSrc (by rw [max]; exact maxInRange) active source.chosen
    low ?_
  rcases high with inText | ⟨finBit, at_, sent, atFin⟩
  · exact Or.inl inText
  · exact Or.inr ⟨finBit, at_, fin.trans sent, atFin⟩

/-- The first position of the planned retry meets the arm. -/
theorem PlanSource.first_arm {law : PoolProofs.Lawful eR eM} {row src : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)} {plan : output.Plan} {textBound : Nat}
    (source : PlanSource bR bM eR eM row src plan)
    (retry : RowPathRetry law row agreed tr)
    (wf : FlightWf law row.flight row.send.iss.val row.send.una.val row.send.max.val textBound)
    (maxInRange : row.send.max.val < seq.LIMIT.val) :
    PathRetryArm agreed tr (UInt32.ofNat plan.seq.val) := by
  refine source.arm retry wf maxInRange (Nat.le_refl _) ?_
  obtain ⟨_, _, _, _, _, _, payload⟩ := TcpLayerFlight.plan_path_retry_some_pure source.chosen
  cases payload with
  | data positive _ _ => exact Or.inl (by omega)
  | fin _ _ sent _ flags _ _ _ =>
    refine Or.inr ⟨?_, plan.seq, ?_, rfl⟩
    · rw [flags, arrive.ACK_eq, arrive.FIN_eq]
      decide
    · exact (congrArg conn.Sending.fin source.send).symm.trans sent

end TcpLayerPathRetry
