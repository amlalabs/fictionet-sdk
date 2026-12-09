import TcpLayer.Inv.PathRetry.Def
import TcpLayer.Lemmas.Flight.RetryFin

/-! # The path-MTU arm of the retransmission timing rule

A segment planned by `Conn::plan_path_retry` retransmits only positions the
armed reduction backs. This gives the opted-in path-MTU arm of
`RetransmitTimingAtSend` (RFC 1191 section 6.4) for each of them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut flightDataHeaderLen)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The opted-in path-MTU arm of `RetransmitTimingAtSend` for position `y`. -/
def PathRetryArm (agreed : Agreed) (tr : List (Entry Message)) (y : UInt32) : Prop :=
  ∃ j t n, tr[j]? = some (.wire (.pathMtuReduced t n)) ∧
    (if true then
      PathMtuRetryCut agreed (tr.take j) y n ∧
      (inResponse tr j tr.length = true ∨
        (j < tr.length ∧
          ∀ k t' n', j < k → k < tr.length → tr[k]? ≠ some (.wire (.pathMtuConfirmed t' n')))) ∧
      (∀ k z m, j < k → k < tr.length → tr[k]? = some (.sent z m) →
        streamSend agreed (proj (tr.take k)) z.seg = true → occupies z.seg y = false)
    else
      inResponse tr j tr.length = true ∧
      ∃ s, lastTxOf agreed tr y = some s ∧ n < s.bytes.length + s.loc.ipOptionSize)

/-- A position the arming reduction backs meets the arm. -/
theorem ArmedAt.arm {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {agreed : Agreed}
    {tr : List (Entry Message)} {j limit : Nat} {y : UInt32}
    (armed : ArmedAt law row agreed tr j limit) (backed : CutBacks agreed tr j limit y) :
    PathRetryArm agreed tr y := by
  obtain ⟨t, entry⟩ := armed.reduced
  refine ⟨j, t, limit, entry, ?_⟩
  simp only [↓reduceIte]
  exact ⟨backed.cut, Or.inr ⟨(List.getElem?_eq_some_iff.mp entry).1, armed.unconfirmed⟩,
    backed.unsent⟩

/-- Every data position of a planned path retry meets the arm. -/
theorem path_retry_data_arm {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)} {plan : output.Plan} {textBound : Nat}
    (retry : RowPathRetry law row agreed tr)
    (wf : FlightWf law row.flight row.send.iss.val row.send.una.val row.send.max.val textBound)
    (maxInRange : row.send.max.val < seq.LIMIT.val)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (positive : 0 < plan.text.val)
    {pos : Nat} (low : plan.seq.val ≤ pos) (high : pos < plan.seq.val + plan.text.val) :
    PathRetryArm agreed tr (UInt32.ofNat pos) := by
  obtain ⟨i, present, active, fromUna, _, groupStart, _, groupEnd, _, why⟩ :=
    TcpLayerFlight.plan_path_retry_witness wf maxInRange chosen positive
  have running : row.flight.retry_end ≠ 0#u64 := by
    intro stopped
    rw [stopped] at active
    exact active rfl
  obtain ⟨j, limit, armed⟩ := retry.armed running
  have outstanding : row.send.una.val ≤ pos := Nat.le_trans fromUna low
  refine armed.arm (armed.data pos outstanding
    ⟨i, present, Nat.le_trans groupStart low, Nat.lt_of_lt_of_le high groupEnd, ?_⟩)
  rcases why with large | ⟨marked, afterStart, beforeEnd, planEnd⟩
  · exact Or.inl large
  · exact Or.inr ⟨marked, afterStart, beforeEnd, Nat.lt_of_lt_of_le high planEnd⟩

/-- The FIN of a path retry that repairs the FIN meets the arm. -/
theorem path_retry_fin_arm {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)} {at_ : U64}
    (retry : RowPathRetry law row agreed tr)
    (running : row.flight.retry_end ≠ 0#u64)
    (pending : row.flight.retry_fin = true)
    (sent : row.send.fin = .Sent at_) (outstanding : row.send.una.val ≤ at_.val) :
    PathRetryArm agreed tr (UInt32.ofNat at_.val) := by
  obtain ⟨j, limit, armed⟩ := retry.armed running
  exact armed.arm (armed.fin pending at_ sent outstanding)

/-- Every position of a planned path retry meets the arm: a data position
by the group it lies in, the FIN the plan carries by the pending FIN repair.
This is the case `row_retxTim_new` needs for a plan `plan_owed_origin` gives
from `plan_path_retry`. -/
theorem path_retry_plan_arm {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)} {plan : output.Plan} {textBound : Nat}
    (retry : RowPathRetry law row agreed tr)
    (wf : FlightWf law row.flight row.send.iss.val row.send.una.val row.send.max.val textBound)
    (maxInRange : row.send.max.val < seq.LIMIT.val)
    (running : row.flight.retry_end ≠ 0#u64)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    {pos : Nat} (low : plan.seq.val ≤ pos)
    (high : pos < plan.seq.val + plan.text.val ∨
      (plan.flags.val.testBit 0 = true ∧
        ∃ at_ : U64, row.send.fin = .Sent at_ ∧ at_.val = pos)) :
    PathRetryArm agreed tr (UInt32.ofNat pos) := by
  rcases high with inText | ⟨finBit, at_, sent, atFin⟩
  · exact path_retry_data_arm retry wf maxInRange chosen (by omega) low inText
  · obtain ⟨pending, at', sent', outstanding⟩ :=
      TcpLayerFlight.plan_path_retry_fin_pending chosen finBit
    have same : at' = at_ := conn.Fin.Sent.inj (sent'.symm.trans sent)
    subst same
    rw [← atFin]
    exact path_retry_fin_arm retry running pending sent outstanding

end TcpLayerPathRetry
