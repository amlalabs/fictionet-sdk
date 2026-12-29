import TcpWork.Calls.OutputConnPlanOpen
import FictionetLayerTcp.Groups.output_Conn_plan
import FictionetLayerTcpCounted.output_Conn_plan

/-! # Work of `output.Conn.plan`

One step, then by state an ACK, a SYN, or `plan_open` in a synchronized
state; only there is the path-retry walk made, so its work enters as `X`
for those states. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- The states in which `output.Conn.plan` plans with `plan_open`. -/
def PlansOpen (st : conn.State) : Prop :=
  st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 ∨ st = .CloseWait ∨ st = .Closing ∨
    st = .LastAck

theorem output.Conn.plan.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (X : Nat)
    (hX : PlansOpen self.incarnation.state → (self.incarnation.send.next.val - self.incarnation.send.una.val + 1) * (13 + 15 * self.flight.len.val + 2 * self.sacked.len.val) ≤ X) :
    Bounded (output.Conn.plan i1 i2 i3 i4 self) (165 + 12 * self.sacked.len.val + X) := by
  unfold output.Conn.plan
  cases hs : self.incarnation.state
  all_goals dsimp only
  all_goals first
    | bound_done
    | (have hX' := hX (by simp [PlansOpen, hs])
       bound_done)

end fictionet_layer_tcp.Counted
