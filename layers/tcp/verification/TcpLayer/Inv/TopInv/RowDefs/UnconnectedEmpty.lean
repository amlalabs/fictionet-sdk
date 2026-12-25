import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf

/-! # A row without a connection holds no text (`UnconnectedEmpty`)

A SEND in LISTEN is refused, and a connection that ends empties its send buffer or had nothing left in it. So
nothing waits for a window in LISTEN or in CLOSED, and neither state starts a persist timer. It is the
`unconnected_empty` clause of `RowSlotWfWith`, and `unconnected_empty_kept` is its default. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

/-- In LISTEN and in CLOSED the send buffer, of length `queued`, is empty. -/
def UnconnectedEmpty (state : conn.State) (queued : Usize) : Prop := ¬ HasFourTuple state → queued = 0#usize

/-- A state other than CLOSED and LISTEN has a connection. -/
theorem four_of_live {state : conn.State} (closed : state ≠ .Closed) (listens : state ≠ .Listen) :
    HasFourTuple state := by
  cases state <;> first | trivial | exact absurd rfl closed | exact absurd rfl listens

namespace UnconnectedEmpty

variable {state state' : conn.State} {queued queued' : Usize}

theorem listen (empty : UnconnectedEmpty state queued) (listens : state = .Listen) : queued = 0#usize :=
  empty (by rw [listens]; exact id)

theorem closed (empty : UnconnectedEmpty state queued) (closed : state = .Closed) : queued = 0#usize :=
  empty (by rw [closed]; exact id)

/-- Frame: the length is kept, and no connection ends. -/
theorem of_frame (kept : UnconnectedEmpty state queued) (ends : ¬ HasFourTuple state' → ¬ HasFourTuple state)
    (same : queued' = queued) : UnconnectedEmpty state' queued' :=
  fun now => same.trans (kept (ends now))

theorem of_four (four : HasFourTuple state) : UnconnectedEmpty state queued := fun none_ => (none_ four).elim

theorem of_live (closed : state ≠ .Closed) (listens : state ≠ .Listen) : UnconnectedEmpty state queued :=
  of_four (four_of_live closed listens)

end UnconnectedEmpty

end TcpLayerTopInv

/-- The `unconnected_empty` clause of a row from a hypothesis that has it, for a row that keeps its state and the
length by `rfl`; or from one that names a state with a connection. -/
elab "unconnected_empty_kept_base" : tactic =>
  TcpLayerTopInv.FlightKept.fromHypotheses #[
    fun h => `(tactic| exact $h),
    fun h => `(tactic| exact ($h).unconnected_empty),
    fun h => `(tactic| exact ($h).slot_wf.unconnected_empty),
    fun h => `(tactic| exact TcpLayerTopInv.UnconnectedEmpty.of_four $h),
    fun h => `(tactic| exact TcpLayerTopInv.UnconnectedEmpty.of_live $h (by assumption)),
    fun h => `(tactic| exact fun none_ => (none_ (($h).symm ▸ trivial)).elim)]

macro "unconnected_empty_kept" : tactic =>
  `(tactic|
    first
    | exact fun _ => rfl
    | exact TcpLayerTopInv.UnconnectedEmpty.of_four trivial
    | unconnected_empty_kept_base
    | (subst_vars; unconnected_empty_kept_base))
