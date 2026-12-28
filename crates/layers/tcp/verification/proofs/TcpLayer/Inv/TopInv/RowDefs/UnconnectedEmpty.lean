import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf

/-! # A row without a connection holds no text and no segment put off (`UnconnectedEmpty`)

A SEND in LISTEN is refused, and a connection that ends empties its send buffer or had nothing left in it, and
forgets what the layer below put off. So nothing waits for a window in LISTEN or in CLOSED, and neither state starts a persist timer. It is the
`unconnected_empty` clause of `RowSlotWfWith`, and `unconnected_empty_kept` is its default. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

/-- In LISTEN and in CLOSED the send buffer, of length `queued`, is empty, and no first segment is put off. -/
def UnconnectedEmpty (state : conn.State) (queued : Usize) (handoff : conn.FirstHandoff) : Prop :=
  ¬ HasFourTuple state → queued = 0#usize ∧ handoff = .None

/-- A state other than CLOSED and LISTEN has a connection. -/
theorem four_of_live {state : conn.State} (closed : state ≠ .Closed) (listens : state ≠ .Listen) :
    HasFourTuple state := by
  cases state <;> trivial

namespace UnconnectedEmpty

variable {state state' : conn.State} {queued queued' : Usize} {handoff handoff' : conn.FirstHandoff}

theorem listen (empty : UnconnectedEmpty state queued handoff) (listens : state = .Listen) : queued = 0#usize :=
  (empty (by rw [listens]; exact id)).1

theorem closed (empty : UnconnectedEmpty state queued handoff) (closed : state = .Closed) : queued = 0#usize :=
  (empty (by rw [closed]; exact id)).1

/-- Frame: the length and the note are kept, and no connection ends. -/
theorem of_frame (kept : UnconnectedEmpty state queued handoff) (ends : ¬ HasFourTuple state' → ¬ HasFourTuple state)
    (same : queued' = queued) (note : handoff' = handoff) : UnconnectedEmpty state' queued' handoff' :=
  fun now => ⟨same.trans (kept (ends now)).1, note.trans (kept (ends now)).2⟩

theorem of_four (four : HasFourTuple state) : UnconnectedEmpty state queued handoff := fun none_ => (none_ four).elim

theorem of_live (closed : state ≠ .Closed) (listens : state ≠ .Listen) :
    UnconnectedEmpty state queued handoff :=
  of_four (four_of_live closed listens)

end UnconnectedEmpty

end TcpLayerTopInv

/-- The `unconnected_empty` clause of a row from a hypothesis that has it, for a row that keeps its state, the
length and the note by `rfl`; or from one that names a state with a connection. -/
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
    | exact fun _ => ⟨rfl, rfl⟩
    | exact TcpLayerTopInv.UnconnectedEmpty.of_four trivial
    | unconnected_empty_kept_base
    | (subst_vars; unconnected_empty_kept_base))
