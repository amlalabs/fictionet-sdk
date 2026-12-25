import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf

/-! # A listener holds no text (`ListenerEmpty`)

A SEND in LISTEN is refused, and a connection that goes back to LISTEN empties its send buffer
(`abandon`, arrive.rs). So nothing waits for a window in LISTEN, and `resume_wait` starts no persist timer
there. It is the `listener_empty` clause of `RowSlotWfWith`, and `listener_empty_kept` is its default. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

/-- In LISTEN the send buffer, of length `queued`, is empty. -/
def ListenerEmpty (state : conn.State) (queued : Usize) : Prop := state = .Listen → queued = 0#usize

/-- Frame: the length is kept, and no other state becomes LISTEN. -/
theorem ListenerEmpty.of_frame {state state' : conn.State} {queued queued' : Usize}
    (kept : ListenerEmpty state queued) (listens : state' = .Listen → state = .Listen)
    (same : queued' = queued) : ListenerEmpty state' queued' :=
  fun now => same.trans (kept (listens now))

/-- A row with a four-tuple is not in LISTEN. -/
theorem ListenerEmpty.of_four {state : conn.State} {queued : Usize} (four : HasFourTuple state) :
    ListenerEmpty state queued :=
  fun listens => by rw [listens] at four; exact four.elim

end TcpLayerTopInv

/-- The `listener_empty` clause of a row from a hypothesis that has it, for a row that keeps its state and the
length by `rfl`; or from one that names another state. -/
elab "listener_empty_kept_base" : tactic =>
  TcpLayerTopInv.FlightKept.fromHypotheses #[
    fun h => `(tactic| exact $h),
    fun h => `(tactic| exact ($h).listener_empty),
    fun h => `(tactic| exact ($h).slot_wf.listener_empty),
    fun h => `(tactic| exact TcpLayerTopInv.ListenerEmpty.of_four $h),
    fun h => `(tactic| exact fun listens => absurd listens $h),
    fun h => `(tactic| exact fun listens => nomatch ($h).symm.trans listens)]

macro "listener_empty_kept" : tactic =>
  `(tactic|
    first
    | exact fun _ => rfl
    | exact fun listens => nomatch listens
    | listener_empty_kept_base
    | (subst_vars; listener_empty_kept_base))
