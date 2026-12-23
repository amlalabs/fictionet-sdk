import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf

/-! # No segment of the initial window is counted before text goes (`InitialNone`)

`iw_sent` counts the segments of new text sent while SND.UNA = ISS + 1 (RFC 5681 3.1), and the planner holds
text back once the count is reached (`initial_segments_sent`, output.rs). While SND.MAX is at most ISS + 1 only
our SYN has gone, so the count is zero. Only `sent_cold` raises it, at a segment that moves SND.MAX past
ISS + 1. It is the `initial_none` clause of `RowSlotWfWith`, and `initial_kept` is its default. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

/-- With SND.MAX at most ISS + 1 no segment of text is counted. -/
def InitialNone (iss max sent : U64) : Prop := max.val ≤ iss.val + 1 → sent = 0#u64

/-- Frame: the ISS and the count are kept, and SND.MAX does not go back. -/
theorem InitialNone.of_frame {iss max sent iss' max' sent' : U64} (kept : InitialNone iss max sent)
    (same : iss' = iss) (count : sent' = sent) (later : max.val ≤ max'.val) : InitialNone iss' max' sent' :=
  fun none_ => count.trans (kept (later.trans (none_.trans (by rw [same]))))

/-- Frame: the ISS is kept, SND.MAX does not go back, and the count is as before or none. -/
theorem InitialNone.of_run {iss max sent iss' max' sent' : U64} (kept : InitialNone iss max sent)
    (count : sent' = sent ∨ sent' = 0#u64) (same : iss' = iss) (later : max.val ≤ max'.val) :
    InitialNone iss' max' sent' :=
  count.elim (fun count => kept.of_frame same count later) (fun zero _ => zero)

/-- Text has gone. -/
theorem InitialNone.of_past {iss max sent : U64} (past : iss.val + 1 < max.val) : InitialNone iss max sent :=
  fun none_ => absurd past (Nat.not_lt.mpr none_)

end TcpLayerTopInv

/-- The `initial_none` clause of a row from a hypothesis that has it, for a row that keeps its ISS, SND.MAX and
count by `rfl`; or a count that is zero by `rfl`. -/
elab "initial_kept_base" : tactic =>
  TcpLayerTopInv.FlightKept.fromHypotheses #[
    fun h => `(tactic| exact $h),
    fun h => `(tactic| exact ($h).initial_none),
    fun h => `(tactic| exact ($h).slot_wf.initial_none)]

macro "initial_kept" : tactic =>
  `(tactic| first | exact fun _ => rfl | initial_kept_base | (subst_vars; initial_kept_base))
