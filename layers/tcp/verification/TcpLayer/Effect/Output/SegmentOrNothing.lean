import FictionetLayerTcp

/-! # `output::segment_or_nothing`, the one place proofs read it

`segment_or_nothing` turns a planner's optional segment into what a pull
sends: the segment, or nothing. `segment_or_nothing_eq` states it as
`planned`; proofs read a run through `segment_or_nothing_segment` and
`segment_or_nothing_nothing`, never by unfolding the function.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSegmentOrNothing

/-- What a pull sends for a planner's optional segment. -/
def planned : Option output.Plan → output.Planned
  | none => .Nothing
  | some p => .Segment p

/-- The effect lemma of `segment_or_nothing`, the only proof that unfolds it. -/
theorem segment_or_nothing_eq (o : Option output.Plan) :
    output.segment_or_nothing o = ok (planned o) := by
  unfold output.segment_or_nothing planned
  cases o <;> rfl

/-- A run sends a segment exactly when the planner gave that segment. -/
theorem segment_or_nothing_segment {o : Option output.Plan} {p : output.Plan} :
    output.segment_or_nothing o = ok (.Segment p) ↔ o = some p := by
  rw [segment_or_nothing_eq]
  cases o <;> simp [planned]

/-- A run sends nothing exactly when the planner gave nothing. -/
theorem segment_or_nothing_nothing {o : Option output.Plan} :
    output.segment_or_nothing o = ok .Nothing ↔ o = none := by
  rw [segment_or_nothing_eq]
  cases o <;> simp [planned]

/-- A run never holds a segment back. -/
theorem segment_or_nothing_not_held {o : Option output.Plan} :
    output.segment_or_nothing o ≠ ok .Held := by
  rw [segment_or_nothing_eq]
  cases o <;> simp [planned]

end TcpLayerSegmentOrNothing
