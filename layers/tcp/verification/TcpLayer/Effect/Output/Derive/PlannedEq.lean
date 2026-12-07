module

public import FictionetLayerTcp.Groups.output_Plan_Insts_CoreCmpPartialEqPlan_eq
public import TcpLayer.Effect.Output.Derive.PlanEq

@[expose] public section

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Matching planning outcomes compare their plans when both carry a segment. -/
theorem output.Planned.eq_eq (left right : output.Planned) :
    output.Planned.Insts.CoreCmpPartialEqPlanned.eq left right =
      (match left, right with
      | .Segment a, .Segment b =>
        ok (decide (a.seq = b.seq ∧ a.text = b.text ∧ a.flags = b.flags))
      | .Held, .Held | .Nothing, .Nothing => ok true
      | _, _ => ok false) := by
  unfold output.Planned.Insts.CoreCmpPartialEqPlanned.eq
  cases left <;> cases right <;> simp [read_discriminant, output.Plan.eq_eq]

end fictionet_layer_tcp
