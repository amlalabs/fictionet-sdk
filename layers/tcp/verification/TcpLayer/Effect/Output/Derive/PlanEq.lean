module

public import FictionetLayerTcp.Groups.output_Plan_Insts_CoreCmpPartialEqPlan_eq

@[expose] public section

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Two plans compare equal when their sequence, text length and flags agree. -/
theorem output.Plan.eq_eq (left right : output.Plan) :
    output.Plan.Insts.CoreCmpPartialEqPlan.eq left right =
      ok (decide (left.seq = right.seq ∧ left.text = right.text ∧ left.flags = right.flags)) := by
  unfold output.Plan.Insts.CoreCmpPartialEqPlan.eq
  by_cases seqEq : left.seq = right.seq <;>
    by_cases textEq : left.text = right.text <;> simp [seqEq, textEq]

end fictionet_layer_tcp
