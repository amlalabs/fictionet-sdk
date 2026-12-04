module

public import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.Attr

/-! The simp set every derived struct adds its `from_wire` and `to_wire`
lemmas to, so an outer struct's proofs read a nested one through them. -/

public section

register_simp_attr pz_wire
