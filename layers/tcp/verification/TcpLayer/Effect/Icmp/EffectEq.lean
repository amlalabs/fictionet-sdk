import FictionetLayerTcp.Groups.icmp_Effect

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

namespace TcpEffect

/-- Effect equality compares whether each outcome keeps the row or aborts it. -/
theorem icmp_effect_eq_eq (left right : icmp.Effect) :
    icmp.Effect.Insts.CoreCmpPartialEqEffect.eq left right =
      ok (match left, right with
      | .Kept, .Kept | .Abort, .Abort => true
      | _, _ => false) := by
  unfold icmp.Effect.Insts.CoreCmpPartialEqEffect.eq
  cases left <;> cases right <;> simp [icmp.Effect.read_discriminant]

end TcpEffect
