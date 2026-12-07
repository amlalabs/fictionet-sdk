import FictionetLayerTcp.Groups.icmp_Effect

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

namespace TcpEffect

/-- Cloning an ICMP effect preserves its tag. -/
theorem icmp_effect_clone_eq (effect : icmp.Effect) :
    icmp.Effect.Insts.CoreCloneClone.clone effect = ok effect := by
  unfold icmp.Effect.Insts.CoreCloneClone.clone
  rfl

end TcpEffect
