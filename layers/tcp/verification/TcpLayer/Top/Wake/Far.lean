import TcpLayer.Effect.Seq.Constants

/-! # The time TCP answers when nothing is due -/

open Aeneas Aeneas.Std fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTop

/-- TCP's "no deadline" is the last `u64`. -/
theorem far_eq : seq.FAR = core.num.U64.MAX := seq.FAR_eq

#print axioms far_eq

end TcpLayerTop
