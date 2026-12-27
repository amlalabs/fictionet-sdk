import FictionetLayerUdp.Groups.connected_ConnectedUdp_Insts_Fictionet_coreLayerLearnsTooBig_learned

/-! # `ConnectedUdp`'s `learned`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- `learned` hands over the lesson the binding keeps and keeps none. -/
theorem learned_effect (binding : connected.ConnectedUdp) :
    connected.ConnectedUdp.Insts.Fictionet_coreLayerLearnsTooBig.learned binding =
      ok (binding.outer_lesson, { binding with outer_lesson := none }) := by
  unfold connected.ConnectedUdp.Insts.Fictionet_coreLayerLearnsTooBig.learned
  rfl

end UdpEffect
