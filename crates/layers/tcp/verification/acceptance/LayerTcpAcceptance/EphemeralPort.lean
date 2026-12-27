import LayerTcpAcceptance.StackCalls
import TcpLayer.Top.Calls.EphemeralPort

/-! # A drawn port is in the dynamic range, each as likely as any other -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerAcceptance

theorem ephemeral_port : EphemeralPort user.ephemeral_port := fun draw =>
  have ⟨port, run, value, _⟩ := TcpTop.ephemeral_port_eq draw
  ⟨port, run, value⟩

end TcpLayerAcceptance
