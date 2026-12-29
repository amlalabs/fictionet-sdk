import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Driven.IfaceChain
import StackProofs.Effect.Tx.PrepareLower
import FictionetStack.Groups.Upper

/-! # The stack's lower preparation and the full four-layer `Chain` preparation -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_core
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackDriven.Prepare

variable {im : IpMemory}

variable {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- Network refusals already use the same units at the Stack boundary. -/
theorem network_forward_refusal (im : IpMemory) (network : _) (why : _) :
    (networkTakes lm im).LayerInst.forward_refusal network why = ok why := by
  simp [layer.Chain.Insts.Fictionet_coreLayerLayer.forward_refusal, layer.Layer.forward_refusal.default]

end StackDriven.Prepare

#print axioms StackDriven.Prepare.network_forward_refusal
