import FictionetNet
import StackProofs.Acceptance.OnMemory

/-! # The stack's interface in net's -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace NetCalls

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Net's interface on the link memory `lm`. -/
abbrev InterfaceOn (lm : _root_.Link.Calls.LinkMemory) (R MB : Usize) : Type :=
  fictionet_net.iface.InterfaceOf lm.M (Std.Array U32 4#usize) lm.Neighbours (Std.Array fictionet_layer_link.nd.Own 4#usize)
    lm.Neighbours6 (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) lm.Notices R MB

/-- `InterfaceOf::core` lends the stack's interface. -/
theorem interface_core_eq {R MB : Usize} (interface : InterfaceOn lm R MB) :
    fictionet_net.iface.InterfaceOf.impl.core lm.mem interface = ok interface.core := by
  unfold fictionet_net.iface.InterfaceOf.impl.core
  rfl

/-- `InterfaceOf::core_mut` lends it too, and what is left there is the interface's afterwards. -/
theorem interface_core_mut_eq {R MB : Usize} (interface : InterfaceOn lm R MB) :
    fictionet_net.iface.InterfaceOf.core_mut lm.mem interface = ok (interface.core, fun core => { core }) := by
  unfold fictionet_net.iface.InterfaceOf.core_mut
  rfl

end NetCalls
