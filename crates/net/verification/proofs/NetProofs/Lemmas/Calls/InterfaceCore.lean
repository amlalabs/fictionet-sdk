import FictionetNet

/-! # The stack's interface in net's -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace NetCalls

/-- `InterfaceOf::core` lends the stack's interface. -/
theorem interface_core_eq {R MB : Usize} (interface : fictionet_net.iface.InterfaceOf R MB) :
    fictionet_net.iface.InterfaceOf.impl.core interface = ok interface.core := by
  unfold fictionet_net.iface.InterfaceOf.impl.core
  rfl

/-- `InterfaceOf::core_mut` lends it too, and what is left there is the interface's afterwards. -/
theorem interface_core_mut_eq {R MB : Usize} (interface : fictionet_net.iface.InterfaceOf R MB) :
    fictionet_net.iface.InterfaceOf.core_mut interface = ok (interface.core, fun core => { core }) := by
  unfold fictionet_net.iface.InterfaceOf.core_mut
  rfl

end NetCalls
