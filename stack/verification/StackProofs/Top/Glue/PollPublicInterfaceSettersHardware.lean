import FictionetStack
import LinkLayer.Inv.State.Memory
import LinkLayer.Top.Hardware

/-! The stack's part of the public hardware address setter, which is the link's setter. On
Ethernet it takes an address that is neither zero nor a group; on bare IP it refuses any address. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `i` with the Ethernet address `address` and everything else kept. -/
abbrev withEthernetAddress (i : iface.InterfaceOf R MB) (address : Std.Array U8 6#usize) :
    iface.InterfaceOf R MB :=
  { i with stack := { i.stack with link := { i.stack.link with address := address } } }

/-- Ethernet takes an address that is neither zero nor a group and answers `true`. -/
theorem interface_set_hardware_addr_ethernet (i : iface.InterfaceOf R MB)
    (address : Std.Array U8 6#usize) (medium : i.stack.link.medium = .Ethernet)
    (valid : LinkEffect.isInvalidEthAddress .Ethernet address = false) :
    (do let (stack, back) ← iface.InterfaceOf.stack_mut i
        let (taken, stack') ← Stack.set_hardware_addr stack (some address)
        ok (taken, back stack')) = ok (true, withEthernetAddress i address) := by
  simp only [iface.InterfaceOf.stack_mut, Stack.set_hardware_addr, bind_ok, Std.uncurry_apply_pair,
    LinkHardware.set_hardware_addr_ethernet_valid _ _ _ medium valid]

/-- Bare IP refuses the address and changes nothing. -/
theorem interface_set_hardware_addr_ip (i : iface.InterfaceOf R MB)
    (address : Std.Array U8 6#usize) (medium : i.stack.link.medium = .Ip) :
    (do let (stack, back) ← iface.InterfaceOf.stack_mut i
        let (taken, stack') ← Stack.set_hardware_addr stack (some address)
        ok (taken, back stack')) = ok (false, i) := by
  simp only [iface.InterfaceOf.stack_mut, Stack.set_hardware_addr, bind_ok, Std.uncurry_apply_pair,
    LinkHardware.set_hardware_addr_ip_some _ _ _ medium]

theorem ethernet_addr_keeps_wake (i : iface.InterfaceOf R MB) (address : Std.Array U8 6#usize) :
    Stack.lower_wake (withEthernetAddress i address).stack = Stack.lower_wake i.stack := rfl

end StackGlue.Poll
