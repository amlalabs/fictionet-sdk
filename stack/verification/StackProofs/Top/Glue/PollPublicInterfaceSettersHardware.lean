import FictionetStack
import LinkLayer.Inv.State.Memory

/-! The stack's part of the public hardware address setter. It takes any six octets on Ethernet
and refuses on bare IP. The zero and multicast checks come before it, in the `net` crate. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `i` with the Ethernet address `address` and everything else kept. -/
abbrev withEthernetAddress (i : iface.InterfaceOf R MB) (address : Std.Array U8 6#usize) :
    iface.InterfaceOf R MB :=
  { i with stack := { i.stack with link := { i.stack.link with address := address } } }

/-- Ethernet takes the address and answers `true`. -/
theorem interface_set_ethernet_addr_ethernet (i : iface.InterfaceOf R MB)
    (address : Std.Array U8 6#usize) (medium : i.stack.link.medium = .Ethernet) :
    (do let (stack, back) ← iface.InterfaceOf.stack_mut i
        let (taken, stack') ← Stack.set_ethernet_addr stack address
        ok (taken, back stack')) = ok (true, withEthernetAddress i address) := by
  simp only [iface.InterfaceOf.stack_mut, Stack.set_ethernet_addr, bind_ok,
    Std.uncurry_apply_pair]
  split
  · simp only [bind_ok, ↓reduceIte, Std.uncurry_apply_pair]
  · rename_i other
    exact absurd (medium.symm.trans other) nofun

/-- Bare IP refuses the address and changes nothing. -/
theorem interface_set_ethernet_addr_ip (i : iface.InterfaceOf R MB)
    (address : Std.Array U8 6#usize) (medium : i.stack.link.medium = .Ip) :
    (do let (stack, back) ← iface.InterfaceOf.stack_mut i
        let (taken, stack') ← Stack.set_ethernet_addr stack address
        ok (taken, back stack')) = ok (false, i) := by
  simp only [iface.InterfaceOf.stack_mut, Stack.set_ethernet_addr, medium, bind_ok,
    Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

theorem ethernet_addr_keeps_wake (i : iface.InterfaceOf R MB) (address : Std.Array U8 6#usize) :
    Stack.lower_wake (withEthernetAddress i address).stack = Stack.lower_wake i.stack := rfl

end StackGlue.Poll
