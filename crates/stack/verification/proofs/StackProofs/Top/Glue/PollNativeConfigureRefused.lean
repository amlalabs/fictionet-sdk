import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import FictionetStack.Groups.iface_InterfaceOf_configure

/-! # A refused configuration changes nothing -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- A rejected `Stack.configure` (`applied = false`) leaves the stack unchanged. -/
theorem stack_configure_false_eq {im : IpMemory}
    {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    (h : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (false, out)) :
    out = before :=
  (stack_configure_native_refused h).1

/-- A rejected `InterfaceOf.configure` (`applied = false`) leaves the interface unchanged. -/
theorem iface_configure_false_eq {im : IpMemory}
    {before after : ifaceOn! lm im} {addressing : iface.Addressing}
    (h : iface.InterfaceOf.configure lm.mem im.mem before addressing = ok (false, after)) :
    after = before := by
  unfold iface.InterfaceOf.configure at h
  obtain ⟨⟨applied, s⟩, hCfg, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases applied with
  | true =>
    simp only [↓reduceIte] at h
    cases (Library.ok_pair_inj h).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hEq := (Library.ok_pair_inj h).2.symm
    have hSt := stack_configure_false_eq hCfg
    rw [hEq, hSt]

#print axioms stack_configure_false_eq
#print axioms iface_configure_false_eq

end StackGlue.Poll
