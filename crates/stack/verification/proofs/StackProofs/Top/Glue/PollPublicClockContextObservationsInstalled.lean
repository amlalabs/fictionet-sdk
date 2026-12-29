import StackProofs.Top.Glue.PollPublicClockContextObservationsContext
import StackProofs.Top.Glue.PollDeferredRouteConfig
import StackProofs.Top.Glue.PollNativeConfigureInstalls4

/-! # Requested addressing against what IP holds

The reads of an interface answer the requested addressing. `set_addressing`
changes only that. A refused `configure` changes nothing. An accepted one makes
the reads answer the new list, gives IP every requested IPv6 address, and gives
IP the first requested IPv4 addresses it has room for: at most four. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- An accepted `Stack.configure` gives IP the first requested IPv4 addresses it has room for. -/
theorem stack_configure_installs4 {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing} (bounds : IpNativeLiveBounds before.ip)
    (ran : Stack.configure lm.mem im.mem before addrs4 n4 addrs6 n6 routing = ok (true, out)) :
    liveAddrs4 out.ip = (addrs4.val.take n4.val).take (room4 before.ip) :=
  native_configure_installs4 bounds.toLiveBounds ran

/-- An accepted `configure`: the reads answer the new list at once, and IP holds
every requested IPv6 address and the first requested IPv4 addresses it has room for. -/
structure PublicAddressingInstalled (before after : ifaceOn! lm im) (a : iface.Addressing) : Prop where
  addressing : after.cx.addressing = a
  deviceMtu : after.cx.device_ip_mtu = before.cx.device_ip_mtu
  now : after.now = before.now
  changed : after.changed = false
  installed4 : liveAddrs4 after.stack.ip = (requested4 a).take (room4 before.stack.ip)
  installed6 : after.stack.ip.host.six.addresses.val.take after.stack.ip.host.six.len.val = requested6 a
  routes : InstalledContextRoutes after
  room : room4 after.stack.ip = room4 before.stack.ip

theorem public_configure_accepted {before after : ifaceOn! lm im} {a : iface.Addressing}
    {frames : List StackBoundary.Frame} (bounds : IpNativeLiveBounds before.stack.ip)
    (owed : IpLayerQueue.Owes (StackEffect.Tx.ipMem im) before.stack.ip.host.icmp frames)
    (ran : iface.InterfaceOf.configure lm.mem im.mem before a = ok (true, after)) : PublicAddressingInstalled before after a := by
  obtain ⟨stackRan, afterEq, post, routes, _⟩ := iface_configure_accepted_readback bounds owed ran
  refine ⟨by rw [afterEq], by rw [afterEq], by rw [afterEq], by rw [afterEq],
    stack_configure_installs4 bounds stackRan, ?_, routes, by unfold room4; rw [post.aux.addressLimitsEq]⟩
  have size : a.v6.val.length = 8 := a.v6.property
  rw [post.sixAddrsEq, post.sixLenEq]
  unfold requested6
  by_cases less : a.n6.val ≤ 8
  · rw [Nat.min_eq_left less]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- A refused `configure` changes no read and nothing IP holds. -/
theorem public_configure_refused {before after : ifaceOn! lm im} {a : iface.Addressing}
    (ran : iface.InterfaceOf.configure lm.mem im.mem before a = ok (false, after)) : after = before :=
  iface_configure_false_eq ran

/-- `set_addressing` changes what the reads answer and leaves what IP holds for the next poll. -/
theorem public_set_addressing_reads {before after : ifaceOn! lm im} {a : iface.Addressing}
    (ran : iface.InterfaceOf.set_addressing lm.mem im.mem before a = ok after) :
    after.cx.addressing = a ∧ after.cx.device_ip_mtu = before.cx.device_ip_mtu ∧ after.now = before.now ∧
      after.stack = before.stack ∧ after.changed = true := by
  obtain ⟨_, addressing, mtu, changed, stack, now, _⟩ := iface_set_addressing_exact ran
  exact ⟨addressing, mtu, now, stack, changed⟩

#print axioms stack_configure_installs4
#print axioms public_configure_accepted

end StackGlue.Poll
