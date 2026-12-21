import StackProofs.Top.Glue.PollPublicClockContextObservationsContext
import StackProofs.Top.Glue.PollDeferredRouteConfig
import StackProofs.Top.Glue.PollNativeConfigureInstalls4

/-! # Requested addressing against what IP holds

The reads of an interface answer the requested addressing. `set_addressing`
changes only that. A refused `configure` changes nothing. An accepted one makes
the reads answer the new list, gives IP every requested IPv6 address, and gives
IP the first requested IPv4 addresses it has room for: at most four, although
eight can be requested. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- An accepted `Stack.configure` gives IP the first requested IPv4 addresses it has room for. -/
theorem stack_configure_installs4 {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing} (bounds : IpNativeLiveBounds before.ip)
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (true, out)) :
    liveAddrs4 out.ip = (addrs4.val.take n4.val).take (room4 before.ip) :=
  native_configure_installs4 bounds.toLiveBounds ran

/-- An accepted `configure`: the reads answer the new list at once, and IP holds
every requested IPv6 address and the first requested IPv4 addresses it has room for. -/
structure PublicAddressingInstalled (before after : iface.InterfaceOf R MB) (a : iface.Addressing) : Prop where
  addressing : after.cx.addressing = a
  deviceMtu : after.cx.device_ip_mtu = before.cx.device_ip_mtu
  now : after.now = before.now
  changed : after.changed = false
  installed4 : liveAddrs4 after.stack.ip = (requested4 a).take (room4 before.stack.ip)
  installed6 : after.stack.ip.host.six.addresses.val.take after.stack.ip.host.six.len.val = requested6 a
  routes : InstalledContextRoutes after
  room : room4 after.stack.ip = room4 before.stack.ip

theorem public_configure_accepted {before after : iface.InterfaceOf R MB} {a : iface.Addressing}
    {frames : List StackBoundary.Frame} (bounds : IpNativeLiveBounds before.stack.ip)
    (owed : IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) before.stack.ip.host.icmp frames)
    (ran : iface.InterfaceOf.configure before a = ok (true, after)) : PublicAddressingInstalled before after a := by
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
theorem public_configure_refused {before after : iface.InterfaceOf R MB} {a : iface.Addressing}
    (ran : iface.InterfaceOf.configure before a = ok (false, after)) : after = before :=
  iface_configure_false_eq ran

/-- `set_addressing` changes what the reads answer and leaves what IP holds for the next poll. -/
theorem public_set_addressing_reads {before after : iface.InterfaceOf R MB} {a : iface.Addressing}
    (ran : iface.InterfaceOf.set_addressing before a = ok after) :
    after.cx.addressing = a ∧ after.cx.device_ip_mtu = before.cx.device_ip_mtu ∧ after.now = before.now ∧
      after.stack = before.stack ∧ after.changed = true := by
  obtain ⟨_, addressing, mtu, changed, stack, now, _⟩ := iface_set_addressing_exact ran
  exact ⟨addressing, mtu, now, stack, changed⟩

/-- The requested list and what IP holds can differ: with five networks requested,
the source chosen for a host on the fifth is an address past the four IP has room for. -/
theorem source_choice_past_room :
    let net (i : U32) : Cidr4 := ⟨i, 24#u8⟩
    let asked := [net 0x0a000101#u32, net 0x0a000201#u32, net 0x0a000301#u32, net 0x0a000401#u32, net 0x0a000501#u32]
    sourceChoice4 asked 0x0a000509#u32 = some 0x0a000501#u32 ∧
      0x0a000501#u32 ∉ (asked.take 4).map (·.address) := by
  decide

#print axioms stack_configure_installs4
#print axioms public_configure_accepted
#print axioms source_choice_past_room

end StackGlue.Poll
