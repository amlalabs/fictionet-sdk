import StackProofs.Top.Glue.PollEntryBareIpConfiguredLink
import StackProofs.Top.Glue.PollNativeIpv6ConfigureContrast

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open fictionet_interface_packets
open LinkLayerState LinkLayerNdCore LinkLayerBareIp
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The addresses in the active prefix of the native Link ownership table. -/
def nativeLinkOwnAddresses (link : StackDriven.LinkState) : List U128 :=
  (link.nd.own.val.take link.nd.own_len.val).map nd.Own.address

/-- A fresh, valid static request at native Link capacity returns the identical
bare-IP Link state. In particular it queues no assignment report. -/
theorem bareIp_static_install_at_capacity
    {c : _root_.Link.Calls.Config} {s : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    (inv : BareIpInv c s q) (now : U64) (addr : U128)
    (mtu : 1280 ≤ s.device_mtu.val) (full : s.nd.own_len = 4#usize)
    (fresh : addr ∉ nativeLinkOwnAddresses s)
    (nonzero : addr ≠ 0#u128) (nonloopback : addr ≠ 1#u128)
    (nonmulticast : addr.val / 2 ^ 120 ≠ 255) :
    discovery.Link.request linkMem s now (.Install addr false none none) = ok s := by
  obtain ⟨slot, place⟩ := own_place_spec s.nd addr inv.own_len_le
  have slotEnd : slot = s.nd.own_len := by
    apply UScalar.eq_of_val_eq
    apply Nat.le_antisymm place.le
    by_contra! lt
    obtain ⟨entry, read, addressEq⟩ := place.found lt
    apply fresh
    exact List.mem_map.mpr ⟨entry, List.mem_of_getElem? (by
      rw [List.getElem?_take_of_lt lt]
      exact read), addressEq⟩
  have withdraw : discovery.Link.withdraw_own linkMem s addr = ok s := by
    unfold discovery.Link.withdraw_own
    rw [place.run, Std.bind_ok, slotEnd]
    simp
  have capacity : nd.Nd.own_capacity linkMem s.nd = ok 4#usize := by
    unfold nd.Nd.own_capacity
    rw [bare_own_ref, Std.bind_ok]
    congr 1
    exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.nd.own.property])
  have enabled : Link.ipv6_disabled linkMem s = ok false := by
    rw [LinkEffect.ipv6_disabled_eq, decide_eq_false]
    change ¬ s.device_mtu.val < nd.MIN_LINK_MTU.val
    simpa [nd.MIN_LINK_MTU] using (Nat.not_lt.mpr mtu)
  have isMulticast : nd.is_multicast addr = ok false := by
    rw [(LinkLayerNdCore.is_multicast_spec addr).1, decide_eq_false nonmulticast]
  unfold discovery.Link.request discovery.Link.install
  simp [enabled, isMulticast, nonzero, nonloopback, place.run, slotEnd,
    bare_drop_owed_na_noop inv addr, withdraw, capacity, full]

#print axioms bareIp_static_install_at_capacity

end StackGlue.Poll
