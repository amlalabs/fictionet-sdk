import FictionetLayerUdpCounted.group4
import FictionetLayerUdpCounted.any_group4_loop
import FictionetLayerUdpCounted.Udp_own
import FictionetLayerUdpCounted.Udp_choose_source
import FictionetLayerUdpCounted.Udp_held_source
import UdpWork.Addresses
import FictionetLayerUdpCounted.Queue_check_sources_loop
import FictionetLayerUdpCounted.check
import FictionetLayerUdpCounted.holds
import FictionetLayerUdpCounted.any_group
import FictionetLayerUdpCounted.Udp_send

/-! # The work of the checks against the host's addresses

Each looks the address up in the lists at most once; `A` bounds the lists'
lengths. -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_udp.Counted.holds {A : Nat}
  (hA4 : ∀ s, memoryAddressListInst.ipv4 addresses = ok s → (Slice.len s).val ≤ A)
  (hA6 : ∀ s, memoryAddressListInst.ipv6 addresses = ok s → (Slice.len s).val ≤ A)
counted_work fictionet_layer_udp.Counted.check {A : Nat}
  (hA4 : ∀ s, memoryAddressListInst.ipv4 addresses = ok s → (Slice.len s).val ≤ A)
  (hA6 : ∀ s, memoryAddressListInst.ipv6 addresses = ok s → (Slice.len s).val ≤ A)
counted_work fictionet_layer_udp.Counted.any_group {A : Nat}
  (hA4 : ∀ s, memoryAddressListInst.ipv4 addresses = ok s → (Slice.len s).val ≤ A)
  (hA6 : ∀ s, memoryAddressListInst.ipv6 addresses = ok s → (Slice.len s).val ≤ A)
counted_work fictionet_layer_udp.Counted.Udp.own {A : Nat}
  (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
  (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
counted_work fictionet_layer_udp.Counted.Udp.choose_source {A : Nat}
  (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
  (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
counted_work fictionet_layer_udp.Counted.Udp.held_source {A : Nat}
  (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
  (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)

#check @fictionet_layer_udp.Counted.holds.work
#check @fictionet_layer_udp.Counted.Udp.held_source.work
