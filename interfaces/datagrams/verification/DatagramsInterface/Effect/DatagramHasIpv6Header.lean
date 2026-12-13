import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_has_ipv6_header

/-! # The family carried by a received datagram -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- Whether the datagram has IPv6 logical endpoints. -/
def datagramIsIpv6 (self : Datagram (Slice U8)) : Bool :=
  match self.endpoints with
  | .V4 _ _ => false
  | .V6 _ _ => true

/-- The generated projection reads the recorded logical address family. -/
theorem datagram_has_ipv6_header_eq (self : Datagram (Slice U8)) :
    DatagramSharedASliceU8.has_ipv6_header self = ok (datagramIsIpv6 self) := by
  cases h : self.endpoints <;> simp [DatagramSharedASliceU8.has_ipv6_header, datagramIsIpv6, h]

end DatagramsEffect
