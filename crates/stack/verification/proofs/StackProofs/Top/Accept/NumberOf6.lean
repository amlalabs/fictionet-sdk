import IcmpChecksum
import LinkLayer.Lemmas.Octets
import StackProofs.Acceptance.NextHop6

/-! # The number of an IPv6 address

The text, Link and IP have one number for an address (`numberOf_ip6Of`, `numberOf_of_octets`). -/

open Aeneas Aeneas.Std
open LinkLayerState
open FictionetSpec.Ip (natBytes)

set_option autoImplicit false

namespace StackAccept

/-- The numbers of the text and of Link for an address are one. -/
theorem numberOf_ip6Of (a : U128) : numberOf (ip6Of a) = a.val := by
  have reads := CodecMeaning.u128_from_be_bytes (core.num.U128.to_be_bytes a)
  rw [AddressOctets.u128_from_to, CodecMeaning.u128_to_be_bytes] at reads
  rw [numberOf, ip6Of_toList, bytes16, List.foldl_map]
  exact reads.symm

/-- So it is that of the octets which IP has for a number. -/
theorem numberOf_of_octets {a : _root_.Link.Nd.Ip6} {hop : U128} (is : a.toList = natBytes 16 hop.val) : numberOf a = hop.val := by
  obtain rfl : a = ip6Of hop := Vector.toList_inj.mp (is.trans (by
    rw [ip6Of_toList, bytes16, IcmpChecksum.natBytes_wire]; rfl))
  exact numberOf_ip6Of hop

end StackAccept
