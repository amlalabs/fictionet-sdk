import StackProofs.Acceptance.PublicProfile
import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.PollBareIpLoopbackUdpSizes
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeIface
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeSetup
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Effect.Stack.Addresses
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Stack.Sizes
import StackProofs.Effect.Stack.Sources

/-! # The bare-IP loopback address, and a source and a size UDP takes on it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev borrowUdpMem := borrowUdpMemory .Off

/-- The four big-endian octets of `bareIpLoopbackCidr.address` (`192.0.2.1`). -/
def borrowedBareIpLoopbackOctets : Array U8 4#usize :=
  Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide)

/-- `U32.from_be_bytes borrowedBareIpLoopbackOctets = bareIpLoopbackCidr.address`. -/
theorem borrowedBareIpLoopbackOctets_from_be_bytes :
    core.num.U32.from_be_bytes borrowedBareIpLoopbackOctets = bareIpLoopbackCidr.address := by
  apply UScalar.eq_of_val_eq
  rw [CodecMeaning.u32_from_be_bytes]
  decide

/-- The octets of `192.0.2.1`. -/
theorem borrowedBareIpLoopbackOctets_to_be_bytes :
    core.num.U32.to_be_bytes bareIpLoopbackCidr.address = borrowedBareIpLoopbackOctets := by
  apply Std.Array.ext
  rw [CodecMeaning.u32_to_be_bytes]
  rfl

/-- `192.0.2.1` is a valid non-zero unicast IPv4 source. -/
theorem bareIpLoopbackAddr_ne_zero : bareIpLoopbackCidr.address ≠ 0#u32 := by decide

/-- `group4 bareIpLoopbackCidr.address = ok false` (unicast, not multicast). -/
theorem bareIpLoopbackAddr_not_group4 : group4 bareIpLoopbackCidr.address = ok false := by
  rw [UdpEffect.group4_eq]; rfl

/-- `check` on IPv4 wildcard with `source4 = 192.0.2.1` returns `SourceCheck.Held`. -/
theorem borrow_check_wildcard4_loopback (addrs : UdpAddresses) :
    check borrowUdpMem.AddressListInst bareIpLoopbackCidr.address 0#u128 addrs
      (.V4 (Array.repeat 4#usize 0#u8)) = ok .Held := by
  have hZero : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
    apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
  unfold check
  simp [hZero, lift, bareIpLoopbackAddr_not_group4, bareIpLoopbackAddr_ne_zero]

end StackGlue.Poll
