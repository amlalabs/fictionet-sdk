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

theorem borrow_fits_family_v4_1480 (len : Usize) (hFit : len.val ≤ 1452) :
    fits_family (.V4 borrowedBareIpLoopbackOctets) len 1480#usize 1460#usize = ok true := by
  unfold fits_family fits
  have hHdrVal : fictionet_layer_udp.HEADER.val = 8 := by unfold fictionet_layer_udp.HEADER; rfl
  have hMaxVal : fictionet_layer_udp.LENGTH4_MAX.val = 65515 := by
    unfold fictionet_layer_udp.LENGTH4_MAX; rfl
  obtain ⟨diff, hSub, hDiff⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := fictionet_layer_udp.LENGTH4_MAX) (y := fictionet_layer_udp.HEADER)
      (by rw [hHdrVal, hMaxVal]; omega))
  have hNotGt : ¬ len > diff := by
    change ¬ diff.val < len.val; rw [hDiff.1, hHdrVal, hMaxVal]; omega
  obtain ⟨tot, hAdd, hTot⟩ := Library.ok_of_spec
    (Usize.add_spec (x := fictionet_layer_udp.HEADER) (y := len)
      (by rw [hHdrVal]; have := usize_max_ge_6000; omega))
  have hLe : decide (tot ≤ 1480#usize) = true := by
    apply decide_eq_true; change tot.val ≤ (1480#usize : Usize).val
    rw [hTot, hHdrVal]; exact Nat.le_trans (Nat.add_le_add_left hFit 8) (by decide)
  rw [hSub, Std.bind_ok, ite_eq_right hNotGt, hAdd, Std.bind_ok]
  exact congrArg ok hLe

end StackGlue.Poll
