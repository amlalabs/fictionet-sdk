import Ip.Spec.WireSpec
import LinkLayer.Top.Form.Rule
import StackProofs.Acceptance.Refused

/-! # The octets of an address, as IP and as Link write them -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackAcceptJoin

private theorem octet (n : Nat) : UInt8.ofNat (n % 256) = _root_.Link.ofWire (Wire.byte n) :=
  UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (Nat.mod_mod n 256))

theorem four_octets (a : U32) : FictionetSpec.Ip.natBytes 4 a.val = LinkLayerState.bytes4 a := by
  simp [FictionetSpec.Ip.natBytes, LinkLayerState.bytes4, Wire.beBytes, List.range_succ, octet]

theorem sixteen_octets (a : U128) : FictionetSpec.Ip.natBytes 16 a.val = LinkLayerState.bytes16 a := by
  simp [FictionetSpec.Ip.natBytes, LinkLayerState.bytes16, Wire.beBytes, List.range_succ, octet]

theorem ipAddrOf_v4 (a : U32) : RfcFormIpReading.ipAddrOf (.V4 (core.num.U32.to_be_bytes a)) = FictionetSpec.Ip.natBytes 4 a.val := by
  rw [show RfcFormIpReading.ipAddrOf (.V4 (core.num.U32.to_be_bytes a)) = IpLayerWire.wire _ from rfl,
    ← IpLayerWire.u32_from_be_bytes_wire, AddressOctets.u32_from_to]

theorem ipAddrOf_v6 (a : U128) :
    RfcFormIpReading.ipAddrOf (.V6 (core.num.U128.to_be_bytes a)) = FictionetSpec.Ip.natBytes 16 a.val := by
  rw [show RfcFormIpReading.ipAddrOf (.V6 (core.num.U128.to_be_bytes a)) = IpLayerWire.wire _ from rfl,
    ← IpLayerWire.u128_from_be_bytes_wire, AddressOctets.u128_from_to]

end StackAcceptJoin
