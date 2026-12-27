import AddressOctets
import UdpLayer.Lemmas.Sim.SendSource

/-! # When an address is unspecified

UDP's meaning of an address (`toAddress`) calls it zero exactly when its
big-endian number is 0: 0.0.0.0 for IPv4, :: for IPv6. A layer above that
tests the number reads these two statements. -/

open Aeneas Aeneas.Std Result fictionet_core UdpLayerRfc UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

/-- An IPv4 address is zero exactly when its number is 0. -/
theorem toAddress_v4_zero (u : Std.Array U8 4#usize) :
    (toAddress (.V4 u)).zero = (core.num.U32.from_be_bytes u == 0#u32) := by
  cases hz : (toAddress (.V4 u)).zero
  · have hne : core.num.U32.from_be_bytes u ≠ 0#u32 := by
      intro h0
      have hbytes : u = core.num.U32.to_be_bytes 0#u32 := by rw [← h0, AddressOctets.u32_to_from]
      rw [hbytes] at hz
      have h0b : (core.num.U32.to_be_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
        rw [CodecMeaning.u32_to_be_bytes]; decide
      have hzz : (toAddress (.V4 (core.num.U32.to_be_bytes 0#u32))).zero = true := by
        simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, h0b]
      rw [hzz] at hz; cases hz
    simp [hne]
  · simp [v4_zero_of hz]

/-- An IPv6 address is zero exactly when its number is 0. -/
theorem toAddress_v6_zero (u : Std.Array U8 16#usize) :
    (toAddress (.V6 u)).zero = (core.num.U128.from_be_bytes u == 0#u128) := by
  cases hz : (toAddress (.V6 u)).zero
  · have hne : core.num.U128.from_be_bytes u ≠ 0#u128 := by
      intro h0
      have hbytes : u = core.num.U128.to_be_bytes 0#u128 := by rw [← h0, AddressOctets.u128_to_from]
      rw [hbytes] at hz
      have h0b : (core.num.U128.to_be_bytes 0#u128).val = List.replicate 16 0#u8 := by
        rw [CodecMeaning.u128_to_be_bytes]; decide
      have hzz : (toAddress (.V6 (core.num.U128.to_be_bytes 0#u128))).zero = true := by
        simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, h0b]
      rw [hzz] at hz; cases hz
    simp [hne]
  · have h0 : core.num.U128.from_be_bytes u = 0#u128 := by
      by_contra h
      rw [toAddress_v6_not_zero u h] at hz; cases hz
    simp [h0]

end UdpLayerTop
