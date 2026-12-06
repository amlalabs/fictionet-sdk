import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_has_ipv6_header
import DatagramsInterface.Effect.Octet
import Library

/-! # `Datagram.has_ipv6_header`, the one place proofs read it

`DatagramSharedASliceU8.has_ipv6_header self` reads octet 0 of `self.packet`
via `octet` and checks whether its upper nibble equals `6`.

`datagram_has_ipv6_header_eq` states its exact boolean result. This is the only
file that unfolds `DatagramSharedASliceU8.has_ipv6_header`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- Whether `self.packet` begins with IP version nibble `6`. -/
def datagramIsIpv6 (self : Datagram (Slice U8)) : Bool :=
  decide ((self.packet.val.headD 0#u8).val / 16 = 6)

/-- `Datagram.has_ipv6_header` always returns `datagramIsIpv6 self`. -/
theorem datagram_has_ipv6_header_eq (self : Datagram (Slice U8)) :
    DatagramSharedASliceU8.has_ipv6_header self = ok (datagramIsIpv6 self) := by
  unfold DatagramSharedASliceU8.has_ipv6_header datagramIsIpv6
  rw [octet_eq, bind_ok]
  have hhead : self.packet.val.getD (0#usize).val 0#u8 = self.packet.val.headD 0#u8 := by
    cases self.packet.val <;> rfl
  rw [hhead]
  obtain ⟨z, hz, hzv, -⟩ :=
    Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec (self.packet.val.headD 0#u8) 4#i32 (by decide) (by decide))
  rw [hz, bind_ok]
  rw [show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  congr 1
  rw [decide_eq_decide]
  exact ⟨fun h => by rw [← hzv, h]; rfl,
    fun h => UScalar.eq_of_val_eq (by rw [hzv]; exact h)⟩

end DatagramsEffect
