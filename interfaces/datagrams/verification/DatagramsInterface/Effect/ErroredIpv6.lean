import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_header_at
import DatagramsInterface.Effect.ErroredHeaderAt
import DatagramsInterface.Effect.Octet
import Library

/-! # `Errored.ipv6`, the one place proofs read it

`ErroredSharedASliceU8.ipv6 self` finds the IP header offset via `header_at`,
reads that octet via `octet`, and checks whether its upper nibble equals `6`.

`errored_ipv6_eq` states its exact boolean result. This is the only file that
unfolds `ErroredSharedASliceU8.ipv6`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- Whether the IP header of `self` begins with IP version nibble `6`. -/
def erroredIsIpv6 (self : Errored (Slice U8)) : Bool :=
  decide ((self.packet.val.getD (erroredHeaderAt self).val 0#u8).val / 16 = 6)

/-- `Errored.ipv6` always returns `erroredIsIpv6 self`. -/
theorem errored_ipv6_eq (self : Errored (Slice U8)) :
    ErroredSharedASliceU8.ipv6 self = ok (erroredIsIpv6 self) := by
  unfold ErroredSharedASliceU8.ipv6 erroredIsIpv6
  rw [errored_header_at_eq, bind_ok, octet_eq, bind_ok]
  obtain ⟨z, hz, hzv, -⟩ :=
    Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec
        (self.packet.val.getD (erroredHeaderAt self).val 0#u8) 4#i32 (by decide) (by decide))
  rw [hz, bind_ok]
  rw [show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  congr 1
  rw [decide_eq_decide]
  exact ⟨fun h => by rw [← hzv, h]; rfl,
    fun h => UScalar.eq_of_val_eq (by rw [hzv]; exact h)⟩

end DatagramsEffect
