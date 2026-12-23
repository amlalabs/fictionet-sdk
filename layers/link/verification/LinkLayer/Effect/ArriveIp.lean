import FictionetLayerLink.Groups.arrive_ip
import LinkLayer.Lemmas.StationSend

/-! # `arrive_ip` on an IPv4 packet -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Octets whose first four bits are 4 go up as an IPv4 packet, whole. -/
theorem arrive_ip_four {octets : Slice U8} (four : ∃ first ∈ octets.val.head?, first.val / 16 = 4)
    (ipv6_disabled : Bool) :
    arrive_ip octets ipv6_disabled = ok (.Up (.Packet (.Ipv4 octets .Unicast))) := by
  obtain ⟨first, member, nibble⟩ := four
  cases eq : octets.val with
  | nil => simp [eq] at member
  | cons head rest =>
    obtain rfl : head = first := by simpa [eq] using member
    have some_ : core.slice.Slice.is_empty octets = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, eq]
    have read : Slice.index_usize octets 0#usize = ok head := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, eq]
    obtain ⟨v, shifted, value⟩ :=
      LinkStationSend.ok_of_spec (U8.ShiftRight_IScalar_spec (x := head) (y := 4#i32) (by decide) (by decide))
    have is : v = 4#u8 := UScalar.eq_of_val_eq (by
      have : v.val = head.val / 16 := by simpa [Nat.shiftRight_eq_div_pow] using value.1
      rw [this, nibble]; rfl)
    subst is
    unfold arrive_ip
    rw [some_, Std.bind_ok, ite_eq_right (by decide), read, Std.bind_ok, shifted, Std.bind_ok]
    show Std.bind (input_of IPV4 .Unicast octets) _ = _
    simp [input_of]

end LinkEffect
