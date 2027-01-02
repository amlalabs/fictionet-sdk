import AddressOctets
import CodecMeaning.ByteFacts
import CodecMeaning.Checksum.Folding
import IpLayer.Top.LinkLocalBroadcast
import NetProofs.Acceptance.OpenCalls

/-! # `connect` opens to no address that no connection can go to -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetAccept

private theorem all_octets {n : Usize} {a : Std.Array U8 n} {o : U8} (all : ∀ x ∈ a.val, x = o) :
    a = Array.repeat n o :=
  (Array.eq_iff _ _).mpr ((List.eq_replicate_of_mem all).trans (by rw [a.property]; simp [Array.repeat]))

private theorem first_octet {n : Usize} {a : Std.Array U8 n} {o : U8} (first : a.val[0]? = some o) :
    Wire.beNat a.val / 256 ^ (n.val - 1) = o.val := by
  have value := Wire.beNat_take a.val 1
  rw [List.take_one, List.head?_eq_getElem?, first, a.property] at value
  simpa [Wire.beNat_cons] using value.symm

theorem peer_of_good {a : addresses.Address} (good : sockets.tcp_calls.bad_remote a = ok false) : ¬ NoPeer a := by
  unfold sockets.tcp_calls.bad_remote at good
  cases a with
  | V4 a =>
    simp only [lift, Std.bind_ok, Result.ok.injEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at good
    rintro (zero | ones | linkLocal | ⟨o, first, group⟩)
    · obtain rfl := all_octets zero
      exact absurd good (by decide)
    · obtain rfl := all_octets ones
      exact absurd good (by decide)
    · exact good.2 (IpLayerTop.link_local_broadcast_octets.mp linkLocal)
    · have value := first_octet first
      rw [← CodecMeaning.u32_from_be_bytes] at value
      change (core.num.U32.from_be_bytes a).val / 16777216 = o.val at value
      scalar_tac
  | V6 a =>
    simp only [lift, Std.bind_ok, Result.ok.injEq, Bool.or_eq_false_iff, decide_eq_false_iff_not] at good
    rintro (zero | first)
    · obtain rfl := all_octets zero
      exact absurd good (by decide)
    · have value := first_octet first
      rw [← CodecMeaning.u128_from_be_bytes] at value
      change (core.num.U128.from_be_bytes a).val / 2 ^ 120 = 255 at value
      scalar_tac

end NetAccept
