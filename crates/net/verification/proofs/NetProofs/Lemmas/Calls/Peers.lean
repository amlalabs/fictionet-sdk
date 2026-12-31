import AddressOctets
import IpLayer.Lemmas.Wire
import NetProofs.Acceptance.OpenCalls

/-! # `connect` opens to no address that no connection can go to -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerWire (wire byteAt_wire u32_from_be_bytes_val u128_from_be_bytes_val)

set_option autoImplicit false

namespace NetAccept

private theorem all_octets {n : Usize} {a : Std.Array U8 n} {o : U8} (all : ∀ x ∈ a.val, x = o) :
    a = Array.repeat n o :=
  (Array.eq_iff _ _).mpr ((List.eq_replicate_of_mem all).trans (by rw [a.property]; simp [Array.repeat]))

private theorem octet_lt (octets : List UInt8) (i : Nat) : FictionetSpec.Ip.byteAt octets i < 256 := by
  unfold FictionetSpec.Ip.byteAt
  cases octets[i]? with
  | none => decide
  | some octet => exact octet.toNat_lt

/-- A number is its first octet, and then the others. -/
private theorem first_octet (octets : List UInt8) :
    ∀ n, FictionetSpec.Ip.beNat octets 0 (n + 1) / 256 ^ n = FictionetSpec.Ip.byteAt octets 0
  | 0 => by simp [FictionetSpec.Ip.beNat]
  | n + 1 => by
    have next : FictionetSpec.Ip.byteAt octets (0 + (n + 1)) < 256 := octet_lt octets _
    rw [IpLayerWire.beNat_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
      show ∀ a b : Nat, b < 256 → (a * 256 + b) / 256 = a by omega, first_octet octets n]
    exact next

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
    · have value := u32_from_be_bytes_val a
      rw [show wire a.val = [169, 254, 255, 255] from beq_iff_eq.mp linkLocal] at value
      exact good.2 (UScalar.eq_of_val_eq (value.trans (by rw [IpEffect.link_local_broadcast_eq]; decide)))
    · have value := first_octet (wire a.val) 3
      rw [← u32_from_be_bytes_val, byteAt_wire _ _ (by simp)] at value
      rw [List.getElem_of_getElem? first |>.2] at value
      scalar_tac
  | V6 a =>
    simp only [lift, Std.bind_ok, Result.ok.injEq, Bool.or_eq_false_iff, decide_eq_false_iff_not] at good
    rintro (zero | first)
    · obtain rfl := all_octets zero
      exact absurd good (by decide)
    · have value := first_octet (wire a.val) 15
      rw [← u128_from_be_bytes_val, byteAt_wire _ _ (by simp)] at value
      rw [List.getElem_of_getElem? first |>.2] at value
      scalar_tac

end NetAccept
