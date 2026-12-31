import FictionetRouter.Groups.header_Seen
import Ipv6HeaderRfc
import Ipv6Write
import RouterProofs.Effect.Header.ValidSeen

/-! # Reading an IPv6 packet header

`header.read6` terminates on every byte slice and produces a `ValidSeen`
whose `octets` is a prefix of `bytes` of length `40..65575`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Header

theorem read6_spec (bytes : Slice U8) :
    header.read6 bytes ⦃ r =>
      match r with
      | none => True
      | some seen => ValidSeen seen ∧ seen.octets.length ≤ bytes.length ⦄ := by
  unfold header.read6
  let cfg : FictionetSpec.Ip.Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩
  step with Ipv6Write.ipv6_fixed_read cfg bytes as ⟨o, ho⟩
  cases o with
  | none => simp [WP.spec_ok]
  | some h =>
    have h40 : 40 ≤ bytes.length := by
      have := ho.1
      simp at this
      exact this
    have hpl : h.payload_length.val < 65536 := h.payload_length.hBounds
    simp only [lift, bind_ok]
    have hh : fictionet_proto_ip.ipv6.HEADER = 40#usize := by
      unfold fictionet_proto_ip.ipv6.HEADER; rfl
    rw [hh]
    have hpl_u : (UScalar.cast .Usize h.payload_length : Usize).val = h.payload_length.val :=
      U16.cast_Usize_val_eq h.payload_length
    step as ⟨len, hlen⟩
    have hlen_val : len.val = 40 + h.payload_length.val := by omega
    by_cases hbad : (decide (len > Slice.len bytes) ||
        decide (h.payload_length = 0#u16) && decide (h.next_header = 0#u8)) = true
    · rw [ite_eq_left hbad, WP.spec_ok]; trivial
    · rw [ite_eq_right hbad]
      have hle : len.val ≤ bytes.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
        scalar_tac
      step as ⟨s, hs⟩
      have hsl : s.length = len.val := by
        show s.val.length = len.val
        rw [hs]; simp; omega
      unfold fictionet_core.addresses.Address.v6
      simp only [lift, bind_ok, WP.spec_ok]
      refine ⟨Or.inr ⟨_, _, rfl, rfl, by show 40 ≤ s.length; omega,
        by show s.length ≤ 65575; omega, rfl, rfl, by
          rw [show s.val[0]! = bytes.val[0]! by rw [hs]; grind [List.slice],
            ← Ipv6HeaderRfc.byteAt_wire bytes.val 0 (by show 0 < bytes.length; omega)]
          exact ho.2.1⟩, by show s.length ≤ bytes.length; omega⟩

end RouterProofs.Effect.Header
