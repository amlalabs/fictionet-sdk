import FictionetLayerLink

/-! # `arrive_ip`, the one place proofs read it

A packet on a bare IP link: IP's input by the version in its first octet,
addressed to this host alone (`LinkCast::Unicast`); an empty packet, one of
another version, or an IPv6 packet while IPv6 is disabled, is taken and
dropped (`Done`). The function is total: `arrive_ip_answer` gives its answer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- What `arrive_ip` answers for `bytes`, IPv6 disabled or not. -/
def bareAnswer (bytes : Slice U8) (v6off : Bool) :
    fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device :=
  match bytes.val with
  | [] => .Done
  | b0 :: _ =>
    if b0.val / 16 = 4 then .Up (.Packet (.Ipv4 bytes .Unicast))
    else if b0.val / 16 = 6 then
      (if v6off then .Done else .Up (.Packet (.Ipv6 bytes false)))
    else .Done

private theorem ok_of_triple {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- The effect of `arrive_ip`. -/
theorem arrive_ip_answer (bytes : Slice U8) (v6off : Bool) :
    arrive_ip bytes v6off = ok (bareAnswer bytes v6off) := by
  unfold arrive_ip bareAnswer
  cases hbytes : bytes.val with
  | nil =>
    have hemp : core.slice.Slice.is_empty bytes = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, hbytes]
    rw [hemp, Std.bind_ok]
    rfl
  | cons b0 rest =>
    have hne : core.slice.Slice.is_empty bytes = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, hbytes]
    have hidx0 : Slice.index_usize bytes 0#usize = ok b0 := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, hbytes]
    obtain ⟨v, hshr, hvv⟩ :=
      ok_of_triple (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    have hv_val : v.val = b0.val / 16 := by simpa [Nat.shiftRight_eq_div_pow] using hvv.1
    rw [hne, Std.bind_ok, ite_eq_right (show ¬ (false = true) by decide), hidx0, Std.bind_ok, hshr,
      Std.bind_ok]
    split
    · have h4 : b0.val / 16 = 4 := by rw [← hv_val]; rfl
      simp only [h4, ↓reduceIte]
      simp [input_of, IPV4]
    · have h6 : b0.val / 16 = 6 := by rw [← hv_val]; rfl
      simp only [h6, ↓reduceIte]
      cases v6off
      · simp [input_of, IPV4, IPV6]
      · rfl
    · rename_i hne4 hne6
      have n4 : ¬ b0.val / 16 = 4 := fun h =>
        hne4 (UScalar.eq_of_val_eq (by rw [hv_val, h]; rfl))
      have n6 : ¬ b0.val / 16 = 6 := fun h =>
        hne6 (UScalar.eq_of_val_eq (by rw [hv_val, h]; rfl))
      simp only [n4, n6, ↓reduceIte]

end LinkEffect
