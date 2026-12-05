import IpLayer.Lemmas.V6.Reasm.V6Held
import IpLayer.Lemmas.V6.Send.V6Parameter

/-! # Rejoining a reassembled IPv6 datagram (`ipv6.rejoin`)

This file: `RejoinStaticPost`, `ipv6_rejoin_eq_rebuildEcn6_static`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- What `ipv6.rejoin` writes: the datagram `rebuildEcn6` rebuilds, with the
stored endpoints. -/
structure RejoinStaticPost (unit : Slice U8) (field : Usize) (next ecn : U8) (body : Bytes)
    (z : FictionetSpec.Ip.Host.Zero) (unit1 : Slice U8) : Prop where
  rejoin_ok : fictionet_proto_ip.ipv6.rejoin unit field next ecn = ok (true, unit1)
  length : unit1.length = unit.length
  wire_eq : wire unit1.val = rebuildEcn6 z body ecn.val
  source : source6 (wire unit1.val) = source6 z.header
  destination : destination6 (wire unit1.val) = destination6 z.header
  payload_length : v6PayloadLength (wire unit1.val) = unit1.length - 40

/-- The actual rejoin writer changes header length and ECN fields while
preserving the stored endpoints. It needs no live address admission. -/
theorem ipv6_rejoin_eq_rebuildEcn6_static (unit : Slice U8) (field : Usize) (next ecn : U8)
    (hdrRaw body : Bytes) (z : FictionetSpec.Ip.Host.Zero)
    (hunit : wire unit.val = hdrRaw ++ body)
    (hzh : hdrRaw.set field.val (UInt8.ofNat next.val) = z.header)
    (hfield : field.val = z.nextHeaderField)
    (head40 : 40 ≤ z.header.length)
    (fieldPos : z.nextHeaderField = 6 ∨ (40 ≤ z.nextHeaderField ∧ z.nextHeaderField < z.header.length))
    (hecn : ecn.val < 4)
    (hfit : unit.length - 40 ≤ 65535) :
    ∃ unit1, RejoinStaticPost unit field next ecn body z unit1 := by
  have hhdr_len : hdrRaw.length = z.header.length := by
    have := congrArg List.length hzh; rw [List.length_set] at this; exact this
  have hlen_u : unit.length = z.header.length + body.length := by
    have := congrArg List.length hunit; rw [wire_length, List.length_append, hhdr_len] at this; exact this
  have h40_u : 40 ≤ unit.length := by have := head40; omega
  have hfld_lt_h : field.val < hdrRaw.length := by
    rw [hhdr_len, hfield]; rcases fieldPos with h6 | ⟨_, hlt⟩
    · have := head40; omega
    · exact hlt
  have hfld_lt_u : field.val < unit.length := by omega
  obtain ⟨⟨rb, unit1⟩, hrej, hrb_iff, _, hrb_bytes⟩ := ok_of_spec (Ipv6Write.ipv6_rejoin unit field next ecn)
  have hrb_t : rb = true := hrb_iff.mpr ⟨h40_u, hfit, hfld_lt_u⟩
  subst hrb_t
  have hbytes := hrb_bytes rfl
  dsimp only at hbytes
  have hov1 : overwrite (wire unit.val) field.val [UInt8.ofNat next.val] = z.header ++ body := by
    rw [overwrite_singleton_eq_set _ _ _ (by rw [wire_length]; exact hfld_lt_u), hunit,
      List.set_append_left field.val (UInt8.ofNat next.val) hfld_lt_h, hzh]
  have hov2 : overwrite (z.header ++ body) 4 (natBytes 2 (unit.length - 40)) = rebuild z body := by
    rw [overwrite_nat2_eq_set45 _ _ (by rw [List.length_append]; have := head40; omega)]
    unfold rebuild; simp [hlen_u]
  have hbase_eq : overwrite (overwrite (wire unit.val) field.val [UInt8.ofNat next.val]) 4 (natBytes 2 (unit.length - 40)) =
      rebuild z body := by rw [hov1, hov2]
  have hreb_len : (rebuild z body).length = unit.length := by unfold rebuild; simp [hlen_u]
  have hba1 : byteAt (rebuild z body) 1 = byteAt z.header 1 := by
    unfold rebuild byteAt
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_append_left (by have := head40; omega)]
  have hfull_eq : wire unit1.val = rebuildEcn6 z body ecn.val := by
    unfold wire; rw [hbytes]
    rw [show List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) unit.val = wire unit.val from rfl,
      hbase_eq, overwrite_singleton_eq_set _ _ _ (by omega), hba1, Nat.mod_eq_of_lt hecn]
    rfl
  have hlen1 : unit1.length = unit.length := by
    have := congrArg List.length hfull_eq; rw [wire_length] at this
    unfold rebuildEcn6 at this; rw [List.length_set, hreb_len] at this; exact this
  have hsrc_eq : source6 (wire unit1.val) = source6 z.header := by
    rw [hfull_eq]; unfold rebuildEcn6 rebuild source6 slice
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, List.length_set]; have := head40; omega
    · intro i hi1 hi2
      have hi16 : i < 16 := by simp [List.length_take, List.length_drop] at hi2; omega
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem_set_ne (show (1 : Nat) ≠ 8 + i by omega),
        List.getElem_set_ne (show (5 : Nat) ≠ 8 + i by omega),
        List.getElem_set_ne (show (4 : Nat) ≠ 8 + i by omega),
        List.getElem_append_left (show 8 + i < z.header.length by have := head40; omega)]
  have hdst_eq : destination6 (wire unit1.val) = destination6 z.header := by
    rw [hfull_eq]; unfold rebuildEcn6 rebuild destination6 slice
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, List.length_set]; have := head40; omega
    · intro i hi1 hi2
      have hi16 : i < 16 := by simp [List.length_take, List.length_drop] at hi2; omega
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem_set_ne (show (1 : Nat) ≠ 24 + i by omega),
        List.getElem_set_ne (show (5 : Nat) ≠ 24 + i by omega),
        List.getElem_set_ne (show (4 : Nat) ≠ 24 + i by omega),
        List.getElem_append_left (show 24 + i < z.header.length by have := head40; omega)]
  have hpl1 : v6PayloadLength (wire unit1.val) = unit1.length - 40 := by
    have hb4 : byteAt (wire unit1.val) 4 = (unit.length - 40) / 256 := by
      rw [hfull_eq]; unfold rebuildEcn6 rebuild byteAt
      rw [List.getElem?_set_ne (by decide : 1 ≠ 4), List.getElem?_set_ne (by decide : 5 ≠ 4),
        List.getElem?_set_self (by rw [List.length_append]; have := head40; omega)]
      simp [hlen_u]; omega
    have hb5 : byteAt (wire unit1.val) 5 = (unit.length - 40) % 256 := by
      rw [hfull_eq]; unfold rebuildEcn6 rebuild byteAt
      rw [List.getElem?_set_ne (by decide : 1 ≠ 5),
        List.getElem?_set_self (by rw [List.length_set, List.length_append]; have := head40; omega)]
      simp [hlen_u]
    have hbe : v6PayloadLength (wire unit1.val) = byteAt (wire unit1.val) 4 * 256 + byteAt (wire unit1.val) 5 := by
      unfold v6PayloadLength be16 beNat; rw [show List.range 2 = [0, 1] from rfl]; simp
    rw [hbe, hb4, hb5, hlen1, Nat.mul_comm]
    exact Nat.div_add_mod (unit.length - 40) 256
  exact ⟨unit1,
    { rejoin_ok := hrej
      length := hlen1
      wire_eq := hfull_eq
      source := hsrc_eq
      destination := hdst_eq
      payload_length := hpl1 }⟩

#print axioms ipv6_rejoin_eq_rebuildEcn6_static

end IpLayerV6
