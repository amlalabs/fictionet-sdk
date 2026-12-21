import IpLayer.Lemmas.Wire

/-! The IPv6 Fragment header fields the native read returns, as fields of the packet on the wire. -/

open Aeneas Aeneas.Std Result
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV6

/-- A Fragment header the native code reads at `at_f` has the wire fields of the packet at `at_f`, which
lies inside the packet, and its 13-bit offset is below 8192. -/
theorem v6_fragment_header_read (p : Slice U8) (at_f : Usize) (f : fictionet_proto_ip.ipv6.Fragment)
    (hread : fictionet_proto_ip.ipv6.fragment_at p at_f = ok (some f)) :
    at_f.val + 8 ≤ p.length ∧
      f.next_header.val = fragNext (wire p.val) at_f.val ∧
      f.offset.val = fragOffset (wire p.val) at_f.val ∧
      f.more = fragMore (wire p.val) at_f.val ∧
      f.identification.val = fragId (wire p.val) at_f.val ∧
      f.offset.val < 8192 := by
  obtain ⟨of, hof, hspec⟩ := ok_of_spec (Ipv6Write.ipv6_fragment_read p at_f)
  obtain rfl : some f = of := Library.ok_inj (hread.symm.trans hof)
  obtain ⟨fragmentFits, hf_next_drop, hf_off_drop, hf_more_drop, hf_id_drop⟩ := hspec
  have hbyte_drop : ∀ k, byteAt ((wire p.val).drop at_f.val) k = byteAt (wire p.val) (at_f.val + k) := fun k => by
    unfold byteAt; rw [List.getElem?_drop]
  have hbe16_drop : be16 ((wire p.val).drop at_f.val) 2 = be16 (wire p.val) (at_f.val + 2) := by
    unfold be16 beNat; simp [List.range_succ, hbyte_drop]
  have hbe32_drop : be32 ((wire p.val).drop at_f.val) 4 = be32 (wire p.val) (at_f.val + 4) := by
    unfold be32 beNat; simp [List.range_succ, hbyte_drop]
  have hf_next : f.next_header.val = fragNext (wire p.val) at_f.val := by
    unfold fragNext; rw [← Nat.add_zero at_f.val, ← hbyte_drop 0]; exact hf_next_drop
  have hf_off : f.offset.val = fragOffset (wire p.val) at_f.val := by
    unfold fragOffset; rw [← hbe16_drop]; exact hf_off_drop
  have hf_more : f.more = fragMore (wire p.val) at_f.val := by
    unfold fragMore; rw [← hbe16_drop]; exact hf_more_drop
  have hf_id : f.identification.val = fragId (wire p.val) at_f.val := by
    unfold fragId; rw [← hbe32_drop]; exact hf_id_drop
  have hfo_lt : f.offset.val < 8192 := by
    rw [hf_off]; unfold fragOffset
    have hbe_lt : be16 (wire p.val) (at_f.val + 2) < 65536 := by
      unfold be16 beNat
      rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      have h0 : byteAt (wire p.val) (at_f.val + 2) < 256 := by unfold byteAt; cases (wire p.val)[at_f.val + 2]? with | none => simp | some x => simpa using x.toNat_lt
      have h1 : byteAt (wire p.val) (at_f.val + 2 + 1) < 256 := by unfold byteAt; cases (wire p.val)[at_f.val + 2 + 1]? with | none => simp | some x => simpa using x.toNat_lt
      omega
    omega
  exact ⟨fragmentFits, hf_next, hf_off, hf_more, hf_id, hfo_lt⟩

end IpLayerV6
