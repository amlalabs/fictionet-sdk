import IpLayer.Lemmas.Pmtu4Cache

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

structure LowerPmtu4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U32) (mtu : U16) (link : Nat)
    (entries : Slice PathMtu4) (out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (updated : Slice PathMtu4) : Prop where
  run : Host.lower_pmtu4 mem h dst mtu = ok out
  frame : out = { h with pmtu4 := out.pmtu4, has_pmtu4 := out.has_pmtu4 }
  view : Pmtu4View mem out updated
  cache_eq : ipv4CacheOf updated out.path_mtu_entries.1.val =
    (ipv4CacheOf entries h.path_mtu_entries.1.val).lower link dst.bv mtu.val
  floor : ∀ row ∈ updated.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val

/-- A lower IPv4 estimate replaces the selected destination's bucket. -/
theorem lower_pmtu4_observed
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U32) (mtu : U16) (link : Nat)
    (hlink : 68 ≤ link) (hwidth : link ≤ 65535)
    (hpayload : h.payload_max.1.val = link - 20) (hmtu : 68 ≤ mtu.val)
    (entries : Slice PathMtu4) (view : Pmtu4View mem h entries)
    (floor : ∀ row ∈ entries.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val) :
    ∃ out updated, LowerPmtu4Post mem h dst mtu link entries out updated := by
  obtain ⟨r, hr, hrv⟩ := payload_max4_native mem h entries view dst
  have hlimit : r.val + 20 = (ipv4CacheOf entries h.path_mtu_entries.1.val).limit link dst.bv := by
    rw [ipv4CacheOf_limit, hrv, hpayload]
    split
    · rename_i hh
      have := pathSlot4_floor entries _ _ floor hh.1
      omega
    · omega
  have hrbound : r.val ≤ link - 20 := by
    rw [hrv, hpayload]
    split
    · exact min_le_left _ _
    · exact Nat.le_refl _
  have h20 : v4.HEADER.val = 20 := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hwidth32 : 65535 < 2 ^ UScalarTy.U32.numBits := by decide
  have hcast : (UScalar.cast .U32 v4.HEADER).val = 20 := by
    rw [UScalar.cast_val_eq, h20, Nat.mod_eq_of_lt (by omega)]
  have hmtuCast : (UScalar.cast .U32 mtu).val = mtu.val := by
    have := mtu.hmax
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  obtain ⟨threshold, hthreshold, htval⟩ :=
    ok_of_spec (UScalar.add_spec (x := r) (y := UScalar.cast .U32 v4.HEADER) (by scalar_tac))
  have htotal : threshold.val = (ipv4CacheOf entries h.path_mtu_entries.1.val).limit link dst.bv := by
    rw [htval, hcast, hlimit]
  have hcmp : (UScalar.cast .U32 mtu < threshold) ↔
      mtu.val < (ipv4CacheOf entries h.path_mtu_entries.1.val).limit link dst.bv := by
    change (UScalar.cast .U32 mtu).val < threshold.val ↔ _
    rw [hmtuCast, htotal]
  rcases capacities : h.path_mtu_entries with ⟨count, count6⟩
  have amount : h.path_mtu_entries.1 = count := by rw [capacities]
  by_cases disabled : count = 0#usize
  · have zero : (ipv4CacheOf entries h.path_mtu_entries.1.val).count = 0 := by
      change h.path_mtu_entries.1.val = 0
      rw [amount, disabled]
      rfl
    refine ⟨h, entries, ?_, rfl, view, ?_, floor⟩
    · simp [Host.lower_pmtu4, capacities, disabled]
    · simp [Whole.Pmtu4Cache.lower, zero]
  have positive : 0 < count.val := Nat.pos_of_ne_zero fun zero =>
    disabled (UScalar.eq_of_val_eq zero)
  have countNe : (ipv4CacheOf entries h.path_mtu_entries.1.val).count ≠ 0 := by
    change h.path_mtu_entries.1.val ≠ 0
    rw [amount]
    exact Nat.ne_of_gt positive
  have convert : core.convert.num.FromU32U16.from mtu = UScalar.cast .U32 mtu := rfl
  have runtime : Host.lower_pmtu4 mem h dst mtu =
      if UScalar.cast .U32 mtu < threshold then do
        let (s, back) ← mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst.as_mut h.pmtu4
        let i ← UScalar.cast .Usize dst % count
        let s' ← Slice.update s i ⟨dst, mtu⟩
        ok { h with pmtu4 := back s', has_pmtu4 := true }
      else ok h := by
    have nonzero : count.val ≠ 0 := Nat.ne_of_gt positive
    simp [Host.lower_pmtu4, capacities, nonzero, lift, convert, hr, hthreshold]
  by_cases lower : mtu.val < (ipv4CacheOf entries h.path_mtu_entries.1.val).limit link dst.bv
  · obtain ⟨index, hash, indexEq⟩ := bucket4_spec dst count positive
    have indexInCache : index.val < h.path_mtu_entries.1.val := by
      rw [amount, indexEq]
      exact Nat.mod_lt _ positive
    have indexInArena := Nat.lt_of_lt_of_le indexInCache view.fits
    obtain ⟨s, back, law⟩ := laws.lawP4.fields_at h.pmtu4
    have sEq : s = entries := by
      have eq := law.ref_eq.symm.trans view.read
      rwa [ok.injEq] at eq
    subst s
    let row : PathMtu4 := ⟨dst, mtu⟩
    obtain ⟨updated, update, updateEq⟩ := ok_of_spec
      (Slice.update_spec entries index row indexInArena)
    have sameSize : updated.length = entries.length := by rw [updateEq]; simp
    have occupied : row.mtu ≠ 0#u16 := fun zero => by
      have e : mtu = 0#u16 := zero
      rw [e] at hmtu
      contradiction
    let out := { h with pmtu4 := back updated, has_pmtu4 := true }
    refine ⟨out, updated, ?_, rfl, ?_, ?_, ?_⟩
    · simp [runtime, hcmp.mpr lower, law.mut_eq, hash, update, out, row]
    · refine ⟨law.back_ref updated sameSize, ?_, ?_, by simp [out]⟩
      · simpa [out, sameSize] using view.fits
      · simpa [out, amount] using positive
    · change ipv4CacheOf updated h.path_mtu_entries.1.val = _
      rw [updateEq, ipv4CacheOf_write entries _ index indexInCache indexInArena row occupied]
      have slotEq : (ipv4CacheOf entries h.path_mtu_entries.1.val).slot dst.bv = index.val := by
        simpa [Whole.Pmtu4Cache.slot, ipv4CacheOf, amount] using indexEq.symm
      rw [Whole.Pmtu4Cache.lower, ite_eq_left ⟨countNe, lower⟩, slotEq]
      rfl
    · intro e inside nonempty
      rw [updateEq, Slice.set_val_eq] at inside
      rcases List.mem_or_eq_of_mem_set inside with previous | rfl
      · exact floor e previous nonempty
      · exact hmtu
  · refine ⟨h, entries, ?_, rfl, view, ?_, floor⟩
    · exact runtime.trans (ite_eq_right (fun e => lower (hcmp.mp e)))
    · simp [Whole.Pmtu4Cache.lower, lower]

end IpLayerPmtu
