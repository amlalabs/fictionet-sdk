import TcpLayerTopCloseArriveSpec
import TcpLayerTopCloseArriveRfc
import TcpLayerTopCloseHelpers
import TcpLayerTopTimersDeferred
import TcpLayerHost
import TcpSegmentRfc

/-! # Phase 3 (close): arrival dispatch helpers & queue-full `Arrived.Untaken`

Provides the shared arrival-ingress helpers for Phase 3 (`IsPhase3Arrival`):
* Datagram unpacking (`dg_addresses_ok`, `dg_datagram_ok`, `ce_of_ok`,
  `below_transport_eq`, `takes_arrive_of_take_with_ce`).
* Segment decoding & `find_for` (`decode_ok_hdr_facts`, `seg_of_spec`,
  `find_for_congr_ok`, `find_for_conn_ends`).
* Phase 3 fast-path bypass (`take_with_ce_phase3_to_general`): every
  `IsPhase3Arrival` either fails the `FIN = 0` header check or fails
  `row.state = .Established`, so `Tcp.take_with_ce` always falls straight
  into `Tcp.take_general` on observationally identical rows.
* Queue-full backpressure (`arrive_phase3_untaken`): when `s.owed_len` equals
  the owed arena capacity and `row_would_owe_reset = true`, proves
  `ArriveObl` via the Form 2 Option C `.offered` disjunct (`OwesPrepare`,
  `controlOnly`, `TcpTopRel`, `At`, `OnTime`) using `CallsEv.clockTick`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseArriveSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUntaken

open TcpLayerScoreboard (ok_of_spec ok_inj bind_ok_inv)

/-! ## Shared datagram, address, and `ce_of` specifications -/

/-- Convert Aeneas `Address` to `AddressesRoutes.Address`. -/
def toAddr : fictionet_core.addresses.Address → AddressesRoutes.Address
  | .V4 a => .v4 (core.num.U32.from_be_bytes a).bv
  | .V6 a => .v6 (core.num.U128.from_be_bytes a).bv

/-- Swap source/destination of `TcpProtoSpec.Network`. -/
def netSwap : TcpProtoSpec.Network → TcpProtoSpec.Network
  | .ipv4 s d => .ipv4 d s
  | .ipv6 s d => .ipv6 d s

private theorem usize_max_eq : UScalar.max .Usize = Usize.max := by
  rw [Usize.max_def]
  simp only [UScalar.max]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, Usize.numBits, h]

private theorem usize_max_ge_40 : 40 ≤ Usize.max := by
  rw [Usize.max_def]
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]

private theorem list_get0_headD {α : Type} (l : List α) (d : α) (h : 0 < l.length) :
    l[0] = l.headD d := by
  cases l with
  | nil => simp at h
  | cons _ _ => rfl

private theorem octet_zero_spec (p : Slice U8) :
    fictionet_interface_datagrams.octet p 0#usize = ok (p.val.headD 0#u8) := by
  unfold fictionet_interface_datagrams.octet
  by_cases h : 0#usize < Slice.len p
  · simp only [h, ↓reduceIte]
    have hlt : 0 < p.val.length := by simpa [Slice.len_val, Slice.length] using h
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec p 0#usize (by simpa [Slice.length] using hlt))
    rw [hb, hbv]
    congr 1
    simpa using list_get0_headD p.val 0#u8 hlt
  · simp only [h, ↓reduceIte]
    have h0 : p.val.length = 0 := by
      have : ¬ 0 < p.val.length := by simpa [Slice.len_val, Slice.length] using h
      omega
    cases hv : p.val with
    | nil => rfl
    | cons x xs => simp [hv] at h0

private theorem four_spec (p : Slice U8) (at' : Usize) (hbound : at'.val + 4 ≤ Usize.max) :
    ∃ a, fictionet_interface_datagrams.four p at' = ok a ∧
      a.val = if at'.val + 4 ≤ p.val.length then (p.val.drop at'.val).take 4 else List.replicate 4 0#u8 := by
  unfold fictionet_interface_datagrams.four
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 4#usize) (by rw [usize_max_eq]; simp; omega))
  rw [hi, bind_ok]
  by_cases hgt : i > Slice.len p
  · simp only [hgt, ↓reduceIte]
    have hnot : ¬ at'.val + 4 ≤ p.val.length := by
      have : p.val.length < i.val := by simpa [Slice.len_val, Slice.length] using hgt
      simp at hiv; omega
    refine ⟨_, rfl, ?_⟩
    simp [hnot, Std.Array.repeat]
  · simp only [hgt, ↓reduceIte]
    have hle : at'.val + 4 ≤ p.val.length := by
      have : ¬ p.val.length < i.val := by simpa [Slice.len_val, Slice.length] using hgt
      simp at hiv; omega
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Slice.index_usize_spec p at' (by simp [Slice.length]; omega))
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize) (by rw [usize_max_eq]; simp; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Slice.index_usize_spec p i3 (by simp [Slice.length] at hi3v ⊢; omega))
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 2#usize) (by rw [usize_max_eq]; simp; omega))
    obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Slice.index_usize_spec p i5 (by simp [Slice.length] at hi5v ⊢; omega))
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 3#usize) (by rw [usize_max_eq]; simp; omega))
    obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (Slice.index_usize_spec p i7 (by simp [Slice.length] at hi7v ⊢; omega))
    simp only [hi2, hi3, hi4, hi5, hi6, hi7, hi8, bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [hle, ↓reduceIte, Std.Array.make_val]
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hk4 : k < 4 := by simpa using hk1
      have hdrop : ((p.val.drop at'.val).take 4)[k] = p.val[at'.val + k]'(by omega) := by
        simp [List.getElem_take, List.getElem_drop]
      rw [hdrop]
      rcases k with _ | _ | _ | _ | k
      · simp [hi2v]
      · simp [hi4v, hi3v]
      · simp [hi6v, hi5v]
      · simp [hi8v, hi7v]
      · omega

private theorem sixteen_loop_spec (p : Slice U8) (at' : Usize) (hle : at'.val + 16 ≤ p.val.length)
    (hbound : at'.val + 16 ≤ Usize.max) :
    ∀ (k : Nat) (out : Std.Array U8 16#usize) (i : Usize) (hi_le : i.val ≤ 16), 16 - i.val ≤ k →
      (∀ j (hj : j < i.val), out.val[j]'(by have hp := out.property; simp only [UScalar.ofNatCore_val_eq] at hp; omega) =
        p.val[at'.val + j]'(by omega)) →
      ∃ res, fictionet_interface_datagrams.sixteen_loop p at' out i = ok res ∧
        ∀ j (hj : j < 16), res.val[j]'(by have hp := res.property; simp only [UScalar.ofNatCore_val_eq] at hp; omega) =
          p.val[at'.val + j]'(by omega)
  | 0, out, i, hi_le, hk, hinv => by
    unfold fictionet_interface_datagrams.sixteen_loop
    have hge : ¬ i < 16#usize := by intro h; have : i.val < 16 := h; omega
    simp only [hge, ↓reduceIte]
    exact ⟨out, rfl, fun j hj => hinv j (by omega)⟩
  | k + 1, out, i, hi_le, hk, hinv => by
    unfold fictionet_interface_datagrams.sixteen_loop
    by_cases hlt : i < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 16 := hlt
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := i) (by rw [usize_max_eq]; omega))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Slice.index_usize_spec p i1 (by simp [Slice.length]; omega))
      obtain ⟨a, ha, hav⟩ := ok_of_spec (Std.Array.update_spec out i i2 (by simpa using hiv))
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
        (by rw [usize_max_eq]; have := usize_max_ge_40; simp; omega))
      simp only [hi1, hi2, ha, hi3, bind_ok]
      refine sixteen_loop_spec p at' hle hbound k a i3 (by simp at hi3v; omega) (by simp at hi3v; omega) (fun j hj => ?_)
      simp only [hav]
      by_cases hji : j = i.val
      · subst hji; simp [hi2v, hi1v]
      · simp [List.getElem_set_ne (Ne.symm hji)]
        exact hinv j (by simp at hi3v; omega)
    · simp only [hlt, ↓reduceIte]
      have hge : 16 ≤ i.val := by have : ¬ i.val < 16 := hlt; omega
      exact ⟨out, rfl, fun j hj => hinv j (by omega)⟩

private theorem sixteen_spec (p : Slice U8) (at' : Usize) (hbound : at'.val + 16 ≤ Usize.max) :
    ∃ a, fictionet_interface_datagrams.sixteen p at' = ok a ∧
      a.val = if at'.val + 16 ≤ p.val.length then (p.val.drop at'.val).take 16 else List.replicate 16 0#u8 := by
  unfold fictionet_interface_datagrams.sixteen
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 16#usize) (by rw [usize_max_eq]; simp; omega))
  rw [hi, bind_ok]
  by_cases hgt : i > Slice.len p
  · simp only [hgt, ↓reduceIte]
    have hnot : ¬ at'.val + 16 ≤ p.val.length := by
      have : p.val.length < i.val := by simpa [Slice.len_val, Slice.length] using hgt
      simp at hiv; omega
    refine ⟨_, rfl, ?_⟩
    simp [hnot, Std.Array.repeat]
  · simp only [hgt, ↓reduceIte]
    have hle : at'.val + 16 ≤ p.val.length := by
      have : ¬ p.val.length < i.val := by simpa [Slice.len_val, Slice.length] using hgt
      simp at hiv; omega
    obtain ⟨res, hres, hget⟩ := sixteen_loop_spec p at' hle hbound 16 _ 0#usize (by simp) (by simp)
      (fun j hj => by simp at hj)
    refine ⟨res, hres, ?_⟩
    simp only [hle, ↓reduceIte]
    apply List.ext_getElem
    · have hp := res.property; simp only [UScalar.ofNatCore_val_eq] at hp; simp [hp]; omega
    · intro j hj1 hj2
      have hj16 : j < 16 := by have hp := res.property; simp only [UScalar.ofNatCore_val_eq] at hp; omega
      rw [hget j hj16, List.getElem_take, List.getElem_drop]

private theorem within_spec (p : Slice U8) (start «end» : Usize) :
    ∃ s, fictionet_interface_datagrams.within p start «end» = ok s ∧
      s.val = if start.val ≤ «end».val ∧ «end».val ≤ p.val.length then
        p.val.slice start.val «end».val else [] := by
  unfold fictionet_interface_datagrams.within
  cases hc : ((start > «end») || («end» > Slice.len p)) with
  | true =>
    simp only [hc, ↓reduceIte]
    obtain ⟨s, hs, hsv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize } p (by simp))
    have hnot : ¬ (start.val ≤ «end».val ∧ «end».val ≤ p.val.length) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      rintro ⟨h1, h2⟩
      rcases hc with hlt | hlt
      · have : «end».val < start.val := hlt; omega
      · have : (Slice.len p).val < «end».val := hlt; rw [Slice.len_val] at this; simp [Slice.length] at this; omega
    refine ⟨s, hs, ?_⟩
    simp [hnot, hsv, List.slice]
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
    have h1 : start.val ≤ «end».val := by
      have := hc.1; change ¬ «end».val < start.val at this; omega
    have h2 : «end».val ≤ p.val.length := by
      have := hc.2; change ¬ (Slice.len p).val < «end».val at this
      rw [Slice.len_val] at this; simpa [Slice.length] using (Nat.le_of_not_lt this)
    obtain ⟨s, hs, hsv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := start, «end» := «end» }
        p h1 (by simpa [Slice.length] using h2))
    refine ⟨s, hs, ?_⟩
    simp [h1, h2, hsv]

private theorem u32_from_be_bv (a : Std.Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).bv =
      BitVec.ofNat 32 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U32.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 32 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 32 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem u128_from_be_bv (a : Std.Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).bv =
      BitVec.ofNat 128 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U128.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 128 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 128 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem dg_addresses_ok (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ src dst net,
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      toAddr src = (if decide ((d.packet.val.headD 0#u8).val / 16 = 6) then
          AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
            (if 24 ≤ d.packet.val.length then ((d.packet.val.drop 8).take 16).map UScalar.bv
             else List.replicate 16 0#8)).toNat)
        else
          AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
            (if 16 ≤ d.packet.val.length then ((d.packet.val.drop 12).take 4).map UScalar.bv
             else List.replicate 4 0#8)).toNat)) ∧
      toAddr dst = (if decide ((d.packet.val.headD 0#u8).val / 16 = 6) then
          AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
            (if 40 ≤ d.packet.val.length then ((d.packet.val.drop 24).take 16).map UScalar.bv
             else List.replicate 16 0#8)).toNat)
        else
          AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
            (if 20 ≤ d.packet.val.length then ((d.packet.val.drop 16).take 4).map UScalar.bv
             else List.replicate 4 0#8)).toNat)) ∧
      ((∃ a b, src = .V4 a ∧ dst = .V4 b ∧
          net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
       (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
          net = .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b))) := by
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.addresses
  rw [octet_zero_spec d.packet, bind_ok]
  obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (d.packet.val.headD 0#u8) 4#i32 (by decide) (by decide))
  rw [hi1, bind_ok]
  have hi1_div : i1.val = (d.packet.val.headD 0#u8).val / 16 := by
    rw [hi1v, Nat.shiftRight_eq_div_pow]; rfl
  have h40 := usize_max_ge_40
  have hzero_map : ∀ k, (List.replicate k (0#u8 : U8)).map UScalar.bv = List.replicate k 0#8 := by
    intro k; simp [List.map_replicate]
  by_cases h6 : i1 = 6#u8
  · have hdiv6 : (d.packet.val.headD 0#u8).val / 16 = 6 := by rw [← hi1_div, h6]; rfl
    simp only [h6, ↓reduceIte, hdiv6, decide_true]
    obtain ⟨a, ha, hav⟩ := sixteen_spec d.packet 8#usize (by simp; omega)
    obtain ⟨a1, ha1, ha1v⟩ := sixteen_spec d.packet 24#usize (by simp; omega)
    rw [ha, bind_ok, ha1, bind_ok]
    refine ⟨.V6 a, .V6 a1, .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes a1),
      rfl, by simp [network_of, lift], ?_, ?_, Or.inr ⟨a, a1, rfl, rfl, rfl⟩⟩
    · have hmap : a.val.map UScalar.bv =
          if 24 ≤ d.packet.val.length then ((d.packet.val.drop 8).take 16).map UScalar.bv
          else List.replicate 16 0#8 := by
        rw [hav]; by_cases hlen : 24 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [toAddr, u128_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes x).toNat)) hmap
    · have hmap : a1.val.map UScalar.bv =
          if 40 ≤ d.packet.val.length then ((d.packet.val.drop 24).take 16).map UScalar.bv
          else List.replicate 16 0#8 := by
        rw [ha1v]; by_cases hlen : 40 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [toAddr, u128_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes x).toNat)) hmap
  · have hndiv6 : (d.packet.val.headD 0#u8).val / 16 ≠ 6 := fun e =>
      h6 (UScalar.eq_of_val_eq (by rw [hi1_div, e]; rfl))
    simp only [h6, ↓reduceIte, hndiv6, decide_false, Bool.false_eq_true]
    obtain ⟨a, ha, hav⟩ := four_spec d.packet 12#usize (by simp; omega)
    obtain ⟨a1, ha1, ha1v⟩ := four_spec d.packet 16#usize (by simp; omega)
    rw [ha, bind_ok, ha1, bind_ok]
    refine ⟨.V4 a, .V4 a1, .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes a1),
      rfl, by simp [network_of, lift], ?_, ?_, Or.inl ⟨a, a1, rfl, rfl, rfl⟩⟩
    · have hmap : a.val.map UScalar.bv =
          if 16 ≤ d.packet.val.length then ((d.packet.val.drop 12).take 4).map UScalar.bv
          else List.replicate 4 0#8 := by
        rw [hav]; by_cases hlen : 16 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [toAddr, u32_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes x).toNat)) hmap
    · have hmap : a1.val.map UScalar.bv =
          if 20 ≤ d.packet.val.length then ((d.packet.val.drop 16).take 4).map UScalar.bv
          else List.replicate 4 0#8 := by
        rw [ha1v]; by_cases hlen : 20 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [toAddr, u32_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes x).toNat)) hmap

theorem dg_datagram_ok (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ s, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok s ∧
      s.val = if d.start.val ≤ d.end.val ∧ d.end.val ≤ d.packet.val.length then
        d.packet.val.slice d.start.val d.end.val else [] := by
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
  simp only [lift, bind_ok]
  have hcast : ∀ x : U32, (UScalar.cast .Usize x).val = x.val := fun x => by
    rw [UScalar.cast_val_eq]
    have hx := x.hBounds
    rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h] at hx ⊢; try omega)
  obtain ⟨s, hs, hsv⟩ := within_spec d.packet (UScalar.cast .Usize d.start) (UScalar.cast .Usize d.end)
  rw [hcast, hcast] at hsv
  exact ⟨s, hs, hsv⟩

theorem ce_of_ok (network : fictionet_proto_tcp.segment.Network)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ b, ce_of network d = ok b := by
  unfold ce_of
  by_cases hlt : Slice.len d.packet < 2#usize
  · simp only [hlt, ↓reduceIte]; exact ⟨false, rfl⟩
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ≤ d.packet.val.length := by
      have : ¬ (Slice.len d.packet).val < 2 := hlt
      rw [Slice.len_val] at this; simpa [Slice.length] using (Nat.le_of_not_lt this)
    cases network with
    | V4 _ _ =>
      obtain ⟨tos, htos, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 1#usize (by simp [Slice.length]; omega))
      rw [htos, bind_ok]; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    | V6 _ _ =>
      obtain ⟨i1, hi1, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 0#usize (by simp [Slice.length]; omega))
      obtain ⟨i3, hi3, -⟩ := ok_of_spec
        (U8.ShiftLeft_IScalar_spec (i1 &&& 15#u8) 4#i32 (by decide) (by decide))
      obtain ⟨i4, hi4, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 1#usize (by simp [Slice.length]; omega))
      obtain ⟨i5, hi5, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec i4 4#i32 (by decide) (by decide))
      rw [hi1, bind_ok]; simp only [lift, bind_ok]; rw [hi3, bind_ok, hi4, bind_ok, hi5, bind_ok]; exact ⟨_, rfl⟩

theorem takes_arrive_of_take_with_ce {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {r : Arrived}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce : ce_of net dg = ok ce)
    (ht : Tcp.take_with_ce mem s net bytes sy ce now = ok (r, s')) :
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
  show Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s now (.Upward (.Transport proto dg)) = ok (.Done, s')
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
  cases ce
  · unfold Tcp.take_with_ce at ht
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    simp only [haddr, hnet, hsy, hce, hbytes, ht, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte]
  · simp only [haddr, hnet, hsy, hce, hbytes, ht, bind_ok, uncurry, ↓reduceIte]

theorem below_transport_eq (h : List LayerEv) (proto : U8)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes) :
    ∃ segIn : TcpProtoSpec.SegmentIn,
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (toAddr src) (toAddr dst) segIn) ∧
      segIn.bytes = tcpOcts bytes.val ∧
      ((∃ a b, src = .V4 a ∧ dst = .V4 b ∧
          net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
       (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
          net = .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b))) := by
  obtain ⟨src0, dst0, net0, haddr0, hnet0, hsrc0, hdst0, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr0)
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj (ok_inj hnet0)
  obtain ⟨bytes0, hbytes0, hbytes_val⟩ := dg_datagram_ok dg
  rw [hbytes] at hbytes0
  obtain rfl := ok_inj hbytes0
  have hnet_match :
      (match toAddr src, toAddr dst with
       | .v4 s, .v4 d => TcpProtoSpec.Network.ipv4 d s
       | .v6 s, .v6 d => TcpProtoSpec.Network.ipv6 d s
       | _, _ => TcpProtoSpec.Network.ipv4 0#32 0#32) = netSwap (TcpSegmentRfc.netOf net) := by
    rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
  let segIn : TcpProtoSpec.SegmentIn :=
    { bytes := tcpOcts bytes.val
      facts :=
        { segment := ()
          broadcastDestination :=
            dg.directed_broadcast ||
            (match dg.link with | .Unicast => false | _ => true) ||
            (netSwap (TcpSegmentRfc.netOf net)).localGroup
          sourceValid :=
            !dg.source_directed_broadcast &&
            !dg.source_anycast &&
            !(netSwap (TcpSegmentRfc.netOf net)).remoteGroup
          more := false
          ce :=
            if dg.packet.val.length < 2 then false
            else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
              ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 +
                (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
            else
              (((dg.packet.val.getD 1 0#u8).val % 4) == 3)
          returnRoute := none }
      ip := { localAddress := toAddr dst, ipOptions := [] } }
  refine ⟨segIn, ?_, rfl, hfam⟩
  unfold tcpReading
  dsimp only [segIn]
  simp only [← hsrc0, ← hdst0, hbytes_val]
  have hbv32 : ∀ x : U32, BitVec.ofNat 32 x.val = x.bv := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.hBounds)
  have hbv128 : ∀ x : U128, BitVec.ofNat 128 x.val = x.bv := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.hBounds)
  by_cases hc : dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.val.length <;>
    simp only [hc, ↓reduceIte, tcpOcts] <;>
    (rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
      (simp [toAddr, netSwap, TcpSegmentRfc.netOf, hbv32, hbv128]; try rfl))

/-! ## `decode`, `seg_of`, and `find_for` helpers -/

theorem decode_ok_hdr_facts {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded)) :
    20 ≤ bytes.length ∧
    bytes.length ≤ 65535 ∧
    5 ≤ decoded.fields.data_offset.val ∧
    4 * decoded.fields.data_offset.val ≤ bytes.length ∧
    TcpSegmentRfc.hdrOf decoded.fields = TcpProtoSpec.parseHeader (tcpOcts bytes.val) := by
  have hspec := TcpSegmentRfc.decode_spec net bytes
  rw [hdec] at hspec
  simp only [WP.spec_ok] at hspec
  rcases htd : TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) with _ | seg
  · rw [htd] at hspec; exact False.elim hspec
  · rw [htd] at hspec
    obtain ⟨hhdr, -, -⟩ := hspec
    have hiff := (TcpProtoSpec.Wire.decode_ok_iff (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) seg).mp htd
    obtain ⟨h20, hmax, h5, h4do, -, os, -, hseg_eq⟩ := hiff
    have htb_eq : TcpSegmentRfc.tb bytes.val = tcpOcts bytes.val := rfl
    have htb_len : (TcpSegmentRfc.tb bytes.val).length = bytes.length := by
      simp [TcpSegmentRfc.tb, Slice.length]
    have hmax_le : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
      cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    have hph : TcpSegmentRfc.hdrOf decoded.fields = TcpProtoSpec.parseHeader (tcpOcts bytes.val) := by
      rw [hhdr, hseg_eq, htb_eq]
    have hdo_eq : decoded.fields.data_offset.val = (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val)).dataOffset := by
      have := congrArg TcpProtoSpec.Header.dataOffset hph
      simpa [TcpSegmentRfc.hdrOf, htb_eq] using this
    refine ⟨?_, ?_, ?_, ?_, hph⟩
    · simp only [TcpProtoSpec.fixedHeaderLen, htb_len] at h20; exact h20
    · rw [htb_len] at hmax; omega
    · omega
    · rw [htb_len] at h4do; omega

theorem seg_of_spec (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length) :
    ∃ seg : arrive.Seg,
      arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
      seg.seq = decoded.fields.sequence ∧
      seg.ack = decoded.fields.acknowledgment ∧
      seg.flags = decoded.fields.flags ∧
      seg.window = decoded.fields.window ∧
      seg.urgent = decoded.fields.urgent ∧
      seg.at.val = 4 * decoded.fields.data_offset.val ∧
      seg.text.val = bytes.length - 4 * decoded.fields.data_offset.val ∧
      seg.stamps = (match decoded.options.timestamps with | none => none | some t => some (t.value, t.echo)) := by
  have hnb32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h
    · rw [h]
    · rw [h]; decide
  have hdo_cast : (UScalar.cast .Usize decoded.fields.data_offset).val = decoded.fields.data_offset.val := by
    rw [UScalar.cast_val_eq]
    have hb := decoded.fields.data_offset.hBounds; change decoded.fields.data_offset.val < 2 ^ 8 at hb
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using (by omega : decoded.fields.data_offset.val < 2 ^ System.Platform.numBits))
  have hmul_le : 4 * (UScalar.cast .Usize decoded.fields.data_offset).val ≤ Usize.max := by
    have hb := decoded.fields.data_offset.hBounds; change decoded.fields.data_offset.val < 2 ^ 8 at hb
    rw [Usize.max_def]
    rcases System.Platform.numBits_eq with h | h <;> (simp [Usize.numBits, h]; omega)
  obtain ⟨atU, hatU, hatUv⟩ := ok_of_spec (UScalar.mul_spec (x := 4#usize)
    (y := UScalar.cast .Usize decoded.fields.data_offset) (by rw [usize_max_eq]; simp; omega))
  have hat_val : atU.val = 4 * decoded.fields.data_offset.val := by rw [hatUv, hdo_cast]; simp
  obtain ⟨txtU, htxtU, htxtUv, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len bytes) (y := atU)
    (by rw [Slice.len_val, hat_val]; exact h4do))
  have htxt_val : txtU.val = bytes.length - 4 * decoded.fields.data_offset.val := by
    rw [htxtUv, Slice.len_val, hat_val]
  unfold arrive.seg_of
  rw [lift, bind_ok, hatU, bind_ok]
  cases hts : decoded.options.timestamps <;>
    (simp only [bind_ok, htxtU]; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, hat_val, htxt_val, rfl⟩)

/-- Two row tables with identical `count` and identical `row` entries. -/
def SameRows {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (t1 t2 : Rw) : Prop :=
  mem.fictionet_corelayerRowsSelf_RowsConnInst.count t1 =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count t2 ∧
  ∀ j : Usize, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t1 j =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row t2 j

theorem find_for_loop_congr_ok {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {t1 t2 : Rw} (hsame : SameRows mem t1 t2)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (count : Usize) :
    ∀ (k : Nat) (listener at_ : Usize) (res : Option Usize), count.val - at_.val ≤ k →
      Tcp.find_for_loop mem t2 net sp dp count listener at_ = ok res →
      Tcp.find_for_loop mem t1 net sp dp count listener at_ = ok res
  | 0, listener, at_, res, hk, h => by
    unfold Tcp.find_for_loop at h ⊢
    have hge : ¬ at_ < count := fun hlt => by have : at_.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h ⊢; exact h
  | k + 1, listener, at_, res, hk, h => by
    unfold Tcp.find_for_loop at h ⊢
    by_cases hlt : at_ < count
    · simp only [hlt, ↓reduceIte] at h ⊢
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      rw [hsame.2 at_, ho, bind_ok]
      cases o with
      | none =>
        dsimp only at h ⊢
        obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
        have h1 : at1.val = at_.val + 1 := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1
        rw [hat1, bind_ok]
        exact find_for_loop_congr_ok mem hsame net sp dp count k listener at1 res (by omega) h
      | some r =>
        dsimp only at h ⊢
        obtain ⟨m, hm, h⟩ := bind_ok_inv h
        rw [hm, bind_ok]
        cases m with
        | Connection => exact h
        | Listener =>
          dsimp only at h ⊢
          obtain ⟨l1, hl1, h⟩ := bind_ok_inv h
          obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
          have h1 : at1.val = at_.val + 1 := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1
          rw [hl1, bind_ok, hat1, bind_ok]
          exact find_for_loop_congr_ok mem hsame net sp dp count k l1 at1 res (by omega) h
        | No =>
          dsimp only at h ⊢
          obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
          have h1 : at1.val = at_.val + 1 := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1
          rw [hat1, bind_ok]
          exact find_for_loop_congr_ok mem hsame net sp dp count k listener at1 res (by omega) h
    · simp only [hlt, ↓reduceIte] at h ⊢; exact h

theorem find_for_congr_ok {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s1 s2 : Tcp M Bf Rn Rw Ow} (hsame : SameRows mem s1.rows s2.rows)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) {res : Option Usize}
    (h : Tcp.find_for mem s2 net sp dp = ok res) :
    Tcp.find_for mem s1 net sp dp = ok res := by
  unfold Tcp.find_for at h ⊢
  obtain ⟨n, hn, hloop⟩ := bind_ok_inv h
  rw [hsame.1, hn, bind_ok]
  exact find_for_loop_congr_ok mem hsame net sp dp n n.val n 0#usize res (by simp) hloop

def NetMatches (rn net : fictionet_proto_tcp.segment.Network) : Prop :=
  match rn, net with
  | .V4 l r, .V4 peer us => l = us ∧ r = peer
  | .V6 l r, .V6 peer us => l = us ∧ r = peer
  | _, _ => False

private def matchFourTuple (ends : conn.Ends) (net : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) : Result Match :=
  if (ends.local_port != dp) || (ends.remote_port != sp) then ok Match.No
  else
    match ends.network with
    | .V4 l r =>
      match net with
      | .V4 peer us => if (l = us) && (r = peer) then ok Match.Connection else ok Match.No
      | .V6 _ _ => ok Match.No
    | .V6 l r =>
      match net with
      | .V4 _ _ => ok Match.No
      | .V6 peer us => if (l = us) && (r = peer) then ok Match.Connection else ok Match.No

private theorem matchFourTuple_conn {ends : conn.Ends}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (h : matchFourTuple ends net sp dp = ok Match.Connection) :
    ends.local_port = dp ∧ ends.remote_port = sp ∧ NetMatches ends.network net := by
  unfold matchFourTuple at h
  by_cases hp : ((ends.local_port != dp) || (ends.remote_port != sp)) = true
  · simp only [hp, ↓reduceIte] at h; cases ok_inj h
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hp
    refine ⟨hp.1, hp.2, ?_⟩
    cases hrn : ends.network <;> cases hnt : net <;>
      simp only [hrn, hnt, NetMatches] at h ⊢
    · rename_i l r peer us
      by_cases heq : (decide (l = us) && decide (r = peer)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at heq; exact heq
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases ok_inj h
    · cases ok_inj h
    · cases ok_inj h
    · rename_i l r peer us
      by_cases heq : (decide (l = us) && decide (r = peer)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at heq; exact heq
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases ok_inj h

private theorem matchFourTuple_ne_listener {ends : conn.Ends}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} :
    matchFourTuple ends net sp dp ≠ ok Match.Listener := by
  intro h
  unfold matchFourTuple at h
  by_cases hp : ((ends.local_port != dp) || (ends.remote_port != sp)) = true
  · simp only [hp, ↓reduceIte] at h; cases ok_inj h
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    cases hrn : ends.network <;> cases hnt : net <;> simp only [hrn, hnt] at h
    · split at h <;> cases ok_inj h
    · cases ok_inj h
    · cases ok_inj h
    · split at h <;> cases ok_inj h

private theorem matches_peer_conn_ends {B E : Type} {row : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (hm : matches_peer row net sp dp = ok Match.Connection) :
    row.ends.local_port = dp ∧ row.ends.remote_port = sp ∧
    NetMatches row.ends.network net := by
  unfold matches_peer at hm
  cases hst : row.state <;> simp only [hst, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hm
  · unfold matches_peer_early at hm; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hm; cases ok_inj hm
  · unfold matches_peer_early at hm; simp only [bind_ok, ↓reduceIte] at hm
    obtain ⟨b1, -, hm⟩ := bind_ok_inv hm
    split at hm <;> cases ok_inj hm
  · unfold matches_peer_early at hm; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hm
    by_cases hmx : row.send.max = row.send.iss
    · simp only [hmx, ↓reduceIte] at hm; cases ok_inj hm
    · simp only [hmx, ↓reduceIte] at hm; exact matchFourTuple_conn hm
  all_goals exact matchFourTuple_conn hm

private theorem matches_peer_listener_is_listen {B E : Type} {row : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (hm : matches_peer row net sp dp = ok Match.Listener) :
    row.state = conn.State.Listen := by
  unfold matches_peer at hm
  cases hst : row.state <;> simp only [hst, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hm
  · unfold matches_peer_early at hm; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hm; cases ok_inj hm
  · rfl
  · unfold matches_peer_early at hm; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hm
    by_cases hmx : row.send.max = row.send.iss
    · simp only [hmx, ↓reduceIte] at hm; cases ok_inj hm
    · simp only [hmx, ↓reduceIte] at hm; exact False.elim (matchFourTuple_ne_listener hm)
  all_goals exact False.elim (matchFourTuple_ne_listener hm)

private theorem find_for_loop_result {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (t : Rw) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (count : Usize) :
    ∀ (k : Nat) (listener at_ : Usize), count.val - at_.val ≤ k →
      (listener.val < count.val → ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t listener = ok (some r) ∧
        matches_peer r net sp dp = ok Match.Listener) →
      ∀ i : Usize, Tcp.find_for_loop mem t net sp dp count listener at_ = ok (some i) →
        ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t i = ok (some r) ∧
          (matches_peer r net sp dp = ok Match.Connection ∨
           matches_peer r net sp dp = ok Match.Listener)
  | 0, listener, at_, hk, hlis, i, h => by
    unfold Tcp.find_for_loop at h
    have hge : ¬ at_ < count := fun hlt => by have : at_.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    by_cases hlt : listener < count
    · simp only [hlt, ↓reduceIte] at h
      obtain rfl := Option.some.inj (ok_inj h)
      obtain ⟨r, hr, hm⟩ := hlis hlt
      exact ⟨r, hr, Or.inr hm⟩
    · simp only [hlt, ↓reduceIte] at h; cases ok_inj h
  | k + 1, listener, at_, hk, hlis, i, h => by
    unfold Tcp.find_for_loop at h
    by_cases hlt : at_ < count
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      cases o with
      | none =>
        obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
        have h1 : at1.val = at_.val + 1 := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1
        exact find_for_loop_result mem t net sp dp count k listener at1 (by omega) hlis i h
      | some r =>
        obtain ⟨m, hm, h⟩ := bind_ok_inv h
        cases m with
        | Connection =>
          obtain rfl := Option.some.inj (ok_inj h)
          exact ⟨r, ho, Or.inl hm⟩
        | Listener =>
          obtain ⟨l1, hl1, h⟩ := bind_ok_inv h
          obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
          have h1 : at1.val = at_.val + 1 := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1
          refine find_for_loop_result mem t net sp dp count k l1 at1 (by omega) (fun hl1_lt => ?_) i h
          by_cases heq : listener = count
          · simp only [heq, ↓reduceIte] at hl1
            obtain rfl := ok_inj hl1
            exact ⟨r, ho, hm⟩
          · simp only [heq, ↓reduceIte] at hl1
            obtain rfl := ok_inj hl1
            exact hlis hl1_lt
        | No =>
          obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
          have h1 : at1.val = at_.val + 1 := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1
          exact find_for_loop_result mem t net sp dp count k listener at1 (by omega) hlis i h
    · simp only [hlt, ↓reduceIte] at h
      by_cases hlt' : listener < count
      · simp only [hlt', ↓reduceIte] at h
        obtain rfl := Option.some.inj (ok_inj h)
        obtain ⟨r, hr, hm⟩ := hlis hlt'
        exact ⟨r, hr, Or.inr hm⟩
      · simp only [hlt', ↓reduceIte] at h; cases ok_inj h

theorem find_for_conn_ends {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (i : Usize) (row : conn.Conn Bf Rn)
    (hfind : Tcp.find_for mem s net sp dp = ok (some i))
    (hslot : SlotSome mem s i row)
    (hft : HasFourTuple row.state) :
    row.ends.local_port = dp ∧ row.ends.remote_port = sp ∧
    NetMatches row.ends.network net := by
  unfold Tcp.find_for at hfind
  obtain ⟨n, hn, hloop⟩ := bind_ok_inv hfind
  obtain ⟨r, hr, hm⟩ := find_for_loop_result mem s.rows net sp dp n n.val n 0#usize
    (by simp) (fun h => by omega) i hloop
  obtain ⟨_, _, _, hrow⟩ := hslot
  rw [hrow] at hr
  obtain rfl := Option.some.inj (ok_inj hr)
  rcases hm with hconn | hlis
  · exact matches_peer_conn_ends hconn
  · have hst := matches_peer_listener_is_listen hlis
    rw [hst] at hft; exact False.elim hft

/-! ## Phase 3 fast-path bypass: `Tcp.take_with_ce` → `Tcp.take_general` -/

private theorem be32_hdr_ports_flags (bytes : Slice U8) (h20 : 20 ≤ bytes.length)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (hph : TcpSegmentRfc.hdrOf decoded.fields = TcpProtoSpec.parseHeader (tcpOcts bytes.val)) :
    ∃ w0 i1 i2 w3 i3 i4 i5 w1 w2 w4 hlen,
      be32 bytes 0#usize = ok w0 ∧
      (w0 >>> 16#i32) = ok i1 ∧
      UScalar.cast .U16 i1 = decoded.fields.source_port ∧
      UScalar.cast .U16 (w0 &&& 65535#u32) = decoded.fields.destination_port ∧
      be32 bytes 4#usize = ok w1 ∧
      be32 bytes 8#usize = ok w2 ∧
      be32 bytes 12#usize = ok w3 ∧
      (w3 >>> 28#i32) = ok i3 ∧
      (w3 >>> 16#i32) = ok i4 ∧
      UScalar.cast .U8 (i4 &&& 255#u32) = decoded.fields.flags ∧
      be32 bytes 16#usize = ok w4 ∧
      UScalar.cast .Usize i3 * 4#usize = ok hlen ∧
      i2 = (w0 &&& 65535#u32) ∧ i5 = (i4 &&& 255#u32) := by
  have hbe : ∀ (at' : Usize), at'.val + 4 ≤ bytes.length →
      ∃ w, be32 bytes at' = ok w ∧
        w.val = ((bytes.val[at'.val]!.val * 256 + bytes.val[at'.val + 1]!.val) * 256 +
          bytes.val[at'.val + 2]!.val) * 256 + bytes.val[at'.val + 3]!.val := by
    intro at' hlt'
    have eq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := rfl
    rw [eq]
    exact ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt')
  obtain ⟨w0, hw0, hw0v⟩ := hbe 0#usize (by show 0 + 4 ≤ bytes.length; omega)
  obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
  obtain ⟨w1, hw1, -⟩ := hbe 4#usize (by show 4 + 4 ≤ bytes.length; omega)
  obtain ⟨w2, hw2, -⟩ := hbe 8#usize (by show 8 + 4 ≤ bytes.length; omega)
  obtain ⟨w3, hw3, hw3v⟩ := hbe 12#usize (by show 12 + 4 ≤ bytes.length; omega)
  obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
  obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
  obtain ⟨w4, hw4, -⟩ := hbe 16#usize (by show 16 + 4 ≤ bytes.length; omega)
  have hi3_le : (UScalar.cast .Usize i3).val * 4 ≤ UScalar.max .Usize := by
    rw [usize_max_eq]
    have hw3b : w3.val < 2 ^ 32 := w3.hBounds
    have hi3_lt : i3.val < 16 := by rw [hi3v, Nat.shiftRight_eq_div_pow]; simp; omega
    have hcast : (UScalar.cast .Usize i3).val = i3.val := by
      rw [UScalar.cast_val_eq]
      rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; try omega)
    rw [Usize.max_def]
    rcases System.Platform.numBits_eq with h | h <;> (simp [Usize.numBits, h]; omega)
  obtain ⟨hlen, hhlen, -⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .Usize i3) (y := 4#usize) (by simpa using hi3_le))
  have hbyte : ∀ k (hk : k < bytes.length),
      TcpProtoSpec.byteAt (tcpOcts bytes.val) k = bytes.val[k]!.val := by
    intro k hk
    have hk' : k < bytes.val.length := hk
    have hlt := (bytes.val[k]'hk').hBounds
    change _ < 2 ^ 8 at hlt
    simp [TcpProtoSpec.byteAt, tcpOcts, List.getElem?_eq_getElem hk', getElem!_pos bytes.val k hk',
      UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hbang_lt : ∀ k : Nat, (bytes.val[k]! : U8).val < 256 := fun k => by
    have hb := (bytes.val[k]! : U8).hBounds; change _ < 2 ^ 8 at hb; omega
  have hsp : UScalar.cast .U16 i1 = decoded.fields.source_port := by
    apply UScalar.eq_of_val_eq
    have h1 := congrArg (fun x => x.srcPort.toNat) hph
    simp only [TcpSegmentRfc.hdrOf, TcpProtoSpec.parseHeader, TcpProtoSpec.be16At] at h1
    have hspb := decoded.fields.source_port.hBounds; change _ < 2 ^ 16 at hspb
    have h1' : decoded.fields.source_port.val =
        (TcpProtoSpec.byteAt (tcpOcts bytes.val) 0 * 256 + TcpProtoSpec.byteAt (tcpOcts bytes.val) 1) % 2 ^ 16 := by
      simpa [UInt16.ofNat, UInt16.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hspb] using h1
    have h0 := hbyte 0 (by omega); have h1b := hbyte 1 (by omega)
    have hb0 := hbang_lt 0; have hb1 := hbang_lt 1; have hb2 := hbang_lt 2; have hb3 := hbang_lt 3
    rw [UScalar.cast_val_eq, hi1v, Nat.shiftRight_eq_div_pow, hw0v]
    simp only [UScalarTy.numBits, h0, h1b, show (16#i32).toNat = 16 by rfl,
      show (0#usize).val = 0 by rfl, Nat.zero_add] at h1' ⊢
    rw [Nat.mod_eq_of_lt (by omega)] at h1' ⊢; omega
  have hdp : UScalar.cast .U16 (w0 &&& 65535#u32) = decoded.fields.destination_port := by
    apply UScalar.eq_of_val_eq
    have h1 := congrArg (fun x => x.dstPort.toNat) hph
    simp only [TcpSegmentRfc.hdrOf, TcpProtoSpec.parseHeader, TcpProtoSpec.be16At] at h1
    have hdpb := decoded.fields.destination_port.hBounds; change _ < 2 ^ 16 at hdpb
    have h1' : decoded.fields.destination_port.val =
        (TcpProtoSpec.byteAt (tcpOcts bytes.val) 2 * 256 + TcpProtoSpec.byteAt (tcpOcts bytes.val) 3) % 2 ^ 16 := by
      simpa [UInt16.ofNat, UInt16.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdpb] using h1
    have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
    have hb0 := hbang_lt 0; have hb1 := hbang_lt 1; have hb2 := hbang_lt 2; have hb3 := hbang_lt 3
    have hand : (w0 &&& 65535#u32).val = w0.val % 65536 := by
      have hm : (65535#u32).val = 2 ^ 16 - 1 := by decide
      have ha : (w0 &&& 65535#u32).val = w0.val &&& (65535#u32).val :=
        BitVec.toNat_and w0.bv (65535#u32).bv
      rw [ha, hm, Nat.and_two_pow_sub_one_eq_mod]
    rw [UScalar.cast_val_eq, hand, hw0v]
    simp only [UScalarTy.numBits, h2, h3, show (0#usize).val = 0 by rfl, Nat.zero_add] at h1' ⊢
    rw [Nat.mod_eq_of_lt (by omega)] at h1' ⊢; omega
  have hfl : UScalar.cast .U8 (i4 &&& 255#u32) = decoded.fields.flags := by
    apply UScalar.eq_of_val_eq
    have h1 := congrArg TcpProtoSpec.Header.flags hph
    simp only [TcpSegmentRfc.hdrOf, TcpProtoSpec.parseHeader] at h1
    have h13 := hbyte 13 (by omega)
    have hb12 := hbang_lt 12; have hb13 := hbang_lt 13; have hb14 := hbang_lt 14; have hb15 := hbang_lt 15
    have hfl_eq : decoded.fields.flags.val = bytes.val[13]!.val := by
      have hfb := decoded.fields.flags.hBounds; change _ < 2 ^ 8 at hfb
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < 8
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
        · have := congrArg TcpProtoSpec.Flags.fin h1; simpa [TcpProtoSpec.Flags.ofNat, h13] using this
        · have := congrArg TcpProtoSpec.Flags.syn h1; simpa [TcpProtoSpec.Flags.ofNat, h13] using this
        · have := congrArg TcpProtoSpec.Flags.rst h1; simpa [TcpProtoSpec.Flags.ofNat, h13] using this
        · have := congrArg TcpProtoSpec.Flags.psh h1; simpa [TcpProtoSpec.Flags.ofNat, h13] using this
        · have := congrArg TcpProtoSpec.Flags.ack h1; simpa [TcpProtoSpec.Flags.ofNat, h13] using this
        · have := congrArg TcpProtoSpec.Flags.urg h1; simpa [TcpProtoSpec.Flags.ofNat, h13] using this
        · have := congrArg TcpProtoSpec.Flags.ece h1; simpa [TcpProtoSpec.Flags.ofNat, h13] using this
        · have := congrArg TcpProtoSpec.Flags.cwr h1; simpa [TcpProtoSpec.Flags.ofNat, h13] using this
        · omega
      · have h8k : 8 ≤ k := by omega
        have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h8k
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hfb hpow),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb13 hpow)]
    have hand : (i4 &&& 255#u32).val = i4.val % 256 := by
      have hm : (255#u32).val = 2 ^ 8 - 1 := by decide
      have ha : (i4 &&& 255#u32).val = i4.val &&& (255#u32).val :=
        BitVec.toNat_and i4.bv (255#u32).bv
      rw [ha, hm, Nat.and_two_pow_sub_one_eq_mod]
    rw [UScalar.cast_val_eq, hand, hi4v, Nat.shiftRight_eq_div_pow, hw3v, hfl_eq]
    simp only [UScalarTy.numBits, show (16#i32).toNat = 16 by rfl, show (12#usize).val = 12 by rfl,
      show (12 + 1 : Nat) = 13 by rfl, show (12 + 2 : Nat) = 14 by rfl, show (12 + 3 : Nat) = 15 by rfl]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨w0, i1, w0 &&& 65535#u32, w3, i3, i4, i4 &&& 255#u32, w1, w2, w4, hlen,
    hw0, hi1, hsp, hdp, hw1, hw2, hw3, hi3, hi4, hfl, hw4, hhlen, rfl, rfl⟩

/-- Every Phase 3 arrival (`IsClosingState row.state` OR `hasFin = true`) skips
the speculative fast path of `Tcp.take` and enters `Tcp.take_general` on
observationally identical rows (`SameRows`). -/
theorem take_with_ce_phase3_to_general {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row)
    (hfin : hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0))
    (hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true)) :
    let now1 : U64 := if now > s.clock then now else s.clock
    let sClk : Tcp M Bf Rn Rw Ow := { s with clock := now1 }
    ∃ rows', SameRows mem rows' s.rows ∧
      Tcp.take_with_ce mem s net bytes syns ce now =
        Tcp.take_general mem { sClk with rows := rows' } net bytes syns ce now1 := by
  intro now1 sClk
  have hsc : Tcp.step_clock mem s now = ok (now1, sClk) := by
    unfold Tcp.step_clock
    by_cases hgt : now > s.clock
    · simp [now1, sClk, hgt]
    · simp [now1, sClk, hgt]
  have htg_idem : ∀ rows', SameRows mem rows' s.rows →
      Tcp.take_general mem { sClk with rows := rows' } net bytes syns ce now1 =
      Tcp.take_general mem { s with rows := rows' } net bytes syns ce now := by
    intro rows' _
    unfold Tcp.take_general Tcp.step_clock
    by_cases hgt : now > s.clock
    · have hnot : ¬ (now > now) := fun h => Nat.lt_irrefl _ h
      simp [now1, sClk, hgt, hnot]
    · simp [now1, sClk, hgt]
  unfold Tcp.take_with_ce
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Tcp.take
    rw [hsc, bind_ok]; simp only [uncurry_apply_pair]
    obtain ⟨h20, -, -, -, hph⟩ := decode_ok_hdr_facts hdec
    have hge20 : Slice.len bytes >= 20#usize := by
      show (20#usize).val ≤ (Slice.len bytes).val; rw [Slice.len_val]; simpa using h20
    simp only [hge20, ↓reduceIte]
    obtain ⟨w0, i1, i2, w3, i3, i4, i5, w1, w2, w4, hlen,
      hw0, hi1, hsp, hdp, hw1, hw2, hw3, hi3, hi4, hfl, hw4, hhlen, rfl, rfl⟩ :=
      be32_hdr_ports_flags bytes h20 decoded hph
    simp only [hw0, hi1, hsp, hdp, hw1, hw2, hw3, hi3, hi4, hfl, hw4, hhlen, lift, bind_ok]
    set mask : U8 := ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)
    by_cases hfast : ((((UScalar.cast .Usize i3 = 5#usize) || (UScalar.cast .Usize i3 = 8#usize)) &&
        (hlen <= Slice.len bytes)) && ((decoded.fields.flags &&& mask) = arrive.ACK)) = true
    · simp only [hfast, ↓reduceIte]
      rcases hp3 with hcl | ⟨_, hfin_true⟩
      · have hfind1 : Tcp.find_for mem sClk net decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
          find_for_congr_ok mem (s2 := s) ⟨rfl, fun _ => rfl⟩ net _ _ hfind
        rw [hfind1, bind_ok]
        dsimp only
        obtain ⟨o, back, ho, hmut⟩ := (laws.rows).1 sClk.rows i
        obtain ⟨_, _, _, hrow⟩ := hslot
        have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row sClk.rows i = ok (some row) := hrow
        rw [hrow1] at ho; obtain rfl := ok_inj ho
        rw [hmut, bind_ok]; simp only [uncurry_apply_pair]
        have hwire : ∃ w, seq.wire row.recv.next = ok w := by unfold seq.wire; simp [lift]
        obtain ⟨wr, hwr⟩ := hwire
        have hreach : ∃ b, seq.reached row.timers.wake now1 = ok b := by
          unfold seq.reached; by_cases h1 : row.timers.wake < seq.FAR <;> by_cases h2 : now1 ≥ row.timers.wake <;>
            simp [h1, h2]
        obtain ⟨br, hbr⟩ := hreach
        have hsame_t : SameRows mem (back (some row)) s.rows := by
          obtain ⟨hcnt, hget⟩ := (laws.rows).2.1 sClk.rows i row back hmut row
          refine ⟨hcnt, fun j => ?_⟩
          rw [hget j]
          by_cases hji : j = i
          · subst hji; simp [hrow]
          · simp [hji, sClk]
        refine ⟨back (some row), hsame_t, ?_⟩
        cases hs : row.state <;> simp only [IsClosingState, hs] at hcl
        all_goals
          cases hfn : row.send.fin <;> cases hid : row.idle <;>
            (simp only [hs, hfn, hid, bind_ok, uncurry_apply_pair, hwr, hbr,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte];
             rw [← hs, ← hfn, ← hid])
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
        have hfl_eq := hfast.2
        have hfin_bit : (decoded.fields.flags.val &&& arrive.FIN.val) ≠ 0 := by
          rw [hfin_true] at hfin; simpa [bne_iff_ne] using hfin.symm
        have h1 : ((decoded.fields.flags &&& mask) &&& arrive.FIN).val = (arrive.ACK &&& arrive.FIN).val := by
          rw [hfl_eq]
        have h2 : (arrive.ACK &&& arrive.FIN).val = 0 := by unfold arrive.ACK arrive.FIN; decide
        have h3 : (mask &&& arrive.FIN).val = arrive.FIN.val := by
          unfold mask arrive.SYN arrive.RST arrive.FIN arrive.URG arrive.ECE arrive.CWR arrive.ACK; decide
        have h4 : ((decoded.fields.flags &&& mask) &&& arrive.FIN).val =
            (decoded.fields.flags.val &&& arrive.FIN.val) := by
          have ha1 : ((decoded.fields.flags &&& mask) &&& arrive.FIN).val =
              (decoded.fields.flags &&& mask).val &&& arrive.FIN.val :=
            BitVec.toNat_and (decoded.fields.flags &&& mask).bv arrive.FIN.bv
          have ha2 : (decoded.fields.flags &&& mask).val = decoded.fields.flags.val &&& mask.val :=
            BitVec.toNat_and decoded.fields.flags.bv mask.bv
          have ha3 : mask.val &&& arrive.FIN.val = arrive.FIN.val :=
            calc mask.val &&& arrive.FIN.val
              _ = (mask &&& arrive.FIN).val := (BitVec.toNat_and mask.bv arrive.FIN.bv).symm
              _ = arrive.FIN.val := h3
          rw [ha1, ha2, Nat.and_assoc, ha3]
        omega
    · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s.rows, ⟨rfl, fun _ => rfl⟩, rfl⟩
  · simp only [↓reduceIte]
    exact ⟨s.rows, ⟨rfl, fun _ => rfl⟩, (htg_idem s.rows ⟨rfl, fun _ => rfl⟩).symm⟩

/-! ## `take_general` returning `Arrived.Untaken` on a Phase 3 row -/

theorem take_general_untaken_phase3 {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (rows' : Rw) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {i : Usize}
    (hsame : SameRows mem rows' s.rows)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hign : syn_ignored seg.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hwo : Tcp.row_would_owe_reset mem s i seg now1 = ok true) :
    Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes syns ce now1 =
      ok (.Untaken, { s with clock := now1, rows := rows' }) := by
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  have hsc1 : Tcp.step_clock mem s1 now1 = ok (now1, s1) := by
    unfold Tcp.step_clock
    have hnot : ¬ (now1 > now1) := fun h => Nat.lt_irrefl _ h
    simp [s1, hnot]
  have hfind1 : Tcp.find_for mem s1 net decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem (s2 := s) hsame net _ _ hfind
  have heq_full : s1.owed_len = Slice.len ((owedLaw laws).view s1.owed) :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hfull)
  have hwo1 : Tcp.row_would_owe_reset mem s1 i seg now1 = ok true := by
    unfold Tcp.row_would_owe_reset at hwo ⊢
    rw [hsame.2 i]; exact hwo
  unfold Tcp.take_general
  rw [hsc1, bind_ok]
  simp only [uncurry_apply_pair, hdec, hseg, hign, hfind1, (owedLaw laws).as_ref, heq_full, hwo1,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ## `controlOnly` for Phase 3 rows with `row_would_owe_reset = true` -/

theorem controlOnly_of_row_would_owe_reset_phase3 {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h)
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (htarg : TargetsRow mem s b i row hasFin)
    (hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true))
    (now1 : U64)
    (hwo : ∀ decoded seg,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i)) →
      Tcp.row_would_owe_reset mem s i seg now1 = ok true) :
    (tcpHostForm config.receive_bytes key).controlOnly l (tcpReading.below (downs h) (.record b)) := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign, hfind, hslot, -⟩ := htarg
  obtain ⟨_, _, _, h4do, hph⟩ := decode_ok_hdr_facts hdec
  obtain ⟨seg, hseg, -, -, hseg_fl, -, -, -, -, -⟩ := seg_of_spec decoded bytes h4do
  have hwo_true := hwo decoded seg ⟨proto, dg, src, dst, net, bytes, sy, rfl, haddr, hnet, hbytes, hdec, hseg, hsy, hign, hfind⟩
  have hst : IsClosingState row.state ∨ IsOpenDataState row.state := hp3.imp id And.left
  have hft : HasFourTuple row.state := by
    rcases hst with h | h <;> cases hs : row.state <;> simp [IsClosingState, IsOpenDataState, HasFourTuple, hs] at h ⊢
  have hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hwo_eq := row_would_owe_reset_phase3_spec mem s i row seg now1 hrow hst
  rw [hwo_true] at hwo_eq
  have hwo_b := (ok_inj hwo_eq).symm
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hwo_b
  obtain ⟨hnrst, hcond⟩ := hwo_b
  obtain ⟨segIn, hbelow, hsegIn_bytes, hfam⟩ := below_transport_eq h proto dg haddr hnet hbytes
  rw [hbelow]
  obtain ⟨cs, hreads, hrows, hnb, _⟩ := hrel.witness
  have hwf := hrows.slot_wf i row hslot
  obtain ⟨-, hiss_le, -, -, -, hdiff, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    inc, hinc_last, hrmi, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hnm := hrmi.in_names
  have hrec := hreads.1 (slotRecordId i row) hnm
  obtain ⟨_, _, _, _, _, hflat, _, _, _⟩ := hrec
  obtain ⟨pre, hcs_eq⟩ : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    cases hcs0 : cs (slotRecordId i row) with
    | nil => rw [hcs0] at hinc_last; simp at hinc_last
    | cons a rest =>
      rw [hcs0] at hinc_last
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      have hdl := List.dropLast_append_getLast hne
      rw [List.getLast?_eq_some_getLast hne] at hinc_last
      obtain rfl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, hdl.symm⟩
  have hlen_sub : (subLog (slotRecordId i row) (toHostLog l)).length =
      TcpLayerTopRecoverable.total pre + inc.own.length := by
    have := congrArg List.length hflat
    simp only [List.length_map, hcs_eq] at this
    rw [this]; simp [TcpLayerTopRecoverable.total]
  have hcur : current (cs (slotRecordId i row)) (subLog (slotRecordId i row) (toHostLog l)).length =
      some (inc, inc.log) := by
    rw [hcs_eq, hlen_sub]
    exact TcpLayerTopRecoverable.current_last inc pre
  have hpair := hrmi.pair_eq hft
  obtain ⟨hdp, hsp, hnet_match⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot hft
  have hdr_eq : parseHeader segIn.bytes = TcpSegmentRfc.hdrOf decoded.fields := by
    rw [hsegIn_bytes, hph]
  have hrst_false : (parseHeader segIn.bytes).flags.rst = false := by
    rw [hdr_eq]
    simp only [TcpSegmentRfc.hdrOf, TcpProtoSpec.Flags.ofNat]
    have h0 : (decoded.fields.flags &&& arrive.RST) = 0#u8 := by
      rw [hseg_fl] at hnrst; simpa [bne_iff_ne] using hnrst
    have hv : (decoded.fields.flags &&& arrive.RST).val = 0 := by rw [h0]; rfl
    have hm : arrive.RST.val = 2 ^ 2 := by unfold arrive.RST; decide
    have ha : (decoded.fields.flags &&& arrive.RST).val = decoded.fields.flags.val &&& arrive.RST.val :=
      BitVec.toNat_and decoded.fields.flags.bv arrive.RST.bv
    rw [ha, hm, Nat.and_two_pow] at hv
    cases hb : decoded.fields.flags.val.testBit 2 <;> simp [hb] at hv ⊢
  have hloc_addr : inc.pair.localSocket.address = toAddr dst := by
    rw [← hpair]; unfold endsToPair
    rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩
    · cases hrn : row.ends.network with
      | V4 l0 r0 => rw [hrn] at hnet_match; simp [NetMatches] at hnet_match; simp [hnet_match.1, toAddr]
      | V6 _ _ => rw [hrn] at hnet_match; exact False.elim hnet_match
    · cases hrn : row.ends.network with
      | V4 _ _ => rw [hrn] at hnet_match; exact False.elim hnet_match
      | V6 l0 r0 => rw [hrn] at hnet_match; simp [NetMatches] at hnet_match; simp [hnet_match.1, toAddr]
  have hrem_addr : inc.pair.remoteSocket.address = toAddr src := by
    rw [← hpair]; unfold endsToPair
    rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩
    · cases hrn : row.ends.network with
      | V4 l0 r0 => rw [hrn] at hnet_match; simp [NetMatches] at hnet_match; simp [hnet_match.2, toAddr]
      | V6 _ _ => rw [hrn] at hnet_match; exact False.elim hnet_match
    · cases hrn : row.ends.network with
      | V4 _ _ => rw [hrn] at hnet_match; exact False.elim hnet_match
      | V6 l0 r0 => rw [hrn] at hnet_match; simp [NetMatches] at hnet_match; simp [hnet_match.2, toAddr]
  have hloc_port : inc.pair.localSocket.port = (parseHeader segIn.bytes).dstPort := by
    rw [← hpair, hdr_eq]; unfold endsToPair TcpSegmentRfc.hdrOf; rw [hdp]
  have hrem_port : inc.pair.remoteSocket.port = (parseHeader segIn.bytes).srcPort := by
    rw [← hpair, hdr_eq]; unfold endsToPair TcpSegmentRfc.hdrOf; rw [hsp]
  have hearliest_of_lt : row.send.una.val < row.send.max.val →
      (earliestOutstanding inc.agreed inc.proto).isSome = true := by
    intro hlt
    have hsnd := hrmi.snd_sync hft (by omega)
    obtain ⟨hiss_s, huna_s, hnxt_s, -, -⟩ := hsnd
    unfold earliestOutstanding; dsimp only
    have hne : UInt32.ofNat row.send.una.val ≠ UInt32.ofNat row.send.max.val := by
      intro heq
      have h1 : row.send.una.val % 2 ^ 32 = row.send.max.val % 2 ^ 32 := by
        simpa [UInt32.ofNat, UInt32.toNat, BitVec.toNat_ofNat] using congrArg UInt32.toNat heq
      omega
    rw [hiss_s, huna_s, hnxt_s]
    simp [bne_iff_ne, hne]
  refine ⟨cs, hreads, Or.inr (Or.inr ⟨hrst_false, slotRecordId i row, hnm, inc, inc.log, hcur,
    hrmi.not_ended, hloc_addr, hrem_addr, hloc_port, hrem_port, ?_⟩)⟩
  rcases hcond with (htw | ⟨_, huna_lt⟩) | ⟨hut_lt, _⟩
  · have htw_st : row.state = .TimeWait := by
      unfold TcpLayerTopCloseSpec.isTimeWaitDue at htw
      cases hs : row.state <;> simp [hs] at htw ⊢
    right; left
    have hss := (hrmi.state_sync hft).1
    rw [htw_st] at hss; exact hss
  · right; right; left
    exact hearliest_of_lt huna_lt
  · have hut_ne_far : row.user_timeout_at ≠ seq.FAR := fun h => by rw [h] at hut_lt; omega
    obtain ⟨hut_ms_ne, -, huna_or_ka⟩ := hnb.user_timeout_valid i row hslot hut_ne_far
    rcases huna_or_ka with huna_lt | ⟨hka_ne, _⟩
    · right; right; left; exact hearliest_of_lt huna_lt
    · right; right; right
      have hset := hrmi.settings_sync
      have hut_some : (userTimeoutNow (entries inc.log)).isSome = true := by
        rw [hset.2.2.2.1]; simp [hut_ms_ne]
      have hka_on : (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true := by
        rw [hset.2.2.2.2.1]; simp [bne_iff_ne, hka_ne]
      exact ⟨hut_some, hka_on⟩

/-! ## `OwesPrepare` when `0 < s.owed_len.val` -/

/-- Hypothesis covering the single `DEFERRED_OWED ∧ deferred_at = eff` subcase
of `choose_len` (discharged by `@tcp-p4-timers` when `TcpLayerTopTimersPrepare`
lands): `choose_rows_cold` succeeds, and if it picks a row `(at_, len)`, that
row is present in `s2.rows`, while if it returns `none`, `s2` still has
`owed_start < owed.length`. -/
def ChooseRowsColdTotal {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s l h} (now : U64),
    TcpTopRel mem laws config key s l h →
    let eff : U64 := if now > s.clock then now else s.clock
    let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
    0 < s.owed_len.val →
    (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 →
    s.deferred_at = eff →
    ∃ res s2, Tcp.choose_rows_cold mem s1 eff = ok (res, s2) ∧
      (∀ at_ len, res = some (at_, len) → ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = ok (some r)) ∧
      (res = none → s2.owed_start.val < ((owedLaw laws).view s2.owed).length)

private theorem tx_ip_fields_ok {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (r : conn.Conn B E) (p : output.Plan) :
    ∃ res, tx_ip_fields bR bM eR eM r p = ok res := by
  unfold tx_ip_fields conn.Conn.tx_tos
  cases hecn : r.agreed.ecn <;> simp only [hecn, lift, bind_ok]
  · by_cases ht : r.tos = 0#u8 <;> simp [ht]
  · by_cases hcond : (decide (p.text > 0#u64) && decide (¬((p.flags &&& (arrive.SYN ||| arrive.RST) != 0#u8) = true)) &&
        decide (p.seq ≥ r.send.max)) = true
    · simp only [hcond, ↓reduceIte, bind_ok]; exact ⟨_, rfl⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind_ok]; exact ⟨_, rfl⟩

private theorem send_of_with_ok (net : fictionet_proto_tcp.segment.Network) (len : Usize)
    (tos : U8) (hop : Option U8) :
    ∃ rq, send_of_with net len tos hop = ok rq := by
  obtain ⟨p, hp⟩ := TcpLayerHost.length_ok len
  cases net with
  | V4 s d => exact ⟨_, by unfold send_of_with; simp only [TcpLayerHost.addresses_of_v4, hp, bind_ok]; rfl⟩
  | V6 s d => exact ⟨_, by unfold send_of_with; simp only [TcpLayerHost.addresses_of_v6, hp, bind_ok]; rfl⟩

/-- Whenever `0 < s.owed_len.val`, `prepare` answers `some _` (`OwesPrepare`).
Handles `deferred_mask = 0`, `deferred_at ≠ eff`, and `(deferred_mask &&& DEFERRED_OWED) = 0`
directly; only the `DEFERRED_OWED ∧ deferred_at = eff` subcase delegates to
`ChooseRowsColdTotal`. -/
theorem owes_prepare_of_owed_pos {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (hcold : ChooseRowsColdTotal mem laws config key)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hrel : TcpTopRel mem laws config key s l h)
    (hpos_val : 0 < s.owed_len.val) :
    OwesPrepare (tcpTakes mem) s now := by
  have hpos : s.owed_len > 0#usize := by show (0#usize).val < s.owed_len.val; simpa using hpos_val
  let eff : U64 := if now > s.clock then now else s.clock
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hsc : Tcp.step_clock mem s now = ok (eff, s1) := by
    unfold Tcp.step_clock
    by_cases hgt : now > s.clock
    · simp [eff, s1, hgt]
    · simp [eff, s1, hgt]
  have hfinish_reset : ∀ (s2 : Tcp M Bf Rn Rw Ow),
      s2.owed_start.val < ((owedLaw laws).view s2.owed).length →
      Tcp.choose_len mem s now = ok (some fictionet_proto_tcp.segment.FIXED_LEN, { s2 with prepared := Prepared.Reset }) →
      OwesPrepare (tcpTakes mem) s now := by
    intro s2 hst hcl
    obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec ((owedLaw laws).view s2.owed) s2.owed_start hst)
    obtain ⟨rq, hrq⟩ := TcpLayerHost.send_of_owed_ok o fictionet_proto_tcp.segment.FIXED_LEN
    refine ⟨{ len := fictionet_proto_tcp.segment.FIXED_LEN, requested := rq, least := 0#usize },
      { s2 with prepared := Prepared.Reset }, ?_⟩
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    rw [hcl, bind_ok]
    simp [uncurry, (owedLaw laws).as_ref, ho, hrq]
  have hst0 : s.owed_start.val < ((owedLaw laws).view s.owed).length := hrel.clock_inv.owed_start_lt
  by_cases hdm0 : s.deferred_mask = 0#u8
  · apply hfinish_reset s1 hst0
    have hmask0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by unfold DEFERRED_OWED; decide
    unfold Tcp.choose_len
    simp only [hpos, hdm0, hsc, s1, hmask0, lift, bind_ok, uncurry_apply_pair,
      decide_true, Bool.true_or, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
  · by_cases hda : s.deferred_at ≠ eff
    · obtain ⟨_, _, hrows, _, _⟩ := hrel.witness
      obtain ⟨n, hn, _⟩ := hrows.count_ok
      obtain ⟨t', hclr, -, -⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows s1 (fun _ => ⟨n, hn⟩)
      have hne_dm : (s.deferred_mask != 0#u8) = true := by simp [bne_iff_ne, hdm0]
      have hne_da : (s.deferred_at != eff) = true := by simp [bne_iff_ne, hda]
      have hmask0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by unfold DEFERRED_OWED; decide
      apply hfinish_reset { s1 with rows := t', deferred_mask := 0#u8, deferred_at := seq.FAR } hst0
      unfold Tcp.choose_len
      simp only [hpos, hsc, s1, hne_dm, decide_true, Bool.true_or, ↓reduceIte, bind_ok, uncurry_apply_pair]
      unfold Tcp.maybe_clear_deferred
      simp only [hne_da, ↓reduceIte]
      rw [hclr, bind_ok]
      simp only [TcpLayerTopTimersDeferred.cleared, s1, hpos, hmask0, lift, bind_ok,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · have hda_eq : s.deferred_at = eff := Classical.byContradiction hda
      have hne_dm : (s.deferred_mask != 0#u8) = true := by simp [bne_iff_ne, hdm0]
      have heq_da : (s.deferred_at != eff) = false := by simp [bne_iff_ne, hda_eq]
      by_cases hdo : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
      · apply hfinish_reset s1 hst0
        unfold Tcp.choose_len
        simp only [hpos, hsc, s1, hne_dm, decide_true, Bool.true_or, ↓reduceIte, bind_ok, uncurry_apply_pair]
        unfold Tcp.maybe_clear_deferred
        simp only [heq_da, Bool.false_eq_true, ↓reduceIte, hpos, hdo, lift, bind_ok, bne_self_eq_false]
      · obtain ⟨res, s2, hcrc, hsome, hnone⟩ := hcold now hrel hpos_val hdo hda_eq
        have hne_do : ((s.deferred_mask &&& DEFERRED_OWED) != 0#u8) = true := by simp [bne_iff_ne, hdo]
        cases res with
        | none =>
          apply hfinish_reset s2 (hnone rfl)
          unfold Tcp.choose_len
          simp only [hpos, hsc, s1, hne_dm, decide_true, Bool.true_or, ↓reduceIte, bind_ok, uncurry_apply_pair]
          unfold Tcp.maybe_clear_deferred
          simp only [heq_da, Bool.false_eq_true, ↓reduceIte, hpos, hne_do, lift, bind_ok]
          change Std.bind (Tcp.choose_rows_cold mem s1 eff) _ = _
          rw [hcrc, bind_ok]; simp only [uncurry_apply_pair]
        | some p =>
          rcases p with ⟨at_, len⟩
          obtain ⟨r, hr⟩ := hsome at_ len rfl
          have hcl : Tcp.choose_len mem s now = ok (some len, { s2 with prepared := Prepared.Row at_ }) := by
            unfold Tcp.choose_len
            simp only [hpos, hsc, s1, hne_dm, decide_true, Bool.true_or, ↓reduceIte, bind_ok, uncurry_apply_pair]
            unfold Tcp.maybe_clear_deferred
            simp only [heq_da, Bool.false_eq_true, ↓reduceIte, hpos, hne_do, lift, bind_ok]
            change Std.bind (Tcp.choose_rows_cold mem s1 eff) _ = _
            rw [hcrc, bind_ok]; simp only [uncurry_apply_pair]
          show ∃ hd s', Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (some hd, s')
          unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          rw [hcl, bind_ok]; simp only [uncurry, hr, bind_ok, lift]
          by_cases hct : ((r.cold_mask &&& conn.COLD_TX) != 0#u8) = true
          · simp only [hct, ↓reduceIte]
            obtain ⟨⟨tos, hop⟩, htx⟩ := tx_ip_fields_ok r s2.built.plan
            obtain ⟨rq, hrq⟩ := send_of_with_ok r.ends.network len tos hop
            rw [htx, bind_ok]; simp only [uncurry_apply_pair, hrq, bind_ok]
            exact ⟨_, _, rfl⟩
          · simp only [hct, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
            obtain ⟨rq, hrq⟩ := send_of_with_ok r.ends.network len 0#u8 none
            rw [hrq, bind_ok]
            exact ⟨_, _, rfl⟩

/-! ## Main theorem: `arrive_phase3_untaken` -/

/-- **Phase 3 (`arrive_close_fin`), queue-full backpressure case:**
When `s.owed_len` is full and `row_would_owe_reset = true` on a Phase 3 row,
`Takes.arrive` leaves the segment untaken (only advancing the host clock) and
satisfies `ArriveObl` via the Form 2 Option C `.offered` disjunct. -/
theorem arrive_phase3_untaken {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (hcold : ChooseRowsColdTotal mem laws config key)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (htarg : TargetsRow mem s b i row hasFin)
    (hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true))
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hwo : ∀ decoded seg,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i)) →
      Tcp.row_would_owe_reset mem s i seg (if now > s.clock then now else s.clock) = ok true) :
    ArriveObl mem laws config key s l h now b := by
  let now1 : U64 := if now > s.clock then now else s.clock
  have hnow1_eq : now1.val = max now.val s.clock.val := by
    dsimp only [now1]
    by_cases hgt : now > s.clock
    · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
    · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    unfold Machines.Rfc.clock
    rw [← hrel.clock_inv.clock_eq]
    omega
  have hlt_lat : (tcpHostForm config.receive_bytes key).latest l ≤ now1.val := by
    rw [← hrel.clock_inv.clock_eq]; exact hclk_le
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy, hign, hfind, hslot, hfin⟩ := htarg
  obtain ⟨_, _, _, h4do, _⟩ := decode_ok_hdr_facts hdec
  obtain ⟨seg, hseg, -, -, hseg_fl, -, -, -, -, -⟩ := seg_of_spec decoded bytes h4do
  obtain ⟨ce, hce⟩ := ce_of_ok net dg
  have hwo_true := hwo decoded seg ⟨proto, dg, src, dst, net, bytes, sy, hb_eq, haddr, hnet, hbytes, hdec, hseg, hsy, hign, hfind⟩
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general mem laws s net bytes sy ce now
    hdec hfind hslot hfin hp3
  have htg := take_general_untaken_phase3 mem laws s rows' net bytes sy ce now1 hsame hdec hseg
    (by rw [hseg_fl]; exact hign) hfind hfull hwo_true
  have harr := takes_arrive_of_take_with_ce mem s { s with clock := now1, rows := rows' } now proto dg
    haddr hnet hbytes hsy hce (htwc.trans htg)
  have hpos_val : 0 < s.owed_len.val := by
    have := hrel.clock_inv.owed_cap_pos; omega
  have howes := owes_prepare_of_owed_pos mem laws config key hcold now hrel hpos_val
  have hctrl := controlOnly_of_row_would_owe_reset_phase3 mem laws config key hrel
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy, hign, hfind, hslot, hfin⟩
    hp3 now1 hwo
  let e : CallsEv Msg := .clockTick now1.val
  have hne : Neutral e := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  have hstep : Step mem s { s with clock := now1, rows := rows' } :=
    { key := rfl, owed := rfl, owed_len := rfl, owed_start := rfl, turn := rfl,
      deferred_mask := rfl, deferred_at := rfl, reports_owed := rfl,
      clock_le := hclk_le, count := hsame.1,
      back := fun j r' hr' => by
        rw [hsame.2 j] at hr'
        exact ⟨r', hr', rfl, Nat.le_refl _,
          Nat.le_trans (hrel.clock_inv.row_now_le j r' (slot_of_row hrel hr')) hclk_le⟩
      fwd := fun j r hr => by
        refine ⟨r, by rw [hsame.2 j]; exact hr, rfl, Nat.le_refl _,
          Nat.le_trans (hrel.clock_inv.row_now_le j r (slot_of_row hrel hr)) hclk_le⟩ }
  have hlstep : LogStep config.receive_bytes key l (l ++ [e]) :=
    { host := by simpa using toHostLog_neutral hne l []
      owed := by simpa using owedState_neutral hne l []
      reports := by simpa using pendingReports_neutral hne l []
      sub := fun _ _ hm => List.mem_append_left _ hm
      nd := by
        simpa using nonDecreasing_insert (l := l) (m := []) (e := e) (t := now1.val)
          (by simpa using hrel.clock_inv.non_decreasing) rfl
          (fun a ha ta hta => Nat.le_trans (time_le_latest config.receive_bytes key l a ha ta hta) hlt_lat)
          (fun _ hb => by cases hb)
      rec_back := fun hrec =>
        recoverable_drop_neutral config.receive_bytes key hne (fun _ _ h => by simp [e] at h)
          (by rw [TcpLayerTopCloseLog.latest_append, latest_single]; exact Nat.le_max_left _ _) hrec }
  have hclock_eq' : ({ s with clock := now1, rows := rows' } : Tcp M Bf Rn Rw Ow).clock.val =
      (tcpHostForm config.receive_bytes key).latest (l ++ [e]) := by
    rw [TcpLayerTopCloseLog.latest_append, latest_single]
    have h1 := hrel.clock_inv.clock_eq
    show now1.val = max ((tcpHostForm config.receive_bytes key).latest l) now1.val
    rw [← h1]; omega
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [e]) (h ++ [.offered b]) := by
    obtain ⟨hal, hbe, hab, hu, hd⟩ := hrel.kept
    refine ⟨allowed_neutral config.receive_bytes key hne rfl hlt_lat hal, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]
      simp [tookBelow, e, tcpHostForm, TcpProtoSpec.HostCalls.form, CallsEv.below]
    · rw [List.flatMap_append, hab, tookAbove_append]
      simp [tookAbove, e, tcpHostForm, TcpProtoSpec.HostCalls.form, CallsEv.above]
    · have hups : ups (h ++ [.offered b]) = ups h := by simp [ups, Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes key).madeUp (l ++ [e]) =
          (tcpHostForm config.receive_bytes key).madeUp l := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [e, tcpHostForm, TcpProtoSpec.HostCalls.form, CallsEv.up]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.offered b]) = downs h := by simp [downs, Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown (l ++ [e]) =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [e, tcpHostForm, TcpProtoSpec.HostCalls.form, CallsEv.down]
      rw [hdowns, hmade]; exact hd
  have hrel' : TcpTopRel mem laws config key { s with clock := now1, rows := rows' } (l ++ [e]) (h ++ [.offered b]) :=
    TcpLayerTopCloseFrame.frame laws config hrel hstep hlstep hclock_eq' hkept'
  refine ⟨.Done, { s with clock := now1, rows := rows' }, by rw [hb_eq]; exact harr, trivial,
    Or.inr ⟨rfl, howes, hctrl, [e], hrel', ?_, ?_⟩⟩
  · intro x hx t' ht'
    rw [List.mem_singleton] at hx; subst hx
    cases ht'; exact hnow1_clk
  · rw [← hnow1_clk]
    exact onTime_neutral config.receive_bytes key hne rfl hlt_lat

#print axioms TcpLayerTopCloseArriveUntaken.arrive_phase3_untaken

end TcpLayerTopCloseArriveUntaken
