import TcpLayerTopDataTake
import TcpLayerTopDataUserHelpers
import TcpLayerTopRecoverable

/-! # Phase 2 arrival preparation: datagram/reading bridge, dispatch, `take ≠ Dropped`, clock step, and `controlOnly`

Provides the shared ingress plumbing for `Phase2Data.arrive_data` (`IsPhase2Arrival`:
decoded, non-ignored `Transport` segment targeting an open data row with `FIN = false`):
* `dg_addresses_spec`, `dg_datagram_spec`, `ce_of_spec`: exact correspondence
  between `DatagramSharedASliceU8.{addresses, datagram}`, `network_of`, `ce_of`,
  and `RfcFormTcpReading.tcpReading.below`.
* `find_for_some_open_ends`: `Tcp.find_for = ok (some at_)` on an open data row
  implies `row.ends = ends` (for `ends_of net sp dp = ok ends`).
* `active_tcb_mem_held` & `targetsRow_dispatch_tcb`: any active open data row's
  4-tuple lies in `(held cs (toHostLog l)).tcbs`, giving `Lookup.Dispatch ... (.tcb pair)`.
* `take_never_dropped_of_decode`: wraps `TcpLayerCalls.take_dispatch_rfc` to rule
  out `Arrived.Dropped` whenever `segment.decode net bytes = ok (.Ok decoded)`.
* `tcpTopRel_clock_step_h` & `tcpTopRel_clock_step_offered`: advances `s.clock`
  via `[.clockTick t]`, preserving `TcpTopRel`, `At`, and `OnTime`.
* `controlOnly_of_row_would_owe_reset`: proves `controlOnly` for the `Arrived.Untaken`
  backpressure disjunct of `ArriveObl`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataKept TcpLayerTopDataTake
open TcpLayerTopDataUserHelpers TcpLayerTopRecoverable

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArrivePrep

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec)

/-! ## Datagram slice / address / CE helpers matching `tcpReading.below` -/

private theorem usize_max_ge_40 : 40 ≤ Usize.max := by
  have h := TcpLayerTopDataTick.usize_max_ge
  omega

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
    | cons _ _ => simp [hv] at h0

private theorem four_spec (p : Slice U8) (at' : Usize) (hbound : at'.val + 4 ≤ Usize.max) :
    ∃ a, fictionet_interface_datagrams.four p at' = ok a ∧
      a.val = if at'.val + 4 ≤ p.val.length then (p.val.drop at'.val).take 4 else List.replicate 4 0#u8 := by
  unfold fictionet_interface_datagrams.four
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 4#usize) (by rw [TcpLayerTopDataRing.usize_max_eq]; simp; omega))
  rw [hi, bind_ok]
  by_cases hgt : i > Slice.len p
  · simp only [hgt, ↓reduceIte]
    have hnot : ¬ at'.val + 4 ≤ p.val.length := by
      have : p.val.length < i.val := by simpa [Slice.len_val, Slice.length] using hgt
      simp at hiv; omega
    exact ⟨_, rfl, by simp [hnot, Std.Array.repeat]⟩
  · simp only [hgt, ↓reduceIte]
    have hle : at'.val + 4 ≤ p.val.length := by
      have : ¬ p.val.length < i.val := by simpa [Slice.len_val, Slice.length] using hgt
      simp at hiv; omega
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Slice.index_usize_spec p at' (by simp [Slice.length]; omega))
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize) (by rw [TcpLayerTopDataRing.usize_max_eq]; simp; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Slice.index_usize_spec p i3 (by simp [Slice.length] at hi3v ⊢; omega))
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 2#usize) (by rw [TcpLayerTopDataRing.usize_max_eq]; simp; omega))
    obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Slice.index_usize_spec p i5 (by simp [Slice.length] at hi5v ⊢; omega))
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 3#usize) (by rw [TcpLayerTopDataRing.usize_max_eq]; simp; omega))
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
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := i) (by rw [TcpLayerTopDataRing.usize_max_eq]; omega))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Slice.index_usize_spec p i1 (by simp [Slice.length]; omega))
      obtain ⟨a, ha, hav⟩ := ok_of_spec (Std.Array.update_spec out i i2 (by simpa using hiv))
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
        (by rw [TcpLayerTopDataRing.usize_max_eq]; have := usize_max_ge_40; simp; omega))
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
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 16#usize) (by rw [TcpLayerTopDataRing.usize_max_eq]; simp; omega))
  rw [hi, bind_ok]
  by_cases hgt : i > Slice.len p
  · simp only [hgt, ↓reduceIte]
    have hnot : ¬ at'.val + 16 ≤ p.val.length := by
      have : p.val.length < i.val := by simpa [Slice.len_val, Slice.length] using hgt
      simp at hiv; omega
    exact ⟨_, rfl, by simp [hnot, Std.Array.repeat]⟩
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
    exact ⟨s, hs, by simp [hnot, hsv, List.slice]⟩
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
    exact ⟨s, hs, by simp [h1, h2, hsv]⟩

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

theorem dg_addresses_spec (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ src dst net,
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      tcpToAddr src = (if decide ((d.packet.val.headD 0#u8).val / 16 = 6) then
          AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
            (if 24 ≤ d.packet.val.length then ((d.packet.val.drop 8).take 16).map UScalar.bv
             else List.replicate 16 0#8)).toNat)
        else
          AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
            (if 16 ≤ d.packet.val.length then ((d.packet.val.drop 12).take 4).map UScalar.bv
             else List.replicate 4 0#8)).toNat)) ∧
      tcpToAddr dst = (if decide ((d.packet.val.headD 0#u8).val / 16 = 6) then
          AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
            (if 40 ≤ d.packet.val.length then ((d.packet.val.drop 24).take 16).map UScalar.bv
             else List.replicate 16 0#8)).toNat)
        else
          AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
            (if 20 ≤ d.packet.val.length then ((d.packet.val.drop 16).take 4).map UScalar.bv
             else List.replicate 4 0#8)).toNat)) ∧
      (((d.packet.val.headD 0#u8).val / 16 ≠ 6 ∧
        ∃ a b, src = .V4 a ∧ dst = .V4 b ∧
          net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
       ((d.packet.val.headD 0#u8).val / 16 = 6 ∧
        ∃ a b, src = .V6 a ∧ dst = .V6 b ∧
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
      rfl, by simp [network_of, lift], ?_, ?_, Or.inr ⟨trivial, a, a1, rfl, rfl, rfl⟩⟩
    · have hmap : a.val.map UScalar.bv =
          if 24 ≤ d.packet.val.length then ((d.packet.val.drop 8).take 16).map UScalar.bv
          else List.replicate 16 0#8 := by
        rw [hav]; by_cases hlen : 24 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [tcpToAddr, u128_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes x).toNat)) hmap
    · have hmap : a1.val.map UScalar.bv =
          if 40 ≤ d.packet.val.length then ((d.packet.val.drop 24).take 16).map UScalar.bv
          else List.replicate 16 0#8 := by
        rw [ha1v]; by_cases hlen : 40 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [tcpToAddr, u128_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes x).toNat)) hmap
  · have hndiv6 : (d.packet.val.headD 0#u8).val / 16 ≠ 6 := fun e =>
      h6 (UScalar.eq_of_val_eq (by rw [hi1_div, e]; rfl))
    simp only [h6, ↓reduceIte, hndiv6, decide_false, Bool.false_eq_true]
    obtain ⟨a, ha, hav⟩ := four_spec d.packet 12#usize (by simp; omega)
    obtain ⟨a1, ha1, ha1v⟩ := four_spec d.packet 16#usize (by simp; omega)
    rw [ha, bind_ok, ha1, bind_ok]
    refine ⟨.V4 a, .V4 a1, .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes a1),
      rfl, by simp [network_of, lift], ?_, ?_, Or.inl ⟨hndiv6, a, a1, rfl, rfl, rfl⟩⟩
    · have hmap : a.val.map UScalar.bv =
          if 16 ≤ d.packet.val.length then ((d.packet.val.drop 12).take 4).map UScalar.bv
          else List.replicate 4 0#8 := by
        rw [hav]; by_cases hlen : 16 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [tcpToAddr, u32_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes x).toNat)) hmap
    · have hmap : a1.val.map UScalar.bv =
          if 20 ≤ d.packet.val.length then ((d.packet.val.drop 16).take 4).map UScalar.bv
          else List.replicate 4 0#8 := by
        rw [ha1v]; by_cases hlen : 20 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [tcpToAddr, u32_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes x).toNat)) hmap

theorem dg_datagram_spec (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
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

theorem ce_of_spec (network : fictionet_proto_tcp.segment.Network)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (hver : ((d.packet.val.headD 0#u8).val / 16 = 6) ↔
      (match network with | .V6 _ _ => True | .V4 _ _ => False)) :
    let p := d.packet.val
    let ceRead : Bool :=
      if p.length < 2 then false
      else if (p.getD 0 0#u8).val / 16 = 6 then
        ((((p.getD 0 0#u8).val % 16 * 16 + (p.getD 1 0#u8).val / 16) % 4) == 3)
      else
        (((p.getD 1 0#u8).val % 4) == 3)
    ce_of network d = ok ceRead := by
  intro p ceRead
  unfold ce_of
  by_cases hlt : Slice.len d.packet < 2#usize
  · have hlt' : p.length < 2 := by simpa [p, Slice.len_val, Slice.length] using hlt
    simp only [hlt, ↓reduceIte, ceRead, hlt']
  · have hge : 2 ≤ p.length := by
      have : ¬ (Slice.len d.packet).val < 2 := hlt
      rw [Slice.len_val] at this; simpa [p, Slice.length] using (Nat.le_of_not_lt this)
    have hnot_lt : ¬ p.length < 2 := by omega
    have hget0 : p.getD 0 0#u8 = p.headD 0#u8 := by
      cases hp : p with
      | nil => simp [hp] at hge
      | cons _ _ => rfl
    simp only [hlt, ↓reduceIte, ceRead, hnot_lt]
    cases network with
    | V4 _ _ =>
      have hne6 : (p.getD 0 0#u8).val / 16 ≠ 6 := by
        rw [hget0]; intro h; exact (hver.mp h)
      simp only [hne6, ↓reduceIte]
      obtain ⟨tos, htos, htosv⟩ := ok_of_spec (Slice.index_usize_spec d.packet 1#usize (by
        have h2 : 2 ≤ d.packet.val.length := hge
        simpa [Slice.length] using (by omega : 1 < d.packet.val.length)))
      rw [htos, bind_ok]
      simp only [lift, bind_ok]
      have hget1 : p.getD 1 0#u8 = tos := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        simpa [p] using htosv.symm
      rw [hget1]
      congr 1
      have h3 : (3#u8 : U8).val = 3 := rfl
      have hmod : (tos &&& 3#u8).val = tos.val % 4 := by
        rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      by_cases h : tos.val % 4 = 3
      · have heq : (tos &&& 3#u8) = 3#u8 := UScalar.eq_of_val_eq (by rw [hmod, h3, h])
        simp [heq, h]
      · have hne : (tos &&& 3#u8) ≠ 3#u8 := fun heq => h (by have := congrArg UScalar.val heq; rw [hmod, h3] at this; exact this)
        simp [hne, h]
    | V6 _ _ =>
      have heq6 : (p.getD 0 0#u8).val / 16 = 6 := by
        rw [hget0]; exact hver.mpr trivial
      simp only [heq6, ↓reduceIte]
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Slice.index_usize_spec d.packet 0#usize (by
        have h2 : 2 ≤ d.packet.val.length := hge
        simpa [Slice.length] using (by omega : 0 < d.packet.val.length)))
      obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec
        (U8.ShiftLeft_IScalar_spec (i1 &&& 15#u8) 4#i32 (by decide) (by decide))
      obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Slice.index_usize_spec d.packet 1#usize (by
        have h2 : 2 ≤ d.packet.val.length := hge
        simpa [Slice.length] using (by omega : 1 < d.packet.val.length)))
      obtain ⟨i5, hi5, hi5v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec i4 4#i32 (by decide) (by decide))
      rw [hi1, bind_ok]
      simp only [lift, bind_ok]
      rw [hi3, bind_ok, hi4, bind_ok, hi5, bind_ok]
      have hget0' : p.getD 0 0#u8 = i1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        simpa [p] using hi1v.symm
      have hget1' : p.getD 1 0#u8 = i4 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        simpa [p] using hi4v.symm
      rw [hget0', hget1']
      congr 1
      have hi1_mod : (i1 &&& 15#u8).val = i1.val % 16 := by
        rw [UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have hi3_eq : i3.val = i1.val % 16 * 16 := by
        have hlt16 : i1.val % 16 < 16 := Nat.mod_lt _ (by decide)
        have hsz8 : U8.size = 256 := by scalar_tac
        rw [hi3v, hi1_mod, show (4#i32).toNat = 4 by decide, Nat.shiftLeft_eq, hsz8,
          Nat.mod_eq_of_lt (by omega)]
      have hi5_eq : i5.val = i4.val / 16 := by
        rw [hi5v, show (4#i32).toNat = 4 by decide, Nat.shiftRight_eq_div_pow]
      have hi5_lt : i5.val < 16 := by
        have := i4.hBounds; rw [hi5_eq]; simp at this; omega
      have hbor_mod : ((i3 ||| i5) &&& 3#u8).val = (i1.val % 16 * 16 + i4.val / 16) % 4 := by
        have h3_eq : (3#u8).val = 2 ^ 2 - 1 := by decide
        rw [UScalar.val_and, h3_eq, Nat.and_two_pow_sub_one_eq_mod, UScalar.val_or]
        have hbit : ∀ k < 2, (i3.val ||| i5.val).testBit k = (i1.val % 16 * 16 + i4.val / 16).testBit k := by
          intro k hk
          rw [Nat.testBit_or]
          have hi3_b : i3.val.testBit k = false := by
            rw [hi3_eq]; rcases k with _ | _ | k
            · rw [Nat.testBit_zero]; simp; omega
            · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; simp; omega
            · omega
          rw [hi3_b, Bool.false_or, hi5_eq]
          rcases k with _ | _ | k
          · simp [Nat.testBit_zero]; omega
          · simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
          · omega
        have hmod4 : ∀ a b : Nat, (∀ k < 2, a.testBit k = b.testBit k) → a % 4 = b % 4 := by
          intro a b hb
          have h0 := hb 0 (by decide)
          have h1 := hb 1 (by decide)
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow] at h0 h1
          omega
        exact hmod4 _ _ hbit
      have h3 : (3#u8 : U8).val = 3 := rfl
      by_cases h : (i1.val % 16 * 16 + i4.val / 16) % 4 = 3
      · have heq : ((i3 ||| i5) &&& 3#u8) = 3#u8 := UScalar.eq_of_val_eq (by rw [hbor_mod, h3, h])
        simp [heq, h]
      · have hne : ((i3 ||| i5) &&& 3#u8) ≠ 3#u8 := fun heq => h (by have := congrArg UScalar.val heq; rw [hbor_mod, h3] at this; exact this)
        simp [hne, h]

/-! ## `Tcp.find_for` on an open data row implies `row.ends = ends` -/

private theorem matches_peer_open_iff {Bf Rn : Type}
    (row : conn.Conn Bf Rn) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (ends : conn.Ends) (hends : ends_of net sp dp = ok ends)
    (hopen : IsOpenDataState row.state) :
    ∃ m, matches_peer row net sp dp = ok m ∧
      (m = Match.Connection ↔ row.ends = ends) ∧ m ≠ Match.Listener := by
  unfold matches_peer
  have hlp_e : ends.local_port = dp := by
    unfold ends_of at hends
    cases net <;> simp only [bind_ok] at hends <;> cases ok_inj hends <;> rfl
  have hrp_e : ends.remote_port = sp := by
    unfold ends_of at hends
    cases net <;> simp only [bind_ok] at hends <;> cases ok_inj hends <;> rfl
  cases hst : row.state <;> try (simp [IsOpenDataState, hst] at hopen)
  all_goals
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases hports : ((row.ends.local_port != dp) || (row.ends.remote_port != sp)) = true
    · simp only [hports, ↓reduceIte]
      refine ⟨.No, rfl, ⟨(fun h => by cases h), fun heq => ?_⟩, (fun h => by cases h)⟩
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hports
      rw [heq, hlp_e, hrp_e] at hports
      rcases hports with h | h <;> exact False.elim (h rfl)
    · simp only [hports, Bool.false_eq_true, ↓reduceIte]
      rw [Bool.not_eq_true] at hports
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hports
      cases hre : row.ends.network with
      | V4 rs rd =>
        cases hne : net with
        | V4 ns nd =>
          simp only [hne, ends_of] at hends; obtain rfl := ok_inj hends
          dsimp only
          by_cases haddr : (decide (rs = nd) && decide (rd = ns)) = true
          · simp only [haddr, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at haddr
            refine ⟨.Connection, rfl, ⟨(fun _ => ?_), (fun _ => rfl)⟩, (fun h => by cases h)⟩
            cases hre_s : row.ends with
            | mk rn rlp rrp =>
              simp only [hre_s] at hre hports
              simp only [hre, hports.1, hports.2, haddr.1, haddr.2]
          · simp only [haddr, Bool.false_eq_true, ↓reduceIte]
            refine ⟨.No, rfl, ⟨(fun h => by cases h), fun heq => ?_⟩, (fun h => by cases h)⟩
            have hn := congrArg conn.Ends.network heq
            rw [hre] at hn; cases hn
            simp at haddr
        | V6 ns nd =>
          simp only [hne, ends_of] at hends; obtain rfl := ok_inj hends
          refine ⟨.No, rfl, ⟨(fun h => by cases h), fun heq => ?_⟩, (fun h => by cases h)⟩
          have hn := congrArg conn.Ends.network heq; rw [hre] at hn; cases hn
      | V6 rs rd =>
        cases hne : net with
        | V4 ns nd =>
          simp only [hne, ends_of] at hends; obtain rfl := ok_inj hends
          refine ⟨.No, rfl, ⟨(fun h => by cases h), fun heq => ?_⟩, (fun h => by cases h)⟩
          have hn := congrArg conn.Ends.network heq; rw [hre] at hn; cases hn
        | V6 ns nd =>
          simp only [hne, ends_of] at hends; obtain rfl := ok_inj hends
          dsimp only
          by_cases haddr : (decide (rs = nd) && decide (rd = ns)) = true
          · simp only [haddr, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at haddr
            refine ⟨.Connection, rfl, ⟨(fun _ => ?_), (fun _ => rfl)⟩, (fun h => by cases h)⟩
            cases hre_s : row.ends with
            | mk rn rlp rrp =>
              simp only [hre_s] at hre hports
              simp only [hre, hports.1, hports.2, haddr.1, haddr.2]
          · simp only [haddr, Bool.false_eq_true, ↓reduceIte]
            refine ⟨.No, rfl, ⟨(fun h => by cases h), fun heq => ?_⟩, (fun h => by cases h)⟩
            have hn := congrArg conn.Ends.network heq
            rw [hre] at hn; cases hn
            simp at haddr

private theorem find_for_loop_some_open {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (t : Rw)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (count : Usize)
    (at_ : Usize) (row : conn.Conn Bf Rn) (ends : conn.Ends)
    (hends : ends_of net sp dp = ok ends)
    (hrow_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row t at_ = ok (some row))
    (hopen : IsOpenDataState row.state) :
    ∀ (fuel : Nat) (listener cur : Usize), count.val - cur.val ≤ fuel →
      (listener ≠ count → listener ≠ at_) →
      Tcp.find_for_loop mem t net sp dp count listener cur = ok (some at_) →
      row.ends = ends
  | 0, listener, cur, hfuel, hne_l, hloop => by
    unfold Tcp.find_for_loop at hloop
    have hge : ¬ (cur < count) := fun hlt => by have : cur.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at hloop
    by_cases hl : listener < count
    · simp only [hl, ↓reduceIte] at hloop
      have heq := Option.some.inj (ok_inj hloop)
      exact absurd heq (hne_l (fun hc => by subst hc; exact Nat.lt_irrefl _ hl))
    · simp only [hl, ↓reduceIte] at hloop; cases ok_inj hloop
  | fuel + 1, listener, cur, hfuel, hne_l, hloop => by
    unfold Tcp.find_for_loop at hloop
    by_cases hlt : cur < count
    · simp only [hlt, ↓reduceIte] at hloop
      obtain ⟨o, ho, hloop⟩ := bind_ok_inv hloop
      cases o with
      | none =>
        obtain ⟨cur1, hcur1, hloop⟩ := bind_ok_inv hloop
        have hcur1v := TcpLayerArrive.add_ok cur 1#usize cur1 hcur1
        exact find_for_loop_some_open mem t net sp dp count at_ row ends hends hrow_at hopen
          fuel listener cur1 (by simp at hcur1v; omega) hne_l hloop
      | some r0 =>
        obtain ⟨m, hm, hloop⟩ := bind_ok_inv hloop
        cases m with
        | Connection =>
          have heq := Option.some.inj (ok_inj hloop)
          subst heq
          rw [hrow_at] at ho
          obtain rfl := Option.some.inj (ok_inj ho)
          obtain ⟨m', hm', hiff, -⟩ := matches_peer_open_iff row net sp dp ends hends hopen
          rw [hm'] at hm; obtain rfl := ok_inj hm
          exact hiff.mp rfl
        | Listener =>
          have hcur_ne : cur ≠ at_ := by
            intro heq; subst heq
            rw [hrow_at] at ho; obtain rfl := Option.some.inj (ok_inj ho)
            obtain ⟨m', hm', -, hneL⟩ := matches_peer_open_iff row net sp dp ends hends hopen
            rw [hm'] at hm; exact hneL (ok_inj hm)
          obtain ⟨listener1, hlist1, hloop⟩ := bind_ok_inv hloop
          obtain ⟨cur1, hcur1, hloop⟩ := bind_ok_inv hloop
          have hcur1v := TcpLayerArrive.add_ok cur 1#usize cur1 hcur1
          have hne_l1 : listener1 ≠ count → listener1 ≠ at_ := by
            by_cases hlc : listener = count
            · simp only [hlc, ↓reduceIte] at hlist1
              obtain rfl := ok_inj hlist1; exact fun _ => hcur_ne
            · simp only [hlc, ↓reduceIte] at hlist1
              obtain rfl := ok_inj hlist1; exact hne_l
          exact find_for_loop_some_open mem t net sp dp count at_ row ends hends hrow_at hopen
            fuel listener1 cur1 (by simp at hcur1v; omega) hne_l1 hloop
        | No =>
          obtain ⟨cur1, hcur1, hloop⟩ := bind_ok_inv hloop
          have hcur1v := TcpLayerArrive.add_ok cur 1#usize cur1 hcur1
          exact find_for_loop_some_open mem t net sp dp count at_ row ends hends hrow_at hopen
            fuel listener cur1 (by simp at hcur1v; omega) hne_l hloop
    · simp only [hlt, ↓reduceIte] at hloop
      by_cases hl : listener < count
      · simp only [hl, ↓reduceIte] at hloop
        have heq := Option.some.inj (ok_inj hloop)
        exact absurd heq (hne_l (fun hc => by subst hc; exact Nat.lt_irrefl _ hl))
      · simp only [hl, ↓reduceIte] at hloop; cases ok_inj hloop

theorem find_for_some_open_ends {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hfind : Tcp.find_for mem s net sp dp = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hopen : IsOpenDataState row.state) :
    ∃ ends, ends_of net sp dp = ok ends ∧ row.ends = ends := by
  obtain ⟨ends, hends, -, -⟩ := ends_of_spec net sp dp
  obtain ⟨n, hcnt, _, hrow_at⟩ := hslot
  unfold Tcp.find_for at hfind
  rw [hcnt, bind_ok] at hfind
  exact ⟨ends, hends, find_for_loop_some_open mem s.rows net sp dp n at_ row ends hends
    hrow_at hopen n.val n 0#usize (by simp) (fun h => absurd rfl h) hfind⟩

/-! ## `ActiveRowInc` -> `Lookup.Dispatch ... (.tcb inc.pair)` -/

private theorem current_getLast_of_recReads {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Msg)} {cs : List (Inc Msg)} {inc : Inc Msg}
    (hrec : RecReads cfgOf secret tolPpm cfg log cs)
    (hlast : cs.getLast? = some inc) :
    current cs log.length = some (inc, inc.log) := by
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs = init ++ [inc] := by
    cases h : cs.reverse with
    | nil =>
      have : cs = [] := List.reverse_eq_nil_iff.mp h
      rw [this] at hlast; simp at hlast
    | cons x xs =>
      have hcs : cs = xs.reverse ++ [x] := by
        rw [← List.reverse_reverse cs, h, List.reverse_cons]
      rw [hcs, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨xs.reverse, hcs⟩
  have hflat : (cs.map fun c => c.own).flatten.length = log.length := by
    have := congrArg List.length hrec.2.2.2.2.2.1
    simpa [List.length_map] using this.symm
  have hlen : (init.map fun c => c.own).flatten.length + inc.own.length = log.length := by
    rw [← hflat, hcs_eq, List.map_append, List.flatten_append, List.length_append]
    simp
  rw [hcs_eq, ← hlen]
  clear hcs_eq hlen hflat hrec hlast
  induction init with
  | nil => simp [current, Conn.log]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
      unfold current
      have hge : ¬ (a.own.length + inc.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte, current, Conn.log]
      have hsub : a.own.length + inc.own.length - a.own.length = inc.own.length := by omega
      rw [hsub, List.take_length]
    | cons b t' =>
      simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      unfold current
      have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + inc.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + inc.own.length - a.own.length =
          (b.own.length + (List.map (fun c => c.own) t').flatten.length) + inc.own.length := by omega
      rw [hsub]
      exact ih

theorem active_open_tcb_mem_held {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (hopen : IsOpenDataState row.state) :
    inc.pair ∈ (held cs (toHostLog l)).tcbs := by
  have hnm := hact.2.2.2.in_names
  have hrec := hR.1 (slotRecordId i row) hnm
  have hcur := current_getLast_of_recReads hrec hact.2.2.1
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    rw [hact.2.2.2.phase_eq]
    unfold rowPhase
    cases hst : row.state <;> simp [IsOpenDataState, hst] at hopen ⊢
  have hrecAt : (recordAt cs (toHostLog l) (slotRecordId i row)).tcbs = [inc.pair] := by
    unfold recordAt stateOf
    rw [hcur]
    have hne : ¬ (ended (proj (entries inc.log)) = true) := by
      change ended inc.proto ≠ true; rw [hact.2.2.2.not_ended]; decide
    have hph' : phase inc.agreed (proj (entries inc.log)) = .synchronized := hph_sync
    simp only [hne, ↓reduceIte, hph']
    rfl
  unfold held
  rw [List.mem_flatMap]
  exact ⟨slotRecordId i row, hnm, by rw [hrecAt]; exact List.mem_cons_self⟩

theorem targetsRow_dispatch_tcb {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (hopen : IsOpenDataState row.state)
    (arr : TcpProtoSpec.Arrival) :
    TcpProtoSpec.Lookup.Dispatch (held cs (toHostLog l)) inc.pair arr (.tcb inc.pair) :=
  ⟨rfl, active_open_tcb_mem_held hR hact hopen⟩

/-! ## Fast-path checksum equivalence (`chk = 0#u16` whenever `segment.decode = ok (.Ok decoded)`) -/

private theorem nat_be32_expand (a b c d : Nat) :
    ((a * 256 + b) * 256 + c) * 256 + d =
      a * 16777216 + b * 65536 + c * 256 + d := by omega

private theorem nat_be32_split (a b c d : Nat) :
    a * 16777216 + b * 65536 + c * 256 + d =
      65535 * (a * 256 + b) + (a * 256 + b + (c * 256 + d)) := by omega

private theorem be32_mod_words16 (bytes : Slice U8) (at' : Usize) (k : Nat) (hk : at'.val = k)
    (hlt : k + 4 ≤ bytes.length)
    (w : U32) (hw : be32 bytes at' = ok w) :
    w.val = bytes.val[k]!.val * 16777216 + bytes.val[k + 1]!.val * 65536 +
            bytes.val[k + 2]!.val * 256 + bytes.val[k + 3]!.val ∧
    w.val % 65535 =
      (bytes.val[k]!.val * 256 + bytes.val[k + 1]!.val +
        (bytes.val[k + 2]!.val * 256 + bytes.val[k + 3]!.val)) % 65535 := by
  have hbe : fictionet_proto_tcp.segment.be32 bytes at' = ok w := hw
  obtain ⟨w', hw', hwv⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' (by rw [hk]; exact hlt))
  rw [hbe] at hw'; obtain rfl := ok_inj hw'
  rw [hk, nat_be32_expand] at hwv
  refine ⟨hwv, ?_⟩
  rw [hwv, nat_be32_split, Nat.mul_add_mod_self_left]

private theorem pseudo_const_flip (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (ends : conn.Ends) (hends : ends_of net sp dp = ok ends) :
    fictionet_proto_tcp.segment.pseudo_const ends.network =
      fictionet_proto_tcp.segment.pseudo_const net := by
  cases net with
  | V4 s d =>
    unfold ends_of at hends; obtain rfl := ok_inj hends
    unfold fictionet_proto_tcp.segment.pseudo_const
    simp only [lift, bind_ok]
    have hs : (UScalar.cast UScalarTy.U64 s).val < 4294967296 := by
      rw [UScalar.cast_val_eq]; have := s.hBounds; simp at this ⊢; omega
    have hd : (UScalar.cast UScalarTy.U64 d).val < 4294967296 := by
      rw [UScalar.cast_val_eq]; have := d.hBounds; simp at this ⊢; omega
    obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 d)
      (y := UScalar.cast UScalarTy.U64 s) (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 s)
      (y := UScalar.cast UScalarTy.U64 d) (by scalar_tac))
    have hab : a = b := UScalar.eq_of_val_eq (by omega)
    rw [ha, hb, hab]
  | V6 s d =>
    unfold ends_of at hends; obtain rfl := ok_inj hends
    unfold fictionet_proto_tcp.segment.pseudo_const
    dsimp only
    obtain ⟨qs, hqs, -, hqsl⟩ := ok_of_spec (TcpSegmentRfc.quads_spec s)
    obtain ⟨qd, hqd, -, hqdl⟩ := ok_of_spec (TcpSegmentRfc.quads_spec d)
    simp only [hqs, hqd, bind_ok]
    obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := qd) (y := qs) (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := qs) (y := qd) (by scalar_tac))
    have hab : a = b := UScalar.eq_of_val_eq (by omega)
    rw [ha, hb, hab]

theorem holds_value_zero_of_decode (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (sum : fictionet_codec.checksum.Internet) (v : U16)
    (hh : CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val))
    (hv : fictionet_codec.checksum.Internet.value sum = ok v) :
    v = 0#u16 := by
  obtain ⟨r_dec, hr_dec, hmatch⟩ := TcpSegmentRfc.decode_rfc net bytes
  rw [hdec] at hr_dec; obtain rfl := ok_inj hr_dec
  have hck_true : 20 ≤ bytes.length ∧
      bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ∧
      TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true := by
    have hsp_ok : ∃ seg, TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok seg := by
      cases net <;>
        (dsimp only [TcpSegmentRfc.netOf, TcpSegmentRfc.tb] at hmatch ⊢;
         cases hsp : TcpProtoSpec.decode _ (bytes.val.map fun b : U8 => UInt8.ofNat b.val) with
         | error _ => rw [hsp] at hmatch; exact False.elim hmatch
         | ok seg => exact ⟨seg, rfl⟩)
    obtain ⟨seg, hsp⟩ := hsp_ok
    unfold TcpProtoSpec.decode at hsp
    have hlen : (TcpSegmentRfc.tb bytes.val).length = bytes.length := by simp [TcpSegmentRfc.tb, Slice.length]
    by_cases h1 : (TcpSegmentRfc.tb bytes.val).length < TcpProtoSpec.fixedHeaderLen
    · simp only [h1, ↓reduceIte] at hsp; cases hsp
    simp only [h1, ↓reduceIte] at hsp
    by_cases h2 : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) < (TcpSegmentRfc.tb bytes.val).length
    · simp only [h2, ↓reduceIte] at hsp; cases hsp
    simp only [h2, ↓reduceIte] at hsp
    by_cases h3 : (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val)).dataOffset < 5
    · simp only [h3, ↓reduceIte] at hsp; cases hsp
    simp only [h3, ↓reduceIte] at hsp
    by_cases h4 : (TcpSegmentRfc.tb bytes.val).length < 4 * (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val)).dataOffset
    · simp only [h4, ↓reduceIte] at hsp; cases hsp
    simp only [h4, ↓reduceIte] at hsp
    cases hck : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) with
    | false => simp only [hck, Bool.not_false, ↓reduceIte] at hsp; cases hsp
    | true => exact ⟨by simp [TcpProtoSpec.fixedHeaderLen, hlen] at h1; omega, by omega, rfl⟩
  obtain ⟨h20, hmax, hck⟩ := hck_true
  obtain ⟨b, hb, hbeq⟩ := ok_of_spec (TcpSegmentRfc.checksum_ok_spec net bytes h20 hmax)
  have hmx : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
    cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  unfold fictionet_proto_tcp.segment.checksum_ok at hb
  dsimp only at hb
  obtain ⟨p, hp, hp_mod, hp_ge, hp_wge, -⟩ := ok_of_spec
    (TcpSegmentRfc.pseudo_sum_spec net (Slice.len bytes) (by simp only [Slice.len_val]; omega))
  rw [hp, bind_ok] at hb
  simp only [Slice.len_val] at hp_mod hp_wge
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (CodecMeaning.internet_spec bytes)
  rw [hc, bind_ok] at hb
  simp only [lift, bind_ok] at hb
  obtain ⟨tot, htot, hb⟩ := bind_ok_inv hb
  obtain ⟨st, hst, hb⟩ := bind_ok_inv hb
  obtain ⟨v', hv', hb⟩ := bind_ok_inv hb
  have hbe : b = decide (v' = 0#u16) := (ok_inj hb).symm
  have hnot : (~~~c).val = 65535 - c.val := by
    show (~~~c.bv).toNat = _; rw [BitVec.toNat_not]; rfl
  have hfrom := core.convert.num.FromU64U16.from_val_eq (~~~c)
  have hos : Wire.onesSum bytes.val = Wire.foldCarries (Wire.words16 bytes.val).sum := rfl
  have hos1 := Wire.foldCarries_lt (Wire.words16 bytes.val).sum
  have hic : Wire.internetChecksum bytes.val = 65535 - Wire.onesSum bytes.val := rfl
  have htotv : tot.val = p.val + Wire.foldCarries (Wire.words16 bytes.val).sum := by
    rw [TcpLayerArrive.add_ok _ _ _ htot, hfrom, hnot, hcv, hic, hos]; omega
  have hfc_mod := TcpSegmentRfc.foldCarries_mod65535 (Wire.words16 bytes.val).sum
  have hmod : tot.val % 65535 =
      (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum % 65535 := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _), htotv,
      Nat.add_mod, hp_mod, hfc_mod, ← Nat.add_mod]
  have hsum_pos : 0 < (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _)]; omega
  have htot_ge : 6 ≤ tot.val := by omega
  obtain ⟨st', hst', hodd', hstv'⟩ := ok_of_spec (CodecMeaning.of_total_spec tot)
  rw [hst] at hst'; obtain rfl := ok_inj hst'
  obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (CodecMeaning.value_spec st)
  rw [hv'] at hv1; obtain rfl := ok_inj hv1
  obtain ⟨v2, hv2, hv2v⟩ := ok_of_spec (CodecMeaning.value_holds sum _ hh)
  rw [hv] at hv2; obtain rfl := ok_inj hv2
  have hfc_eq : Wire.foldCarries tot.val =
      Wire.foldCarries (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum :=
    CodecMeaning.foldCarries_congr hmod (by omega)
  have hvv' : v = v' := by
    apply UScalar.eq_of_val_eq
    rw [hv1v, CodecMeaning.pendingSum, hodd', hstv', hfc_eq, hv2v, Wire.internetChecksum, Wire.onesSum]
  rw [hvv']
  have hb_true : b = true := by rw [hbeq]; exact hck
  rw [hbe] at hb_true
  exact of_decide_eq_true hb_true

private theorem sum10_reassoc (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) :
    a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + a9)))))))) =
      (a0 + a1) + (a2 + a3) + (a4 + a5) + (a6 + a7) + (a8 + a9) := by omega

private theorem sum6_reassoc (a0 a1 a2 a3 a4 a5 : Nat) :
    a0 + (a1 + (a2 + (a3 + (a4 + a5)))) =
      (a0 + a1) + (a2 + a3) + (a4 + a5) := by omega

private theorem words16_take20_mod (l : List U8) (h : 20 ≤ l.length) :
    (Wire.words16 (l.take 20)).sum % 65535 =
      ((l[0]!.val * 256 + l[1]!.val + (l[2]!.val * 256 + l[3]!.val)) +
       (l[4]!.val * 256 + l[5]!.val + (l[6]!.val * 256 + l[7]!.val)) +
       (l[8]!.val * 256 + l[9]!.val + (l[10]!.val * 256 + l[11]!.val)) +
       (l[12]!.val * 256 + l[13]!.val + (l[14]!.val * 256 + l[15]!.val)) +
       (l[16]!.val * 256 + l[17]!.val + (l[18]!.val * 256 + l[19]!.val))) % 65535 := by
  have htl : l.take 20 = [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!,
      l[10]!, l[11]!, l[12]!, l[13]!, l[14]!, l[15]!, l[16]!, l[17]!, l[18]!, l[19]!] := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hk20 : k < 20 := by simpa using hk2
      rw [List.getElem_take]
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals try omega
      all_goals exact (getElem!_pos l _ (by omega)).symm
  rw [htl]
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [sum10_reassoc]

private theorem words16_drop20_take12_mod (l : List U8) (h : 32 ≤ l.length) :
    (Wire.words16 ((l.drop 20).take 12)).sum % 65535 =
      ((l[20]!.val * 256 + l[21]!.val + (l[22]!.val * 256 + l[23]!.val)) +
       (l[24]!.val * 256 + l[25]!.val + (l[26]!.val * 256 + l[27]!.val)) +
       (l[28]!.val * 256 + l[29]!.val + (l[30]!.val * 256 + l[31]!.val))) % 65535 := by
  have htl : (l.drop 20).take 12 = [l[20]!, l[21]!, l[22]!, l[23]!, l[24]!, l[25]!, l[26]!, l[27]!,
      l[28]!, l[29]!, l[30]!, l[31]!] := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hk12 : k < 12 := by simpa using hk2
      rw [List.getElem_take, List.getElem_drop]
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals try omega
      all_goals exact (getElem!_pos l _ (by omega)).symm
  rw [htl]
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [sum6_reassoc]

theorem fast_hdr_total_holds (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (row_tx_base_sum : U64) (pc : U64) (sp dp : U16)
    (w0 seq_w ack_w w3 w4 : U32) (header_len : Usize) (opt_sum hdr_tot : U64)
    (h20 : 20 ≤ bytes.length) (h65 : bytes.length ≤ 65535)
    (hpc : fictionet_proto_tcp.segment.pseudo_const net = ok pc)
    (htxsum : row_tx_base_sum.val = pc.val + dp.val + sp.val)
    (_hw0 : be32 bytes 0#usize = ok w0)
    (hsp : sp.val = bytes.val[0]!.val * 256 + bytes.val[1]!.val)
    (hdp : dp.val = bytes.val[2]!.val * 256 + bytes.val[3]!.val)
    (hseqw : be32 bytes 4#usize = ok seq_w)
    (hackw : be32 bytes 8#usize = ok ack_w)
    (hw3 : be32 bytes 12#usize = ok w3)
    (hw4 : be32 bytes 16#usize = ok w4)
    (hhl_cases : (header_len.val = 20 ∧ opt_sum = 0#u64) ∨
      (header_len.val = 32 ∧ 32 ≤ bytes.length ∧
       ∃ o0 o1 o2 : U32, be32 bytes 20#usize = ok o0 ∧ be32 bytes 24#usize = ok o1 ∧
         be32 bytes 28#usize = ok o2 ∧ opt_sum.val = o0.val + o1.val + o2.val))
    (hhdr_tot : hdr_tot.val = row_tx_base_sum.val + bytes.length + seq_w.val + ack_w.val +
      w3.val + w4.val + opt_sum.val)
    (sum : fictionet_codec.checksum.Internet)
    (hsum : fictionet_codec.checksum.Internet.of_total hdr_tot = ok sum) :
    CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val) := by
  obtain ⟨-, hsqm⟩ := be32_mod_words16 bytes 4#usize 4 rfl (by omega) seq_w hseqw
  obtain ⟨-, hakm⟩ := be32_mod_words16 bytes 8#usize 8 rfl (by omega) ack_w hackw
  obtain ⟨-, hw3m⟩ := be32_mod_words16 bytes 12#usize 12 rfl (by omega) w3 hw3
  obtain ⟨-, hw4m⟩ := be32_mod_words16 bytes 16#usize 16 rfl (by omega) w4 hw4
  obtain ⟨ps, hps, hps_mod, hps_ge, hps_wge, -⟩ := ok_of_spec
    (TcpSegmentRfc.pseudo_sum_spec net (Slice.len bytes) (by simp only [Slice.len_val]; omega))
  have hps_val : ps.val = pc.val + bytes.length := by
    unfold fictionet_proto_tcp.segment.pseudo_sum at hps
    rw [hpc, bind_ok] at hps; simp only [lift, bind_ok] at hps
    rw [TcpLayerArrive.add_ok _ _ _ hps, TcpLayerArrive.cast_usize_u64, Slice.len_val]
  rw [Slice.len_val] at hps_mod hps_wge
  rw [hps_val] at hps_mod hps_ge
  have h20_mod : (dp.val + sp.val + seq_w.val + ack_w.val + w3.val + w4.val) % 65535 =
      (Wire.words16 (bytes.val.take 20)).sum % 65535 := by
    rw [words16_take20_mod bytes.val h20]
    have hw0_eq : dp.val + sp.val = bytes.val[0]!.val * 256 + bytes.val[1]!.val +
        (bytes.val[2]!.val * 256 + bytes.val[3]!.val) := by omega
    rw [hw0_eq]
    exact TcpLayerSegmentOut.add_mod2
      (TcpLayerSegmentOut.add_mod2
        (TcpLayerSegmentOut.add_mod2
          (TcpLayerSegmentOut.add_mod2 rfl hsqm) hakm) hw3m) hw4m
  have hopt_mod : opt_sum.val % 65535 =
      (Wire.words16 ((bytes.val.drop 20).take (header_len.val - 20))).sum % 65535 := by
    rcases hhl_cases with ⟨h20e, h0⟩ | ⟨h32e, h32l, o0, o1, o2, ho0, ho1, ho2, hosv⟩
    · rw [h20e, h0]; simp [Wire.words16]
    · rw [h32e, show 32 - 20 = 12 by decide, words16_drop20_take12_mod bytes.val h32l, hosv]
      obtain ⟨-, hm0⟩ := be32_mod_words16 bytes 20#usize 20 rfl (by omega) o0 ho0
      obtain ⟨-, hm1⟩ := be32_mod_words16 bytes 24#usize 24 rfl (by omega) o1 ho1
      obtain ⟨-, hm2⟩ := be32_mod_words16 bytes 28#usize 28 rfl (by omega) o2 ho2
      exact TcpLayerSegmentOut.add_mod3 hm0 hm1 hm2
  have htake_split : bytes.val.take header_len.val =
      bytes.val.take 20 ++ (bytes.val.drop 20).take (header_len.val - 20) := by
    rcases hhl_cases with ⟨h20e, _⟩ | ⟨h32e, _, _⟩
    · rw [h20e]; simp
    · rw [h32e]
      conv_lhs => rw [← List.take_append_drop 20 (bytes.val.take 32)]
      rw [List.take_take, List.drop_take]; simp
  have hhl_le : header_len.val ≤ bytes.length := by
    rcases hhl_cases with ⟨h20e, _⟩ | ⟨h32e, h32l, _⟩ <;> omega
  have htake_len : (bytes.val.take header_len.val).length = header_len.val := by
    simp [List.length_take]; omega
  have htot_rearr : hdr_tot.val =
      (pc.val + bytes.length) + (dp.val + sp.val + seq_w.val + ack_w.val + w3.val + w4.val) + opt_sum.val := by
    omega
  have hmod_all : hdr_tot.val % 65535 =
      (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val)).sum % 65535 := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _), htake_split,
      Wire.words16_sum_append _ _ (by simp [List.length_take]; have : 20 ≤ bytes.val.length := h20; omega),
      ← Nat.add_assoc, htot_rearr]
    exact TcpLayerSegmentOut.add_mod3 hps_mod h20_mod hopt_mod
  have hpos_all : 0 < (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val)).sum := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _)]; omega
  have htot_pos : 0 < hdr_tot.val := by omega
  obtain ⟨t, ht, hth⟩ := ok_of_spec (CodecMeaning.holds_of_total hdr_tot
    (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val)
    (by rw [List.length_append, htake_len]
        have := TcpSegmentRfc.pseudoBytes_even net bytes.length
        rcases hhl_cases with ⟨h20e, _⟩ | ⟨h32e, _, _⟩ <;> omega)
    (CodecMeaning.foldCarries_congr hmod_all (by omega)))
  rw [hsum] at ht; rw [ok_inj ht]; exact hth

/-! ## Clock-step preservation (`TcpTopRel` across `sClk` + `[.clockTick t]`) -/

theorem tcpTopRel_clock_step_core {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hs : List LayerEv)
    (htb : tookBelow tcpReading h hs = [])
    (hta : tookAbove tcpReading h hs = [])
    (hup : ups hs = []) (hdown : downs hs = [])
    (hrel : TcpTopRel mem laws config key s l h) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let sClk := if now > s.clock then { s with clock := now } else s
    TcpTopRel mem laws config key sClk (l ++ [.clockTick t]) (h ++ hs) ∧
    r.At t [.clockTick t] ∧
    OnTime r l [.clockTick t] t t := by
  intro r t sClk
  rcases hrel with ⟨hkept, hclk, hq, cs, hR, hRows, hNB, hDue⟩
  have hsClk_val : sClk.clock.val = t := by
    have hcl : t = max now.val s.clock.val := by
      dsimp only [t, r, Rfc.clock]; rw [hclk.clock_eq]
    rw [hcl]; dsimp only [sClk]
    by_cases hgt : now > s.clock
    · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
    · have : ¬ s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
  have hsClk_rows : sClk.rows = s.rows := by dsimp only [sClk]; split <;> rfl
  have hsClk_key : sClk.key = s.key := by dsimp only [sClk]; split <;> rfl
  have hsClk_owed : sClk.owed = s.owed := by dsimp only [sClk]; split <;> rfl
  have hsClk_olen : sClk.owed_len = s.owed_len := by dsimp only [sClk]; split <;> rfl
  have hsClk_ost : sClk.owed_start = s.owed_start := by dsimp only [sClk]; split <;> rfl
  have hsClk_turn : sClk.turn = s.turn := by dsimp only [sClk]; split <;> rfl
  have hsClk_dm : sClk.deferred_mask = s.deferred_mask := by dsimp only [sClk]; split <;> rfl
  have hsClk_da : sClk.deferred_at = s.deferred_at := by dsimp only [sClk]; split <;> rfl
  have hsClk_rep : sClk.reports_owed = s.reports_owed := by dsimp only [sClk]; split <;> rfl
  have hslot_iff : ∀ i row, SlotSome mem sClk i row ↔ SlotSome mem s i row := by
    intro i row; unfold SlotSome; rw [hsClk_rows]
  have hto : toHostLog (l ++ [.clockTick t]) = toHostLog l := by
    rw [toHostLog_append]; simp [toHostLog]
  have hnd' : NonDecreasing (l ++ [.clockTick t]) :=
    nonDecreasing_snoc hclk.non_decreasing
      (fun e he te ht => time_le_clock_of_mem now he ht)
      (fun te ht => by simp only [CallsEv.time, Option.some.injEq] at ht; exact ht.symm)
  have hlat' : r.latest (l ++ [.clockTick t]) = t :=
    latest_snoc_at (latest_le_clock l now) rfl
  obtain ⟨ost, host, hlen_o, hrep_o, hnod_o, hab_l, hab_r⟩ := hq.owed_match
  obtain ⟨prs, hprs, hnod_p, hpend_p, hmem_p⟩ := hq.pending_reports_match
  have host' : owedState (l ++ [.clockTick t]) = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  have hprs' : pendingReports (l ++ [.clockTick t]) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hallowed' : r.Allowed (l ++ [.clockTick t]) :=
    ⟨by rw [hto]; exact hkept.allowed.1, ⟨ost, host'⟩, ⟨prs, hprs'⟩, hnd'⟩
  have hkept' : Kept r tcpReading (l ++ [.clockTick t]) (h ++ hs) := by
    refine kept_step hkept hallowed' ?_ ?_ ?_ ?_
    · rw [htb]; simp [r, tcpHostForm, HostCalls.form, CallsEv.below]
    · rw [hta]; simp [r, tcpHostForm, HostCalls.form, CallsEv.above]
    · rw [hup]; simp [r, tcpHostForm, HostCalls.form, CallsEv.up]
    · rw [hdown]; simp [r, tcpHostForm, HostCalls.form, CallsEv.down]
  have ht_ge : s.clock.val ≤ t := by
    have := latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now
    rw [← hclk.clock_eq] at this; exact this
  have hclk' : ClockInv mem laws config.receive_bytes key sClk (l ++ [.clockTick t]) :=
    { key_eq := hsClk_key.trans hclk.key_eq
      non_decreasing := hnd'
      clock_eq := hsClk_val.trans hlat'.symm
      host_time_le := fun e he ta hta => by
        rw [hto] at he; rw [hsClk_val]; exact Nat.le_trans (hclk.host_time_le e he ta hta) ht_ge
      owed_cap_pos := by rw [hsClk_owed]; exact hclk.owed_cap_pos
      owed_cap_ok := by rw [hsClk_owed]; exact hclk.owed_cap_ok
      owed_len_le := by rw [hsClk_owed, hsClk_olen]; exact hclk.owed_len_le
      owed_start_lt := by rw [hsClk_owed, hsClk_ost]; exact hclk.owed_start_lt
      turn_bound := fun n hc hp => by rw [hsClk_turn]; exact hclk.turn_bound n (hsClk_rows ▸ hc) hp
      deferred_clock := fun hne => by
        rw [hsClk_val, hsClk_da]; exact Nat.le_trans (hclk.deferred_clock (hsClk_dm ▸ hne)) ht_ge
      row_now_le := fun i row hs => by
        rw [hsClk_val]; exact Nat.le_trans (hclk.row_now_le i row ((hslot_iff i row).mp hs)) ht_ge }
  have hq' : HostQueueInv mem laws sClk (l ++ [.clockTick t]) :=
    { owed_match := ⟨ost, host', by rw [hsClk_olen]; exact hlen_o,
        by rw [hsClk_owed, hsClk_olen, hsClk_ost]; exact hrep_o, hnod_o,
        fun nm en hmem => by
          obtain ⟨i, row, ends, sq, tos, hop, hs, h1, h2, h3⟩ := hab_l nm en hmem
          exact ⟨i, row, ends, sq, tos, hop, (hslot_iff i row).mpr hs, h1, h2, h3⟩,
        fun i row ends sq tos hop hs hr => hab_r i row ends sq tos hop ((hslot_iff i row).mp hs) hr⟩
      deferred_rows_sync := fun ⟨i, row, hs, h1, h2⟩ => by
        rw [hsClk_dm]; exact hq.deferred_rows_sync ⟨i, row, (hslot_iff i row).mp hs, h1, h2⟩
      deferred_row_logged := fun i row hs h1 h2 => by
        rw [hsClk_da]
        exact List.mem_append_left _ (hq.deferred_row_logged i row ((hslot_iff i row).mp hs) h1 h2)
      deferred_owed_imp := by rw [hsClk_dm, hsClk_olen]; exact hq.deferred_owed_imp
      deferred_mask_bits := by rw [hsClk_dm]; exact hq.deferred_mask_bits
      deferred_at_far := fun h0 => by rw [hsClk_da]; exact hq.deferred_at_far (hsClk_dm ▸ h0)
      reports_owed_sound := fun hf i row hs =>
        hq.reports_owed_sound (hsClk_rep ▸ hf) i row ((hslot_iff i row).mp hs)
      pending_reports_match := ⟨prs, hprs', hnod_p,
        fun i row hs => hpend_p i row ((hslot_iff i row).mp hs),
        fun nm rep => by
          rw [hmem_p nm rep]
          exact ⟨fun ⟨i, row, hs, h1, h2⟩ => ⟨i, row, (hslot_iff i row).mpr hs, h1, h2⟩,
                 fun ⟨i, row, hs, h1, h2⟩ => ⟨i, row, (hslot_iff i row).mp hs, h1, h2⟩⟩⟩ }
  have hmatch_iff : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.clockTick t]) nm row inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := by
    intro nm row inc
    constructor <;> intro hm
    · exact { hm with
        in_names := by have h := hm.in_names; rwa [hto] at h
        listen_sync := fun hst => by
          have := hm.listen_sync hst; rwa [hto] at this }
    · exact { hm with
        in_names := by rw [hto]; exact hm.in_names
        listen_sync := fun hst => by
          have := hm.listen_sync hst; rwa [hto] }
  have hact_iff : ∀ i row inc,
      ActiveRowInc mem laws sClk cs (l ++ [.clockTick t]) i row inc ↔
      ActiveRowInc mem laws s cs l i row inc := by
    intro i row inc
    unfold ActiveRowInc
    rw [hslot_iff, hmatch_iff]
  have howns_iff : ∀ nm inc,
      ActiveRowOwns mem laws sClk (l ++ [.clockTick t]) nm inc ↔
      ActiveRowOwns mem laws s l nm inc := by
    intro nm inc
    unfold ActiveRowOwns
    constructor
    · rintro ⟨i, row, hs, h1, h2, h3⟩
      exact ⟨i, row, (hslot_iff i row).mp hs, h1, h2, (hmatch_iff _ _ _).mp h3⟩
    · rintro ⟨i, row, hs, h1, h2, h3⟩
      exact ⟨i, row, (hslot_iff i row).mpr hs, h1, h2, (hmatch_iff _ _ _).mpr h3⟩
  have hRows' : RowsInv mem laws config key sClk cs (l ++ [.clockTick t]) :=
    { count_ok := by rw [hsClk_rows]; exact hRows.count_ok
      gen_mono := fun i row g hs hnm => by
        rw [hto] at hnm; exact hRows.gen_mono i row g ((hslot_iff i row).mp hs) hnm
      cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).mp hs)
      live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).mp hs)
      live_no_close_report := fun i row hs => hRows.live_no_close_report i row ((hslot_iff i row).mp hs)
      rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).mp hs)
      pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).mp hs)
      send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).mp hs)
      reopen_no_syn_data := by rw [hto]; exact hRows.reopen_no_syn_data
      all_syns_ws := by rw [hto]; exact hRows.all_syns_ws
      slot_wf := fun i row hs => by
        have hw := hRows.slot_wf i row ((hslot_iff i row).mp hs)
        refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
          hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
          hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
        · intro hli
          obtain ⟨hw1, inc, hgl, hm, hg⟩ := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hli
          exact ⟨hw1, inc, hgl, (hmatch_iff _ _ _).mpr hm, hg⟩
        · intro hft
          rcases hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
             h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, inc, hgl, hm, hg⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
            h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, inc, hgl, (hmatch_iff _ _ _).mpr hm, hg⟩
      closed_inc_ended := fun nm hnm inc hinc hna => by
        rw [hto] at hnm
        have hna0 : ¬ ActiveRowOwns mem laws s l nm inc := fun h => hna ((howns_iff nm inc).mpr h)
        obtain ⟨h1, h2, h3⟩ := hRows.closed_inc_ended nm hnm inc hinc hna0
        refine ⟨h1, h2, fun hrec' => ?_⟩
        -- Recoverability at `t` implies recoverability at `latest l`:
        have hrec_l : r.Recoverable l (r.latest l) := by
          obtain ⟨ext, hown, hfrom, hfin⟩ := hrec'
          refine ⟨.clockTick t :: ext, ?_, ?_, ?_⟩
          · intro e he; rcases List.mem_cons.mp he with rfl | h0
            · exact ⟨rfl, rfl⟩
            · exact hown e h0
          · intro e he te hte
            rcases List.mem_cons.mp he with rfl | h0
            · simp only [r, tcpHostForm, HostCalls.form, CallsEv.time, Option.some.injEq] at hte
              subst hte; exact latest_le_clock l now
            · rw [hlat'] at hfrom
              exact Nat.le_trans (latest_le_clock l now) (hfrom e h0 te hte)
          · simpa [List.append_assoc] using hfin
        obtain ⟨ha, hf⟩ := h3 hrec_l
        exact ⟨ackDeadlinesOkCalls_append_right ha, finishedAckOkCalls_append_right hf⟩
      unique_tcb := fun i j r1 r2 hne h1 h2 =>
        hRows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
      unique_listen := fun i j r1 r2 hne h1 h2 =>
        hRows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
      reopen_saved_sync := fun i row inc hact =>
        hRows.reopen_saved_sync i row inc ((hact_iff i row inc).mp hact) }
  have hNB' : NotBeforeInv mem laws sClk cs (l ++ [.clockTick t]) :=
    { rto_floor := fun i row inc hact => hNB.rto_floor i row inc ((hact_iff _ _ _).mp hact)
      persist_floor := fun i row inc hact => hNB.persist_floor i row inc ((hact_iff _ _ _).mp hact)
      time_wait_exact := fun i row inc hact => hNB.time_wait_exact i row inc ((hact_iff _ _ _).mp hact)
      time_wait_only := fun i row hs => hNB.time_wait_only i row ((hslot_iff i row).mp hs)
      user_timeout_valid := fun i row hs => hNB.user_timeout_valid i row ((hslot_iff i row).mp hs)
      idle_positive_and_eligible := fun i row hs => hNB.idle_positive_and_eligible i row ((hslot_iff i row).mp hs)
      idle_deadlines_exact := fun i row hs => hNB.idle_deadlines_exact i row ((hslot_iff i row).mp hs)
      rtt_min_floor := fun i row hs => hNB.rtt_min_floor i row ((hslot_iff i row).mp hs)
      timers_wake_eq := fun i row hs => hNB.timers_wake_eq i row ((hslot_iff i row).mp hs) }
  have hDue' : DueInv mem laws sClk cs (l ++ [.clockTick t]) :=
    { owed_conn_replies := fun i row inc hact => hDue.owed_conn_replies i row inc ((hact_iff _ _ _).mp hact)
      active_open_syn_due := fun i row inc hact => hDue.active_open_syn_due i row inc ((hact_iff _ _ _).mp hact)
      ack_deadline_armed := fun i row inc idx rx hact hi hna hun => by
        obtain ⟨h1, h2, h3, h4⟩ := hDue.ack_deadline_armed i row inc idx rx ((hact_iff _ _ _).mp hact) hi hna hun
        refine ⟨h1, h2, h3, ?_⟩
        rcases h4 with ha | ⟨hb1, hb2, hdef⟩ | hc
        · exact Or.inl ha
        · exact Or.inr (Or.inl ⟨hb1, hb2, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hsClk_val]; omega)⟩)
        · exact Or.inr (Or.inr hc)
      unacked_rto_armed := fun i row inc t0 hact heo => by
        obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed i row inc t0 ((hact_iff _ _ _).mp hact) heo
        refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (by rw [hsClk_val]; omega))
      zwp_armed := fun i row inc b hact hpw hpos => by
        obtain ⟨h1, h2⟩ := hDue.zwp_armed i row inc b ((hact_iff _ _ _).mp hact) hpw hpos
        refine ⟨fun heq => ?_, fun hlt => ?_⟩
        · rcases h1 heq with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by rw [hsClk_val]; omega))
        · rcases h2 hlt with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by rw [hsClk_val]; omega))
      fin_queued_progress := fun i row inc hact => hDue.fin_queued_progress i row inc ((hact_iff _ _ _).mp hact)
      pending_reset_tracked := fun i row hs => hDue.pending_reset_tracked i row ((hslot_iff i row).mp hs)
      pending_report_pullable := fun i row inc hact hnp => by
        rw [hsClk_rep]; exact hDue.pending_report_pullable i row inc ((hact_iff _ _ _).mp hact) hnp }
  refine ⟨⟨hkept', hclk', hq', cs, by rw [hto]; exact hR, hRows', hNB', hDue'⟩, ?_, ?_⟩
  · intro e he te hte
    simp only [List.mem_singleton] at he; subst he
    simp only [r, tcpHostForm, HostCalls.form, CallsEv.time, Option.some.injEq] at hte
    exact hte.symm
  · exact onTime_of_rel_same_host hclk hclk' hq' hR hRows hRows' hto ht_ge (by rw [hsClk_val])

theorem tcpTopRel_clock_step_offered {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let sClk := if now > s.clock then { s with clock := now } else s
    TcpTopRel mem laws config key sClk (l ++ [.clockTick t]) (h ++ [.offered b]) ∧
    r.At t [.clockTick t] ∧
    OnTime r l [.clockTick t] t t :=
  tcpTopRel_clock_step_core now [.offered b] (by simp [tookBelow]) (by simp [tookAbove])
    (by simp [ups, Calls.Ev.asUp]) (by simp [downs, Calls.Ev.asDown]) hrel

/-! ## `controlOnly` for `Arrived.Untaken` on an open data row -/

theorem controlOnly_of_row_would_owe_reset {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg} (now1 : U64)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l at_ row inc)
    (hopen : IsOpenDataState row.state)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hwould : Tcp.row_would_owe_reset mem s at_ seg now1 = ok true) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  have hslot := hact.1
  obtain ⟨ends, hends, hrow_ends⟩ := find_for_some_open_ends mem s net _ _ at_ row hfind hslot hopen
  obtain ⟨src0, dst0, net0, haddr0, hnet0, hsrc_eq, hdst_eq, hkind⟩ := dg_addresses_spec dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (ok_inj hnet0)
  obtain ⟨bs0, hbs0, hbs0_val⟩ := dg_datagram_spec dg
  rw [hbytes] at hbs0; obtain rfl := ok_inj hbs0
  obtain ⟨h20, h65, hdo5, h4do, -⟩ := decode_ok_bounds net bytes decoded hdec
  obtain ⟨seg0, hseg0, -, -, hfl0, -, -, -, -, -⟩ := arrive_seg_of_spec decoded bytes h4do h65
  rw [hseg] at hseg0; obtain rfl := ok_inj hseg0
  obtain ⟨r_dec, hr_dec, hmatch⟩ := TcpSegmentRfc.decode_rfc net bytes
  rw [hdec] at hr_dec; obtain rfl := ok_inj hr_dec
  have hparse_hdr :
      let hdr := parseHeader (tcpOcts bytes.val)
      hdr.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
      hdr.dstPort = UInt16.ofNat decoded.fields.destination_port.val ∧
      hdr.flags = Flags.ofNat decoded.fields.flags.val := by
    let n : TcpProtoSpec.Network := TcpSegmentRfc.netOf net
    have hmatch' :
        match (core.result.Result.Ok decoded : core.result.Result fictionet_proto_tcp.segment.Decoded fictionet_proto_tcp.segment.DecodeError),
          TcpProtoSpec.decode n (tcpOcts bytes.val) with
        | .Ok d, .ok seg =>
          seg.header =
            ({ srcPort := UInt16.ofNat d.fields.source_port.val
               dstPort := UInt16.ofNat d.fields.destination_port.val
               seq := UInt32.ofNat d.fields.sequence.val
               ack := UInt32.ofNat d.fields.acknowledgment.val
               dataOffset := d.fields.data_offset.val
               reserved := d.fields.reserved.val
               flags := Flags.ofNat d.fields.flags.val
               window := UInt16.ofNat d.fields.window.val
               checksum := UInt16.ofNat d.fields.checksum.val
               urgent := UInt16.ofNat d.fields.urgent.val } : TcpProtoSpec.Header)
        | _, _ => False := by
      cases hsp : TcpProtoSpec.decode n (tcpOcts bytes.val) with
      | error _ =>
        change (match (core.result.Result.Ok decoded : core.result.Result fictionet_proto_tcp.segment.Decoded fictionet_proto_tcp.segment.DecodeError),
            TcpProtoSpec.decode n (tcpOcts bytes.val) with
          | .Ok _, .ok _ => _ | .Err _, .error _ => _ | _, _ => False) at hmatch
        rw [hsp] at hmatch; exact False.elim hmatch
      | ok pseg =>
        change (match (core.result.Result.Ok decoded : core.result.Result fictionet_proto_tcp.segment.Decoded fictionet_proto_tcp.segment.DecodeError),
            TcpProtoSpec.decode n (tcpOcts bytes.val) with
          | .Ok _, .ok _ => _ | .Err _, .error _ => _ | _, _ => False) at hmatch
        rw [hsp] at hmatch; exact hmatch.1
    cases hsp : TcpProtoSpec.decode n (tcpOcts bytes.val) with
    | error _ => rw [hsp] at hmatch'; exact False.elim hmatch'
    | ok pseg =>
      rw [hsp] at hmatch'
      have hpe : parseHeader (tcpOcts bytes.val) = pseg.header := by
        unfold TcpProtoSpec.decode at hsp
        by_cases c1 : (tcpOcts bytes.val).length < TcpProtoSpec.fixedHeaderLen
        · simp only [c1, ↓reduceIte] at hsp; cases hsp
        simp only [c1, ↓reduceIte] at hsp
        by_cases c2 : TcpProtoSpec.maxSegmentLen n < (tcpOcts bytes.val).length
        · simp only [c2, ↓reduceIte] at hsp; cases hsp
        simp only [c2, ↓reduceIte] at hsp
        by_cases c3 : (parseHeader (tcpOcts bytes.val)).dataOffset < 5
        · simp only [c3, ↓reduceIte] at hsp; cases hsp
        simp only [c3, ↓reduceIte] at hsp
        by_cases c4 : (tcpOcts bytes.val).length < 4 * (parseHeader (tcpOcts bytes.val)).dataOffset
        · simp only [c4, ↓reduceIte] at hsp; cases hsp
        simp only [c4, ↓reduceIte] at hsp
        by_cases c5 : (!TcpProtoSpec.checksumOk n (tcpOcts bytes.val)) = true
        · simp only [c5, ↓reduceIte] at hsp; cases hsp
        simp only [c5, Bool.false_eq_true, ↓reduceIte] at hsp
        cases ho : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea (tcpOcts bytes.val)) <;> rw [ho] at hsp
        · cases hsp
        · cases hsp; rfl
      rw [hpe, hmatch']; exact ⟨rfl, rfl, rfl⟩
  -- Unpack `row_would_owe_reset` on open data row `row`:
  unfold Tcp.row_would_owe_reset at hwould
  have ⟨_, _, _, hrow_at⟩ := hslot
  rw [hrow_at, bind_ok] at hwould
  dsimp only at hwould
  rw [TcpLayerTopDataArriveText.arrive_has_spec, bind_ok] at hwould
  by_cases hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · simp only [hrst, ↓reduceIte] at hwould; cases ok_inj hwould
  have htw_due_f : conn.Conn.time_wait_due
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 = ok false := by
    unfold conn.Conn.time_wait_due
    cases hst : row.state <;> simp [IsOpenDataState, hst] at hopen ⊢
  simp only [hrst, Bool.false_eq_true, ↓reduceIte, htw_due_f, TcpLayerTopDataTick.seq_reached_spec,
    bind_ok, Bool.false_or] at hwould
  have hrst_false : (parseHeader (tcpOcts bytes.val)).flags.rst = false := by
    rw [hparse_hdr.2.2, ← hfl0]
    have hspec := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerTopDataArriveText.arrive_has_spec] at hspec
    have hfalse : ((seg.flags &&& arrive.RST) != 0#u8) = false := by
      cases h : ((seg.flags &&& arrive.RST) != 0#u8) <;> simp [h] at hrst ⊢
    rw [hfalse] at hspec
    exact (ok_inj hspec).symm
  -- Pair match between `inc.pair` and `(src, dst, hdr.srcPort, hdr.dstPort)`:
  have hpair_eq : inc.pair.localSocket.address = tcpToAddr dst ∧
      inc.pair.remoteSocket.address = tcpToAddr src ∧
      inc.pair.localSocket.port = (parseHeader (tcpOcts bytes.val)).dstPort ∧
      inc.pair.remoteSocket.port = (parseHeader (tcpOcts bytes.val)).srcPort := by
    have hp := hact.2.2.2.pair_eq (open_has_four_tuple hopen)
    rw [← hp, hrow_ends]
    rcases hkind with ⟨_, a, b, rfl, rfl, rfl⟩ | ⟨_, a, b, rfl, rfl, rfl⟩
    · simp only [ends_of] at hends; obtain rfl := ok_inj hends
      simp [endsToPair, tcpToAddr, hparse_hdr.1, hparse_hdr.2.1]
    · simp only [ends_of] at hends; obtain rfl := ok_inj hends
      simp [endsToPair, tcpToAddr, hparse_hdr.1, hparse_hdr.2.1]
  have hcur := current_getLast_of_recReads (hR.1 (slotRecordId at_ row) hact.2.2.2.in_names) hact.2.2.1
  have hbs_eq : (if dg.start.val ≤ dg.«end».val ∧ dg.«end».val ≤ dg.packet.val.length
      then tcpOcts (dg.packet.val.slice dg.start.val dg.«end».val) else []) = tcpOcts bytes.val := by
    rw [hbs0_val]; split <;> rfl
  -- Now prove `controlOnly`!
  simp only [tcpHostForm, HostCalls.form, tcpReading]
  rw [← hsrc_eq, ← hdst_eq, hbs_eq]
  refine ⟨cs, hR, Or.inr (Or.inr ⟨hrst_false, slotRecordId at_ row, hact.2.2.2.in_names, inc, inc.log,
    hcur, hact.2.2.2.not_ended, hpair_eq.1, hpair_eq.2.1, hpair_eq.2.2.1, hpair_eq.2.2.2, ?_⟩)⟩
  -- Since `row.state` is open data, the `match row.state` arm returns `false`, so `may_close_on_tick = true`!
  have hmay : (((row.timers.retransmit <= now1) && (row.timers.retransmit < seq.FAR)) &&
      decide (row.send.max > row.send.una) ||
      ((row.user_timeout_at <= now1) && (row.user_timeout_at < seq.FAR))) = true := by
    by_cases hm : (((row.timers.retransmit <= now1) && (row.timers.retransmit < seq.FAR)) &&
        decide (row.send.max > row.send.una) ||
        ((row.user_timeout_at <= now1) && (row.user_timeout_at < seq.FAR))) = true
    · exact hm
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hwould
      cases hst : row.state <;> simp [IsOpenDataState, hst] at hopen hwould
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmay
  -- Helper: `row.send.una.val < row.send.max.val → (earliestOutstanding inc.agreed inc.proto).isSome = true`
  have heo_of_lt : row.send.una.val < row.send.max.val →
      (earliestOutstanding inc.agreed inc.proto).isSome = true := by
    intro hlt
    have hft := open_has_four_tuple hopen
    have hwf := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    have hiss_lt : row.send.iss.val < row.send.max.val := by omega
    obtain ⟨hiss_s, huna_s, hnxt_s, -, -⟩ := hact.2.2.2.snd_sync hft hiss_lt
    -- `st.una ≠ st.nxt` since `0 < max - una ≤ 1073741826 < 2^31`:
    have hne_u32 : (sndState inc.agreed inc.proto).una ≠ (sndState inc.agreed inc.proto).nxt := by
      rw [huna_s, hnxt_s]
      intro heq
      have h1 : row.send.una.val % 2 ^ 32 = row.send.max.val % 2 ^ 32 := by
        simpa [UInt32.toNat, UInt32.ofNat, BitVec.toNat_ofNat] using congrArg UInt32.toNat heq
      have hspan := hwf.2.2.2.2.2.1
      omega
    -- `earliestOutstanding` is `some st.una` when `st.iss.isSome && st.una != st.nxt`:
    unfold earliestOutstanding
    dsimp only
    rw [hiss_s]
    simp [hne_u32]
  rcases hmay with ⟨_, hgt⟩ | ⟨_, hut_lt_far⟩
  · exact Or.inr (Or.inr (Or.inl (heo_of_lt hgt)))
  · have hut_ne_far : row.user_timeout_at ≠ seq.FAR := fun h => by
      rw [h] at hut_lt_far; exact Nat.lt_irrefl _ hut_lt_far
    obtain ⟨hut_ms_ne, -, huna_lt | ⟨hka_ms_ne, _⟩⟩ := hNB.user_timeout_valid at_ row hslot hut_ne_far
    · exact Or.inr (Or.inr (Or.inl (heo_of_lt huna_lt)))
    · have hss := hact.2.2.2.settings_sync
      refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · rw [hss.2.2.2.1]; simp [hut_ms_ne]
      · rw [hss.2.2.2.2.1]; simp [hka_ms_ne]

#print axioms dg_addresses_spec
#print axioms dg_datagram_spec
#print axioms ce_of_spec
#print axioms find_for_some_open_ends
#print axioms active_open_tcb_mem_held
#print axioms targetsRow_dispatch_tcb
#print axioms holds_value_zero_of_decode
#print axioms fast_hdr_total_holds
#print axioms tcpTopRel_clock_step_core
#print axioms tcpTopRel_clock_step_offered
#print axioms controlOnly_of_row_would_owe_reset

end TcpLayerTopDataArrivePrep
