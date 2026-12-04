import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRecoverable

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArrivePrep

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec)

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
    fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header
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
      by simp only [bind_ok, ↓reduceIte], by simp [network_of, lift],
      ?_, ?_, Or.inr ⟨trivial, a, a1, rfl, rfl, rfl⟩⟩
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
      by simp only [bind_ok, Bool.false_eq_true, ↓reduceIte], by simp [network_of, lift],
      ?_, ?_, Or.inl ⟨hndiv6, a, a1, rfl, rfl, rfl⟩⟩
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
    (arr : TcpProtoSpec.Arrival)
    (hnd : TcpProtoSpec.Lookup.discardsIngress arr = false) :
    TcpProtoSpec.Lookup.Dispatch (held cs (toHostLog l)) inc.pair arr (.tcb inc.pair) :=
  ⟨hnd, rfl, active_open_tcb_mem_held hR hact hopen⟩

#print axioms dg_addresses_spec
#print axioms ce_of_spec
#print axioms active_open_tcb_mem_held
#print axioms targetsRow_dispatch_tcb
end TcpLayerTopDataArrivePrep
