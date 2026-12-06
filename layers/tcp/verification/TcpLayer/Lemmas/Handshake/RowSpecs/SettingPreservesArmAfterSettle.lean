import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeRowSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-! # Phase 1 (`Handshake`) datagram, segment, and row-level `*_spec` lemmas

Reusable thin `*_spec` lemmas (named projections only) for:
* `ends_of_spec`, `arrive.seg_of_spec`,
* `dg_addresses_spec`, `dg_datagram_spec`, `ce_of_spec`, `quoted_ends_spec`,
* `open_passive_spec`, `listen_spec`,
* `take_falls_to_general_of_not_estab` (for all Phase 1 arrivals not hitting an
  `Established` row),
* Complete `ArriveObl` discharges for `PathMtu` and `ProbeDue`.
-/

/-! ## `ends_of` and `arrive.seg_of` -/

theorem ends_of_spec (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    ∃ e, ends_of net sp dp = ok e ∧
      e.local_port = dp ∧
      e.remote_port = sp ∧
      e.network = (match net with
        | .V4 s d => .V4 d s
        | .V6 s d => .V6 d s) := by
  unfold ends_of
  cases net <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem seg_of_spec (decoded : fictionet_proto_tcp.segment.Decoded) (len : Usize)
    (hdo : decoded.fields.data_offset.val ≤ 15)
    (hlen : 4 * decoded.fields.data_offset.val ≤ len.val) :
    ∃ sg, arrive.seg_of decoded len = ok sg ∧
      sg.seq = decoded.fields.sequence ∧
      sg.ack = decoded.fields.acknowledgment ∧
      sg.flags = decoded.fields.flags ∧
      sg.window = decoded.fields.window ∧
      sg.urgent = decoded.fields.urgent ∧
      sg.«at».val = 4 * decoded.fields.data_offset.val ∧
      sg.text.val = len.val - 4 * decoded.fields.data_offset.val ∧
      sg.stamps = decoded.options.timestamps.map (fun t => (t.value, t.echo)) := by
  unfold arrive.seg_of
  have hcast : (UScalar.cast .Usize decoded.fields.data_offset).val = decoded.fields.data_offset.val := by
    rw [UScalar.cast_val_eq]
    rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; omega)
  have h40 : 60 ≤ Usize.max := by
    rw [Usize.max_def]
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
  obtain ⟨at_, hat_, hat_v⟩ := ok_of_spec (UScalar.mul_spec (x := 4#usize)
    (y := UScalar.cast .Usize decoded.fields.data_offset)
    (by rw [usize_max_eq, hcast]; simp; omega))
  have hat_eq : at_.val = 4 * decoded.fields.data_offset.val := by simpa [hcast] using hat_v
  obtain ⟨txt, htxt, htxtv⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := at_) (by omega))
  simp only [lift, bind_ok]
  rw [hat_, bind_ok]
  cases decoded.options.timestamps with
  | none =>
    simp only [bind_ok, htxt]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, hat_eq, by rw [htxtv.1, hat_eq], rfl⟩
  | some t =>
    simp only [bind_ok, htxt]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, hat_eq, by rw [htxtv.1, hat_eq], rfl⟩

/-! ## Datagram & ICMP slice `*_spec` helpers -/

theorem usize_max_ge_40 : 40 ≤ Usize.max := by
  rw [Usize.max_def]
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]

private theorem list_get0_headD {α : Type} (l : List α) (d : α) (h : 0 < l.length) :
    l[0] = l.headD d := by
  cases l with
  | nil => simp at h
  | cons _ _ => rfl

theorem octet_zero_spec (p : Slice U8) :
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

theorem four_spec (p : Slice U8) (at' : Usize) (hbound : at'.val + 4 ≤ Usize.max) :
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
    exact ⟨_, rfl, by simp [hnot, Std.Array.repeat]⟩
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

theorem sixteen_spec (p : Slice U8) (at' : Usize) (hbound : at'.val + 16 ≤ Usize.max) :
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

theorem within_spec (p : Slice U8) (start «end» : Usize) :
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
      ((∃ a b, src = .V4 a ∧ dst = .V4 b ∧
          net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
       (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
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
      by simp only [↓reduceIte, Bool.false_eq_true, bind_ok], by simp [network_of, lift], ?_, ?_, Or.inr ⟨a, a1, rfl, rfl, rfl⟩⟩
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
      by simp only [↓reduceIte, Bool.false_eq_true, bind_ok], by simp [network_of, lift], ?_, ?_, Or.inl ⟨a, a1, rfl, rfl, rfl⟩⟩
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
      s.val = if d.start.val ≤ d.«end».val ∧ d.«end».val ≤ d.packet.val.length then
        d.packet.val.slice d.start.val d.«end».val else [] := by
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
  simp only [lift, bind_ok]
  have hcast : ∀ x : U32, (UScalar.cast .Usize x).val = x.val := fun x => by
    rw [UScalar.cast_val_eq]
    have hx := x.hBounds
    rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h] at hx ⊢; try omega)
  obtain ⟨s, hs, hsv⟩ := within_spec d.packet (UScalar.cast .Usize d.start) (UScalar.cast .Usize d.«end»)
  rw [hcast, hcast] at hsv
  exact ⟨s, hs, hsv⟩

theorem ce_of_spec (network : fictionet_proto_tcp.segment.Network)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ b, ce_of network d = ok b := by
  unfold ce_of
  by_cases hlt : Slice.len d.packet < 2#usize
  · exact ⟨false, by simp [hlt]⟩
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
      obtain ⟨i3, hi3, -⟩ := ok_of_spec (U8.ShiftLeft_IScalar_spec (i1 &&& 15#u8) 4#i32 (by decide) (by decide))
      obtain ⟨i4, hi4, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 1#usize (by simp [Slice.length]; omega))
      obtain ⟨i5, hi5, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec i4 4#i32 (by decide) (by decide))
      rw [hi1, bind_ok]; simp only [lift, bind_ok]
      rw [hi3, bind_ok, hi4, bind_ok, hi5, bind_ok]; exact ⟨_, rfl⟩

/-! ## `TcpRowsEquiv` and `TcpTopRel` transport across row-equivalent hosts -/

variable {M Bf Rn Rw Ow : Type}

/-- Two hosts `s0` and `s` are row-observationally identical (all scalar/owed/clock
fields equal, same `Rows.count`, same `Rows.row` at every slot, and the same
generation, the last name an OPEN gave). -/
def TcpRowsEquiv (mem : memory.Memory M Bf Rn Rw Ow)
    (s0 s : Tcp M Bf Rn Rw Ow) : Prop :=
  s0.owed = s.owed ∧ s0.owed_start = s.owed_start ∧ s0.owed_len = s.owed_len ∧
  s0.key = s.key ∧ s0.turn = s.turn ∧ s0.prepared = s.prepared ∧ s0.built = s.built ∧
  s0.reports_owed = s.reports_owed ∧ s0.advice_owed = s.advice_owed ∧
  s0.deferred_mask = s.deferred_mask ∧
  s0.deferred_at = s.deferred_at ∧ s0.clock = s.clock ∧
  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
  (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
  s0.generation = s.generation

theorem TcpRowsEquiv.owed {mem : memory.Memory M Bf Rn Rw Ow} {s0 s : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem s0 s) : s0.owed = s.owed := h.1

theorem TcpRowsEquiv.owed_len {mem : memory.Memory M Bf Rn Rw Ow} {s0 s : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem s0 s) : s0.owed_len = s.owed_len := h.2.2.1

theorem TcpRowsEquiv.key {mem : memory.Memory M Bf Rn Rw Ow} {s0 s : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem s0 s) : s0.key = s.key := h.2.2.2.1

theorem TcpRowsEquiv.count {mem : memory.Memory M Bf Rn Rw Ow} {s0 s : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem s0 s) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem TcpRowsEquiv.with_reports {mem : memory.Memory M Bf Rn Rw Ow} {s0 s : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem s0 s) (pending : Bool) :
    TcpRowsEquiv mem { s0 with reports_owed := pending } { s with reports_owed := pending } := by
  simp only [TcpRowsEquiv, eq_self] at h ⊢
  tauto

theorem TcpRowsEquiv.generation {mem : memory.Memory M Bf Rn Rw Ow} {s0 s : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem s0 s) : s0.generation = s.generation :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem TcpRowsEquiv.row {mem : memory.Memory M Bf Rn Rw Ow} {s0 s : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem s0 s) (j : Usize) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j

theorem tcpRowsEquiv_refl (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) : TcpRowsEquiv mem s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem tcpHostApi_call_eq {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {c : fictionet_interface_streams.tcp.TcpHostCall}
    {data : Slice U8} {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_call mem s now c = ok (ans, s'))
    (hc : MovesNoOctets c := by trivial) :
    (tcpHostApi mem).call s now (c, data) = ok ((ans, []), s') := by
  rw [tcpHostApi_call_other mem hc, h, bind_ok]; rfl

/-- ACK delay is capped at 200 ms and lives in the persistent settings. -/
theorem apply_setting_ackDelay_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (ms : U64) :
    let delay := if 200#u64 < ms then 200#u64 else ms
    conn.Conn.apply_setting bR bM eR eM row (.AckDelayMs ms) =
      ok { row with settings := { row.settings with ack_delay_ms := delay } } ∧
    delay.val = min ms.val 200 := by
  constructor
  · unfold conn.Conn.apply_setting
    by_cases h : 200#u64 < ms <;> simp [h]
  · split <;> scalar_tac

theorem apply_setting_challengeLimit_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (limit : U32) :
    let count := if limit < row.incarnation.challenge.count then limit else row.incarnation.challenge.count
    conn.Conn.apply_setting bR bM eR eM row (.ChallengeAckLimit limit) =
      ok { row with settings := { row.settings with challenge_limit := limit }, incarnation := {
        row.incarnation with challenge := { row.incarnation.challenge with count := count } } } ∧
    count.val = min row.incarnation.challenge.count.val limit.val := by
  constructor
  · unfold conn.Conn.apply_setting conn.Conn.set_challenge_ack_limit
    by_cases lower : limit < row.incarnation.challenge.count <;> simp [lower]
  · split <;> scalar_tac

theorem apply_setting_challengeInterval_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (ms : U64) :
    let interval := if ms = 0#u64 then 1#u64 else ms
    conn.Conn.apply_setting bR bM eR eM row (.ChallengeAckIntervalMs ms) =
      ok { row with settings := { row.settings with challenge_interval_ms := interval } } ∧
    interval.val = max 1 ms.val := by
  constructor
  · unfold conn.Conn.apply_setting conn.Conn.set_challenge_ack_interval
    by_cases zero : ms = 0#u64 <;> simp [zero]
  · split <;> scalar_tac

theorem idle_on_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ b : Bool, alive.Conn.idle_on bR bM eR eM c = ok b := by
  exact ⟨_, TcpLayerIdleOn.idle_on_eq _ _ _ _ _⟩

theorem clamp_idle_ms_spec (ms : U64) :
    ∃ v : U64, alive.clamp_idle_ms ms = ok v ∧
      (ms = seq.FAR → v = seq.FAR) ∧
      (ms ≠ seq.FAR → v.val = if ms.val = 0 then 1 else min ms.val (U64.max / 4)) := by
  unfold alive.clamp_idle_ms
  by_cases hf : ms = seq.FAR
  · simp only [hf, ↓reduceIte]
    exact ⟨seq.FAR, rfl, fun _ => rfl, fun h => False.elim (h rfl)⟩
  · simp only [hf, ↓reduceIte]
    by_cases hz : ms = 0#u64
    · simp only [hz, ↓reduceIte]
      refine ⟨1#u64, rfl, fun h => False.elim h, fun _ => ?_⟩
      simp
    · simp only [hz, ↓reduceIte]
      have hmax_ok : ∃ m : U64, alive.MAX_IDLE_MS = ok m ∧ m.val = U64.max / 4 := by
        unfold alive.MAX_IDLE_MS
        obtain ⟨m, hm, hmv⟩ := UScalar.div_spec (x := seq.FAR) (y := 4#u64) (by decide)
        refine ⟨m, hm, ?_⟩
        rw [hmv]
        have hfar : seq.FAR.val = U64.max := by
          simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]
        have h4 : (4#u64 : U64).val = 4 := rfl
        rw [hfar, h4]
      obtain ⟨m, hm, hmv⟩ := hmax_ok
      rw [hm, bind_ok]
      have hnz : ms.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
      by_cases hgt : ms > m
      · simp only [hgt, ↓reduceIte]
        refine ⟨m, rfl, fun h => False.elim h, fun _ => ?_⟩
        simp only [hnz, ↓reduceIte, hmv]
        have : m.val < ms.val := by scalar_tac
        omega
      · simp only [hgt, ↓reduceIte]
        refine ⟨ms, rfl, fun h => False.elim h, fun _ => ?_⟩
        simp only [hnz, ↓reduceIte]
        have : ms.val ≤ m.val := by scalar_tac
        omega

/-- Structural predicate capturing all fields preserved by `conn.Conn.apply_setting`
(every field referenced by `RowsInv`, `NotBeforeInv`, `DueInv`, `HostQueueInv`,
and `ClockInv` except `owes` which can only change `false → true`, `timers.idle`/
`timers.wake` which remain settled, and `cold_mask` whose `COLD_DEFERRED` bit is
preserved). -/
structure SettingPreserves {B E : Type} (c c' : conn.Conn B E) : Prop where
  state           : c'.state = c.state
  generation      : c'.generation = c.generation
  ends            : c'.ends = c.ends
  bound           : c'.bound = c.bound
  opened          : c'.opened = c.opened
  reopen          : c'.reopen = c.reopen
  send            : c'.send = c.send
  send_buffer     : c'.send_buffer = c.send_buffer
  recv_buffer     : c'.recv_buffer = c.recv_buffer
  early           : c'.early = c.early
  recv            : c'.recv = c.recv
  agreed          : c'.agreed = c.agreed
  congestion      : c'.congestion = c.congestion
  rtt             : c'.rtt = c.rtt
  rtt_config      : c'.rtt_config = c.rtt_config
  sacked          : c'.sacked = c.sacked
  isn             : c'.isn = c.isn
  isn_chosen_at   : c'.incarnation.isn_chosen_at = c.incarnation.isn_chosen_at
  reset           : c'.reset = c.reset
  now             : c'.now = c.now
  tx_base_sum     : c'.tx_base_sum = c.tx_base_sum
  tx_max_len      : c'.tx_max_len = c.tx_max_len
  ack_owed        : c'.ack_owed = c.ack_owed
  last_ack_sent   : c'.last_ack_sent = c.last_ack_sent
  last_send       : c'.last_send = c.last_send
  tw_at_far       : c'.incarnation.tw_at_far = c.incarnation.tw_at_far
  ts_recent       : c'.ts_recent = c.ts_recent
  resend          : c'.resend = c.resend
  send_cold       : { c'.send_cold with active_ts_offer := .Current } =
      { c.send_cold with active_ts_offer := .Current }
  recv_cold       : c'.recv_cold = c.recv_cold
  reports_pending : c'.reports.pending = c.reports.pending
  reports_close   : c'.reports.close = c.reports.close
  reports_urgent  : c'.reports.urgent = c.reports.urgent
  reports_icmp    : c'.reports.icmp = c.reports.icmp
  reports_r1      : c'.reports.r1 = c.reports.r1
  reports_abandoned : c'.reports.abandoned = c.reports.abandoned
  retrans_una     : c'.retrans.una_since = c.retrans.una_since
  retrans_count   : c'.retrans.retransmissions = c.retrans.retransmissions
  retrans_r2_syn  : c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms
  retrans_r1_adv  : c'.retrans.r1_advised = true → c.retrans.r1_advised = true
  retrans_neg     : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed
  retrans_probe_at : c'.retrans.probe_at = c.retrans.probe_at
  timer_retx      : c'.timers.retransmit = c.timers.retransmit
  timer_persist   : c'.timers.persist = c.timers.persist
  timer_tw        : c'.timers.time_wait = c.timers.time_wait
  timer_ack       : c'.timers.ack = c.timers.ack
  ecn_hold        : c'.ecn.timer_hold = c.ecn.timer_hold
  timers_settled  : c.timers.wake.val =
      min c.timers.retransmit.val (min c.timers.persist.val
        (min c.timers.time_wait.val (min c.timers.ack.val c.timers.idle.val))) →
      c'.timers.wake.val =
      min c'.timers.retransmit.val (min c'.timers.persist.val
        (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val)))
  owes_mono       : c.owes = true → c'.owes = true
  cold_deferred   : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val)
  unsent_ts_offer : c.state = .SynSent → c.send.max = c.send.iss →
    c'.send_cold.active_ts_offer = c.send_cold.active_ts_offer
  active_cubic : c'.cc.cubic.epoch_active = true →
    c'.cc.cubic = c.cc.cubic ∧ c'.settings.algorithm = c.settings.algorithm
  last_keep_alive : c'.last_keep_alive = c.last_keep_alive

theorem settingPreserves_refl {B E : Type} (c : conn.Conn B E) : SettingPreserves c c where
  state := rfl; generation := rfl; ends := rfl; bound := rfl; opened := rfl; reopen := rfl
  send := rfl; send_buffer := rfl; recv_buffer := rfl; early := rfl; recv := rfl; agreed := rfl; congestion := rfl; rtt := rfl; rtt_config := rfl
  sacked := rfl; isn := rfl; isn_chosen_at := rfl; reset := rfl; now := rfl; tx_base_sum := rfl; tx_max_len := rfl
  ack_owed := rfl; last_ack_sent := rfl; last_send := rfl; tw_at_far := rfl; ts_recent := rfl
  resend := rfl; send_cold := rfl; recv_cold := rfl
  reports_pending := rfl; reports_close := rfl; reports_urgent := rfl; reports_icmp := rfl; reports_r1 := rfl
  reports_abandoned := rfl
  retrans_una := rfl; retrans_count := rfl; retrans_r2_syn := rfl; retrans_r1_adv := id; retrans_neg := rfl; retrans_probe_at := rfl
  timer_retx := rfl; timer_persist := rfl; timer_tw := rfl; timer_ack := rfl; ecn_hold := rfl
  timers_settled := id; owes_mono := id; cold_deferred := rfl
  unsent_ts_offer := fun _ _ => rfl
  active_cubic := fun _ => ⟨rfl, rfl⟩
  last_keep_alive := rfl

theorem settingPreserves_trans {B E : Type} {c1 c2 c3 : conn.Conn B E}
    (h12 : SettingPreserves c1 c2) (h23 : SettingPreserves c2 c3) :
    SettingPreserves c1 c3 where
  state := h23.state.trans h12.state
  generation := h23.generation.trans h12.generation
  ends := h23.ends.trans h12.ends
  bound := h23.bound.trans h12.bound
  opened := h23.opened.trans h12.opened
  reopen := h23.reopen.trans h12.reopen
  send := h23.send.trans h12.send
  send_buffer := h23.send_buffer.trans h12.send_buffer
  recv_buffer := h23.recv_buffer.trans h12.recv_buffer
  early := h23.early.trans h12.early
  recv := h23.recv.trans h12.recv
  agreed := h23.agreed.trans h12.agreed
  congestion := h23.congestion.trans h12.congestion
  rtt := h23.rtt.trans h12.rtt
  rtt_config := h23.rtt_config.trans h12.rtt_config
  sacked := h23.sacked.trans h12.sacked
  isn := h23.isn.trans h12.isn
  isn_chosen_at := h23.isn_chosen_at.trans h12.isn_chosen_at
  reset := h23.reset.trans h12.reset
  now := h23.now.trans h12.now
  tx_base_sum := h23.tx_base_sum.trans h12.tx_base_sum
  tx_max_len := h23.tx_max_len.trans h12.tx_max_len
  ack_owed := h23.ack_owed.trans h12.ack_owed
  last_ack_sent := h23.last_ack_sent.trans h12.last_ack_sent
  last_send := h23.last_send.trans h12.last_send
  tw_at_far := h23.tw_at_far.trans h12.tw_at_far
  ts_recent := h23.ts_recent.trans h12.ts_recent
  resend := h23.resend.trans h12.resend
  send_cold := h23.send_cold.trans h12.send_cold
  recv_cold := h23.recv_cold.trans h12.recv_cold
  reports_pending := h23.reports_pending.trans h12.reports_pending
  reports_close := h23.reports_close.trans h12.reports_close
  reports_urgent := h23.reports_urgent.trans h12.reports_urgent
  reports_icmp := h23.reports_icmp.trans h12.reports_icmp
  reports_r1 := h23.reports_r1.trans h12.reports_r1
  reports_abandoned := h23.reports_abandoned.trans h12.reports_abandoned
  retrans_una := h23.retrans_una.trans h12.retrans_una
  retrans_count := h23.retrans_count.trans h12.retrans_count
  retrans_r2_syn := h23.retrans_r2_syn.trans h12.retrans_r2_syn
  retrans_r1_adv := fun h => h12.retrans_r1_adv (h23.retrans_r1_adv h)
  retrans_neg := h23.retrans_neg.trans h12.retrans_neg
  retrans_probe_at := h23.retrans_probe_at.trans h12.retrans_probe_at
  timer_retx := h23.timer_retx.trans h12.timer_retx
  timer_persist := h23.timer_persist.trans h12.timer_persist
  timer_tw := h23.timer_tw.trans h12.timer_tw
  timer_ack := h23.timer_ack.trans h12.timer_ack
  ecn_hold := h23.ecn_hold.trans h12.ecn_hold
  timers_settled := fun h => h23.timers_settled (h12.timers_settled h)
  owes_mono := fun h => h23.owes_mono (h12.owes_mono h)
  cold_deferred := h23.cold_deferred.trans h12.cold_deferred
  unsent_ts_offer := fun hst heq => (h23.unsent_ts_offer (by rw [h12.state]; exact hst)
    (by rw [h12.send]; exact heq)).trans (h12.unsent_ts_offer hst heq)
  active_cubic := fun active => by
    obtain ⟨epoch, algo⟩ := h23.active_cubic active
    obtain ⟨earlier, prior⟩ := h12.active_cubic (by rwa [epoch] at active)
    exact ⟨epoch.trans earlier, algo.trans prior⟩
  last_keep_alive := h23.last_keep_alive.trans h12.last_keep_alive

theorem setting_preserves_start_keeping {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', alive.Conn.start_keeping bR bM eR eM c = ok c' ∧ SettingPreserves c c' ∧ c'.settings = c.settings := by
  unfold alive.Conn.start_keeping
  obtain ⟨idle, run⟩ := idle_on_spec bR bM eR eM c
  rw [run, bind_ok]
  cases idle
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> refine ⟨_, rfl, ?_, rfl⟩ <;> constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  · exact ⟨_, rfl, settingPreserves_refl c, rfl⟩

private theorem setting_preserves_settle_idle {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', alive.Conn.settle_idle bR bM eR eM c = ok c' ∧ SettingPreserves c c' ∧ c'.settings = c.settings := by
  simp only [TcpLayerSettleIdle.settle_idle_eq, TcpLayerSettleIdle.idleOf]
  split <;> refine ⟨_, rfl, ?_, rfl⟩ <;> constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)

private theorem setting_preserves_arm_idle {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hiss : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val) :
    ∃ c', alive.Conn.arm_idle bR bM eR eM c = ok c' ∧ SettingPreserves c c' ∧ c'.settings = c.settings := by
  obtain ⟨ka, ut, idle, wake, run, _, _, _, settled⟩ :=
    TcpLayerTopTimersTickRow.arm_idle_spec bR bM eR eM c hiss
  refine ⟨_, run, { settingPreserves_refl c with timers_settled := fun _ => ?_ }, rfl⟩
  simpa only [conn.Conn.timers, Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using settled

theorem setting_preserves_arm_after_settle {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (frame : SettingPreserves c c1)
    (hiss : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val) :
    ∃ c', (do
      let settled ← alive.Conn.settle_idle bR bM eR eM c1
      alive.Conn.arm_idle bR bM eR eM settled) = ok c' ∧ SettingPreserves c c' ∧
      c'.settings = c1.settings := by
  obtain ⟨c2, run, hsettled, hcfg⟩ := setting_preserves_settle_idle bR bM eR eM c1
  have frame2 := settingPreserves_trans frame hsettled
  have hiss2 : HasFourTuple c2.state → c2.send.iss.val ≤ c2.send.una.val := by
    rw [frame2.state, frame2.send]
    exact hiss
  obtain ⟨c', armed, harm, hcfg'⟩ := setting_preserves_arm_idle bR bM eR eM c2 hiss2
  exact ⟨c', by rw [run, bind_ok, armed], settingPreserves_trans frame2 harm, hcfg'.trans hcfg⟩

end TcpLayerTopHandshakeRowSpecs
