import TcpLayerTopHandshakeSpecs
import TcpLayerStepClock
import TcpLayerHost
import TcpLayerTopTimersTickRow
import TcpLayerUser
import TcpLayerTopArriveOver

/-! # Phase 1 (`Handshake`) datagram, segment, and row-level `*_spec` lemmas

Reusable thin `*_spec` lemmas (named projections only) for:
* `ends_of_spec`, `arrive.seg_of_spec`,
* `dg_addresses_spec`, `dg_datagram_spec`, `ce_of_spec`, `quoted_ends_spec`,
* `open_passive_spec`, `listen_spec`,
* `take_falls_to_general_of_not_estab` (for all Phase 1 arrivals not hitting an
  `Established` row),
* Complete `ArriveObl` discharges for `PathMtu` and `ProbeDue`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeRowSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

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

/-- Two hosts `s0` and `s` are row-observationally identical (all scalar/owed/clock
fields equal, same `Rows.count`, and same `Rows.row` at every slot). -/
def TcpRowsEquiv {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (s0 s : Tcp M Bf Rn Rw Ow Ls) : Prop :=
  s0.owed = s.owed ∧ s0.owed_start = s.owed_start ∧ s0.owed_len = s.owed_len ∧
  s0.key = s.key ∧ s0.turn = s.turn ∧ s0.prepared = s.prepared ∧ s0.built = s.built ∧
  s0.reports_owed = s.reports_owed ∧ s0.advice_owed = s.advice_owed ∧
  s0.deferred_mask = s.deferred_mask ∧
  s0.deferred_at = s.deferred_at ∧ s0.clock = s.clock ∧
  mem.fictionet_corelayerRowsSelf_RowsConnInst.count s0.rows =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
  ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j

theorem tcpRowsEquiv_refl {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (s : Tcp M Bf Rn Rw Ow Ls) : TcpRowsEquiv mem s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- The witness half of `tcpTopRel_of_rowsEquiv`: a row-equivalent host keeps
`RowsInv`, `NotBeforeInv` and `DueInv` at the same witness `cs`. -/
theorem witness_of_rowsEquiv {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (heq : TcpRowsEquiv mem s0 s)
    (hrows : RowsInv mem laws config key s cs l) (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l) :
    RowsInv mem laws config key s0 cs l ∧ NotBeforeInv mem laws s0 cs l ∧
      DueInv mem laws s0 cs l := by
  obtain ⟨-, -, -, -, -, -, -, hrep, -, -, -, hclk, hcnt, hrow⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  have hown_iff : ∀ nm inc, ActiveRowOwns mem laws s0 l nm inc ↔ ActiveRowOwns mem laws s l nm inc := by
    intro nm inc; simp only [ActiveRowOwns, hslot_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact
      { count_ok := by
          obtain ⟨n, h1, h2⟩ := hrows.count_ok
          exact ⟨n, hcnt.trans h1, h2⟩
        gen_mono := fun i r g hs => hrows.gen_mono i r g ((hslot_iff i r).mp hs)
        cold_mask_sound := fun i r hs => hrows.cold_mask_sound i r ((hslot_iff i r).mp hs)
        live_no_reset := fun i r hs => hrows.live_no_reset i r ((hslot_iff i r).mp hs)
        live_no_close_report := fun i r hs => hrows.live_no_close_report i r ((hslot_iff i r).mp hs)
        est_fin_none := fun i r hs => hrows.est_fin_none i r ((hslot_iff i r).mp hs)
        est_recv_fin := fun i r hs => hrows.est_recv_fin i r ((hslot_iff i r).mp hs)
        rx_shift_eq := fun i r hs => hrows.rx_shift_eq i r ((hslot_iff i r).mp hs)
        retrans_limits_wf := fun i r hs => hrows.retrans_limits_wf i r ((hslot_iff i r).mp hs)
        syn_una_iss_sync := fun i r hs => hrows.syn_una_iss_sync i r ((hslot_iff i r).mp hs)
        ts_offset_sync := fun i r hs => hrows.ts_offset_sync i r ((hslot_iff i r).mp hs)
        receive_shift_sync := fun i r hs => hrows.receive_shift_sync i r ((hslot_iff i r).mp hs)
        pre_sync_clean := fun i r hs => hrows.pre_sync_clean i r ((hslot_iff i r).mp hs)
        send_max_le_buf := fun i r hs => hrows.send_max_le_buf i r ((hslot_iff i r).mp hs)
        reopen_no_syn_data := hrows.reopen_no_syn_data
        listen_start_clean := hrows.listen_start_clean
        all_syns_ws := hrows.all_syns_ws
        slot_wf := fun i r hs => hrows.slot_wf i r ((hslot_iff i r).mp hs)
        closed_inc_ended := fun nm hnm inc hinc hna =>
          hrows.closed_inc_ended nm hnm inc hinc (fun h => hna ((hown_iff nm inc).mpr h))
        unique_tcb := fun i j r1 r2 hne hs1 hs2 =>
          hrows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
        unique_listen := fun i j r1 r2 hne hs1 hs2 =>
          hrows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
        reopen_saved_sync := fun i r inc ha => hrows.reopen_saved_sync i r inc ((hact_iff i r inc).mp ha) }
  · exact
      { rto_floor := fun i r inc ha => hnb.rto_floor i r inc ((hact_iff i r inc).mp ha)
        persist_floor := fun i r inc ha => hnb.persist_floor i r inc ((hact_iff i r inc).mp ha)
        persist_at_una := fun i r inc ha => by
          rw [hclk]
          exact hnb.persist_at_una i r inc ((hact_iff i r inc).mp ha)
        time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc ((hact_iff i r inc).mp ha)
        time_wait_only := fun i r hs => hnb.time_wait_only i r ((hslot_iff i r).mp hs)
        user_timeout_valid := fun i r hs => hnb.user_timeout_valid i r ((hslot_iff i r).mp hs)
        idle_positive_and_eligible := fun i r hs => hnb.idle_positive_and_eligible i r ((hslot_iff i r).mp hs)
        idle_deadlines_exact := fun i r hs => hnb.idle_deadlines_exact i r ((hslot_iff i r).mp hs)
        rtt_min_floor := fun i r hs => hnb.rtt_min_floor i r ((hslot_iff i r).mp hs)
        timers_wake_eq := fun i r hs => hnb.timers_wake_eq i r ((hslot_iff i r).mp hs) }
  · exact
      { owed_conn_replies := fun i r inc ha => hdue.owed_conn_replies i r inc ((hact_iff i r inc).mp ha)
        active_open_syn_due := fun i r inc ha => by
          rw [hclk]; exact hdue.active_open_syn_due i r inc ((hact_iff i r inc).mp ha)
        ack_deadline_armed := fun i r inc idx rx ha => by rw [hclk]; exact hdue.ack_deadline_armed i r inc idx rx ((hact_iff i r inc).mp ha)
        unacked_rto_armed := fun i r inc t0 ha => by rw [hclk]; exact hdue.unacked_rto_armed i r inc t0 ((hact_iff i r inc).mp ha)
        unacked_retransmit_armed := fun i r inc ha => by rw [hclk]; exact hdue.unacked_retransmit_armed i r inc ((hact_iff i r inc).mp ha)
        zwp_armed := fun i r inc b ha => by rw [hclk]; exact hdue.zwp_armed i r inc b ((hact_iff i r inc).mp ha)
        fin_queued_progress := fun i r inc ha => by rw [hclk]; exact hdue.fin_queued_progress i r inc ((hact_iff i r inc).mp ha)
        fin_queued_ready := fun i r inc ha => hdue.fin_queued_ready i r inc ((hact_iff i r inc).mp ha)
        unsent_progress := fun i r inc ha => by rw [hclk]; exact hdue.unsent_progress i r inc ((hact_iff i r inc).mp ha)
        pending_reset_tracked := fun i r hs => hdue.pending_reset_tracked i r ((hslot_iff i r).mp hs)
        pending_report_pullable := fun i r inc ha hnp => by
          rw [hrep]; exact hdue.pending_report_pullable i r inc ((hact_iff i r inc).mp ha) hnp }

theorem tcpTopRel_of_rowsEquiv {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (heq : TcpRowsEquiv mem s0 s)
    (hRel : TcpTopRel mem laws config key s l h) :
    TcpTopRel mem laws config key s0 l h := by
  have heq0 := heq
  obtain ⟨ho, hos, hol, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  refine
    { kept := hRel.kept
      no_wire_close := hRel.no_wire_close
      no_rtt_cleared := hRel.no_rtt_cleared
      open_first := hRel.open_first
      clock_inv :=
        { key_eq := hk.trans hRel.clock_inv.key_eq
          non_decreasing := hRel.clock_inv.non_decreasing
          clock_eq := by rw [hclk]; exact hRel.clock_inv.clock_eq
          host_time_le := fun e he ta hta => by rw [hclk]; exact hRel.clock_inv.host_time_le e he ta hta
          owed_cap_pos := by rw [ho]; exact hRel.clock_inv.owed_cap_pos
          owed_cap_ok := by rw [ho]; exact hRel.clock_inv.owed_cap_ok
          owed_len_le := by rw [ho, hol]; exact hRel.clock_inv.owed_len_le
          owed_start_lt := by rw [ho, hos]; exact hRel.clock_inv.owed_start_lt
          turn_bound := fun n hn hpos => by
            rw [ht]; exact hRel.clock_inv.turn_bound n (hcnt.symm.trans hn) hpos
          deferred_clock := fun hne => by
            rw [hda, hclk]; exact hRel.clock_inv.deferred_clock (by rwa [← hdm])
          row_now_le := fun i r hs => by
            rw [hclk]; exact hRel.clock_inv.row_now_le i r ((hslot_iff i r).mp hs)
          row_ecn_hold_clock := fun i r hs => by
            rw [hclk]; exact hRel.clock_inv.row_ecn_hold_clock i r ((hslot_iff i r).mp hs)
          row_fresh_isn := fun i r hs => by
            rw [hclk]; exact hRel.clock_inv.row_fresh_isn i r ((hslot_iff i r).mp hs) }
      host_queue :=
        { owed_match := by
            obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
            exact ⟨ost, h1, by rw [hol]; exact h2,
              fun k hk => by rw [ho, hos]; exact h3 k (by rwa [← hol]),
              h4,
              fun nm entry hmem => by
                obtain ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, rest⟩ := h5 nm entry hmem
                exact ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, (hslot_iff i row).mpr hs, rest⟩,
              fun i row ends seqNo tos hop ts_p ts_v ts_e hs hr =>
                h6 i row ends seqNo tos hop ts_p ts_v ts_e ((hslot_iff i row).mp hs) hr⟩
          deferred_rows_sync := fun ⟨i, r, hs, hr⟩ => by
            rw [hdm]; exact hRel.host_queue.deferred_rows_sync ⟨i, r, (hslot_iff i r).mp hs, hr⟩
          deferred_row_logged := fun i r hs hne hcm => by
            rw [hda]; exact hRel.host_queue.deferred_row_logged i r ((hslot_iff i r).mp hs) hne hcm
          deferred_tw_live := fun i r hs hne hcm => by
            rw [hda]; exact hRel.host_queue.deferred_tw_live i r ((hslot_iff i r).mp hs) hne hcm
          deferred_owed_imp := fun hne => by
            rw [hol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hdm])
          deferred_mask_bits := by rw [hdm]; exact hRel.host_queue.deferred_mask_bits
          deferred_at_far := fun hz => by
            rw [hda]; exact hRel.host_queue.deferred_at_far (by rwa [← hdm])
          reports_owed_sound := fun hf i r hs =>
            hRel.host_queue.reports_owed_sound (by rwa [← hrep]) i r ((hslot_iff i r).mp hs)
          advice_owed_sound := fun hf i r hs =>
            hRel.host_queue.advice_owed_sound (by rwa [← hadv]) i r ((hslot_iff i r).mp hs)
          pending_reports_match := by
            obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
            refine ⟨prs, h1, hnd_p, fun i r hs => h2 i r ((hslot_iff i r).mp hs), fun nm r => ?_⟩
            rw [h3 nm r]
            exact ⟨fun ⟨i, row, hs, rest⟩ => ⟨i, row, (hslot_iff i row).mpr hs, rest⟩,
                   fun ⟨i, row, hs, rest⟩ => ⟨i, row, (hslot_iff i row).mp hs, rest⟩⟩ }
      witness := ?_ }
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  exact ⟨cs, hreads, witness_of_rowsEquiv heq0 hrows hnb hdue⟩

/-- `tcpTopRel_of_rowsEquiv` at a named witness: the relation, and `RowsInv`,
`NotBeforeInv` and `DueInv` at the witness `cs` of `s`. -/
theorem tcpTopRel_of_rowsEquiv_with {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)}
    (heq : TcpRowsEquiv mem s0 s)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrows : RowsInv mem laws config key s cs l) (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l) :
    TcpTopRel mem laws config key s0 l h ∧ RowsInv mem laws config key s0 cs l ∧
      NotBeforeInv mem laws s0 cs l ∧ DueInv mem laws s0 cs l :=
  ⟨tcpTopRel_of_rowsEquiv heq hRel, witness_of_rowsEquiv heq hrows hnb hdue⟩

theorem take_falls_to_general_of_not_estab {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (now : U64)
    (hnot : ∀ (sp dp : U16) (i : Usize),
      Tcp.find_for mem s net sp dp = ok (some i) →
      ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
        row.state ≠ .Established)
    (hcnt : ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n) :
    ∃ eff s0, Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      TcpRowsEquiv mem s0 { s with clock := eff } ∧
      Tcp.take mem s net bytes syns now =
        Tcp.take_general mem s0 net bytes syns false eff := by
  obtain ⟨n, hn⟩ := hcnt
  obtain ⟨eff, hclk, -, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow Ls := { s with clock := eff }
  suffices h : ∃ s0, TcpRowsEquiv mem s0 s1 ∧
      Tcp.take mem s net bytes syns now = Tcp.take_general mem s0 net bytes syns false eff by
    obtain ⟨s0, heq, htk⟩ := h
    exact ⟨eff, s0, hclk, heq, htk⟩
  unfold Tcp.take
  rw [hclk, bind_ok]
  simp only [uncurry_apply_pair]
  by_cases h20 : Slice.len bytes >= 20#usize
  · simp only [h20, ↓reduceIte]
    have hge : 20 ≤ bytes.length := by
      have : 20 ≤ (Slice.len bytes).val := h20; rwa [Slice.len_val] at this
    have hbe : ∀ (at' : Usize), at'.val + 4 ≤ bytes.length → ∃ w, be32 bytes at' = ok w := by
      intro at' hlt'
      have eq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := rfl
      rw [eq]
      obtain ⟨w, hw, -⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt')
      exact ⟨w, hw⟩
    obtain ⟨w0, hw0⟩ := hbe 0#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨i2, hi2, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
    obtain ⟨w1, hw1⟩ := hbe 4#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨w2, hw2⟩ := hbe 8#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨w3, hw3⟩ := hbe 12#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
    obtain ⟨i5, hi5, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
    obtain ⟨w4, hw4⟩ := hbe 16#usize (by simp [Slice.length] at hge ⊢; omega)
    have hi4_le : (UScalar.cast .Usize i4).val * 4 ≤ UScalar.max .Usize := by
      rw [usize_max_eq]
      have hw3b : w3.val < 2 ^ 32 := by have := w3.hBounds; simpa using this
      have hi4_lt : i4.val < 16 := by
        rw [hi4v, Nat.shiftRight_eq_div_pow]; simp; omega
      have hcast : (UScalar.cast .Usize i4).val = i4.val := by
        rw [UScalar.cast_val_eq]
        rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; try omega)
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with h | h <;> (simp [Usize.numBits, h]; omega)
    obtain ⟨hlen, hhlen, -⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .Usize i4) (y := 4#usize)
      (by simpa using hi4_le))
    rw [hw0, bind_ok, hi2, bind_ok]
    simp only [lift, bind_ok]
    rw [hw1, bind_ok, hw2, bind_ok, hw3, bind_ok, hi4, bind_ok, hi5, bind_ok, hw4, bind_ok, hhlen, bind_ok]
    by_cases hfast : ((((UScalar.cast .Usize i4 = 5#usize) || (UScalar.cast .Usize i4 = 8#usize)) &&
        (hlen <= Slice.len bytes)) &&
        ((UScalar.cast .U8 (i5 &&& 255#u32) &&&
          ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) ||| arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) =
          arrive.ACK)) = true
    · simp only [hfast, ↓reduceIte]
      obtain ⟨o, hfind, -, -⟩ := find_for_spec hRows s1 n hn net _ _
      have hfind_s : Tcp.find_for mem s net (UScalar.cast .U16 i2) (UScalar.cast .U16 (w0 &&& 65535#u32)) = ok o := by
        simpa [Tcp.find_for, s1] using hfind
      rw [hfind, bind_ok]
      cases o with
      | none => exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
      | some at_ =>
        dsimp only
        obtain ⟨o1, back, ho1, hmut1⟩ := hRows.1 s1.rows at_
        rw [hmut1, bind_ok]
        simp only [uncurry_apply_pair]
        cases o1 with
        | none =>
          have hb := hRows.2.2.2 s1.rows at_ back hmut1
          rw [hb]
          exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
        | some row =>
          dsimp only
          have hne := hnot _ _ at_ hfind_s row ho1
          obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.recv.next = ok w := by
            unfold seq.wire; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
          obtain ⟨b_rch, hb_rch⟩ : ∃ b, seq.reached row.timers.wake eff = ok b := by
            unfold seq.reached; exact ⟨_, rfl⟩
          obtain ⟨hcnt', hrow'⟩ := hRows.2.1 s1.rows at_ row back hmut1 row
          have heq_row : TcpRowsEquiv mem { s1 with rows := back (some row) } s1 := by
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt', fun j => ?_⟩
            rw [hrow' j]
            by_cases hja : j = at_
            · subst hja; simp [ho1]
            · simp [hja]
          refine ⟨{ s1 with rows := back (some row) }, heq_row, ?_⟩
          cases hst : row.state with
          | Established => exact absurd hst hne
          | Closed | Listen | SynSent | SynReceived | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
            simp only [hst, bind_ok, uncurry_apply_pair, hwire]
            cases hfin : row.send.fin <;> (
              simp only [hfin, bind_ok, uncurry_apply_pair]
              cases hidl : row.idle <;> (
                simp only [hidl, bind_ok, uncurry_apply_pair, hb_rch,
                  Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [← hst, ← hfin, ← hidl]))
    · simp only [hfast, ↓reduceIte]
      exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
  · simp only [h20, ↓reduceIte]
    exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩

/-! ## Arrival of a path probe notice -/

/-- The path probe notice at a named witness: the host clock moves, the rows and
the witness are kept. -/
theorem arrive_probe_due_with {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (pn : fictionet_interface_datagrams.PathNotice)
    (hRel : TcpTopRel mem laws config key s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowsKeptAt mem laws config key s cs) s l h now (.ProbeDue p pn) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ev : CallsEv Msg := .unmatchedPath t (tcpToAddr pn.source) (tcpToAddr pn.destination) pn.tos.val pn.mtu.val
  have harr : (tcpTakes mem).arrive s now (.ProbeDue p pn) = ok (.Done, { s with clock := eff }) := by
    simp only [tcpTakes,
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive,
      hclk, bind_ok, uncurry_apply_pair]
  obtain ⟨hRel', hAt, hOT, hwit⟩ := step_noop_event_with (xs := [.below (.ProbeDue p pn)]) now eff ev hRel heff rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by simp [ev] at h)
    (unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]))
    (by simp [ev, CallsEv.below, tookBelow, tcpReading])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs]) hreads hrows hnb hdue
  exact ⟨.Done, { s with clock := eff }, harr, trivial, Or.inl ⟨[ev], ⟨hRel', rfl, hwit⟩, hAt, hOT, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

theorem arrive_probe_due {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (pn : fictionet_interface_datagrams.PathNotice)
    (hRel : TcpTopRel mem laws config key s l h) :
    ArriveObl mem laws config key s l h now (.ProbeDue p pn) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowsKept
    (arrive_probe_due_with now p pn hRel hreads hrows hnb hdue)

/-! ## Refused host calls -/

theorem call_refused_of_rowsEquiv {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (c : fictionet_interface_streams.tcp.TcpHostCall) (data out : Slice U8)
    (te : fictionet_interface_streams.tcp.TcpError) (err : CallError)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hcall : (tcpHostApi mem).call s now (c, data, out) = ok ((.Refused te, out), s'))
    (heq : TcpRowsEquiv mem s' { s with clock := eff })
    (hmatch : tcpErrorMatches te err) :
    CallObl mem laws config key s l h now (c, data, out) := by
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ask : HostForm.Above := tcpReading.above (ups h) (.call (c, data, out))
  let ev : CallsEv Msg := .hostRefused t ask err
  have hup_ev : List.Forall₂ tcpReading.up
      (ups ([.above (.call (c, data, out)), .up (.answer (.Refused te, out))] : List LayerEv)) ev.up := by
    cases c <;>
      (simp only [ups, ev, ask, tcpReading, CallsEv.up];
       exact .cons (Or.inr ⟨_, err, hmatch, rfl⟩) .nil)
  obtain ⟨hRel1, hAt, hOT⟩ := step_noop_event
    (xs := [.above (.call (c, data, out)), .up (.answer (.Refused te, out))])
    now eff ev hRel heff rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by simp [ev] at h)
    (unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]))
    (by simp [ev, CallsEv.below, tookBelow])
    (by simp [ev, CallsEv.above, tookAbove, ask])
    hup_ev
    (by simp [ev, CallsEv.down, downs])
  exact ⟨(.Refused te, out), s', [ev], hcall, tcpTopRel_of_rowsEquiv heq hRel1, hAt, hOT⟩

theorem tcpHostApi_call_eq {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {now : U64} {c : fictionet_interface_streams.tcp.TcpHostCall}
    {data out out' : Slice U8} {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_call mem s now c data out = ok (ans, s', out')) :
    (tcpHostApi mem).call s now (c, data, out) = ok ((ans, out'), s') := by
  simp [tcpHostApi, h]

/-- `CallObl` for `TcpHostCall.Status` when the slot is absent, has mismatched
generation, or is `Closed`. -/
theorem call_status_refused {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (href : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none ∨
      ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) ∧
        (row.generation ≠ nm.generation ∨ row.incarnation.state = .Closed)) :
    CallObl mem laws config key s l h now (.Status nm, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow Ls := { s with clock := eff }
  obtain ⟨ans, hans, hcases⟩ := host_status_spec laws.rows s1 nm
  have hans_eq : ans = .Refused .ConnectionDoesNotExist := by
    rcases hcases with ⟨row, ho, hgen, hne, -⟩ | ⟨-, heq⟩
    · exfalso
      rcases href with hn | ⟨r', hr', hbad⟩
      · rw [ho] at hn; cases ok_inj hn
      · rw [ho] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
        rcases hbad with hg | hst
        · exact hg hgen
        · exact hne hst
    · exact heq
  subst hans_eq
  have hcall : (tcpHostApi mem).call s now (.Status nm, data, out) =
      ok ((.Refused .ConnectionDoesNotExist, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow Ls) = s1 := rfl
      rw [hs1, hans, bind_ok])
  exact call_refused_of_rowsEquiv now eff (.Status nm) data out .ConnectionDoesNotExist
    .connectionDoesNotExist hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

/-- `CallObl` for `TcpHostCall.Set` when the slot is absent, has mismatched
generation, or is `Closed`. -/
theorem call_set_refused {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (href : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none ∨
      ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) ∧
        (row.generation ≠ nm.generation ∨ row.incarnation.state = .Closed)) :
    CallObl mem laws config key s l h now (.Set nm setting, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow Ls := { s with clock := eff }
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s1.rows nm.row
  cases o with
  | none =>
    have hb := laws.rows.2.2.2 s1.rows nm.row back hmut
    have hcall : (tcpHostApi mem).call s now (.Set nm setting, data, out) =
        ok ((.Refused .ConnectionDoesNotExist, out), s1) :=
      tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow Ls) = s1 := rfl
        rw [hs1]
        simp only [Tcp.host_set, hmut, bind_ok, uncurry_apply_pair, hb])
    exact call_refused_of_rowsEquiv now eff (.Set nm setting) data out .ConnectionDoesNotExist
      .connectionDoesNotExist hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial
  | some row =>
    have hbad : row.generation ≠ nm.generation ∨ row.incarnation.state = .Closed := by
      rcases href with hn | ⟨r', hr', hb⟩
      · rw [ho] at hn; cases ok_inj hn
      · rw [ho] at hr'; obtain rfl := Option.some.inj (ok_inj hr'); exact hb
    have hset : Tcp.host_set mem s1 eff nm setting =
        ok (.Refused .ConnectionDoesNotExist, { s1 with rows := back (some row) }) := by
      unfold Tcp.host_set
      rw [hmut, bind_ok]
      simp only [uncurry_apply_pair]
      cases hst : row.incarnation.state with
      | Closed =>
        simp only [bind_ok, Bool.true_or, ↓reduceIte]
      | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        have hg : row.generation ≠ nm.generation := by
          rcases hbad with h | h
          · exact h
          · rw [hst] at h; cases h
        simp only [bind_ok, Bool.false_or, bne_iff_ne, hg, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have hcall : (tcpHostApi mem).call s now (.Set nm setting, data, out) =
        ok ((.Refused .ConnectionDoesNotExist, out), { s1 with rows := back (some row) }) :=
      tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow Ls) = s1 := rfl
        rw [hs1, hset, bind_ok]; simp only [uncurry_apply_pair])
    obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s1.rows nm.row row back hmut row
    have heq : TcpRowsEquiv mem { s1 with rows := back (some row) } s1 := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt', fun j => ?_⟩
      rw [hrow' j]
      by_cases hjn : j = nm.row
      · subst hjn; simp [ho]
      · simp [hjn]
    exact call_refused_of_rowsEquiv now eff (.Set nm setting) data out .ConnectionDoesNotExist
      .connectionDoesNotExist hRel heff hcall heq trivial

/-! ## Native settings and unchanged row fields -/

/-- ECN SET stores the requested offer for the next handshake. It changes
the wire offer before a SYN is emitted or while the socket is idle. -/
theorem apply_setting_ecn_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (on : Bool) :
    let offer : conn.Ecn := if on then .On else .Off
    let next := { row with settings := { row.settings with offer_ecn := offer } }
    conn.Conn.apply_setting bR bM eR eM row (.Ecn on) =
      if (match row.incarnation.state with
          | .Closed | .Listen => true
          | .SynSent => decide (row.incarnation.send.max = row.incarnation.send.iss)
          | _ => false)
      then conn.Conn.refresh_cold_mask bR bM eR eM {
        next with incarnation := {
          next.incarnation with ecn := { next.incarnation.ecn with enabled := offer } } }
      else ok next := by
  cases row with
  | mk incarnation =>
    cases incarnation with
    | mk state =>
      cases state <;> cases on <;>
        simp [conn.Conn.apply_setting, conn.Conn.set_ecn, bind_ok, uncurry_apply_pair]

/-- Selecting a different congestion algorithm clears its CUBIC history. -/
theorem apply_setting_cubic_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (on : Bool) :
    let algorithm := if on then congestion.Algorithm.Cubic else .Reno
    let changed := match row.settings.algorithm with
      | .Reno => on
      | .Cubic => !on
    let cc := if changed then { cubic := congestion.Cubic.INITIAL } else row.incarnation.cc
    conn.Conn.apply_setting bR bM eR eM row (.Cubic on) =
      conn.Conn.refresh_cold_mask bR bM eR eM
        { row with settings.algorithm := algorithm, incarnation.cc := cc } := by
  cases on <;> cases old : row.settings.algorithm <;>
    simp [conn.Conn.apply_setting, conn.Conn.set_congestion_control, old, bind_ok]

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
  unfold alive.Conn.idle_on
  cases c.incarnation.idle <;> exact ⟨_, rfl⟩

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
          simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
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

private theorem setting_preserves_start_keeping {B E : Type}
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
  unfold alive.Conn.settle_idle
  simp only [lift, bind_ok]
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

private theorem setting_preserves_arm_after_settle {B E : Type}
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

theorem apply_setting_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting)
    (hiss : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val) :
    ∃ c', conn.Conn.apply_setting bR bM eR eM c setting = ok c' ∧ SettingPreserves c c' ∧
      c'.settings.offer_timestamps = (match setting with
        | .Timestamps on => on
        | _ => c.settings.offer_timestamps) ∧
      c'.settings.challenge_limit = (match setting with
        | .ChallengeAckLimit limit => limit
        | _ => c.settings.challenge_limit) ∧
      c'.settings.challenge_interval_ms = (match setting with
        | .ChallengeAckIntervalMs ms => if ms = 0#u64 then 1#u64 else ms
        | _ => c.settings.challenge_interval_ms) := by
  have refreshed {c1 : conn.Conn B E} (frame : SettingPreserves c c1)
      (offer : c1.settings.offer_timestamps = c.settings.offer_timestamps ∧
        c1.settings.challenge_limit = c.settings.challenge_limit ∧
        c1.settings.challenge_interval_ms = c.settings.challenge_interval_ms) :
      ∃ c', conn.Conn.refresh_cold_mask bR bM eR eM c1 = ok c' ∧ SettingPreserves c c' ∧
        c'.settings.offer_timestamps = c.settings.offer_timestamps ∧
        c'.settings.challenge_limit = c.settings.challenge_limit ∧
        c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms := by
    obtain ⟨mask, run, deferred⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM c1
    exact ⟨_, run, settingPreserves_trans frame
      { settingPreserves_refl c1 with cold_deferred := deferred }, offer⟩
  have armAfterSettle {c1 : conn.Conn B E} (frame : SettingPreserves c c1)
      (offer : c1.settings.offer_timestamps = c.settings.offer_timestamps ∧
        c1.settings.challenge_limit = c.settings.challenge_limit ∧
        c1.settings.challenge_interval_ms = c.settings.challenge_interval_ms) :
      ∃ c', (do
        let ready ← alive.Conn.settle_idle bR bM eR eM c1
        alive.Conn.arm_idle bR bM eR eM ready) = ok c' ∧ SettingPreserves c c' ∧
        c'.settings.offer_timestamps = c.settings.offer_timestamps ∧
        c'.settings.challenge_limit = c.settings.challenge_limit ∧
        c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms := by
    obtain ⟨c', operation, preserve, settingsEq⟩ :=
      setting_preserves_arm_after_settle bR bM eR eM c c1 frame hiss
    exact ⟨c', operation, preserve, (congrArg conn.Settings.offer_timestamps settingsEq).trans offer.1,
      (congrArg conn.Settings.challenge_limit settingsEq).trans offer.2.1,
      (congrArg conn.Settings.challenge_interval_ms settingsEq).trans offer.2.2⟩
  cases setting with
  | Nagle on =>
    cases on
    · unfold conn.Conn.apply_setting user.Conn.set_nagle user.Conn.release_nagle
      cases hst : c.incarnation.state <;> simp only [hst, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, ↓reduceIte, bind_ok, uncurry_apply_pair]
      all_goals try split
      all_goals
        refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
        constructor <;> first | rfl | exact hst.symm | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
    · simp only [conn.Conn.apply_setting, user.Conn.set_nagle, ↓reduceIte, bind_ok]
      refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
      constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | R2Ms ms =>
    refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
    constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | R1Ms ms => exact ⟨c, rfl, settingPreserves_refl c, rfl, rfl, rfl⟩
  | UserTimeoutMs ms =>
    unfold conn.Conn.apply_setting alive.Conn.set_user_timeout
    obtain ⟨c1, started, hf, cfg⟩ := setting_preserves_start_keeping bR bM eR eM c
    obtain ⟨_, clamped, _, _⟩ := clamp_idle_ms_spec ms
    dsimp only
    rw [started, bind_ok]
    have offerCfg := And.intro (congrArg conn.Settings.offer_timestamps cfg)
      (And.intro (congrArg conn.Settings.challenge_limit cfg) (congrArg conn.Settings.challenge_interval_ms cfg))
    by_cases disable : c1.settings.user_timeout_ms = seq.FAR <;>
      by_cases outstanding : c1.incarnation.send.max > c1.incarnation.send.una
    all_goals
      simp only [disable, outstanding, ↓reduceIte, bind_ok, uncurry_apply_pair]
      rw [clamped, bind_ok]
      cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
          Bool.false_eq_true, ↓reduceIte] <;>
          exact armAfterSettle (settingPreserves_trans hf (by constructor <;>
            first | rfl | exact hst.symm | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)))
            offerCfg
  | KeepAliveMs ms =>
    unfold conn.Conn.apply_setting alive.Conn.set_keep_alive
    obtain ⟨c1, started, hf, cfg⟩ := setting_preserves_start_keeping bR bM eR eM c
    obtain ⟨_, clamped, _, _⟩ := clamp_idle_ms_spec ms
    dsimp only
    rw [started, bind_ok]
    have offerCfg := And.intro (congrArg conn.Settings.offer_timestamps cfg)
      (And.intro (congrArg conn.Settings.challenge_limit cfg) (congrArg conn.Settings.challenge_interval_ms cfg))
    by_cases disabled : c1.settings.keep_alive_ms = seq.FAR <;> by_cases disable : ms = seq.FAR
    all_goals
      have run := clamped
      try rw [disable] at run
      simp only [disabled, disable, ↓reduceIte, bind_ok, run]
      cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
        Bool.false_eq_true, ↓reduceIte] <;>
        exact armAfterSettle (settingPreserves_trans hf (by constructor <;>
          first | rfl | exact hst.symm | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)))
          offerCfg
  | Reports on =>
    unfold conn.Conn.apply_setting conn.Conn.set_reports
    cases h : c.settings.reports <;> cases on <;>
      simp only [h, bind_ok, Bool.false_and, Bool.true_and, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
      refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩ <;> constructor <;>
      first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩) | intro h; cases h
  | Tos v =>
    unfold conn.Conn.apply_setting conn.Conn.set_tos
    simp only [lift, bind_ok]
    refine refreshed ?_ ⟨rfl, rfl, rfl⟩
    constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | HopLimit limit =>
    unfold conn.Conn.apply_setting conn.Conn.set_hop_limit
    cases limit with
    | Default =>
      dsimp only
      obtain ⟨c', run, frame⟩ := refreshed (c1 := { c with settings.hop_limit := none })
        (by constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)) ⟨rfl, rfl, rfl⟩
      exact ⟨c', by simp [run], frame⟩
    | Set ms =>
      dsimp only
      by_cases zero : ms = 0#u8
      · exact ⟨c, by simp [zero], settingPreserves_refl c, rfl, rfl, rfl⟩
      · obtain ⟨c', run, frame⟩ := refreshed
          (c1 := { c with settings.hop_limit := some ms })
          (by constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)) ⟨rfl, rfl, rfl⟩
        exact ⟨c', by simp [zero, run], frame⟩
  | Timestamps on =>
    unfold conn.Conn.apply_setting
    refine ⟨_, TcpLayerUser.set_timestamps_readback bR bM eR eM c on, ?_, rfl, rfl, rfl⟩
    constructor <;> try first | rfl | exact id | (intro _; exact ⟨rfl, rfl⟩)
    intro hst heq
    have hu : TcpLayerUser.connSynOfferUnsettled c = false := by
      unfold TcpLayerUser.connSynOfferUnsettled
      rw [hst, heq]
      simp
    simp [hu, conn.Conn.send_cold]
  | Ecn on =>
    rw [apply_setting_ecn_readback bR bM eR eM c on]
    dsimp only
    by_cases updateWire : (match c.incarnation.state with
        | .Closed | .Listen => true
        | .SynSent => decide (c.incarnation.send.max = c.incarnation.send.iss)
        | _ => false) = true
    · simp only [updateWire, ↓reduceIte]
      refine refreshed ?_ ⟨rfl, rfl, rfl⟩
      constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
    · simp only [updateWire, ↓reduceIte]
      refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
      constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | AckDelayMs ms =>
    refine ⟨_, (apply_setting_ackDelay_readback bR bM eR eM c ms).1, ?_, rfl, rfl, rfl⟩
    constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | Cubic on =>
    rw [apply_setting_cubic_readback bR bM eR eM c on]
    refine refreshed ?_ ⟨rfl, rfl, rfl⟩
    constructor <;> try first | rfl | exact id | (intros; rfl)
    case active_cubic =>
      cases on <;> cases old : c.settings.algorithm <;> intro active <;>
        first
        | exact ⟨rfl, rfl⟩
        | simp [conn.Conn.cc, congestion.Cubic.INITIAL] at active
  | ChallengeAckLimit limit =>
    refine ⟨_, (apply_setting_challengeLimit_readback bR bM eR eM c limit).1, ?_, rfl, rfl, rfl⟩
    constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | ChallengeAckIntervalMs ms =>
    refine ⟨_, (apply_setting_challengeInterval_readback bR bM eR eM c ms).1, ?_, rfl, rfl, rfl⟩
    constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)

/-- The typed call records exactly the future timestamp offer stored by SET. -/
theorem apply_setting_timestamp_trace {B E M : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting)
    (a : Agreed) (tr : List (Entry M)) (reopened : Bool) (t : Nat) (call : UserCall)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (run : conn.Conn.apply_setting bR bM eR eM row setting = ok row')
    (ask : call.toAsk = tcpSettingAsk setting)
    (before : row.settings.offer_timestamps = tsOfferSetting a tr reopened) :
    row'.settings.offer_timestamps = tsOfferSetting a (tr ++ [.user t call]) reopened := by
  obtain ⟨actual, operation, _, offer, -⟩ := apply_setting_spec bR bM eR eM row setting hiss
  rw [operation] at run
  obtain rfl := ok_inj run
  let pick : UserAsk → Option Bool
    | .setTimestampOffer on => some on
    | _ => none
  have asked := congrArg pick ask
  have native : pick (tcpSettingAsk setting) = match setting with
      | .Timestamps on => some on
      | _ => none := by
    cases setting <;> try rfl
    case KeepAliveMs ms =>
      simp only [tcpSettingAsk]
      split <;> rfl
    case HopLimit limit =>
      cases limit with
      | Default => rfl
      | Set ms =>
        simp only [tcpSettingAsk]
        split <;> rfl
  have logged : tsOfferSetting a (tr ++ [.user t call]) reopened =
      (pick call.toAsk).getD (tsOfferSetting a tr reopened) := by
    cases call <;> simp [tsOfferSetting, lastCall, UserCall.toAsk, pick]
  rw [logged, asked, native, ← before]
  exact offer.trans (by cases setting <;> rfl)

#print axioms witness_of_rowsEquiv
#print axioms tcpTopRel_of_rowsEquiv_with

end TcpLayerTopHandshakeRowSpecs
