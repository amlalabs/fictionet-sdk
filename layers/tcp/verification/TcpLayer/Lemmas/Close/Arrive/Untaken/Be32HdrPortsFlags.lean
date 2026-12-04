import TcpSegmentRfc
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
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUntaken

open TcpLayerScoreboard (ok_of_spec ok_inj bind_ok_inv)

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
    | cons x xs => simp [hv] at h0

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

theorem u32_from_be_bv (a : Std.Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).bv =
      BitVec.ofNat 32 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U32.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 32 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 32 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem u128_from_be_bv (a : Std.Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).bv =
      BitVec.ofNat 128 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U128.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 128 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 128 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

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
    exact matchFourTuple_conn hm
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
    exact False.elim (matchFourTuple_ne_listener hm)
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

theorem be32_hdr_ports_flags (bytes : Slice U8) (h20 : 20 ≤ bytes.length)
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

end TcpLayerTopCloseArriveUntaken
