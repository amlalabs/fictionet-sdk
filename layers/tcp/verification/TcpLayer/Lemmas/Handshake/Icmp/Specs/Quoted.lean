import CodecMeaning
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Errored
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopHandshakeIcmpSpecs: quoted_ends_spec, the icmpQuotedPair and quotedSeq bridge and the quote's disposition -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

/-! ## `quoted_ends_spec` and `icmpQuotedPair` / `quotedSeq` bridge -/

private theorem quoted_ends_loop_spec (orig : Slice U8) (h40 : 40 ≤ orig.val.length)
    (s d : Std.Array U8 16#usize) (at_ : Usize) (hle : at_.val ≤ 16)
    (hs : ∀ j, j < at_.val → s.val[j]? = orig.val[8 + j]?)
    (hd : ∀ j, j < at_.val → d.val[j]? = orig.val[24 + j]?) :
    ∃ s' d' : Std.Array U8 16#usize,
      quoted_ends_loop orig s d at_ = ok (s', d') ∧
      (∀ j, j < 16 → s'.val[j]? = orig.val[8 + j]?) ∧
      (∀ j, j < 16 → d'.val[j]? = orig.val[24 + j]?) := by
  have hwf : ∀ rem (at_ : Usize) (s d : Std.Array U8 16#usize),
      rem = 16 - at_.val → at_.val ≤ 16 →
      (∀ j, j < at_.val → s.val[j]? = orig.val[8 + j]?) →
      (∀ j, j < at_.val → d.val[j]? = orig.val[24 + j]?) →
      ∃ s' d' : Std.Array U8 16#usize,
        quoted_ends_loop orig s d at_ = ok (s', d') ∧
        (∀ j, j < 16 → s'.val[j]? = orig.val[8 + j]?) ∧
        (∀ j, j < 16 → d'.val[j]? = orig.val[24 + j]?) := by
    intro rem
    induction rem with
    | zero =>
      intro at_ s d hrem hle hs hd
      have h16 : at_.val = 16 := by omega
      unfold quoted_ends_loop
      have hnot : ¬ (at_ < 16#usize) := by
        intro h; have : at_.val < (16#usize).val := h; simp at this; omega
      simp only [hnot, ↓reduceIte]
      exact ⟨s, d, rfl, fun j hj => hs j (by omega), fun j hj => hd j (by omega)⟩
    | succ r ih =>
      intro at_ s d hrem hle hs hd
      have hlt : at_ < 16#usize := by
        change at_.val < (16#usize).val; simp; omega
      have hlt_v : at_.val < 16 := by omega
      have hmax40 := usize_max_ge_40
      have hmax_eq := usize_max_eq
      unfold quoted_ends_loop
      simp only [hlt, ↓reduceIte]
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := 8#usize) (y := at_) (by rw [hmax_eq]; simp; omega))
      rw [hi, bind_ok]
      have hiv' : i.val = 8 + at_.val := by simpa using hiv
      obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Slice.index_usize_spec orig i (by simp [Slice.length]; omega))
      rw [hb1, bind_ok]
      obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec s at_ b1 (by simp; omega))
      rw [ha, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := 24#usize) (y := at_) (by rw [hmax_eq]; simp; omega))
      rw [hi2, bind_ok]
      have hi2v' : i2.val = 24 + at_.val := by simpa using hi2v
      obtain ⟨b2, hb2, hb2v⟩ := ok_of_spec (Slice.index_usize_spec orig i2 (by simp [Slice.length]; omega))
      rw [hb2, bind_ok]
      obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Array.update_spec d at_ b2 (by simp; omega))
      rw [ha1, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by rw [hmax_eq]; simp; omega))
      rw [hat1, bind_ok]
      have hat1v' : at1.val = at_.val + 1 := by simpa using hat1v
      apply ih at1 a a1 (by omega) (by omega)
      · intro j hj
        by_cases hje : j = at_.val
        · subst hje
          have hs_len : s.val.length = 16 := by simp
          simp only [hav, Array.set_val_eq, List.getElem?_set_self (by omega : at_.val < s.val.length), hb1v,
            List.getElem?_eq_getElem (by omega : 8 + at_.val < orig.val.length), hiv']
        · simp only [hav, Array.set_val_eq, List.getElem?_set_ne (Ne.symm hje)]
          exact hs j (by omega)
      · intro j hj
        by_cases hje : j = at_.val
        · subst hje
          have hd_len : d.val.length = 16 := by simp
          simp only [ha1v, Array.set_val_eq, List.getElem?_set_self (by omega : at_.val < d.val.length), hb2v,
            List.getElem?_eq_getElem (by omega : 24 + at_.val < orig.val.length), hi2v']
        · simp only [ha1v, Array.set_val_eq, List.getElem?_set_ne (Ne.symm hje)]
          exact hd j (by omega)
  exact hwf (16 - at_.val) at_ s d rfl hle hs hd

private theorem beNat_map_tcpOcts (l : List U8) :
    Wire.beNat ((tcpOcts l).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) =
      (BitVec.fromBEBytes (l.map UScalar.bv)).toNat := by
  have h1 : (tcpOcts l).map (fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = l := by
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [tcpOcts, List.map_cons, List.cons.injEq] at ih ⊢
      refine ⟨?_, ih⟩
      apply UScalar.eq_of_val_eq
      change (BitVec.ofNat 8 x.val).toNat = x.val
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by scalar_tac)
  rw [h1, CodecMeaning.fromBEBytes_toNat]

private theorem u32_from_be_toNat_eq (a : Std.Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).bv =
      BitVec.ofNat 32 (Wire.beNat ((tcpOcts a.val).map fun b => (⟨b.toBitVec⟩ : Wire.Byte))) := by
  rw [beNat_map_tcpOcts]
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U32.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 32 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 32 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem u128_from_be_toNat_eq (a : Std.Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).bv =
      BitVec.ofNat 128 (Wire.beNat ((tcpOcts a.val).map fun b => (⟨b.toBitVec⟩ : Wire.Byte))) := by
  rw [beNat_map_tcpOcts]
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U128.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 128 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 128 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem byteAt_tcpOcts {l : List U8} {i : Nat} (hi : i < l.length) :
    byteAt (tcpOcts l) i = (l[i]'hi).val := by
  unfold byteAt tcpOcts
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some, UInt8.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by scalar_tac)

def quotedNetworkIpv6 : fictionet_proto_tcp.segment.Network → Bool
  | .V4 _ _ => false
  | .V6 _ _ => true

theorem quoted_ends_spec (orig : Slice U8) :
    ∃ o, quoted_ends orig = ok o ∧
      (o = none → orig.val.length <
        if byteAt (tcpOcts orig.val) 0 / 16 = 6 then 40 else 20) ∧
      (∀ src dst, o = some (src, dst) →
        ∃ net, network_of src dst = ok (some net) ∧
          decide (byteAt (tcpOcts orig.val) 0 / 16 = 6) = quotedNetworkIpv6 net) ∧
      ∀ src dst net, o = some (src, dst) → network_of src dst = ok (some net) →
        20 ≤ orig.val.length ∧
        (∀ s d, net = .V4 s d →
          AddressesRoutes.decodeAddress false (((tcpOcts orig.val).drop 12).take 4 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v4 s.bv) ∧
          AddressesRoutes.decodeAddress false (((tcpOcts orig.val).drop 16).take 4 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v4 d.bv)) ∧
        (∀ s d, net = .V6 s d →
          40 ≤ orig.val.length ∧
          AddressesRoutes.decodeAddress true (((tcpOcts orig.val).drop 8).take 16 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v6 s.bv) ∧
          AddressesRoutes.decodeAddress true (((tcpOcts orig.val).drop 24).take 16 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v6 d.bv)) := by
  unfold quoted_ends core.slice.Slice.is_empty
  by_cases hemp : orig.length = 0
  · simp only [hemp, decide_true, ↓reduceIte, bind_ok]
    refine ⟨none, rfl, (fun _ => ?_), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    split <;> decide
  · have hpos : 0 < orig.val.length := by rw [← Slice.length]; omega
    simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    obtain ⟨b0, hb0, hb0_val⟩ := ok_of_spec (Slice.index_usize_spec orig 0#usize (by simpa [Slice.length] using hpos))
    rw [hb0, bind_ok]
    obtain ⟨i1, hi1, hi1_val, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec b0 4#i32 (by decide) (by decide))
    rw [hi1, bind_ok]
    have hversion : i1.val = byteAt (tcpOcts orig.val) 0 / 16 := by
      have hshift : i1.val = b0.val >>> 4 := by simpa using hi1_val
      rw [hshift, Nat.shiftRight_eq_div_pow, byteAt_tcpOcts hpos, hb0_val]
      rfl
    have hv6eq : i1 = 6#u8 ↔ byteAt (tcpOcts orig.val) 0 / 16 = 6 := by
      constructor
      · intro h
        rw [← hversion, h]
        rfl
      · intro h
        apply UScalar.eq_of_val_eq
        rw [hversion, h]
        rfl
    by_cases hv6 : i1 = 6#u8
    · simp only [hv6, ↓reduceIte]
      by_cases h40 : Slice.len orig < 40#usize
      · simp only [h40, ↓reduceIte]
        refine ⟨none, rfl, (fun _ => ?_), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
        rw [ite_eq_left (hv6eq.mp hv6)]
        have hlt : (Slice.len orig).val < (40#usize).val := h40
        simpa [Slice.len_val, Slice.length] using hlt
      · simp only [h40, ↓reduceIte]
        have h40_v : 40 ≤ orig.val.length := by
          have : ¬ (Slice.len orig).val < (40#usize).val := h40
          rw [Slice.len_val, Slice.length] at this; simp at this; omega
        obtain ⟨s1, d1, hloop, hs1, hd1⟩ := quoted_ends_loop_spec orig h40_v
          (Array.repeat 16#usize 0#u8) (Array.repeat 16#usize 0#u8) 0#usize (by simp)
          (fun _ h => by simp at h) (fun _ h => by simp at h)
        rw [hloop, bind_ok]
        refine ⟨some (.V6 s1, .V6 d1), rfl, (fun h => by cases h), ?_, (fun src dst net ho hnet => ?_)⟩
        · rintro _ _ h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V6 (core.num.U128.from_be_bytes s1) (core.num.U128.from_be_bytes d1),
            by simp [network_of, lift, bind_ok],
            decide_eq_true (hv6eq.mp hv6)⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
        subst hnet
        have hs_eq : s1.val = (orig.val.drop 8).take 16 := by
          apply List.ext_getElem?
          intro j
          by_cases hj : j < 16
          · rw [hs1 j hj, List.getElem?_take_of_lt hj, List.getElem?_drop]
          · have hl1 : s1.val.length = 16 := by simp
            have hl2 : ((orig.val.drop 8).take 16).length = 16 := by simp; omega
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        have hd_eq : d1.val = (orig.val.drop 24).take 16 := by
          apply List.ext_getElem?
          intro j
          by_cases hj : j < 16
          · rw [hd1 j hj, List.getElem?_take_of_lt hj, List.getElem?_drop]
          · have hl1 : d1.val.length = 16 := by simp
            have hl2 : ((orig.val.drop 24).take 16).length = 16 := by simp; omega
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        refine ⟨by omega, (fun _ _ h => by cases h), fun s d h => ?_⟩
        obtain ⟨rfl, rfl⟩ := fictionet_proto_tcp.segment.Network.V6.inj h
        have hlen16 : ∀ l : List U8, l.length = 16 →
            ((tcpOcts l).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)).length = 16 := fun l hl => by simp [tcpOcts, hl]
        have hdrop_take : ∀ a b, ((tcpOcts orig.val).drop a).take b = tcpOcts ((orig.val.drop a).take b) := by
          intro a b; simp [tcpOcts, List.map_take, List.map_drop]
        refine ⟨h40_v, ?_, ?_⟩
        · unfold AddressesRoutes.decodeAddress
          rw [hdrop_take, ← hs_eq, ite_eq_left rfl, ite_eq_left (hlen16 s1.val (by simp)),
            ← u128_from_be_toNat_eq s1]
        · unfold AddressesRoutes.decodeAddress
          rw [hdrop_take, ← hd_eq, ite_eq_left rfl, ite_eq_left (hlen16 d1.val (by simp)),
            ← u128_from_be_toNat_eq d1]
    · simp only [hv6, ↓reduceIte]
      by_cases h20 : Slice.len orig < 20#usize
      · simp only [h20, ↓reduceIte]
        refine ⟨none, rfl, (fun _ => ?_), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
        rw [ite_eq_right (fun h => hv6 (hv6eq.mpr h))]
        have hlt : (Slice.len orig).val < (20#usize).val := h20
        simpa [Slice.len_val, Slice.length] using hlt
      · simp only [h20, ↓reduceIte]
        have h20_v : 20 ≤ orig.val.length := by
          have : ¬ (Slice.len orig).val < (20#usize).val := h20
          rw [Slice.len_val, Slice.length] at this; simp at this; omega
        obtain ⟨b12, hb12, hv12⟩ := ok_of_spec (Slice.index_usize_spec orig 12#usize (by simp [Slice.length]; omega))
        obtain ⟨b13, hb13, hv13⟩ := ok_of_spec (Slice.index_usize_spec orig 13#usize (by simp [Slice.length]; omega))
        obtain ⟨b14, hb14, hv14⟩ := ok_of_spec (Slice.index_usize_spec orig 14#usize (by simp [Slice.length]; omega))
        obtain ⟨b15, hb15, hv15⟩ := ok_of_spec (Slice.index_usize_spec orig 15#usize (by simp [Slice.length]; omega))
        obtain ⟨b16, hb16, hv16⟩ := ok_of_spec (Slice.index_usize_spec orig 16#usize (by simp [Slice.length]; omega))
        obtain ⟨b17, hb17, hv17⟩ := ok_of_spec (Slice.index_usize_spec orig 17#usize (by simp [Slice.length]; omega))
        obtain ⟨b18, hb18, hv18⟩ := ok_of_spec (Slice.index_usize_spec orig 18#usize (by simp [Slice.length]; omega))
        obtain ⟨b19, hb19, hv19⟩ := ok_of_spec (Slice.index_usize_spec orig 19#usize (by simp [Slice.length]; omega))
        rw [hb12, bind_ok, hb13, bind_ok, hb14, bind_ok, hb15, bind_ok,
            hb16, bind_ok, hb17, bind_ok, hb18, bind_ok, hb19, bind_ok]
        let s4 := Array.make 4#usize [b12, b13, b14, b15]
        let d4 := Array.make 4#usize [b16, b17, b18, b19]
        refine ⟨some (.V4 s4, .V4 d4), rfl, (fun h => by cases h), ?_, (fun src dst net ho hnet => ?_)⟩
        · rintro _ _ h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V4 (core.num.U32.from_be_bytes s4) (core.num.U32.from_be_bytes d4),
            by simp [network_of, lift, bind_ok],
            decide_eq_false (fun h => hv6 (hv6eq.mpr h))⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
        subst hnet
        have hs_eq : s4.val = (orig.val.drop 12).take 4 := by
          apply List.ext_getElem?
          intro j
          match j with
          | 0 => simp [s4, Array.make, hv12, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 12 < orig.val.length)]
          | 1 => simp [s4, Array.make, hv13, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 13 < orig.val.length)]
          | 2 => simp [s4, Array.make, hv14, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 14 < orig.val.length)]
          | 3 => simp [s4, Array.make, hv15, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 15 < orig.val.length)]
          | k + 4 =>
            rw [List.getElem?_eq_none (by simp [s4, Array.make]), List.getElem?_eq_none (by simp)]
        have hd_eq : d4.val = (orig.val.drop 16).take 4 := by
          apply List.ext_getElem?
          intro j
          match j with
          | 0 => simp [d4, Array.make, hv16, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 16 < orig.val.length)]
          | 1 => simp [d4, Array.make, hv17, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 17 < orig.val.length)]
          | 2 => simp [d4, Array.make, hv18, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 18 < orig.val.length)]
          | 3 => simp [d4, Array.make, hv19, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 19 < orig.val.length)]
          | k + 4 =>
            rw [List.getElem?_eq_none (by simp [d4, Array.make]), List.getElem?_eq_none (by simp)]
        refine ⟨h20_v, fun s d h => ?_, fun _ _ h => by cases h⟩
        obtain ⟨rfl, rfl⟩ := fictionet_proto_tcp.segment.Network.V4.inj h
        have hdrop_take : ∀ a b, ((tcpOcts orig.val).drop a).take b = tcpOcts ((orig.val.drop a).take b) := by
          intro a b; simp [tcpOcts, List.map_take, List.map_drop]
        constructor
        · unfold AddressesRoutes.decodeAddress
          rw [hdrop_take, ← hs_eq, ite_eq_right (by decide), ite_eq_left (by simp [tcpOcts, s4, Array.make]),
            ← u32_from_be_toNat_eq s4]
        · unfold AddressesRoutes.decodeAddress
          rw [hdrop_take, ← hd_eq, ite_eq_right (by decide), ite_eq_left (by simp [tcpOcts, d4, Array.make]),
            ← u32_from_be_toNat_eq d4]

theorem nat_mul_pow2_or_add {x y k : Nat} (hy : y < 2 ^ k) :
    (x * 2 ^ k) ||| y = x * 2 ^ k + y := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  have h1 : (x * 2 ^ k).testBit i = (decide (k ≤ i) && x.testBit (i - k)) := by
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  have h2 : (x * 2 ^ k + y).testBit i = if i < k then y.testBit i else x.testBit (i - k) := by
    rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hy]
  rw [h1, h2]
  by_cases hi : i < k
  · have hge : ¬ k ≤ i := by omega
    simp [hi, hge]
  · have hge : k ≤ i := by omega
    have hy0 : y.testBit i = false :=
      Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hge))
    simp [hi, hge, hy0]

theorem quoted_be16_val (a b : U8) :
    ∃ r : U16,
      (do
        let i3 ← lift (core.convert.num.FromU16U8.from a)
        let i4 ← i3 <<< 8#i32
        let i6 ← lift (core.convert.num.FromU16U8.from b)
        lift (i4 ||| i6)) = ok r ∧
      r.val = a.val * 256 + b.val := by
  simp only [lift, bind_ok]
  have ha_lt : a.val < 256 := by scalar_tac
  have hb_lt : b.val < 256 := by scalar_tac
  have ha : (core.convert.num.FromU16U8.from a).val = a.val := by
    unfold core.convert.num.FromU16U8.from
    change (BitVec.setWidth 16 a.bv).toNat = a.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hb : (core.convert.num.FromU16U8.from b).val = b.val := by
    unfold core.convert.num.FromU16U8.from
    change (BitVec.setWidth 16 b.bv).toNat = b.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from a) 8#i32 (UScalar.size .U16) (by decide) (by decide) rfl)
  rw [hi4, bind_ok]
  refine ⟨i4 ||| core.convert.num.FromU16U8.from b, rfl, ?_⟩
  have hi4_eq : i4.val = a.val * 2 ^ 8 := by
    rw [hi4v, ha]; simp only [UScalar.size_def, UScalarTy.numBits, Nat.shiftLeft_eq]
    have h8 : (8#i32).toNat = 8 := by decide
    rw [h8]; exact Nat.mod_eq_of_lt (by omega)
  rw [UScalar.val_or, hi4_eq, hb, nat_mul_pow2_or_add (k := 8) (by omega)]
  omega

theorem quoted_be32_val (a b c d : U8) :
    ∃ r : U32,
      (do
        let i15 ← lift (core.convert.num.FromU32U8.from a)
        let i16 ← i15 <<< 24#i32
        let i18 ← lift (core.convert.num.FromU32U8.from b)
        let i19 ← i18 <<< 16#i32
        let i20 ← lift (i16 ||| i19)
        let i22 ← lift (core.convert.num.FromU32U8.from c)
        let i23 ← i22 <<< 8#i32
        let i24 ← lift (i20 ||| i23)
        let i26 ← lift (core.convert.num.FromU32U8.from d)
        lift (i24 ||| i26)) = ok r ∧
      r.val = ((a.val * 256 + b.val) * 65536) + (c.val * 256 + d.val) := by
  simp only [lift, bind_ok]
  have ha_lt : a.val < 256 := by scalar_tac
  have hb_lt : b.val < 256 := by scalar_tac
  have hc_lt : c.val < 256 := by scalar_tac
  have hd_lt : d.val < 256 := by scalar_tac
  have hfrom : ∀ x : U8, (core.convert.num.FromU32U8.from x).val = x.val := fun x => by
    have hx : x.val < 256 := by scalar_tac
    unfold core.convert.num.FromU32U8.from
    change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨i16, hi16, hi16v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from a) 24#i32 (UScalar.size .U32) (by decide) (by decide) rfl)
  obtain ⟨i19, hi19, hi19v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from b) 16#i32 (UScalar.size .U32) (by decide) (by decide) rfl)
  obtain ⟨i23, hi23, hi23v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from c) 8#i32 (UScalar.size .U32) (by decide) (by decide) rfl)
  rw [hi16, bind_ok, hi19, bind_ok, hi23, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have h16 : i16.val = a.val * 2 ^ 24 := by
    rw [hi16v, hfrom]; simp only [UScalar.size_def, UScalarTy.numBits, Nat.shiftLeft_eq]
    have h24 : (24#i32).toNat = 24 := by decide
    rw [h24]; exact Nat.mod_eq_of_lt (by omega)
  have h19 : i19.val = b.val * 2 ^ 16 := by
    rw [hi19v, hfrom]; simp only [UScalar.size_def, UScalarTy.numBits, Nat.shiftLeft_eq]
    have h16n : (16#i32).toNat = 16 := by decide
    rw [h16n]; exact Nat.mod_eq_of_lt (by omega)
  have h23 : i23.val = c.val * 2 ^ 8 := by
    rw [hi23v, hfrom]; simp only [UScalar.size_def, UScalarTy.numBits, Nat.shiftLeft_eq]
    have h8n : (8#i32).toNat = 8 := by decide
    rw [h8n]; exact Nat.mod_eq_of_lt (by omega)
  simp only [UScalar.val_or, h16, h19, h23, hfrom]
  have h1 : (a.val * 2 ^ 24) ||| (b.val * 2 ^ 16) = (a.val * 256 + b.val) * 2 ^ 16 := by
    rw [show a.val * 2 ^ 24 = (a.val * 2 ^ 8) <<< 16 by simp [Nat.shiftLeft_eq]; omega,
        show b.val * 2 ^ 16 = b.val <<< 16 by simp [Nat.shiftLeft_eq],
        ← Nat.shiftLeft_or_distrib, nat_mul_pow2_or_add (k := 8) (by omega), Nat.shiftLeft_eq]
    omega

  have h2 : ((a.val * 256 + b.val) * 2 ^ 16) ||| (c.val * 2 ^ 8) = ((a.val * 256 + b.val) * 256 + c.val) * 2 ^ 8 := by
    rw [show (a.val * 256 + b.val) * 2 ^ 16 = ((a.val * 256 + b.val) * 2 ^ 8) <<< 8 by simp [Nat.shiftLeft_eq]; omega,
        show c.val * 2 ^ 8 = c.val <<< 8 by simp [Nat.shiftLeft_eq],
        ← Nat.shiftLeft_or_distrib, nat_mul_pow2_or_add (k := 8) (by omega), Nat.shiftLeft_eq]
    omega
  rw [h1, h2, nat_mul_pow2_or_add (k := 8) (by omega)]
  omega

theorem icmp_quote_ignored_by_connection {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (quotedSeq : U32) (total ihl : U16) (said : icmp.Reading)
    (kind : icmp.reading msg v6 = ok said)
    (ignored : said = .Quench ∨
      ∃ pos, seq.lift_seq row.send.una quotedSeq = ok pos ∧
        (pos < row.send.una ∨ row.send.max ≤ pos)) :
    icmp.Conn.icmp_error_with_quote bR bM eR eM row msg v6 quotedSeq total ihl =
      ok (.Kept, row) := by
  unfold icmp.Conn.icmp_error_with_quote
  rw [kind, bind_ok]
  rcases ignored with rfl | ⟨pos, position, outside⟩
  · simp only [bind_ok, ↓reduceIte]
  · cases said
    case Quench => simp only [bind_ok, ↓reduceIte]
    all_goals
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, position]
      rcases outside with below | atOrAbove
      · rw [ite_eq_left below]
      · by_cases below : pos < row.send.una
        · rw [ite_eq_left below]
        · rw [ite_eq_right below, ite_eq_left atOrAbove]

def icmpQuoteDisposition {B E : Type} (row : conn.Conn B E)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (said : icmp.Reading) :
    icmp.Effect × conn.Conn B E :=
    let abort := match said, row.state with
      | .Hard, .SynSent | .Hard, .SynReceived => true
      | _, _ => false
    let reports :=
      match row.settings.reports with
      | .On =>
        { row.reports with
          icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
          pending := true }
      | .Off => row.reports
    (if abort then .Abort else .Kept,
     { row with
       changed := true
       reports := reports
       incarnation.soft_error := if abort then row.soft_error else some msg })

/-- An ordinary handled ICMP error keeps the connection outside an opening hard error. -/
theorem icmp_quote_disposition_kept {B E : Type} (row : conn.Conn B E)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (said : icmp.Reading)
    (ordinary : said = .Hard ∨ said = .Soft)
    (notOpening : ¬ (said = .Hard ∧ (row.state = .SynSent ∨ row.state = .SynReceived))) :
    icmpQuoteDisposition row msg v6 said =
      (.Kept, { row with
        changed := true
        incarnation.soft_error := some msg
        reports := (icmpQuoteDisposition row msg v6 said).2.reports }) := by
  rcases ordinary with rfl | rfl
  · have noSent : row.state ≠ .SynSent := fun state => notOpening ⟨rfl, Or.inl state⟩
    have noRecv : row.state ≠ .SynReceived := fun state => notOpening ⟨rfl, Or.inr state⟩
    unfold icmpQuoteDisposition
    cases st : row.state
    case SynSent => exact (noSent st).elim
    case SynReceived => exact (noRecv st).elim
    all_goals rfl
  · rfl

#print axioms icmp_quote_disposition_kept

/-- An in-flight error that carries no path limit records its disposition and
queues a report only when reports are enabled. -/
theorem icmp_quote_handled_without_path_reduction {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (quotedSeq : U32) (total ihl : U16) (said : icmp.Reading) (pos : U64)
    (kind : icmp.reading msg v6 = ok said)
    (noMtu : said = .Hard ∨ said = .Soft)
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max) :
    icmp.Conn.icmp_error_with_quote bR bM eR eM row msg v6 quotedSeq total ihl =
      ok (icmpQuoteDisposition row msg v6 said) := by
  have notBelow : ¬ pos < row.send.una := not_lt_of_ge inFlight.1
  have notAfter : ¬ row.send.max ≤ pos := not_le_of_gt inFlight.2
  unfold icmp.Conn.icmp_error_with_quote icmpQuoteDisposition
  rw [kind, bind_ok]
  rcases noMtu with rfl | rfl
  · cases hstate : row.state <;> cases henabled : row.settings.reports <;>
      simp only [hstate, henabled, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        position, notBelow, notAfter]
  · cases henabled : row.settings.reports <;>
      simp only [henabled, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        position, notBelow, notAfter]

theorem icmp_quote_keeps_path_update {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row reduced : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (quotedSeq : U32) (total ihl : U16) (mtu : U32) (pos : U64)
    (kind : icmp.reading msg v6 = ok (.TooBig mtu))
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max)
    (path : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced) :
    ∃ after,
      icmp.Conn.icmp_error_with_quote bR bM eR eM row msg v6 quotedSeq total ihl =
        ok (.Kept, after) ∧
      if reduced.congestion.mss < row.congestion.mss ∧
          reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64 then
        ∃ cwnd : U64,
          cwnd.val = reduced.congestion.cwnd.val * reduced.congestion.mss.val / row.congestion.mss.val ∧
            after = { reduced with incarnation.congestion := { reduced.congestion with cwnd := cwnd } }
      else after = reduced := by
  have notBelow : ¬ pos < row.send.una := not_lt_of_ge inFlight.1
  have notAfter : ¬ row.send.max ≤ pos := not_le_of_gt inFlight.2
  unfold icmp.Conn.icmp_error_with_quote
  simp only [kind, bind_ok, Bool.false_eq_true, ↓reduceIte, position, notBelow, notAfter, path]
  by_cases decrease : reduced.congestion.mss < row.congestion.mss
  · by_cases initial : reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64
    · simp only [decrease, initial, and_self, ↓reduceIte, lift, bind_ok]
      have from64 (x : U64) : (core.convert.num.FromU128U64.from x).val = x.val := by
        change (BitVec.setWidth 128 x.bv).toNat = x.val
        rw [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by have := x.bv.isLt; change x.val < 2 ^ 64 at this; omega)
      have bound (x : U64) : x.val ≤ 2 ^ 64 - 1 := by
        have h := x.bv.isLt
        change x.val < 2 ^ 64 at h
        omega
      have productBound : reduced.congestion.cwnd.val * reduced.congestion.mss.val ≤ U128.max :=
        (Nat.mul_le_mul (bound reduced.congestion.cwnd) (bound reduced.congestion.mss)).trans
          (by rw [U128.max_eq]; decide)
      obtain ⟨product, hproduct, hproductVal⟩ := ok_of_spec (U128.mul_spec
        (x := core.convert.num.FromU128U64.from reduced.congestion.cwnd)
        (y := core.convert.num.FromU128U64.from reduced.congestion.mss) (by simpa only [from64] using productBound))
      have oldPositive : row.congestion.mss.val ≠ 0 := by
        have hlt : reduced.congestion.mss.val < row.congestion.mss.val := decrease
        omega
      obtain ⟨quotient, hquotient, hquotientVal⟩ := UScalar.div_spec product
        (y := core.convert.num.FromU128U64.from row.congestion.mss) (by simpa only [from64] using oldPositive)
      rw [hproduct, bind_ok, hquotient, bind_ok]
      have quotientRead : quotient.val =
          reduced.congestion.cwnd.val * reduced.congestion.mss.val / row.congestion.mss.val := by
        rw [hquotientVal, hproductVal, from64, from64, from64]
      have quotientFit : quotient.val < 2 ^ 64 := by
        have decreases : reduced.congestion.mss.val ≤ row.congestion.mss.val :=
          Nat.le_of_lt (show reduced.congestion.mss.val < row.congestion.mss.val from decrease)
        have hle : quotient.val ≤ reduced.congestion.cwnd.val := by
          rw [quotientRead]
          apply Nat.div_le_of_le_mul
          rw [Nat.mul_comm row.congestion.mss.val]
          exact Nat.mul_le_mul_left _ decreases
        have hbound := bound reduced.congestion.cwnd
        omega
      refine ⟨_, rfl, UScalar.cast .U64 quotient, ?_, rfl⟩
      rw [UScalar.cast_val_eq]
      exact (Nat.mod_eq_of_lt quotientFit).trans quotientRead
    · simp only [decrease, initial, and_false, ↓reduceIte, lift, bind_ok]
      exact ⟨reduced, rfl, rfl⟩
  · simp only [decrease, false_and, ↓reduceIte]
    exact ⟨reduced, rfl, rfl⟩

end TcpLayerTopHandshakeIcmpSpecs
