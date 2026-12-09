import CodecMeaning
import TcpProtoSpec.Progress
import TcpProtoSpec.PathMtuRetry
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
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Errored
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Lemmas.Flight.Mutate
import TcpLayer.Lemmas.Flight.Groups
import TcpLayer.Lemmas.Flight.FinHistory
import TcpLayer.Lemmas.Flight.Repair
import TcpLayer.Lemmas.Flight.Retransmit
import TcpLayer.Lemmas.Flight.RetryFields
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Lemmas.Handshake.Icmp.Specs.QuotedEndsLoop
import TcpLayer.Effect.Tcp.QuotedEnds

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
  simp only [TcpEffect.quoted_ends_eq, core.slice.Slice.is_empty]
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
        obtain ⟨s1, d1, hloop, source, destination⟩ :=
          TcpLayerQuotedEnds.quoted_ends_loop_readback orig h40_v
            (Array.repeat 16#usize 0#u8) (Array.repeat 16#usize 0#u8) 0#usize
        have hs1 := source (fun j hj => by have : j < 0 := hj; omega)
        have hd1 := destination (fun j hj => by have : j < 0 := hj; omega)
        rw [hloop, bind_ok]
        refine ⟨some (.V6 s1, .V6 d1), rfl, (fun h => by cases h), ?_, (fun src dst net ho hnet => ?_)⟩
        · rintro _ _ h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V6 (core.num.U128.from_be_bytes s1) (core.num.U128.from_be_bytes d1),
            by simp [TcpEffect.network_of_eq, lift, bind_ok],
            decide_eq_true (hv6eq.mp hv6)⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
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
            by simp [TcpEffect.network_of_eq, lift, bind_ok],
            decide_eq_false (fun h => hv6 (hv6eq.mpr h))⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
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
  rcases ignored with rfl | ⟨pos, position, outside⟩
  · exact (TcpEffect.icmp_error_with_quote_effect bR bM eR eM row msg v6 quotedSeq total ihl _).mpr
      (.quench kind)
  · by_cases quench : said = .Quench
    · subst quench
      exact (TcpEffect.icmp_error_with_quote_effect bR bM eR eM row msg v6 quotedSeq total ihl _).mpr
        (.quench kind)
    · exact (TcpEffect.icmp_error_with_quote_effect bR bM eR eM row msg v6 quotedSeq total ihl _).mpr
        (.outside kind quench position outside)

/-- An ordinary handled ICMP error keeps the connection outside an opening hard error. -/
theorem icmp_quote_disposition_kept {B E : Type} (row : conn.Conn B E)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (said : icmp.Reading)
    (ordinary : said = .Hard ∨ said = .Soft)
    (notOpening : ¬ (said = .Hard ∧ (row.state = .SynSent ∨ row.state = .SynReceived))) :
    TcpEffect.icmpDisposition row msg v6 said =
      (.Kept, { row with
        changed := true
        incarnation.soft_error := some msg
        reports := (TcpEffect.icmpDisposition row msg v6 said).2.reports }) := by
  rcases ordinary with rfl | rfl
  · have noSent : row.state ≠ .SynSent := fun state => notOpening ⟨rfl, Or.inl state⟩
    have noRecv : row.state ≠ .SynReceived := fun state => notOpening ⟨rfl, Or.inr state⟩
    unfold TcpEffect.icmpDisposition
    cases st : row.incarnation.state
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
      ok (TcpEffect.icmpDisposition row msg v6 said) := by
  exact (TcpEffect.icmp_error_with_quote_effect bR bM eR eM row msg v6 quotedSeq total ihl _).mpr
    (.ordinary kind noMtu position inFlight)

/-- The retry arm can change the flight store and make output owed after the
path update. An unchanged path update leaves the original row in place. -/
structure IcmpPathRowFrame {B E : Type} (row reduced after : conn.Conn B E) : Prop where
  afterShape : after = { reduced with owes := after.owes, flight := after.flight }
  keepsOwed : reduced.owes = true → after.owes = true
  unchanged : reduced = row → after = row

/-- The cut keeps only groups already present and arms FIN from its own packet. -/
structure IcmpPathRepairOrigin {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before : conn.Conn B E) (after : flight.Flight E) : Prop where
  groups : ∀ i, i < after.len.val → ∃ k, k < before.flight.len.val ∧
    TcpLayerTopInv.flightGroupAt law after i = TcpLayerTopInv.flightGroupAt law before.flight k
  activeBounds : after.retry_end ≠ 0#u64 →
    after.retry_at = before.send.una ∧ after.retry_end = before.send.max
  fin : after.retry_fin = true →
    ∃ at_, before.incarnation.send.fin = .Sent at_ ∧ before.incarnation.send.una ≤ at_ ∧
      before.incarnation.send_cold.path_mss.val +
        (UScalar.cast .U64 fictionet_proto_tcp.segment.FIXED_LEN).val < before.flight.fin_packet_len.val

theorem icmp_path_repair_origin {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {textBound : Nat}
    {before : conn.Conn B E} {after : flight.Flight E}
    (flightWf : TcpLayerTopInv.FlightWf law before.flight
      before.send.iss.val before.send.una.val before.send.max.val textBound)
    (maxInRange : before.send.max.val < seq.LIMIT.val)
    (run : flight.Flight.begin_retry eR eM before.flight before.send.una before.send.max
      before.incarnation.agreed.send_mss (TcpEffect.icmpRetryFin before) = ok after) :
    IcmpPathRepairOrigin law before after := by
  obtain ⟨priorGroups, stoppedOrActive⟩ := TcpLayerFlight.flight_begin_retry_origin flightWf maxInRange run
  refine ⟨priorGroups, ?_, ?_⟩
  · intro active
    rcases stoppedOrActive with ⟨cancelled, _⟩ | ⟨start, stop, _⟩
    · exact (active cancelled).elim
    · exact ⟨start, stop⟩
  · intro pending
    have eligible := (TcpEffect.flight_begin_retry_fin_eq run).symm.trans pending
    exact TcpEffect.icmp_retry_fin_facts before eligible

/-- The fixed header and the Timestamp option always carried with data. -/
def flightDataHeaderLen (agreed : TcpProtoSpec.Agreed) : Nat :=
  20 + (if agreed.tsOk then 12 else 0)

/-- Each outstanding byte in a stored group has a physical predecessor at
least as large as the group's payload plus its wire headers. -/
def FlightDataHistory {E Message : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (stored : flight.Flight E) (una : Nat)
    (agreed : TcpProtoSpec.Agreed) (trace : List (TcpProtoSpec.Entry Message)) : Prop :=
  ∀ i pos : Nat, i < stored.len.val → una ≤ pos →
    let group := flightGroupAt law stored i
    group.1 ≤ pos → pos < group.2.1 →
    ∃ packet, TcpProtoSpec.lastTxOf agreed trace (UInt32.ofNat pos) = some packet ∧
      group.2.2 + flightDataHeaderLen agreed ≤ packet.bytes.length

/-- Wire reads that must agree with the stored packet groups and the last FIN
before applying an ICMP path reduction. -/
structure FlightAtWireCut {B E Message : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (agreed : TcpProtoSpec.Agreed) (trace : List (TcpProtoSpec.Entry Message)) : Prop where
  outstanding : ∀ pos : Nat, row.send.una.val ≤ pos → pos < row.send.max.val →
    TcpProtoSpec.outstanding (TcpProtoSpec.sndState agreed (TcpProtoSpec.proj trace)) (UInt32.ofNat pos) = true
  dataLast : FlightDataHistory law row.flight row.send.una.val agreed trace
  finLast : ∀ at_ : U64, row.incarnation.send.fin = .Sent at_ → row.send.una ≤ at_ →
    row.flight.fin_packet_len ≠ 0#u64 →
    ∃ packet, TcpProtoSpec.lastTxOf agreed trace (UInt32.ofNat at_.val) = some packet ∧
      row.flight.fin_packet_len.val = packet.bytes.length

/-- A cleared native flight has no previous packet to relate to the wire log. -/
theorem FlightAtWireCut.of_cleared {B E Message : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {before : flight.Flight E}
    {agreed : TcpProtoSpec.Agreed} {trace : List (TcpProtoSpec.Entry Message)}
    (closed : row.send.una = row.send.max) (cleared : row.flight = TcpEffect.flightCleared before) :
    FlightAtWireCut law row agreed trace := by
  constructor
  · intro pos low high
    rw [closed] at low
    exact (Nat.not_lt_of_ge low high).elim
  · intro i pos indexed
    rw [cleared] at indexed
    change i < 0 at indexed
    exact (Nat.not_lt_zero i indexed).elim
  · intro at_ fin low stored
    rw [cleared] at stored
    exact (stored rfl).elim

/-- An advancing ACK may retire flight groups. The surviving groups and
the outstanding FIN still refer to their preceding physical transmissions. -/
theorem FlightAtWireCut.after_advancing_ack {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {bufferLaw : PoolProofs.Lawful bR bM} {law : PoolProofs.Lawful eR eM}
    {row after : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)} {eceBlock : Bool}
    {inc : Inc Msg} {calls : List (CallsEv Msg)} {recordId : Nat}
    {trace : List (TcpProtoSpec.Entry Msg)}
    {packet : TcpProtoSpec.Rx} {mark : TcpProtoSpec.RecvMore}
    (history : FlightAtWireCut law row inc.agreed trace) (flightWf : RowFlightWf law row)
    (maxInRange : row.send.max.val ≤ seq.LIMIT.val) (advances : row.send.una.val < ack.val)
    (native : arrive.Conn.advance_una_inner bR bM eR eM row ack stamps eceBlock = ok after)
    (matched : RowMatchesInc bufferLaw law calls recordId after inc)
    (receive : entries inc.log = trace ++ [.received packet mark])
    (live : HasFourTuple after.state) (initial : row.send.iss.val ≤ row.send.una.val)
    (span : after.send.max.val - after.send.una.val ≤ 1073741826) :
    FlightAtWireCut law after inc.agreed (trace ++ [.received packet mark]) := by
  have post := TcpLayerArrive.advance_una_inner_flight_post bR bM eR eM row after ack stamps eceBlock native
  obtain ⟨_, _, _, _, flightAck, _⟩ := post.updates
  have origin := TcpLayerFlight.flight_acknowledge_origin flightWf maxInRange flightAck
  have priorUna {pos : Nat} (latest : after.send.una.val ≤ pos) : row.send.una.val ≤ pos := by
    rw [post.una] at latest
    exact advances.le.trans latest
  refine ⟨?_, ?_, ?_⟩
  · intro pos low high
    have issLe : after.send.iss.val ≤ after.send.una.val := by
      rw [post.iss, post.una]
      exact initial.trans advances.le
    obtain ⟨syn, start, finish, _⟩ := matched.snd_sync live (by omega)
    rw [← receive]
    exact TcpLayerTopDataProcPos.outstanding_of_lifted syn start finish (by omega) low high
  · intro i pos indexed current
    dsimp only
    intro low high
    obtain ⟨old, oldIndex, sameGroup⟩ := origin.groups i indexed
    rw [sameGroup] at low high ⊢
    rw [TcpProtoSpec.lastTxOf_snoc]
    exact history.dataLast old pos oldIndex (priorUna current) low high
  · intro at_ lastFin current stored
    rw [origin.finLength] at stored ⊢
    have oldFin : row.send.fin = .Sent at_ := post.fin.symm.trans lastFin
    rw [TcpProtoSpec.lastTxOf_snoc]
    exact history.finLast at_ oldFin (priorUna current) stored

/-- Recording the actual packet preserves last-wire evidence for retained
groups and extends the evidence over its newly transmitted payload. -/
theorem FlightAtWireCut.record_data {B E Message : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {after : flight.Flight E}
    {agreed : TcpProtoSpec.Agreed} {trace : List (TcpProtoSpec.Entry Message)}
    {start finish packetLen : Nat} {packet : TcpProtoSpec.Tx} {mark : TcpProtoSpec.SendMore}
    (history : FlightAtWireCut law row agreed trace)
    (recorded : TcpLayerFlight.FlightRecordPost law row.flight after start finish packetLen)
    (beforeStart : ∀ i, i < row.flight.len.val → (TcpLayerTopInv.flightGroupAt law row.flight i).2.1 ≤ start)
    (wireSend : TcpProtoSpec.streamSend agreed (TcpProtoSpec.proj trace) packet.seg = true)
    (unchanged : ∀ pos : Nat, row.send.una.val ≤ pos → pos < start →
      TcpProtoSpec.occupies packet.seg (UInt32.ofNat pos) = false)
    (occupied : ∀ pos : Nat, start ≤ pos → pos < finish →
      TcpProtoSpec.occupies packet.seg (UInt32.ofNat pos) = true)
    (packetBytes : packetLen + flightDataHeaderLen agreed ≤ packet.bytes.length) :
    FlightDataHistory law after row.send.una.val agreed (trace ++ [.sent packet mark]) := by
  intro i pos indexed fromUna
  dsimp only
  intro low high
  have prior {k : Nat} (oldIndex : k < row.flight.len.val)
      (lower : (TcpLayerTopInv.flightGroupAt law row.flight k).1 ≤ pos)
      (higher : pos < (TcpLayerTopInv.flightGroupAt law row.flight k).2.1)
      (sameLength : (TcpLayerTopInv.flightGroupAt law after i).2.2 =
        (TcpLayerTopInv.flightGroupAt law row.flight k).2.2) :
      ∃ latest, TcpProtoSpec.lastTxOf agreed (trace ++ [TcpProtoSpec.Entry.sent packet mark])
          (UInt32.ofNat pos) = some latest ∧
        (TcpLayerTopInv.flightGroupAt law after i).2.2 +
          flightDataHeaderLen agreed ≤ latest.bytes.length := by
    obtain ⟨latest, last, length⟩ := history.dataLast k pos oldIndex fromUna lower higher
    have oldPosition := higher.trans_le (beforeStart k oldIndex)
    refine ⟨latest, ?_, by rwa [sameLength]⟩
    rw [TcpProtoSpec.lastTxOf_snoc]
    dsimp only
    simpa only [unchanged pos fromUna oldPosition, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using last
  have newlySent (fromStart : start ≤ pos) (beforeFinish : pos < finish)
      (sameLength : (TcpLayerTopInv.flightGroupAt law after i).2.2 = packetLen) :
      ∃ latest, TcpProtoSpec.lastTxOf agreed (trace ++ [TcpProtoSpec.Entry.sent packet mark])
          (UInt32.ofNat pos) = some latest ∧
        (TcpLayerTopInv.flightGroupAt law after i).2.2 +
          flightDataHeaderLen agreed ≤ latest.bytes.length := by
    refine ⟨packet, ?_, by rwa [sameLength]⟩
    rw [TcpProtoSpec.lastTxOf_snoc]
    dsimp only
    rw [wireSend, occupied pos fromStart beforeFinish]
    rfl
  rcases recorded.group_origin i indexed with
    ⟨old, oldIndex, trimmed, sameEnd, sameLength⟩ |
    ⟨old, oldIndex, sameStart, endsAtStart, endsAtFinish, sameLength, size⟩ | direct
  · exact prior oldIndex (trimmed.trans low) (sameEnd ▸ high) sameLength
  · by_cases before : pos < start
    · exact prior oldIndex (sameStart ▸ low) (endsAtStart ▸ before) sameLength
    · exact newlySent (Nat.le_of_not_gt before) (endsAtFinish ▸ high) size
  · rw [direct] at low high
    exact newlySent low high (congrArg (fun group : Nat × Nat × Nat => group.2.2) direct)

/-- Replacing a transmitted packet updates the wire predecessor of bytes in
that transmission. A retained prefix or suffix keeps its own last packet. -/
theorem FlightAtWireCut.replace_packet_data {B E Message : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {after : flight.Flight E}
    {agreed : TcpProtoSpec.Agreed} {trace : List (TcpProtoSpec.Entry Message)}
    {start finish : Nat} {packet : TcpProtoSpec.Tx} {mark : TcpProtoSpec.SendMore}
    (history : FlightAtWireCut law row agreed trace)
    (origin : TcpLayerFlight.PacketReplacementOrigin law row.flight after start finish)
    (wireSend : TcpProtoSpec.streamSend agreed (TcpProtoSpec.proj trace) packet.seg = true)
    (coverage : ∀ i pos, i < after.len.val → row.send.una.val ≤ pos →
      (flightGroupAt law after i).1 ≤ pos → pos < (flightGroupAt law after i).2.1 →
      TcpProtoSpec.occupies packet.seg (UInt32.ofNat pos) = decide (start ≤ pos ∧ pos < finish))
    (packetBytes : finish - start + flightDataHeaderLen agreed ≤ packet.bytes.length) :
    FlightDataHistory law after row.send.una.val agreed (trace ++ [.sent packet mark]) := by
  intro i pos current fromUna
  dsimp only
  intro low high
  have atPosition := coverage i pos current fromUna low high
  rcases origin i pos current low high with ⟨startLe, endLt, length⟩ | ⟨outside, old, oldIndex, startLe, endLt, length⟩
  · refine ⟨packet, ?_, by omega⟩
    have covered : decide (start ≤ pos ∧ pos < finish) = true := decide_eq_true ⟨startLe, endLt⟩
    rw [TcpProtoSpec.lastTxOf_snoc]
    simp only [wireSend, atPosition, covered, Bool.and_self, ↓reduceIte]
  · obtain ⟨prior, latest, oldLength⟩ := history.dataLast old pos oldIndex fromUna startLe endLt
    have unoccupied : ¬ (start ≤ pos ∧ pos < finish) := by omega
    refine ⟨prior, ?_, by omega⟩
    rw [TcpProtoSpec.lastTxOf_snoc]
    simpa only [atPosition, decide_eq_false unoccupied, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte] using latest

/-- The actual selected data retry updates the last physical packet over
exactly the sequence interval it repairs. -/
theorem FlightAtWireCut.path_retry_data {B E Message : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {after : flight.Flight E}
    {agreed : TcpProtoSpec.Agreed} {trace : List (TcpProtoSpec.Entry Message)}
    {plan : output.Plan} {packet : TcpProtoSpec.Tx} {mark : TcpProtoSpec.SendMore} {wireEnd : Nat}
    (history : FlightAtWireCut law row agreed trace) (wf : RowFlightWf law row)
    (maxInRange : row.send.max.val < seq.LIMIT.val) (room : row.send.max.val - row.send.una.val ≤ 1073741826)
    (noResend : row.incarnation.resend = .No)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (positive : 0 < plan.text.val) (sent : TcpEffect.SentRepairRun eR eM row plan after)
    (wireSend : TcpProtoSpec.streamSend agreed (TcpProtoSpec.proj trace) packet.seg = true)
    (wireSeq : packet.seg.header.seq = UInt32.ofNat plan.seq.val)
    (wireLen : packet.seg.segLen = wireEnd - plan.seq.val)
    (wireWidth : wireEnd - plan.seq.val < 2147483648)
    (wireExtent : wireEnd = plan.seq.val + plan.text.val ∨
      (plan.seq.val + plan.text.val ≤ wireEnd ∧ textStart row + row.send_buffer.len.val ≤
        plan.seq.val + plan.text.val))
    (packetBytes : plan.text.val + flightDataHeaderLen agreed ≤ packet.bytes.length) :
    FlightDataHistory law after row.send.una.val agreed (trace ++ [.sent packet mark]) := by
  have origin :=
    TcpLayerFlight.sent_path_retry_packet_origin wf maxInRange (by omega) noResend chosen positive sent
  obtain ⟨_, _, afterUna, _, _, withinMax, _⟩ := TcpLayerFlight.plan_path_retry_some_pure chosen
  refine history.replace_packet_data origin wireSend ?_ (by omega)
  intro i pos present fromUna low high
  have location := origin i pos present low high
  have beforeMax : pos < row.send.max.val := by
    rcases location with ⟨_, newEnd, _⟩ | ⟨_, old, oldIndex, _, oldEnd, _⟩
    · exact newEnd.trans_le withinMax
    · obtain ⟨_, _, _, _, maxBound, _⟩ := wf.groups_wf old oldIndex
      exact oldEnd.trans_le maxBound
  have seqWithin : plan.seq.val ≤ row.send.max.val :=
    (Nat.le_add_right _ _).trans withinMax
  rw [TcpLayerTopDataProcPos.occupies_of_lifted_window packet.seg wireSeq wireLen room wireWidth
    afterUna seqWithin fromUna beforeMax]
  rcases wireExtent with exactData | ⟨coversData, finAfterText⟩
  · rw [exactData]
  · have isData : pos < plan.seq.val + plan.text.val := by
      rcases location with ⟨_, newEnd, _⟩ | ⟨_, old, oldIndex, _, oldEnd, _⟩
      · exact newEnd
      · obtain ⟨_, _, _, _, _, textBound⟩ := wf.groups_wf old oldIndex
        exact oldEnd.trans_le (textBound.trans finAfterText)
    have onWire := isData.trans_le coversData
    simp only [isData, onWire, and_true]

/-- Recording FIN binds the stored length to the wire packet at its own
sequence position, including when the packet also carried data. -/
theorem flight_record_fin_wire_history {E Message : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {before after : flight.Flight E} {packetLen at_ : U64} {repair : Bool}
    {agreed : TcpProtoSpec.Agreed} {trace : List (TcpProtoSpec.Entry Message)}
    {packet : TcpProtoSpec.Tx} {mark : TcpProtoSpec.SendMore}
    (recorded : flight.Flight.record_fin eR eM before packetLen repair = ok after)
    (configured : after.capacity ≠ 0#usize)
    (wireSend : TcpProtoSpec.streamSend agreed (TcpProtoSpec.proj trace) packet.seg = true)
    (occupied : TcpProtoSpec.occupies packet.seg (UInt32.ofNat at_.val) = true)
    (packetBytes : packetLen.val = packet.bytes.length) :
    TcpProtoSpec.lastTxOf agreed (trace ++ [TcpProtoSpec.Entry.sent packet mark])
      (UInt32.ofNat at_.val) = some packet ∧ after.fin_packet_len.val = packet.bytes.length := by
  have fin := TcpLayerFlight.flight_record_fin_history recorded configured
  refine ⟨?_, by rw [fin.packetLength]; exact packetBytes⟩
  rw [TcpProtoSpec.lastTxOf_snoc]
  dsimp only
  rw [wireSend, occupied]
  rfl

theorem IcmpPathRepairOrigin.data_cut {B E Message : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before : conn.Conn B E} {after : flight.Flight E}
    {agreed : TcpProtoSpec.Agreed} {trace : List (TcpProtoSpec.Entry Message)}
    (origin : IcmpPathRepairOrigin law before after) (history : FlightAtWireCut law before agreed trace)
    {i pos limit : Nat} (indexed : i < after.len.val)
    (fromUna : before.send.una.val ≤ pos) (beforeMax : pos < before.send.max.val)
    (inGroup : (TcpLayerTopInv.flightGroupAt law after i).1 ≤ pos)
    (beforeGroupEnd : pos < (TcpLayerTopInv.flightGroupAt law after i).2.1)
    (large : limit < (TcpLayerTopInv.flightGroupAt law after i).2.2 +
      flightDataHeaderLen agreed)
    (time : Nat) (error : TcpProtoSpec.IcmpError Message) :
    TcpProtoSpec.PathMtuRetryCut agreed
      ((trace ++ [TcpProtoSpec.Entry.icmp time error, TcpProtoSpec.Entry.wire (.pathMtuReduced time limit)]).take (trace.length + 1))
      (UInt32.ofNat pos) limit := by
  obtain ⟨old, oldIndex, group⟩ := origin.groups i indexed
  rw [group] at inGroup beforeGroupEnd large
  obtain ⟨packet, last, length⟩ := history.dataLast old pos oldIndex fromUna inGroup beforeGroupEnd
  have cut : TcpProtoSpec.PathMtuRetryCut agreed trace (UInt32.ofNat pos) limit :=
    ⟨history.outstanding pos fromUna beforeMax, packet, last, by omega⟩
  exact TcpProtoSpec.pathMtuRetryCut_after_icmp cut time error

theorem IcmpPathRepairOrigin.fin_cut {B E Message : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before : conn.Conn B E} {after : flight.Flight E}
    {agreed : TcpProtoSpec.Agreed} {trace : List (TcpProtoSpec.Entry Message)}
    (origin : IcmpPathRepairOrigin law before after) (history : FlightAtWireCut law before agreed trace)
    (pending : after.retry_fin = true) {limit : Nat}
    (budget : limit ≤ before.incarnation.send_cold.path_mss.val +
      (UScalar.cast .U64 fictionet_proto_tcp.segment.FIXED_LEN).val)
    (finBelowMax : ∀ at_, before.incarnation.send.fin = .Sent at_ → at_.val < before.send.max.val)
    (time : Nat) (error : TcpProtoSpec.IcmpError Message) :
    ∃ at_, before.incarnation.send.fin = .Sent at_ ∧
      TcpProtoSpec.PathMtuRetryCut agreed
        ((trace ++ [TcpProtoSpec.Entry.icmp time error, TcpProtoSpec.Entry.wire (.pathMtuReduced time limit)]).take (trace.length + 1))
        (UInt32.ofNat at_.val) limit := by
  obtain ⟨at_, fin, outstanding, oversized⟩ := origin.fin pending
  have stored : before.flight.fin_packet_len ≠ 0#u64 := by
    intro zero
    rw [zero] at oversized
    exact (Nat.not_lt_zero _ oversized).elim
  obtain ⟨packet, last, length⟩ := history.finLast at_ fin outstanding stored
  have cut : TcpProtoSpec.PathMtuRetryCut agreed trace (UInt32.ofNat at_.val) limit :=
    ⟨history.outstanding at_.val outstanding (finBelowMax at_ fin), packet, last, by omega⟩
  exact ⟨at_, fin, TcpProtoSpec.pathMtuRetryCut_after_icmp cut time error⟩

theorem icmp_quote_keeps_path_update {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {law : PoolProofs.Lawful eR eM} {textBound : Nat}
    (row reduced : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (quotedSeq : U32) (total ihl : U16) (mtu : U32) (pos : U64)
    (kind : icmp.reading msg v6 = ok (.TooBig mtu))
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max)
    (path : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (flightWf : TcpLayerTopInv.FlightWf law reduced.flight
      reduced.send.iss.val reduced.send.una.val reduced.send.max.val textBound)
    (maxInRange : reduced.send.max.val < seq.LIMIT.val) :
    ∃ after, TcpEffect.IcmpErrorWithQuoteRun bR bM eR eM row msg v6 quotedSeq total ihl (.Kept, after) ∧
      IcmpPathRowFrame row reduced after ∧
      TcpLayerTopInv.FlightWf law after.flight
        after.send.iss.val after.send.una.val after.send.max.val textBound := by
  by_cases retry : reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
      reduced.incarnation.send.iss < reduced.incarnation.send.una
  · obtain ⟨lowered, synced⟩ := retry
    obtain ⟨updated, beginRetry, wellFormed⟩ := TcpLayerFlight.flight_begin_retry_total flightWf maxInRange
      reduced.send.una reduced.send.max reduced.incarnation.agreed.send_mss (TcpEffect.icmpRetryFin reduced)
      (Nat.le_refl _) (fun _ => synced)
      (fun eligible => flightWf.fin_storage (Or.inl (TcpEffect.icmp_retry_fin_has_history reduced eligible)))
    refine ⟨{ reduced with owes := true, flight := updated },
      .tooBigRetry kind position inFlight path lowered synced beginRetry,
      ⟨rfl, fun _ => rfl, ?_⟩, wellFormed⟩
    intro same
    rw [same] at lowered
    exact (Nat.lt_irrefl _ lowered).elim
  · exact ⟨reduced, .tooBig kind position inFlight path retry, ⟨rfl, id, id⟩, flightWf⟩

end TcpLayerTopHandshakeIcmpSpecs
