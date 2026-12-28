import Endpoints
import TcpProtoSpec.Replies
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

/-- Boolean indicator for `conn.Scaling = .On`. -/
abbrev scalingIsOn : conn.Scaling → Bool | .On => true | .Off => false
/-- Boolean indicator for `conn.Sack = .On`. -/
abbrev sackIsOn : conn.Sack → Bool | .On => true | .Off => false
section ValidTraceAndReopen

/-! ## Section 1: `ValidTraceUntimed` & Reopen Discharges -/

def zeroKey : Std.Array U8 32#usize :=
  Std.Array.make 32#usize
    [ 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8 ]

def oneKey : Std.Array U8 32#usize :=
  Std.Array.make 32#usize
    [ 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8 ]

private theorem key_word_zeroKey_at (off : Usize) (h : off.val + 7 < 32) :
    fictionet_core.siphash.key_word zeroKey off = ok 0#u64 := by
  have hnb : 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hzero_el : ∀ k : Fin 32, zeroKey.val[k.val]'(by show k.val < 32; exact k.isLt) = 0#u8 := by decide
  have hidx : ∀ (i : Usize), i.val < 32 → Array.index_usize zeroKey i = ok 0#u8 := by
    intro i hi
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Array.index_usize_spec zeroKey i (by simpa using hi))
    rw [hv, hveq]
    exact congrArg ok (hzero_el ⟨i.val, hi⟩)
  have hstep : ∀ (k : Usize), k.val ≤ 7 → ∃ i : Usize, off + k = ok i ∧ i.val = off.val + k.val := by
    intro k hk
    obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := off) (y := k) (by
      simp only [UScalar.max, UScalarTy.numBits]; omega))
    exact ⟨i, hi, add_ok off k i hi⟩
  have h1u : (1#usize : Usize).val = 1 := rfl
  have h2u : (2#usize : Usize).val = 2 := rfl
  have h3u : (3#usize : Usize).val = 3 := rfl
  have h4u : (4#usize : Usize).val = 4 := rfl
  have h5u : (5#usize : Usize).val = 5 := rfl
  have h6u : (6#usize : Usize).val = 6 := rfl
  have h7u : (7#usize : Usize).val = 7 := rfl
  unfold fictionet_core.siphash.key_word
  rw [hidx off (by omega), bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := hstep 1#usize (by decide)
  rw [hi1, bind_ok, hidx i1 (by omega), bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := hstep 2#usize (by decide)
  rw [hi3, bind_ok, hidx i3 (by omega), bind_ok]
  obtain ⟨i5, hi5, hi5v⟩ := hstep 3#usize (by decide)
  rw [hi5, bind_ok, hidx i5 (by omega), bind_ok]
  obtain ⟨i7, hi7, hi7v⟩ := hstep 4#usize (by decide)
  rw [hi7, bind_ok, hidx i7 (by omega), bind_ok]
  obtain ⟨i9, hi9, hi9v⟩ := hstep 5#usize (by decide)
  rw [hi9, bind_ok, hidx i9 (by omega), bind_ok]
  obtain ⟨i11, hi11, hi11v⟩ := hstep 6#usize (by decide)
  rw [hi11, bind_ok, hidx i11 (by omega), bind_ok]
  obtain ⟨i13, hi13, hi13v⟩ := hstep 7#usize (by decide)
  rw [hi13, bind_ok, hidx i13 (by omega), bind_ok]
  rfl

theorem key_word_oneKey_pos (off : Usize) (h1 : 1 ≤ off.val) (h2 : off.val + 7 < 32) :
    fictionet_core.siphash.key_word oneKey off = ok 0#u64 := by
  have hnb : 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have h1u : (1#usize : Usize).val = 1 := rfl
  have h2u : (2#usize : Usize).val = 2 := rfl
  have h3u : (3#usize : Usize).val = 3 := rfl
  have h4u : (4#usize : Usize).val = 4 := rfl
  have h5u : (5#usize : Usize).val = 5 := rfl
  have h6u : (6#usize : Usize).val = 6 := rfl
  have h7u : (7#usize : Usize).val = 7 := rfl
  have hone_el : ∀ k : Fin 32, 1 ≤ k.val → oneKey.val[k.val]'(by show k.val < 32; exact k.isLt) = 0#u8 := by decide
  have hidx_pos : ∀ (i : Usize), 1 ≤ i.val → i.val < 32 → Array.index_usize oneKey i = ok 0#u8 := by
    intro i ha hb
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Array.index_usize_spec oneKey i (by simpa using hb))
    rw [hv, hveq]
    exact congrArg ok (hone_el ⟨i.val, hb⟩ ha)
  have hstep : ∀ (k : Usize), k.val ≤ 7 → ∃ i : Usize, off + k = ok i ∧ i.val = off.val + k.val := by
    intro k hk
    obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := off) (y := k) (by
      simp only [UScalar.max, UScalarTy.numBits]; omega))
    exact ⟨i, hi, add_ok off k i hi⟩
  unfold fictionet_core.siphash.key_word
  rw [hidx_pos off (by omega) (by omega), bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := hstep 1#usize (by decide)
  rw [hi1, bind_ok, hidx_pos i1 (by omega) (by omega), bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := hstep 2#usize (by decide)
  rw [hi3, bind_ok, hidx_pos i3 (by omega) (by omega), bind_ok]
  obtain ⟨i5, hi5, hi5v⟩ := hstep 3#usize (by decide)
  rw [hi5, bind_ok, hidx_pos i5 (by omega) (by omega), bind_ok]
  obtain ⟨i7, hi7, hi7v⟩ := hstep 4#usize (by decide)
  rw [hi7, bind_ok, hidx_pos i7 (by omega) (by omega), bind_ok]
  obtain ⟨i9, hi9, hi9v⟩ := hstep 5#usize (by decide)
  rw [hi9, bind_ok, hidx_pos i9 (by omega) (by omega), bind_ok]
  obtain ⟨i11, hi11, hi11v⟩ := hstep 6#usize (by decide)
  rw [hi11, bind_ok, hidx_pos i11 (by omega) (by omega), bind_ok]
  obtain ⟨i13, hi13, hi13v⟩ := hstep 7#usize (by decide)
  rw [hi13, bind_ok, hidx_pos i13 (by omega) (by omega), bind_ok]
  rfl

theorem fold_key_zeroKey : fictionet_core.siphash.fold_key zeroKey = ok (0#u64, 0#u64) := by
  unfold fictionet_core.siphash.fold_key
  rw [key_word_zeroKey_at 0#usize (by decide), bind_ok,
    key_word_zeroKey_at 8#usize (by decide), bind_ok,
    key_word_zeroKey_at 16#usize (by decide), bind_ok,
    key_word_zeroKey_at 24#usize (by decide), bind_ok]
  simp only [lift, bind_ok]
  rfl

private def sipInitPure (k0 k1 : U64) : fictionet_core.siphash.State :=
  { v0 := fictionet_core.siphash.IV0 ^^^ k0
    v1 := fictionet_core.siphash.IV1 ^^^ k1
    v2 := fictionet_core.siphash.IV2 ^^^ k0
    v3 := fictionet_core.siphash.IV3 ^^^ k1 }

private def sipRoundPure (s : fictionet_core.siphash.State) : fictionet_core.siphash.State :=
  let i := core.num.U64.wrapping_add s.v0 s.v1
  let i1 := core.num.U64.rotate_left s.v1 13#u32
  let i2 := i1 ^^^ i
  let i3 := core.num.U64.rotate_left i 32#u32
  let i4 := core.num.U64.wrapping_add s.v2 s.v3
  let i5 := core.num.U64.rotate_left s.v3 16#u32
  let i6 := i5 ^^^ i4
  let i7 := core.num.U64.wrapping_add i3 i6
  let i8 := core.num.U64.rotate_left i6 21#u32
  let i9 := i8 ^^^ i7
  let i10 := core.num.U64.wrapping_add i4 i2
  let i11 := core.num.U64.rotate_left i2 17#u32
  let i12 := i11 ^^^ i10
  let i13 := core.num.U64.rotate_left i10 32#u32
  { v0 := i7, v1 := i12, v2 := i13, v3 := i9 }

private def sipCompressPure (s : fictionet_core.siphash.State) (m : U64) : fictionet_core.siphash.State :=
  let s1 := sipRoundPure { s with v3 := s.v3 ^^^ m }
  let s2 := sipRoundPure s1
  { s2 with v0 := s2.v0 ^^^ m }

private def sipFinalizePure (s : fictionet_core.siphash.State) : U64 :=
  let s1 := sipRoundPure { s with v2 := s.v2 ^^^ 255#u64 }
  let s2 := sipRoundPure s1
  let s3 := sipRoundPure s2
  let s4 := sipRoundPure s3
  ((s4.v0 ^^^ s4.v1) ^^^ s4.v2) ^^^ s4.v3

def sipHash24_2blocksPure (k0 k1 m0 m1 : U64) : U64 :=
  sipFinalizePure (sipCompressPure (sipCompressPure (sipInitPure k0 k1) m0) m1)

private theorem siphash_init_eq (k0 k1 : U64) :
    fictionet_core.siphash.init k0 k1 = ok (sipInitPure k0 k1) := by
  unfold fictionet_core.siphash.init sipInitPure; simp only [lift, bind_ok]

private theorem siphash_round_eq (s : fictionet_core.siphash.State) :
    fictionet_core.siphash.sip_round s = ok (sipRoundPure s) := by
  unfold fictionet_core.siphash.sip_round sipRoundPure; simp only [lift, bind_ok]

private theorem siphash_compress_eq (s : fictionet_core.siphash.State) (m : U64) :
    fictionet_core.siphash.compress s m = ok (sipCompressPure s m) := by
  unfold fictionet_core.siphash.compress sipCompressPure
  simp only [lift, bind_ok, siphash_round_eq]

private theorem siphash_finalize_eq (s : fictionet_core.siphash.State) :
    fictionet_core.siphash.finalize s = ok (sipFinalizePure s) := by
  unfold fictionet_core.siphash.finalize sipFinalizePure
  simp only [lift, bind_ok, siphash_round_eq]

theorem siphash24_2blocks_eq (k0 k1 m0 m1 : U64) :
    fictionet_core.siphash.siphash24_2blocks k0 k1 m0 m1 = ok (sipHash24_2blocksPure k0 k1 m0 m1) := by
  unfold fictionet_core.siphash.siphash24_2blocks sipHash24_2blocksPure
  rw [siphash_init_eq, bind_ok, siphash_compress_eq, bind_ok, siphash_compress_eq, bind_ok,
    siphash_finalize_eq]

theorem tcpCoreAddrOf_v4_zero :
    tcpCoreAddrOf (.v4 0#32) = .V4 (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]) := by
  unfold tcpCoreAddrOf
  dsimp only
  congr 1
  apply Aeneas.Std.Array.ext
  unfold core.num.U32.to_be_bytes
  rw [Std.Array.from_val]
  have hbe : (0#32 : BitVec 32).toBEBytes = [0#8, 0#8, 0#8, 0#8] := by
    have hlen : (0#32 : BitVec 32).toBEBytes.length = 4 := by
      simp [BitVec.toBEBytes, BitVec.toLEBytes]
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    have hi4 : i < 4 := by simpa using hi2
    have h4 : ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8))[i] = 0#8 := by
      rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
    rw [h4]
    apply BitVec.eq_of_getElem_eq
    intro k hk
    have hget_be : (0#32 : BitVec 32).toBEBytes[i]'hi1 =
        (0#32 : BitVec 32).toLEBytes[(0#32 : BitVec 32).toLEBytes.length - 1 - i]'(by
          simp [BitVec.toLEBytes]; omega) := by
      simp only [BitVec.toBEBytes, List.getElem_reverse]
    rw [hget_be]
    have hget := BitVec.toLEBytes_getElem!_testBit (0#32 : BitVec 32)
      ((0#32 : BitVec 32).toLEBytes.length - 1 - i) k hk
    rw [List.Inhabited_getElem_eq_getElem!]
    · have h0_zero : ((0#32 : BitVec 32))[8 * ((0#32 : BitVec 32).toLEBytes.length - 1 - i) + k]! = false := by
        rw [BitVec.getElem!_eq_testBit_toNat]
        have hv0 : (0#32 : BitVec 32).toNat = 0 := rfl
        rw [hv0, Nat.zero_testBit]
      have hrhs : (0#8 : BitVec 8)[k] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        have hv0 : (0#8 : BitVec 8).toNat = 0 := rfl
        rw [hv0, Nat.zero_testBit]
      rw [hrhs, BitVec.getElem_eq_testBit_toNat]
      simpa [Byte.testBit] using hget.trans h0_zero
    · simp [BitVec.toLEBytes]; omega
  have h0 : (@UScalar.mk UScalarTy.U8 0#8) = 0#u8 := (UScalar.eq_equiv_bv_eq _ _).mpr rfl
  change (0#32 : BitVec 32).toBEBytes.map (@UScalar.mk UScalarTy.U8) = [0#u8, 0#u8, 0#u8, 0#u8]
  rw [hbe]
  simp only [List.map_cons, List.map_nil, h0]

theorem tcpIsnOffset_eq_of_ok (key : Std.Array U8 32#usize) (lp : UInt16) (v : U32)
    (h : fictionet_core.endpoints.isn_hash key (tcpCoreAddrOf (.v4 0#32)) (UScalar.mk lp.toBitVec)
      (tcpCoreAddrOf (.v4 0#32)) (UScalar.mk (0 : UInt16).toBitVec) = ok v) :
    tcpIsnOffset key (.ipv4 0#32 0#32) lp 0 = v.val := by
  unfold tcpIsnOffset
  dsimp only
  have hex : ∃ u, fictionet_core.endpoints.isn_hash key (tcpCoreAddrOf (.v4 0#32)) (UScalar.mk lp.toBitVec)
      (tcpCoreAddrOf (.v4 0#32)) (UScalar.mk (0 : UInt16).toBitVec) = ok u := ⟨v, h⟩
  rw [dite_eq_left hex]
  have hch := Classical.choose_spec hex
  have heq : Classical.choose hex = v := ok_inj (hch.symm.trans h)
  rw [heq]

private structure SipBVState where
  v0 : BitVec 64
  v1 : BitVec 64
  v2 : BitVec 64
  v3 : BitVec 64

private def sipInitBV (k0 k1 : BitVec 64) : SipBVState :=
  { v0 := (8317987319222330741 : BitVec 64) ^^^ k0
    v1 := (7237128888997146477 : BitVec 64) ^^^ k1
    v2 := (7816392313619706465 : BitVec 64) ^^^ k0
    v3 := (8387220255154660723 : BitVec 64) ^^^ k1 }

private def sipRoundBV (s : SipBVState) : SipBVState :=
  let i := s.v0 + s.v1
  let i1 := s.v1.rotateLeft 13
  let i2 := i1 ^^^ i
  let i3 := i.rotateLeft 32
  let i4 := s.v2 + s.v3
  let i5 := s.v3.rotateLeft 16
  let i6 := i5 ^^^ i4
  let i7 := i3 + i6
  let i8 := i6.rotateLeft 21
  let i9 := i8 ^^^ i7
  let i10 := i4 + i2
  let i11 := i2.rotateLeft 17
  let i12 := i11 ^^^ i10
  let i13 := i10.rotateLeft 32
  { v0 := i7, v1 := i12, v2 := i13, v3 := i9 }

private def sipCompressBV (s : SipBVState) (m : BitVec 64) : SipBVState :=
  let s1 := sipRoundBV { s with v3 := s.v3 ^^^ m }
  let s2 := sipRoundBV s1
  { s2 with v0 := s2.v0 ^^^ m }

private def sipFinalizeBV (s : SipBVState) : BitVec 64 :=
  let s1 := sipRoundBV { s with v2 := s.v2 ^^^ (255 : BitVec 64) }
  let s2 := sipRoundBV s1
  let s3 := sipRoundBV s2
  let s4 := sipRoundBV s3
  ((s4.v0 ^^^ s4.v1) ^^^ s4.v2) ^^^ s4.v3

private def sipHash24_2blocksBV (k0 k1 m0 m1 : BitVec 64) : BitVec 64 :=
  sipFinalizeBV (sipCompressBV (sipCompressBV (sipInitBV k0 k1) m0) m1)

private def stateToBV (s : fictionet_core.siphash.State) : SipBVState :=
  { v0 := s.v0.bv, v1 := s.v1.bv, v2 := s.v2.bv, v3 := s.v3.bv }

private theorem stateToBV_init (k0 k1 : U64) :
    stateToBV (sipInitPure k0 k1) = sipInitBV k0.bv k1.bv := by
  unfold stateToBV sipInitPure sipInitBV
  simp only [fictionet_core.siphash.IV0, fictionet_core.siphash.IV1,
    fictionet_core.siphash.IV2, fictionet_core.siphash.IV3]
  rfl

private theorem stateToBV_round (s : fictionet_core.siphash.State) :
    stateToBV (sipRoundPure s) = sipRoundBV (stateToBV s) := rfl

private theorem stateToBV_compress (s : fictionet_core.siphash.State) (m : U64) :
    stateToBV (sipCompressPure s m) = sipCompressBV (stateToBV s) m.bv := by
  unfold sipCompressPure sipCompressBV
  dsimp only
  have h0 : SipBVState.mk (stateToBV s).v0 (stateToBV s).v1 (stateToBV s).v2 ((stateToBV s).v3 ^^^ m.bv) =
      stateToBV { s with v3 := s.v3 ^^^ m } := rfl
  rw [h0, ← stateToBV_round, ← stateToBV_round]
  rfl

private theorem bv_finalize (s : fictionet_core.siphash.State) :
    (sipFinalizePure s).bv = sipFinalizeBV (stateToBV s) := by
  unfold sipFinalizePure sipFinalizeBV
  dsimp only
  have h0 : SipBVState.mk (stateToBV s).v0 (stateToBV s).v1 ((stateToBV s).v2 ^^^ (255 : BitVec 64)) (stateToBV s).v3 =
      stateToBV { s with v2 := s.v2 ^^^ 255#u64 } := rfl
  rw [h0, ← stateToBV_round, ← stateToBV_round, ← stateToBV_round, ← stateToBV_round]
  rfl

theorem sipHash24_2blocksPure_bv (k0 k1 m0 m1 : U64) :
    (sipHash24_2blocksPure k0 k1 m0 m1).bv = sipHash24_2blocksBV k0.bv k1.bv m0.bv m1.bv := by
  unfold sipHash24_2blocksPure sipHash24_2blocksBV
  rw [bv_finalize, stateToBV_compress, stateToBV_compress, stateToBV_init]

private theorem u64_from_le_bytes_bv (b0 b1 b2 b3 b4 b5 b6 b7 : U8) (w : BitVec 64)
    (h : ∀ j : Fin 64, ([b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv][j.val / 8]'(by simp; omega)).getLsbD (j.val % 8) = w.getLsbD j.val) :
    (core.num.U64.from_le_bytes (Std.Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).bv = w := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  dsimp only [core.num.U64.from_le_bytes]
  rw [BitVec.getElem_cast]
  have hlst : (Std.Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]).val.map U8.bv =
      [b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv] := rfl
  rw [BitVec.fromLEBytes_getElem _ j (by rw [hlst]; simp; omega)]
  simp only [hlst, Byte.testBit]
  have hj8 : j % 8 < 8 := Nat.mod_lt j (by decide)
  rw [← BitVec.getElem_eq_testBit_toNat _ (j % 8) hj8]
  have h' := h ⟨j, hj⟩
  rw [BitVec.getLsbD_eq_getElem hj8, BitVec.getLsbD_eq_getElem hj] at h'
  exact h'

theorem m0_bv_eq :
    (core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [fictionet_core.endpoints.DOMAIN_ISN, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])).bv =
    (1025 : BitVec 64) := by
  unfold fictionet_core.endpoints.DOMAIN_ISN
  exact u64_from_le_bytes_bv _ _ _ _ _ _ _ _ _ (by decide)

theorem m0'_bv_eq :
    (core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [fictionet_core.endpoints.DOMAIN_ISN, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8])).bv =
    (281474976711681 : BitVec 64) := by
  unfold fictionet_core.endpoints.DOMAIN_ISN
  exact u64_from_le_bytes_bv _ _ _ _ _ _ _ _ _ (by decide)

theorem m1_bv_eq :
    (core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 15#u8])).bv =
    (1080863910568919044 : BitVec 64) :=
  u64_from_le_bytes_bv _ _ _ _ _ _ _ _ _ (by decide)

theorem siphash_isn_key_ne :
    (sipHash24_2blocksBV 0 0 1025 1080863910568919044).setWidth 32 ≠
      (sipHash24_2blocksBV 1 0 1025 1080863910568919044).setWidth 32 := by
  decide

theorem siphash_isn_port_ne :
    (sipHash24_2blocksBV 0 0 1025 1080863910568919044).setWidth 32 ≠
      (sipHash24_2blocksBV 0 0 281474976711681 1080863910568919044).setWidth 32 := by
  decide

/-- **Direct `ReopenIsnOk` discharge** from the TIME-WAIT reopen ISS condition proved by
`TcpLayerTopTimersEmitRow.seat_syn_iss_spec` / `TcpLayerTier1.plan_row_reopen_isn_rfc`. -/
theorem reopenIsnOk_of_reopen_seat {a : Agreed} {old : List Event} {prevMax iss : U64}
    (hpos : 1 ≤ prevMax.val)
    (hnxt : (sndState a old).nxt = UInt32.ofNat prevMax.val)
    (hlt : lt32 (UInt32.ofNat ((prevMax.val - 1) % 4294967296)) (UInt32.ofNat iss.val) = true) :
    ReopenIsnOk a old (UInt32.ofNat iss.val) := by
  unfold ReopenIsnOk
  rw [hnxt]
  have hsub : UInt32.ofNat prevMax.val - 1 = UInt32.ofNat ((prevMax.val - 1) % 4294967296) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.mod_mod]
    omega
  rw [hsub]
  exact hlt

/-- **`AgreedOk` preservation on any non-SYN send**: none of `peerSyn`, `peerSyns`, `ourSyns`,
`handshakeSeen`, `crossingSyns`, `windowScaleSeen`, or `crossingOptionsSettled` change. -/
theorem agreedOk_after_emit_nonSyn {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed} {tx : Tx}
    (hag : AgreedOk v r p a) (hns : tx.seg.isSyn = false) :
    AgreedOk v r (p ++ [.sent tx]) a := by
  have hps : peerSyn (p ++ [.sent tx]) = peerSyn p := TcpLayerTopTimersSendRfc.peerSyn_snoc_sent p tx
  have hpss : peerSyns (p ++ [.sent tx]) = peerSyns p := TcpLayerTopTimersSendRfc.peerSyns_snoc_sent p tx
  have hos : ourSyns (p ++ [.sent tx]) = ourSyns p := by
    rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hns]; simp
  have hhs : handshakeSeen (p ++ [.sent tx]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hcs : crossingSyns (p ++ [.sent tx]) = crossingSyns p := by
    unfold crossingSyns
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, hos]
  have hws : windowScaleSeen (p ++ [.sent tx]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hos]
  have hca : crossingAckSeen (p ++ [.sent tx]) = crossingAckSeen p := by
    have hnis : tx.seg.isInitialSyn = false := by
      unfold Segment.isInitialSyn; unfold Segment.isSyn at hns; rw [hns]; rfl
    exact TcpProtoSpec.Progress.crossingAckSeen_snoc_sent p tx hnis
  have hcos : crossingOptionsSettled (p ++ [.sent tx]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hca, hos, hpss]
  unfold AgreedOk at hag ⊢
  rw [hps, hhs, hpss, hos, hcs, hws, hcos]
  exact hag

/-- **`AgreedOk` preservation on `SYN-SENT`** (`peerSyn = none` → `handshakeSeen = false`). -/
theorem agreedOk_after_emit_synSent {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed} {tx : Tx}
    (hps_none : peerSyn p = none) :
    AgreedOk v r (p ++ [.sent tx]) a := by
  have hps : peerSyn (p ++ [.sent tx]) = none := by
    rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, hps_none]
  unfold AgreedOk
  refine ⟨(fun ps h => by rw [hps] at h; cases h), (fun hhs => ?_)⟩
  unfold handshakeSeen at hhs
  rw [hps] at hhs
  cases hhs

end ValidTraceAndReopen

section CoreActiveFields

theorem lt32_of_nat_lt {a b : Nat} (hlt : a < b) (hdiff : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  have hsub : (UInt32.ofNat b - UInt32.ofNat a).toNat = b - a := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    omega
  rw [hsub]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem lt32_false_of_nat_le {a b : Nat} (hle : a ≤ b) (hdiff : b - a < 2147483648) :
    lt32 (UInt32.ofNat b) (UInt32.ofNat a) = false := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  have hsub : (UInt32.ofNat a - UInt32.ofNat b).toNat =
      if a = b then 0 else 4294967296 - (b - a) := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    split_ifs <;> omega
  rw [hsub]
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ↓reduceIte, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right; omega

theorem sndState_una_snoc_sent_of_not_first_syn (a : Agreed) (p : List Event) (tx : Tx)
    (hnot_first : (sndState a p).iss.isSome = true ∨ tx.seg.isSyn = false) :
    (sndState a (p ++ [.sent tx])).una = (sndState a p).una := by
  rw [TcpLayerTopTimersSendRfc.sndState_snoc_sent]
  unfold sndStep; dsimp only
  split
  · rfl
  · cases hi : (sndState a p).iss with
    | some _ => rfl
    | none =>
      rcases hnot_first with hs | hns
      · rw [hi] at hs; cases hs
      · simp [hns]

/-- `ourFinAcked` across a non-RST `.sent tx` is unchanged whenever `tx` does not carry SYN
when `ourFinSeq` is already set and any newly sent FIN has `una ≤ finSeq`. -/
theorem ourFinAcked_snoc_sent {a : Agreed} {p : List Event} {tx : Tx}
    (hno_rst : tx.seg.header.flags.rst = false)
    (hfin_una : ourFinSeq p = none → tx.seg.header.flags.fin = true →
      lt32 (finSeqOf tx.seg) (sndState a (p ++ [.sent tx])).una = false)
    (hnot_first : (ourFinSeq p).isSome = true → (sndState a p).iss.isSome = true ∨ tx.seg.isSyn = false) :
    ourFinAcked a (p ++ [.sent tx]) = ourFinAcked a p := by
  unfold ourFinAcked
  rw [TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent]
  cases hof : ourFinSeq p with
  | some fs =>
    simp only [Option.some_or]
    rw [sndState_una_snoc_sent_of_not_first_syn a p tx (hnot_first (by simp [hof]))]
  | none =>
    simp only [Option.none_or, hno_rst, Bool.not_false, Bool.and_true]
    cases hfin : tx.seg.header.flags.fin with
    | false => simp
    | true => simp [hfin_una hof hfin]

/-- The SYN bit of a plan's SYN/FIN mask is bit 1 of its flags. -/
theorem synMask_testBit (f : U8) :
    (((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = f.val.testBit 1 := by
  have h1 : ((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN).val =
      if f.val.testBit 1 then 2 else 0 := by
    rw [UScalar.val_and, UScalar.val_and, UScalar.val_or]
    have hs : (arrive.SYN : U8).val = 2 := arrive.SYN_val
    have hf : (arrive.FIN : U8).val = 1 := arrive.FIN_val
    rw [hs, hf]
    have : f.val &&& 3 &&& 2 = f.val &&& 2 := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and]
      have h2 : (2 : Nat).testBit k = decide (k = 1) := by
        cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k =>
            have hlt : 2 < 2 ^ (k + 2) := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k + 2 by omega)
              omega
            rw [Nat.testBit_lt_two_pow hlt]; simp
      have h3 : (3 : Nat).testBit 1 = true := rfl
      rw [h2]; cases h : decide (k = 1) with
      | false => simp [h]
      | true => have hk : k = 1 := of_decide_eq_true h; subst hk; simp [h3]
    rw [show (2 : Nat) ||| 1 = 3 from rfl, this]
    have h2p : (2 : Nat) = 2 ^ 1 := rfl
    rw [h2p, Nat.and_two_pow]; cases f.val.testBit 1 <;> simp
  cases hb : f.val.testBit 1 with
  | true => rw [hb] at h1; simp only [↓reduceIte] at h1; apply bne_iff_ne.mpr; intro hc; rw [hc] at h1; cases h1
  | false => rw [hb] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; apply bne_eq_false_iff_eq.mpr; exact UScalar.eq_of_val_eq h1

/-- The transmitted SYN,ACK and the two native flags that commit its send. -/
theorem wireSynAck_iff {seg : Segment} {flags : U8}
    (syn : seg.header.flags.syn = flags.val.testBit 1)
    (ack : seg.header.flags.ack = flags.val.testBit 4) :
    ((flags &&& arrive.ACK) ≠ 0#u8 ∧ ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8) ↔
      seg.isSynAck = true := by
  rw [arrive.ack_mask_iff, ← bne_iff_ne, synMask_testBit, ← syn, ← ack]
  simp [Segment.isSynAck, and_comm]


end CoreActiveFields

section SeqStreamAndTsActiveFields

/-! ## Section 4: Sequence, Byte-Stream, & Timestamp Active Fields -/

private theorem foldl_sentOctets_any_iff (fseq : UInt32) (dlen : Nat) (data : Bytes) (inside : Bool)
    (y : UInt32) :
    ∀ (l : List Nat) (hs : List SentOctet),
      (l.foldl (fun hs i =>
        let z := fseq + UInt32.ofNat i
        let e := fseq + UInt32.ofNat dlen
        if hs.any (fun h => h.seq == z) then
          hs.map (fun h => if h.seq == z then
            { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e then e else h.keepUntil }
            else h)
        else hs ++ [{ seq := z, value := data.getD i 0,
                      count := 1, originalInWindow := inside, keepUntil := e }]) hs).any
        (fun h => h.seq == y) =
      (hs.any (fun h => h.seq == y) || l.any (fun i => fseq + UInt32.ofNat i == y)) := by
  intro l
  induction l with
  | nil => intro hs; simp
  | cons i rest ih =>
    intro hs
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, ← Bool.or_assoc]
    congr 1
    split
    · rename_i hpres
      have hmap : ∀ (xs : List SentOctet) (z e : UInt32),
          (xs.map (fun (h : SentOctet) => if h.seq == z then
            SentOctet.mk h.seq h.value (h.count + 1) h.originalInWindow
              (if lt32 h.keepUntil e then e else h.keepUntil)
            else h)).any (fun h => h.seq == y) = xs.any (fun h => h.seq == y) := by
        intro xs z e; induction xs with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.map_cons, List.any_cons, ihx]
          congr 1; split <;> rfl
      rw [hmap]
      cases hye : (fseq + UInt32.ofNat i == y) with
      | false => simp
      | true =>
        have hy := beq_iff_eq.mp hye; subst hy
        rw [hpres]; rfl
    · simp

/-- Exact `sentBefore` transition across a non-RST, non-keepalive `.sent tx`. -/
theorem sentBefore_snoc_sent_iff (a : Agreed) (p : List Event) (tx : Tx) (y : UInt32)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hno_ka : keepAliveForm (sndState a p) tx.seg = false) :
    sentBefore a (p ++ [.sent tx]) y =
      (sentBefore a p y || (List.range tx.seg.data.length).any
        (fun i => tx.seg.firstDataSeq + UInt32.ofNat i == y)) := by
  unfold sentBefore sentOctets
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp only [hno_rst, hno_ka, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  exact foldl_sentOctets_any_iff tx.seg.firstDataSeq tx.seg.data.length tx.seg.data _ y
    (List.range tx.seg.data.length) _

theorem ofNat32_eq_iff_of_lt {a b : Nat} (hdiff : (if a ≤ b then b - a else a - b) < 4294967296) :
    (UInt32.ofNat a == UInt32.ofNat b) = decide (a = b) := by
  by_cases heq : a = b
  · subst heq; simp
  · have hne : UInt32.ofNat a ≠ UInt32.ofNat b := by
      intro h
      have ht := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at ht
      split_ifs at hdiff <;> omega
    simp [hne, heq]

theorem bytesSent_snoc_sent (p : List Event) (tx : Tx) (t : Nat) :
    bytesSent (p ++ [.sent tx]) t =
      bytesSent p t + if tx.t ≤ t then tx.seg.data.length else 0 := by
  unfold bytesSent
  rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, List.filter_append, List.map_append, List.sum_append]
  by_cases h : tx.t ≤ t <;> simp [h]

end SeqStreamAndTsActiveFields

section AliveKarnRetransEcnActiveFields

/-! ## Section 5: Keep-Alive, ZWP, Karn, Retransmission, & ECN Active Fields -/

/-- `keepAlivesUnanswered` across `.sent tx m`. -/
theorem keepAlivesUnanswered_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (tx : Tx) (m : SendMore) :
    keepAlivesUnanswered a (tr ++ [.sent tx m]) =
      if keepAliveForm (sndState a (proj tr)) tx.seg && !isWindowProbe a tr tx.seg then
        keepAlivesUnanswered a tr + 1
      else keepAlivesUnanswered a tr := by
  unfold keepAlivesUnanswered
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `lastKeepAliveTime` across `.sent tx m`. -/
theorem lastKeepAliveTime_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (tx : Tx) (m : SendMore) :
    lastKeepAliveTime a (tr ++ [.sent tx m]) =
      if keepAliveForm (sndState a (proj tr)) tx.seg && !isWindowProbe a tr tx.seg then some tx.t
      else lastKeepAliveTime a tr := by
  unfold lastKeepAliveTime
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem withPrefix_length (p : List Event) : (withPrefix p).length = p.length := by
  have haux : ∀ (pre xs : List Event), (withPrefixAux pre xs).length = xs.length := by
    intro pre xs; induction xs generalizing pre with
    | nil => rfl
    | cons e es ih => simp only [withPrefixAux, List.length_cons, ih]
  exact haux [] p

/-- A sent segment leaves the effective window as it was (`sndStep` on `.sent` moves only ISS,
SND.UNA of a first SYN and SND.NXT), so whether it is zero is kept. -/
theorem adoptedZero_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    adoptedZero a (p ++ [.sent x]) = adoptedZero a p := by
  unfold adoptedZero effectiveWindow
  rw [TcpLayerTopTimersSendRfc.sndState_snoc_sent]
  unfold sndStep
  dsimp only
  split
  · rfl
  · cases (sndState a p).iss with
    | none =>
      by_cases hs : x.seg.isSyn = true
      · simp only [hs, ↓reduceIte]; cases (sndState a p).wnd <;> rfl
      · simp only [hs, ↓reduceIte, Bool.false_eq_true]
    | some _ => rfl

/-- `stalledSince` across `.sent tx`. -/
theorem stalledSince_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (tx : Tx) (m : SendMore) (y : UInt32) :
    stalledSince a (tr ++ [.sent tx m]) y =
      if streamSend a (proj tr) tx.seg && occupies tx.seg y then
        (stalledSince a tr y).or (some tx.t)
      else stalledSince a tr y := by
  unfold stalledSince
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `probeTransmissions` across `.sent tx`. -/
theorem probeTransmissions_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (tx : Tx) (m : SendMore) (y : UInt32) :
    probeTransmissions a (tr ++ [.sent tx m]) y =
      let acc := probeTransmissions a tr y
      if zeroWindowRegime a (proj tr) && !tx.seg.header.flags.syn &&
          streamSend a (proj tr) tx.seg && occupies tx.seg y then
        (acc.1 + 1, acc.2.or (some tx.t))
      else acc := by
  unfold probeTransmissions
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `lastSend` across `.sent tx`. -/
theorem lastSend_snoc_sent (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg)) (tx : Tx) (m : SendMore) (y : UInt32) :
    lastSend p a (tr ++ [.sent tx m]) y =
      if streamSend a (proj tr) tx.seg && occupies tx.seg y then
        some (tx.t, (rtoAfter p a tr).rto)
      else lastSend p a tr y := by
  unfold lastSend
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The segment carries new data exactly when at least one octet extends the stream. -/
theorem newData_iff_newOctets_pos (a : Agreed) (p : List Event) (s : Segment) :
    newData a p s = true ↔ 0 < newOctets a p s := by
  cases rst : s.header.flags.rst <;> cases ka : keepAliveForm (sndState a p) s <;>
    simp [newData, newOctets, streamSend, rst, ka, List.any_eq_true,
      List.length_pos_iff_exists_mem, List.mem_filter]

end AliveKarnRetransEcnActiveFields

#print axioms reopenIsnOk_of_reopen_seat
#print axioms agreedOk_after_emit_nonSyn
#print axioms agreedOk_after_emit_synSent
#print axioms ourFinAcked_snoc_sent
#print axioms sentBefore_snoc_sent_iff
#print axioms keepAlivesUnanswered_snoc_sent
#print axioms lastKeepAliveTime_snoc_sent
#print axioms stalledSince_snoc_sent
#print axioms probeTransmissions_snoc_sent
#print axioms lastSend_snoc_sent
end TcpLayerTopTimersRowEmitActive
