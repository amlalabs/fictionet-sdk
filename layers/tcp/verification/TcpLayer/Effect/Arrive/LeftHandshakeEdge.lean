import FictionetLayerTcp.Groups.arrive_Conn_left_handshake_edge
import TcpLayer.Effect.Conn.Constants
import Library

/-! # `Conn::left_handshake_edge`, the one place proofs read it

`Conn::left_handshake_edge self una ack` updates the connection when `SND.UNA`
leaves the handshake edge (`ISS` or `ISS + 1`):

- When `una = SND.ISS` and `ack > SND.ISS`, data RTT measurement begins via
  `fictionet_core.rtt.Tcp.begin_data`; otherwise `rtt` is unchanged.
- `conn.COLD_IW` in `cold_mask` is set when `ack = SND.ISS + 1` and cleared
  otherwise.

`left_handshake_edge_effect` states a run as `LeftHandshakeEdgeRun`. This is
the only file that unfolds `arrive.Conn.left_handshake_edge`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Updated `cold_mask`: sets `conn.COLD_IW` when `initial` holds and clears it
otherwise. -/
def leftHandshakeMask (mask : U8) (initial : Bool) : U8 :=
  if initial then mask ||| conn.COLD_IW else mask &&& ~~~conn.COLD_IW

/-- Row after `left_handshake_edge` with updated `rtt` and `cold_mask`. -/
def leftHandshakeRow (self : conn.Conn B E) (next_rtt : fictionet_core.rtt.Tcp)
    (initial : Bool) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        cold_mask := leftHandshakeMask self.incarnation.cold_mask initial
        rtt := next_rtt } }

/-- `leftHandshakeMask` sets the `conn.COLD_IW` bit when `initial` holds and
clears it otherwise. -/
theorem leftHandshakeMask_iw_bit (mask : U8) (initial : Bool) :
    ((leftHandshakeMask mask initial).val &&& conn.COLD_IW.val) =
      if initial then conn.COLD_IW.val else 0 := by
  unfold leftHandshakeMask
  cases initial
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ← UScalar.val_and]
    have hbv : ((mask &&& ~~~conn.COLD_IW) &&& conn.COLD_IW).bv = 0#8 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [UScalar.bv_and, UScalar.bv_not, BitVec.getElem_and, BitVec.getElem_not]
      cases (conn.COLD_IW.bv[i]'hi) <;> simp
    exact congrArg BitVec.toNat hbv
  · rw [ite_eq_left rfl, ite_eq_left rfl, ← UScalar.val_and]
    have hbv : ((mask ||| conn.COLD_IW) &&& conn.COLD_IW).bv = conn.COLD_IW.bv := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or]
      cases (conn.COLD_IW.bv[i]'hi) <;> simp
    exact congrArg BitVec.toNat hbv

/-- `leftHandshakeMask` preserves every bit outside `conn.COLD_IW`. -/
theorem leftHandshakeMask_other_bits (mask : U8) (initial : Bool) (k : Nat)
    (hk : k &&& conn.COLD_IW.val = 0) :
    ((leftHandshakeMask mask initial).val &&& k) = (mask.val &&& k) := by
  unfold leftHandshakeMask
  have hw : conn.COLD_IW.val = 8 := conn.COLD_IW_val
  rw [hw] at hk
  cases initial
  · have hn : (~~~conn.COLD_IW : U8).val = 247 := by
      rewrite [conn.COLD_IW_eq]
      decide
    have hm : mask.val < 256 := Nat.lt_of_lt_of_le mask.bv.isLt (by decide)
    rw [ite_eq_right Bool.false_ne_true, UScalar.val_and, hn]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and]
    by_cases hj3 : j = 3
    · subst hj3
      have hk3 : k.testBit 3 = false := by
        have h := congrArg (fun n : Nat => n.testBit 3) hk
        rw [Nat.testBit_and, show (8 : Nat).testBit 3 = true by decide,
          Bool.and_true, Nat.zero_testBit] at h
        exact h
      rw [hk3, Bool.and_false, Bool.and_false]
    · by_cases hj8 : j < 8
      · have h247 : (247 : Nat).testBit j = true :=
          (by decide : ∀ i < 8, i ≠ 3 → (247 : Nat).testBit i = true) j hj8 hj3
        rw [h247, Bool.and_true]
      · have hle : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        have hmj : mask.val.testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hle)
        simp only [hmj, Bool.false_and]
  · have hk' : 8 &&& k = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Bool.and_comm, ← Nat.testBit_and, hk]
    rw [ite_eq_left rfl, UScalar.val_or, hw, Nat.and_or_distrib_right, hk', Nat.or_zero]

private theorem shift_fromBool_3 (b : Bool) :
    (UScalar.cast_fromBool .U8 b) <<< 3#i32 = ok (if b then conn.COLD_IW else 0#u8) := by
  obtain ⟨out, hout, hval, -⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 b) 3#i32
      (UScalar.size .U8) (by decide) (by decide) rfl)
  have hsz : UScalar.size .U8 = 256 := by
    simp only [UScalar.size, UScalarTy.numBits]
    decide
  have hto : (3#i32).toNat = 3 := by decide
  rw [hout]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hval, hsz, hto, Nat.shiftLeft_eq]
  cases b
  · have h0 : (UScalar.cast_fromBool .U8 false).val = 0 := by decide
    rw [h0, ite_eq_right Bool.false_ne_true]
    decide
  · have h1 : (UScalar.cast_fromBool .U8 true).val = 1 := by decide
    rw [h1, ite_eq_left rfl, conn.COLD_IW_val]

private theorem mask_or_shifted (mask : U8) (b : Bool) :
    ((mask &&& ~~~conn.COLD_IW) ||| (if b then conn.COLD_IW else 0#u8)) =
      leftHandshakeMask mask b := by
  unfold leftHandshakeMask
  apply UScalar.eq_of_val_eq
  cases b
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, UScalar.val_or]
    have h0 : (0#u8 : U8).val = 0 := by decide
    rw [h0, Nat.or_zero]
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    have hbv : ((mask &&& ~~~conn.COLD_IW) ||| conn.COLD_IW).bv = (mask ||| conn.COLD_IW).bv := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not,
        BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
      cases (conn.COLD_IW.bv[i]'hi) <;> simp
    exact congrArg BitVec.toNat hbv

/-- What a run of `arrive.Conn.left_handshake_edge` produces. -/
inductive LeftHandshakeEdgeRun (self : conn.Conn B E) (una ack : U64) :
    conn.Conn B E → Prop
  /-- `una = SND.ISS` and `ack > SND.ISS`: begins data RTT measurement and
  updates `COLD_IW` according to `ack = SND.ISS + 1`. -/
  | begin_data {next_rtt : fictionet_core.rtt.Tcp} {iss_next : U64}
      (at_iss : una = self.incarnation.send.iss)
      (past_iss : self.incarnation.send.iss < ack)
      (begin_ok : fictionet_core.rtt.Tcp.begin_data self.incarnation.rtt = ok next_rtt)
      (add_ok : self.incarnation.send.iss + 1#u64 = ok iss_next) :
      LeftHandshakeEdgeRun self una ack
        (leftHandshakeRow self next_rtt (decide (ack = iss_next)))
  /-- Otherwise (`una ≠ SND.ISS` or `ack ≤ SND.ISS`): keeps `rtt` and updates
  `COLD_IW` according to `ack = SND.ISS + 1`. -/
  | keep_rtt {iss_next : U64}
      (not_syn_ack : una ≠ self.incarnation.send.iss ∨ ack ≤ self.incarnation.send.iss)
      (add_ok : self.incarnation.send.iss + 1#u64 = ok iss_next) :
      LeftHandshakeEdgeRun self una ack
        (leftHandshakeRow self self.incarnation.rtt (decide (ack = iss_next)))

/-- Every run of `arrive.Conn.left_handshake_edge` produces the same row. -/
theorem LeftHandshakeEdgeRun.det {self : conn.Conn B E} {una ack : U64}
    {r1 r2 : conn.Conn B E}
    (h1 : LeftHandshakeEdgeRun self una ack r1)
    (h2 : LeftHandshakeEdgeRun self una ack r2) : r1 = r2 := by
  match h1 with
  | .begin_data (at_iss := heq1) (past_iss := hgt1) (begin_ok := hb1) (add_ok := ha1) =>
    match h2 with
    | .begin_data (begin_ok := hb2) (add_ok := ha2) .. =>
      cases Library.ok_inj (hb1.symm.trans hb2)
      cases Library.ok_inj (ha1.symm.trans ha2)
      rfl
    | .keep_rtt (not_syn_ack := hnot2) .. =>
      rcases hnot2 with hne | hle
      · exact absurd heq1 hne
      · exact absurd hgt1 (Nat.not_lt_of_le hle)
  | .keep_rtt (not_syn_ack := hnot1) (add_ok := ha1) =>
    match h2 with
    | .begin_data (at_iss := heq2) (past_iss := hgt2) .. =>
      rcases hnot1 with hne | hle
      · exact absurd heq2 hne
      · exact absurd hgt2 (Nat.not_lt_of_le hle)
    | .keep_rtt (add_ok := ha2) .. =>
      cases Library.ok_inj (ha1.symm.trans ha2)
      rfl

theorem left_handshake_edge_to_run {self out : conn.Conn B E} {una ack : U64}
    (h : arrive.Conn.left_handshake_edge iR iM eR eM self una ack = ok out) :
    LeftHandshakeEdgeRun self una ack out := by
  unfold arrive.Conn.left_handshake_edge at h
  obtain ⟨t, ht, h⟩ := Library.bind_ok_inv h
  obtain ⟨iss_next, hadd, h⟩ := Library.bind_ok_inv h
  simp only [lift, bind_ok] at h
  rw [shift_fromBool_3 (decide (ack = iss_next)), bind_ok, mask_or_shifted] at h
  cases Library.ok_inj h
  by_cases huna : una = self.incarnation.send.iss
  · by_cases hack : ack > self.incarnation.send.iss
    · rw [ite_eq_left huna, ite_eq_left hack] at ht
      exact .begin_data huna hack ht hadd
    · rw [ite_eq_left huna, ite_eq_right hack] at ht
      cases Library.ok_inj ht
      exact .keep_rtt (Or.inr (Nat.le_of_not_lt hack)) hadd
  · rw [ite_eq_right huna] at ht
    cases Library.ok_inj ht
    exact .keep_rtt (Or.inl huna) hadd

theorem left_handshake_edge_of_run {self out : conn.Conn B E} {una ack : U64}
    (run : LeftHandshakeEdgeRun self una ack out) :
    arrive.Conn.left_handshake_edge iR iM eR eM self una ack = ok out := by
  unfold arrive.Conn.left_handshake_edge
  match run with
  | .begin_data (at_iss := heq) (past_iss := hgt) (begin_ok := hbegin) (add_ok := hadd) =>
    have hgt' : ack > self.incarnation.send.iss := hgt
    rw [ite_eq_left heq, ite_eq_left hgt', hbegin, bind_ok, hadd, bind_ok]
    simp only [lift, bind_ok]
    rw [shift_fromBool_3, bind_ok, mask_or_shifted]
    rfl
  | .keep_rtt (not_syn_ack := hnot) (add_ok := hadd) =>
    have ht :
        (if una = self.incarnation.send.iss then
          if ack > self.incarnation.send.iss then
            fictionet_core.rtt.Tcp.begin_data self.incarnation.rtt
          else ok self.incarnation.rtt
        else ok self.incarnation.rtt) = ok self.incarnation.rtt := by
      rcases hnot with hne | hle
      · rw [ite_eq_right hne]
      · by_cases heq : una = self.incarnation.send.iss
        · have hnotgt : ¬ ack > self.incarnation.send.iss := Nat.not_lt_of_le hle
          rw [ite_eq_left heq, ite_eq_right hnotgt]
        · rw [ite_eq_right heq]
    rw [ht, bind_ok, hadd, bind_ok]
    simp only [lift, bind_ok]
    rw [shift_fromBool_3, bind_ok, mask_or_shifted]
    rfl

/-- `arrive.Conn.left_handshake_edge` succeeds with `out` iff
`LeftHandshakeEdgeRun` holds. -/
theorem left_handshake_edge_effect (self : conn.Conn B E) (una ack : U64)
    (out : conn.Conn B E) :
    arrive.Conn.left_handshake_edge iR iM eR eM self una ack = ok out ↔
      LeftHandshakeEdgeRun self una ack out :=
  ⟨left_handshake_edge_to_run iR iM eR eM, left_handshake_edge_of_run iR iM eR eM⟩

/-- When `una = SND.ISS` and `ack > SND.ISS`, `left_handshake_edge` runs
`rtt.Tcp.begin_data` and updates `COLD_IW` for `ack = SND.ISS + 1`. -/
theorem left_handshake_edge_begin_data_eq (self : conn.Conn B E) {una ack : U64}
    {next_rtt : fictionet_core.rtt.Tcp} {iss_next : U64}
    (at_iss : una = self.incarnation.send.iss)
    (past_iss : self.incarnation.send.iss < ack)
    (begin_ok : fictionet_core.rtt.Tcp.begin_data self.incarnation.rtt = ok next_rtt)
    (add_ok : self.incarnation.send.iss + 1#u64 = ok iss_next) :
    arrive.Conn.left_handshake_edge iR iM eR eM self una ack =
      ok (leftHandshakeRow self next_rtt (decide (ack = iss_next))) :=
  left_handshake_edge_of_run iR iM eR eM (.begin_data at_iss past_iss begin_ok add_ok)

/-- When `una ≠ SND.ISS` or `ack ≤ SND.ISS`, `left_handshake_edge` keeps `rtt`
and updates `COLD_IW` for `ack = SND.ISS + 1`. -/
theorem left_handshake_edge_keep_rtt_eq (self : conn.Conn B E) {una ack : U64}
    {iss_next : U64}
    (not_syn_ack : una ≠ self.incarnation.send.iss ∨ ack ≤ self.incarnation.send.iss)
    (add_ok : self.incarnation.send.iss + 1#u64 = ok iss_next) :
    arrive.Conn.left_handshake_edge iR iM eR eM self una ack =
      ok (leftHandshakeRow self self.incarnation.rtt (decide (ack = iss_next))) :=
  left_handshake_edge_of_run iR iM eR eM (.keep_rtt not_syn_ack add_ok)

end TcpEffect
