import TcpLayer.Lemmas.Data.General.Go.Adv.Cong
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.CongFloor.Ece
/-! # The congestion state an advancing ACK leaves, for both controllers (`TcpLayerTopDataGeneralGoAdvCongCc`)

The congestion controller is a configuration choice: Reno (RFC 5681) or
CUBIC (RFC 8312, RFC 9438). `TcpLayerTopDataGeneralGoAdvCong` reads the
advancing ACK outside fast recovery with Reno. With CUBIC the cold path of
`advance_una_inner` runs `advance_una_cubic`, whose `congestion.cubic_new_ack`
clears the duplicate count and keeps ssthresh, SMSS, `round_end`, `recover`
and the repair mode, and sets cwnd by RFC 9438 section 4. The congestion
avoidance and repair budgets of `cong_sync` count no CUBIC growth
(`cubicOn`), so `cong_sync` of the processed row holds for either controller.

* `CubicShape`, `advance_una_cubic_cc`: what `advance_una_cubic` leaves.
* `advance_una_cold_cc`, `advance_una_inner_cc`, `adv_ack_congestion_cases_cc`,
  `adv_open_congestion_cc`: the readbacks of `TcpLayerTopDataGeneralGoAdvCong`
  without the Reno premise: the state is `congestion.open_ack`'s, or (CUBIC)
  of `CubicShape`.
* `adv_cong_sync_open_cc`, `adv_cong_sync_slice_cc`: `cong_sync` of the
  processed row for either controller (`adv_cong_sync_slice_any`, which also
  covers fast recovery and the SACK entry, is in
  `TcpLayerTopDataGeneralGoAdvCongEntry`).
* `prevAfter`, `LossKeep`, `adv_prev_loss`: the previous loss window an
  episode leaves (RFC 6582 section 4.2, RFC 6675 section 5.1) across the
  advancing ACK. The row clears it once SND.UNA reaches its end or SND.MAX,
  the log once SND.UNA reaches its end (serial order) or SND.NXT; the two
  agree since the window ends within 2^31 of SND.UNA (`rowPreviousLoss`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCongCc

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGoAdvCong

/-! ## CUBIC's new ACK -/

/-- The congestion state `nw` CUBIC's new ACK outside fast recovery leaves of
`od`: the duplicate count and the recovery flag cleared, ssthresh, SMSS,
`round_end`, `recover` and the repair mode kept; cwnd as `nw` has it, at most one SMSS above
`od`'s in slow start (`cwnd ≤ ssthresh`, `TcpLayerCubic.cubic_new_ack_slow_start_le`). -/
def CubicShape (od nw : congestion.Congestion) : Prop :=
  nw = { od with cwnd := nw.cwnd, duplicate_acks := 0#u64, recovery := .None } ∧
    (od.cwnd.val ≤ od.ssthresh.val → nw.cwnd.val ≤ od.cwnd.val + od.mss.val)

theorem cubic_shape_of {c c' : congestion.Congestion} (hm : c'.mss = c.mss)
    (hr : c'.recover = c.recover) (hp : c'.repair = c.repair) (hs : c'.ssthresh = c.ssthresh)
    (hre : c'.round_end = c.round_end) (hd : c'.duplicate_acks = 0#u64)
    (hv : c'.recovery = .None)
    (hslow : c.cwnd.val ≤ c.ssthresh.val → c'.cwnd.val ≤ c.cwnd.val + c.mss.val) :
    CubicShape c c' := by
  refine ⟨?_, hslow⟩
  obtain ⟨cw, ss, ms, da, rc, re, rv, rp⟩ := c
  obtain ⟨cw', ss', ms', da', rc', re', rv', rp'⟩ := c'
  dsimp only at hm hr hp hs hre hd hv
  subst hm hr hp hs hre hd hv
  rfl

theorem CubicShape.mss {od nw : congestion.Congestion} (h : CubicShape od nw) :
    nw.mss = od.mss := by
  rw [h.1]

/-- The congestion state `nw` and CUBIC state `nb` are what CUBIC's new ACK
(`congestion::cubic_new_ack`) gives of `od` and `ob` for `acked` octets, at some
SEG.ACK, RTT, clock and application-limited flag. -/
def CubicCall (od : congestion.Congestion) (ob : congestion.Cubic) (acked : U64)
    (nw : congestion.Congestion) (nb : congestion.Cubic) : Prop :=
  ∃ (ack rtt now : U64) (app : Bool), congestion.cubic_new_ack od ob acked ack rtt now app = ok (nw, nb)

/-- CUBIC's new ACK outside fast recovery clears the recovery flag: every
branch of `congestion.cubic_new_ack` there sets `Recovery::None`. -/
theorem cubic_new_ack_recovery {c : congestion.Congestion} {cb : congestion.Cubic}
    {acked ack rtt now : U64} {app : Bool} {c' : congestion.Congestion} {cb' : congestion.Cubic}
    (hnf : c.recovery ≠ .Fast)
    (h : congestion.cubic_new_ack c cb acked ack rtt now app = ok (c', cb')) :
    c'.recovery = .None := by
  unfold congestion.cubic_new_ack at h
  have done {c0 : congestion.Congestion} {cb0 : congestion.Cubic}
      (e : ok (c0, cb0) = ok (c', cb')) (hv : c0.recovery = .None) : c'.recovery = .None := by
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj e); exact hv
  cases hrec : c.recovery with
  | Fast => exact absurd hrec hnf
  | None | Timeout =>
    simp only [hrec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · exact done h rfl
    split at h
    · exact done h rfl
    split at h
    · repeat (first | exact done h rfl | obtain ⟨_, _, h⟩ := bind_ok_inv h)
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, -, h⟩ := bind_ok_inv h
    iterate 3 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    split at h
    · repeat (first | exact done h rfl | obtain ⟨_, _, h⟩ := bind_ok_inv h)
    iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    split at h
    · repeat (first | exact done h rfl | obtain ⟨_, _, h⟩ := bind_ok_inv h)
    · exact done h rfl

#print axioms cubic_new_ack_recovery

theorem cubic_new_ack_shape {c : congestion.Congestion} {cb : congestion.Cubic}
    {acked ack rtt now : U64} {app : Bool} {c' : congestion.Congestion} {cb' : congestion.Cubic}
    (hmss : c.mss.val ≤ 65535) (hnf : c.recovery ≠ .Fast)
    (h : congestion.cubic_new_ack c cb acked ack rtt now app = ok (c', cb')) :
    CubicShape c c' := by
  have hv := cubic_new_ack_recovery hnf h
  obtain ⟨c2, cb2, h2, hm, hr, hp, hs, hre, hd⟩ :=
    TcpLayerTopCloseArriveCcSpec.cubic_new_ack_total_spec c cb acked ack rtt now app hmss
  have hslow := fun hle => TcpLayerCubic.cubic_new_ack_slow_start_le c c' cb cb' acked ack rtt now
    app h hnf hle
  rw [h2] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
  exact cubic_shape_of hm hr hp hs hre hd hv hslow

#print axioms cubic_new_ack_shape

/-- RFC 5681 section 3.1: an ACK that acknowledges no octet grows no window.
`congestion.open_ack` with `bytes = 0` keeps cwnd. -/
theorem open_ack_zero_cwnd {c c' : congestion.Congestion} {una next : U64}
    (h : congestion.open_ack c 0#u64 una next = ok c') : c'.cwnd = c.cwnd := by
  unfold congestion.open_ack at h
  simp only [↓reduceIte] at h
  rw [← ok_inj h]

/-- An ACK of no data outside fast recovery preserves the CUBIC epoch and cwnd. -/
theorem cubic_new_ack_zero_state {c : congestion.Congestion} {cb : congestion.Cubic}
    {ack rtt now : U64} {app : Bool} {c' : congestion.Congestion} {cb' : congestion.Cubic}
    (hnf : c.recovery ≠ .Fast)
    (h : congestion.cubic_new_ack c cb 0#u64 ack rtt now app = ok (c', cb')) :
    c'.cwnd = c.cwnd ∧ cb' = cb := by
  unfold congestion.cubic_new_ack at h
  cases hrec : c.recovery with
  | Fast => exact absurd hrec hnf
  | None | Timeout =>
    simp only [hrec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      eq_self_iff_true] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, rfl⟩

theorem cubic_new_ack_zero_cwnd {c : congestion.Congestion} {cb : congestion.Cubic}
    {ack rtt now : U64} {app : Bool} {c' : congestion.Congestion} {cb' : congestion.Cubic}
    (hnf : c.recovery ≠ .Fast)
    (h : congestion.cubic_new_ack c cb 0#u64 ack rtt now app = ok (c', cb')) :
    c'.cwnd = c.cwnd := by
  unfold congestion.cubic_new_ack at h
  cases hrec : c.recovery with
  | Fast => exact absurd hrec hnf
  | None | Timeout =>
    simp only [hrec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      eq_self_iff_true] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h)
    rfl

section Inner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

theorem advance_una_cubic_cc {x d : conn.Conn B E} {ack acked next : U64}
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d)
    (hmss : x.congestion.mss.val ≤ 65535) (hnf : x.congestion.recovery ≠ .Fast) :
    CubicShape x.congestion d.congestion ∧ d.send_cold = x.send_cold ∧ d.ecn = x.ecn ∧
      d.send = x.send ∧ d.settings = x.settings ∧
      (acked = 0#u64 → d.congestion.cwnd = x.congestion.cwnd) := by
  unfold arrive.Conn.advance_una_cubic at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨cg, cb⟩, hcg, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  refine ⟨cubic_new_ack_shape hmss hnf hcg, rfl, rfl, rfl, rfl, fun hz => ?_⟩
  subst hz
  exact cubic_new_ack_zero_cwnd hnf hcg

#print axioms advance_una_cubic_cc

/-- `advance_una_cubic` leaves the congestion and CUBIC state of its
`congestion::cubic_new_ack` call on the row's. -/
theorem advance_una_cubic_call {x d : conn.Conn B E} {ack acked next : U64}
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d) :
    CubicCall x.congestion x.cc.cubic acked d.congestion d.cc.cubic := by
  unfold arrive.Conn.advance_una_cubic at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨cg, cb⟩, hcg, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  unfold CubicCall
  exact ⟨_, _, _, _, hcg⟩

#print axioms advance_una_cubic_call

/-- The end of the previous loss window after an advancing ACK to `ack`
outside fast recovery (`advance_una_cold`): cleared once the ACK reaches the
window's end or SND.MAX `mx`, kept otherwise. -/
def prevAfter (ple ack mx : U64) : U64 :=
  if ple ≠ 0#u64 ∧ (ple ≤ ack ∨ mx ≤ ack) then 0#u64 else ple

theorem prevAfter_zero (ack mx : U64) : prevAfter 0#u64 ack mx = 0#u64 := by
  unfold prevAfter
  split <;> rfl

/-- `prevAfter` read in the lifted sequence space: cleared, or kept with the
ACK below both the window's end and SND.MAX (or no window). -/
theorem prevAfter_cases (ple ack mx : U64) :
    (prevAfter ple ack mx = 0#u64 ∧ ple ≠ 0#u64 ∧ (ple.val ≤ ack.val ∨ mx.val ≤ ack.val)) ∨
    (prevAfter ple ack mx = ple ∧ (ple = 0#u64 ∨ (ack.val < ple.val ∧ ack.val < mx.val))) := by
  unfold prevAfter
  by_cases h : ple ≠ 0#u64 ∧ (ple ≤ ack ∨ mx ≤ ack)
  · exact Or.inl ⟨ite_eq_left h, h.1, h.2⟩
  · refine Or.inr ⟨ite_eq_right h, ?_⟩
    by_cases hz : ple = 0#u64
    · exact Or.inl hz
    · right
      have h' : ¬ (ple ≤ ack ∨ mx ≤ ack) := fun h2 => h ⟨hz, h2⟩
      have h1 : ¬ ple.val ≤ ack.val := fun q => h' (Or.inl q)
      have h2 : ¬ mx.val ≤ ack.val := fun q => h' (Or.inr q)
      omega

/-- The cold send state's loss fields after an advancing ACK to `ack` outside
fast recovery, with SND.MAX `mx`: kept, but the previous loss window's end,
which is `prevAfter`'s. -/
def LossKeep (c d : conn.Conn B E) (ack mx : U64) : Prop :=
  d.send_cold.loss_flight = c.send_cold.loss_flight ∧
  d.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧
  d.send_cold.ep_last_seq = c.send_cold.ep_last_seq ∧
  d.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
  d.send_cold.prev_loss_end = prevAfter c.send_cold.prev_loss_end ack mx

theorem LossKeep.cold_left {c d e : conn.Conn B E} {ack mx : U64} (h1 : ColdKeep c d)
    (h2 : LossKeep d e ack mx) : LossKeep c e ack mx := by
  obtain ⟨a1, a2, a3, -, a4, a5⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, by rw [b5, a5]⟩

theorem LossKeep.cold_right {c d e : conn.Conn B E} {ack mx : U64} (h1 : LossKeep c d ack mx)
    (h2 : ColdKeep d e) : LossKeep c e ack mx := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨b1, b2, b3, -, b4, b5⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

theorem LossKeep.of_cold {c d : conn.Conn B E} {ack mx : U64} (h : ColdKeep c d)
    (hz : c.send_cold.prev_loss_end = 0#u64) : LossKeep c d ack mx := by
  obtain ⟨a1, a2, a3, -, a4, a5⟩ := h
  exact ⟨a1, a2, a3, a4, by rw [a5, hz, prevAfter_zero]⟩

/-- `left_handshake_edge` moves only the RTT state and the `COLD_IW` bit of
the cold mask. -/
theorem left_handshake_edge_cc {x y : conn.Conn B E} {una ack : U64}
    (h : arrive.Conn.left_handshake_edge iR iM eR eM x una ack = ok y) :
    CcKeep x y ∧ y.settings = x.settings ∧ y.send.max = x.send.max ∧
      y.cold_mask.val &&& 18 = x.cold_mask.val &&& 18 := by
  unfold arrive.Conn.left_handshake_edge at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i, _, h⟩ := bind_ok_inv h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  have hcb : ∀ b : Bool, (UScalar.cast_fromBool .U8 b).val ≤ 1 := by intro b; cases b <;> decide
  obtain ⟨i4', hi4', hi4v, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 (decide (ack = i))) 3#i32
      (UScalar.size .U8) (by decide) (by decide) rfl)
  rw [hi4'] at hi4
  obtain rfl := ok_inj hi4
  have hsz : UScalar.size .U8 = 256 := by scalar_tac
  have hto : (3#i32).toNat = 3 := by decide
  have hi4c : i4'.val = 0 ∨ i4'.val = 8 := by
    rw [hi4v, hsz, hto, Nat.shiftLeft_eq]
    rcases (by have := hcb (decide (ack = i)); omega :
      (UScalar.cast_fromBool .U8 (decide (ack = i))).val = 0 ∨
      (UScalar.cast_fromBool .U8 (decide (ack = i))).val = 1) with h0 | h0 <;> rw [h0] <;> decide
  have hbit : ∀ (z : U8) (k : Nat), z.val &&& k = 0 → 247 &&& k = k →
      (((x.cold_mask &&& ~~~conn.COLD_IW) ||| z).val &&& k) = (x.cold_mask.val &&& k) := by
    intro z k hz hk
    have hn : (~~~conn.COLD_IW : U8).val = 247 := by unfold conn.COLD_IW; decide
    rw [UScalar.val_or, UScalar.val_and, hn, Nat.and_or_distrib_right, hz, Nat.or_zero,
      Nat.and_assoc, hk]
  exact hbit i4' 18 (by rcases hi4c with h | h <;> rw [h] <;> decide) (by decide)

#print axioms left_handshake_edge_cc

theorem left_handshake_edge_cubic {x y : conn.Conn B E} {una ack : U64}
    (h : arrive.Conn.left_handshake_edge iR iM eR eM x una ack = ok y) : y.cc = x.cc := by
  unfold arrive.Conn.left_handshake_edge at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

/-- With the cold mask's receive bits clear, a row whose `COLD_RX` bit is sound
has no previous loss window, is not in fast recovery and runs Reno (CUBIC sets
`COLD_RX`). -/
theorem quiet_of_mask_clear {x : conn.Conn B E}
    (hrx : coldRx x = true → (x.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)
    (h18 : x.cold_mask.val &&& 18 = 0) :
    x.send_cold.prev_loss_end = 0#u64 ∧ x.congestion.recovery ≠ .Fast ∧
      x.settings.algorithm = .Reno := by
  have hrx2 : conn.COLD_RX.val = 2 := by unfold conn.COLD_RX; decide
  have h2 : x.cold_mask.val &&& conn.COLD_RX.val = 0 := by
    have e : x.cold_mask.val &&& 2 = (x.cold_mask.val &&& 18) &&& 2 :=
      (congrArg (fun k => x.cold_mask.val &&& k) (by decide : (2 : Nat) = 18 &&& 2)).trans
        (Nat.and_assoc _ _ _).symm
    rw [hrx2, e, h18, Nat.zero_and]
  have quiet : coldRx x = false := by
    cases hc : coldRx x
    · rfl
    · exact absurd h2 (hrx hc)
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    have : coldRx x = true := by unfold coldRx; simp [hne]
    rw [quiet] at this
    cases this
  · intro hfast
    have : coldRx x = true := by unfold coldRx; simp [hfast]
    rw [quiet] at this
    cases this
  · cases halg : x.settings.algorithm
    · rfl
    · have : coldRx x = true := by unfold coldRx; simp [halg]
      rw [quiet] at this
      cases this

#print axioms quiet_of_mask_clear

/-- `advance_una_cold` without ECN-Echo, outside fast recovery, for either
controller: the congestion state `congestion.new_ack` gives (`open_ack`
outside fast recovery) with Reno, or CUBIC's (`CubicShape`), and the cold
send state's loss fields kept but the previous loss window's end, which the
ACK clears once it reaches that end or SND.MAX (`prevAfter`). -/
theorem advance_una_cold_cc {x d : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps false = ok d)
    (hmss : x.congestion.mss.val ≤ 65535) (hnf : x.congestion.recovery ≠ .Fast) :
    ∃ cg, (congestion.open_ack x.congestion acked una x.send.max = ok cg ∨
        (x.settings.algorithm = .Cubic ∧ CubicShape x.congestion cg)) ∧
      d.congestion = cg ∧ LossKeep x d ack x.send.max ∧ d.ecn = x.ecn ∧
      (acked = 0#u64 → cg.cwnd = x.congestion.cwnd ∧ d.cc.cubic = x.cc.cubic) ∧
      (x.settings.algorithm = .Cubic → CubicCall x.congestion x.cc.cubic acked cg d.cc.cubic) ∧
      (x.settings.algorithm = .Reno → d.cc.cubic = x.cc.cubic) := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFrame : cleared.congestion = x.congestion ∧ cleared.send = x.send ∧
      cleared.settings = x.settings ∧ ColdKeep x cleared ∧ cleared.ecn = x.ecn ∧
      cleared.cc = x.cc := by
    unfold conn.Conn.clear_limited_transmit at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;>
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨clearCong, clearSend, clearSettings, clearCold, clearEcn, clearCc⟩ := clearFrame
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨tws, b1⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  obtain ⟨hk1, hs1, hc1⟩ := sample_from_ack_cc hx1
  have cc1 : x1.cc = x.cc := (sample_from_ack_cubic hx1).trans clearCc
  have cong : x1.congestion = x.congestion := hk1.1.trans clearCong
  have send : x1.send = x.send := hs1.trans clearSend
  have settings : x1.settings = x.settings := hc1.trans clearSettings
  have ecn : x1.ecn = x.ecn := hk1.2.2.1.trans clearEcn
  have cold : ColdKeep x x1 := by
    unfold ColdKeep
    rw [hk1.2.1]
    exact clearCold
  have hrec1 : x1.congestion.recovery = x.congestion.recovery :=
    congrArg congestion.Congestion.recovery cong
  obtain ⟨⟨r1, wf⟩, hr1, h⟩ := bind_ok_inv h
  have hwf : wf = false ∧ r1 = x1.congestion.recovery := by
    revert hr1
    cases hk : x1.congestion.recovery <;> intro hr1
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
    · rw [hrec1] at hk; exact absurd hk hnf
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
  obtain ⟨rfl, rfl⟩ := hwf
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨x3, hx3, h⟩ := bind_ok_inv h
  -- the controller's step
  have step : ∃ cg, (congestion.open_ack x.congestion acked una x.send.max = ok cg ∨
      (x.settings.algorithm = .Cubic ∧ CubicShape x.congestion cg)) ∧
      x3.congestion = cg ∧ x3.send_cold = x1.send_cold ∧ x3.ecn = x1.ecn ∧
      x3.send = x1.send ∧ (acked = 0#u64 → cg.cwnd = x.congestion.cwnd ∧ x3.cc.cubic = x.cc.cubic) ∧
      (x.settings.algorithm = .Cubic → CubicCall x.congestion x.cc.cubic acked cg x3.cc.cubic) ∧
      (x.settings.algorithm = .Reno → x3.cc.cubic = x.cc.cubic) := by
    cases halg : x1.settings.algorithm
    · rw [halg] at hx3
      simp only at hx3
      obtain ⟨y3, hy3, hx3⟩ := bind_ok_inv hx3
      have hx3e : x3 = y3 := (ok_inj hx3).symm
      subst hx3e
      obtain ⟨cg, hcg, hy3⟩ := bind_ok_inv hy3
      rw [← ok_inj hy3]
      have hopen : congestion.open_ack x.congestion acked una x.send.max = ok cg := by
        change congestion.new_ack x1.congestion acked una ack x1.send.max = ok cg at hcg
        rw [cong, send] at hcg
        unfold congestion.new_ack at hcg
        revert hcg
        cases hk : x.congestion.recovery
        · intro hcg
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hcg
          rw [← hk] at hcg; exact hcg
        · exact absurd hk hnf
        · intro hcg
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hcg
          rw [← hk] at hcg; exact hcg
      refine ⟨cg, Or.inl hopen, rfl, rfl, rfl, rfl, fun hz => ?_, fun hcub => ?_,
        fun _ => congrArg (·.cubic) cc1⟩
      · subst hz
        exact ⟨open_ack_zero_cwnd hopen, congrArg (·.cubic) cc1⟩
      · rw [← settings, halg] at hcub
        cases hcub
    · rw [halg] at hx3
      simp only at hx3
      obtain ⟨y3, hy3, hx3⟩ := bind_ok_inv hx3
      have hx3e : x3 = y3 := (ok_inj hx3).symm
      subst hx3e
      obtain ⟨shape, hsc, hec, hsd, -, _⟩ := advance_una_cubic_cc hy3
        (show x1.congestion.mss.val ≤ 65535 by rw [cong]; exact hmss)
        (show x1.congestion.recovery ≠ .Fast by rw [cong]; exact hnf)
      have shape' : CubicShape x1.congestion x3.congestion := shape
      rw [cong] at shape'
      have call0 := advance_una_cubic_call hy3
      have call : CubicCall x1.congestion x1.cc.cubic acked x3.congestion x3.cc.cubic := call0
      rw [cong, cc1] at call
      refine ⟨x3.congestion, Or.inr ⟨by rw [← settings]; exact halg, shape'⟩, rfl, hsc, hec, hsd,
        ?_, fun _ => call, ?_⟩
      · intro empty
        obtain ⟨_, _, _, _, run⟩ := call
        subst empty
        exact cubic_new_ack_zero_state hnf run
      · intro reno
        rw [← settings, halg] at reno
        cases reno
  obtain ⟨cg, hcg, hc3, hsc3, hec3, hsd3, hzero3, hcall3, reno3⟩ := step
  have hpl3 : x3.send_cold.prev_loss_end = x.send_cold.prev_loss_end := by
    rw [hsc3]; exact cold.2.2.2.2.2
  have hmx3 : x3.send.max = x.send.max := by rw [hsd3, send]
  simp only [hpl3, hmx3] at h
  obtain ⟨v, row, h, hv, rcong, rcold, recn, rcc⟩ : ∃ (v : U64) (row : conn.Conn B E),
      conn.Conn.refresh_cold_mask iR iM eR eM row = ok d ∧
      v = prevAfter x.send_cold.prev_loss_end ack x.send.max ∧
      row.congestion = x3.congestion ∧
      row.send_cold = { x3.send_cold with prev_loss_end := v } ∧ row.ecn = x3.ecn ∧
      row.cc = x3.cc := by
    split at h
    · rename_i hc
      simp only [bind_ok] at h
      refine ⟨0#u64, _, h, ?_, rfl, rfl, rfl, rfl⟩
      unfold prevAfter
      rw [ite_eq_left (by simpa using hc)]
    · rename_i hc
      simp only [bind_ok] at h
      refine ⟨x.send_cold.prev_loss_end, _, h, ?_, rfl, rfl, rfl, rfl⟩
      unfold prevAfter
      rw [ite_eq_right (by simpa using hc)]
  have hd := refresh_cold_mask_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
  have hdcc : d.cc = x3.cc := (refresh_cold_mask_cubic h).trans rcc
  refine ⟨cg, hcg, (hd.1.trans rcong).trans hc3, ?_, (hd.2.2.1.trans recn).trans (hec3.trans ecn),
    (fun empty => by rw [hdcc]; exact hzero3 empty),
    (fun hcub => by rw [hdcc]; exact hcall3 hcub),
    fun hreno => by rw [hdcc]; exact reno3 hreno⟩
  unfold LossKeep
  rw [hd.2.1, rcold]
  obtain ⟨flight, budget, last, -, start, _⟩ := cold
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (·.loss_flight) hsc3).trans flight
  · exact (congrArg (·.ep_seg_budget) hsc3).trans budget
  · exact (congrArg (·.ep_last_seq) hsc3).trans last
  · exact (congrArg (·.prev_loss_start) hsc3).trans start
  · exact hv

#print axioms advance_una_cold_cc

/-- `advance_una_inner` without ECN-Echo, outside fast recovery, for either
controller: on either path (cold mask's `COLD_RX` set or not), the congestion
state `congestion.open_ack` gives for the octets acknowledged, SND.UNA before
the ACK and SND.MAX, or CUBIC's (`CubicShape`), and the cold send state's loss
fields as `LossKeep` has them. With a sound `COLD_RX` bit a previous loss
window takes the cold path. The octets acknowledged are the text from
max(SND.UNA, ISS + 1) up to the ACK (`acked`: neither the SYN at ISS nor the FIN
is text), so at most SEG.ACK - max(SND.UNA, ISS + 1), and an ACK that acknowledges no
octet keeps cwnd (RFC 5681 section 3.1). CUBIC takes the cold path (it sets
`COLD_RX`), and the row's congestion and CUBIC state are its new ACK's. -/
theorem advance_una_inner_cc {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps false = ok d)
    (hmss : x.congestion.mss.val ≤ 65535) (hnf : x.congestion.recovery ≠ .Fast)
    (hrx : coldRx x = true → (x.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) :
    ∃ bytes cg, (congestion.open_ack x.congestion bytes x.send.una x.send.max = ok cg ∨
        (x.settings.algorithm = .Cubic ∧ CubicShape x.congestion cg)) ∧
      d.congestion = cg ∧ LossKeep x d ack x.send.max ∧ d.ecn = x.ecn ∧
      bytes.val ≤ ack.val - max x.send.una.val (x.send.iss.val + 1) ∧
      (bytes = 0#u64 → cg.cwnd = x.congestion.cwnd ∧ d.cc.cubic = x.cc.cubic) ∧
      (x.settings.algorithm = .Cubic → CubicCall x.congestion x.cc.cubic bytes cg d.cc.cubic) ∧
      (x.settings.algorithm = .Reno → d.cc.cubic = x.cc.cubic) ∧
      (∀ at' : U64, x.send.fin = .Sent at' →
        bytes.val ≤ at'.val - max x.send.una.val (x.send.iss.val + 1)) := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, hfa, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨ts, hts, h⟩ := bind_ok_inv h
  obtain ⟨te, hte, h⟩ := bind_ok_inv h
  obtain ⟨acked, hacked, h⟩ := bind_ok_inv h
  have hbytes : acked.val ≤ ack.val - max x.send.una.val (x.send.iss.val + 1) := by
    have e := UScalar.add_equiv x.incarnation.send.iss 1#u64
    rw [hi] at e
    simp only [Result.match.ok] at e
    have hiv : i.val = x.incarnation.send.iss.val + (1#u64 : U64).val := e.2.1
    have h1 : (1#u64 : U64).val = 1 := rfl
    have hts' := TcpLayerScoreboard.max64_val hts
    have hte' := TcpLayerScoreboard.min64_val hte
    have hac := TcpLayerScoreboard.sub0_val hacked
    show acked.val ≤ ack.val - max x.incarnation.send.una.val (x.incarnation.send.iss.val + 1)
    omega
  have hbytesFin : ∀ at' : U64, x.send.fin = .Sent at' →
      acked.val ≤ at'.val - max x.send.una.val (x.send.iss.val + 1) := by
    intro at' hs
    have hs' : x.incarnation.send.fin = .Sent at' := hs
    rw [hs'] at hfa
    simp only [Result.ok.injEq, Prod.mk.injEq] at hfa
    have hfa' : fa = at' := hfa.2.symm
    subst hfa'
    have e := UScalar.add_equiv x.incarnation.send.iss 1#u64
    rw [hi] at e
    simp only [Result.match.ok] at e
    have hiv : i.val = x.incarnation.send.iss.val + (1#u64 : U64).val := e.2.1
    have h1 : (1#u64 : U64).val = 1 := rfl
    have hts' := TcpLayerScoreboard.max64_val hts
    have hte' := TcpLayerScoreboard.min64_val hte
    have hac := TcpLayerScoreboard.sub0_val hacked
    show acked.val ≤ fa.val - max x.incarnation.send.una.val (x.incarnation.send.iss.val + 1)
    omega
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy1 : CcKeep x y ∧ y.settings = x.settings ∧ y.send.max = x.send.max ∧
      y.cold_mask.val &&& 18 = x.cold_mask.val &&& 18 ∧ y.cc = x.cc := by
    split at hy
    · have e := left_handshake_edge_cc hy
      have e2 := left_handshake_edge_cubic hy
      exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2, e2⟩
    · rw [← ok_inj hy]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : ∃ cg, (congestion.open_ack x.congestion acked x.send.una x.send.max = ok cg ∨
        (x.settings.algorithm = .Cubic ∧ CubicShape x.congestion cg)) ∧
      x1.congestion = cg ∧ LossKeep x x1 ack x.send.max ∧ x1.ecn = x.ecn ∧
      (acked = 0#u64 → cg.cwnd = x.congestion.cwnd ∧ x1.cc.cubic = x.cc.cubic) ∧
      (x.settings.algorithm = .Cubic → CubicCall x.congestion x.cc.cubic acked cg x1.cc.cubic) ∧
      (x.settings.algorithm = .Reno → x1.cc.cubic = x.cc.cubic) := by
    split at hx1
    · obtain ⟨cg, hcg, hc, hk, he, hz, hcall, hreno⟩ := advance_una_cold_cc hx1
        (by rw [hy1.1.1]; exact hmss) (by rw [hy1.1.1]; exact hnf)
      rw [hy1.1.1, hy1.2.2.1, hy1.2.1] at hcg
      rw [hy1.2.2.1] at hk
      rw [hy1.1.1, hy1.2.2.2.2] at hz
      rw [hy1.1.1, hy1.2.2.2.2, hy1.2.1] at hcall
      exact ⟨cg, hcg, hc, LossKeep.cold_left (ColdKeep.of_eq hy1.1.2.1) hk, he.trans hy1.1.2.2.1,
        hz, hcall, fun reno => by simpa only [hy1.2.2.2.2] using hreno (by rw [hy1.2.1]; exact reno)⟩
    · rename_i hcond
      have m18 : conn.COLD_RX.val ||| conn.COLD_LIMITED.val = 18 := by
        unfold conn.COLD_RX conn.COLD_LIMITED
        decide
      have hz : y.cold_mask.val &&& 18 = 0 := by
        simpa [m18] using hcond
      rw [hy1.2.2.2.1] at hz
      have hple := (quiet_of_mask_clear hrx hz).1
      have hreno := (quiet_of_mask_clear hrx hz).2.2
      obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      obtain ⟨hk2, hs2, -⟩ := sample_from_ack_cc hx2
      obtain ⟨⟨r1, b⟩, hr, hx1⟩ := bind_ok_inv hx1
      have hrec2 : x2.congestion.recovery = x.congestion.recovery := by
        rw [hk2.1, hy1.1.1]
      have hb : b = false ∧ r1 = x2.congestion.recovery := by
        revert hr
        cases hk : x2.congestion.recovery <;> intro hr
        · exact ⟨(Prod.mk.inj (ok_inj hr)).2.symm, (Prod.mk.inj (ok_inj hr)).1.symm⟩
        · rw [hrec2] at hk; exact absurd hk hnf
        · exact ⟨(Prod.mk.inj (ok_inj hr)).2.symm, (Prod.mk.inj (ok_inj hr)).1.symm⟩
      obtain ⟨rfl, rfl⟩ := hb
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hx1
      obtain ⟨cg, hcg, hx1⟩ := bind_ok_inv hx1
      rw [← ok_inj hx1]
      have hopen : congestion.open_ack x.congestion acked x.send.una x.send.max = ok cg := by
        change congestion.open_ack x2.congestion acked x.send.una x2.send.max = ok cg at hcg
        rw [hk2.1, hs2, hy1.1.1, hy1.2.2.1] at hcg
        exact hcg
      refine ⟨cg, Or.inl hopen, rfl, LossKeep.of_cold (ColdKeep.of_eq ?_) hple,
        hk2.2.2.1.trans hy1.1.2.2.1, fun hz => ?_, fun hcub => ?_,
        fun _ => congrArg (·.cubic) ((sample_from_ack_cubic hx2).trans hy1.2.2.2.2)⟩
      · show x2.send_cold = x.send_cold
        rw [hk2.2.1, hy1.1.2.1]
      · subst hz
        exact ⟨open_ack_zero_cwnd hopen,
          congrArg (·.cubic) ((sample_from_ack_cubic hx2).trans hy1.2.2.2.2)⟩
      · rw [hreno] at hcub
        cases hcub
  obtain ⟨cg, hcg, hc1, hk1, he1, hz1, hcall1, reno1⟩ := h1
  refine ⟨acked, cg, hcg, ?_⟩
  let frame := fun row : conn.Conn B E =>
    row.congestion = x1.congestion ∧ ColdKeep x1 row ∧ row.ecn = x1.ecn ∧ row.cc = x1.cc
  have retime {before after : conn.Conn B E} {at_ : U64}
      (run : conn.Conn.set_retransmit iR iM eR eM before at_ = ok after)
      (prior : frame before) : frame after := by
    have timer := set_retransmit_cc run
    exact ⟨timer.1.trans prior.1, prior.2.1.trans (ColdKeep.of_eq timer.2.1),
      timer.2.2.1.trans prior.2.2.1, (set_retransmit_cubic run).trans prior.2.2.2⟩
  have hfin : frame d := by
    split at h
    · split at h
      · obtain ⟨after, timer, done⟩ := bind_ok_inv h
        rw [← ok_inj done]
        exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨after, timer, done⟩ := bind_ok_inv h
            rw [← ok_inj done]
            exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · rw [← ok_inj h]
            exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · obtain ⟨after, timer, done⟩ := bind_ok_inv h
          rw [← ok_inj done]
          exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨after, timer, done⟩ := bind_ok_inv h
      have timed : frame after := by
        split at timer
        · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · split at timer
          · split at timer
            · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
            · split at timer
              · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
              · rw [← ok_inj timer]
                exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      obtain ⟨_, _, done⟩ := bind_ok_inv done
      split at done <;> (rw [← ok_inj done]; exact timed)
  exact ⟨hfin.1.trans hc1, LossKeep.cold_right hk1 hfin.2.1, hfin.2.2.1.trans he1, hbytes, (fun empty => by rw [hfin.2.2.2]; exact hz1 empty),
    (fun hcub => by rw [hfin.2.2.2]; exact hcall1 hcub),
    fun hreno => by rw [hfin.2.2.2]; exact reno1 hreno, hbytesFin⟩

#print axioms advance_una_inner_cc

/-- The SMSS a Reno or CUBIC new ACK leaves is the old one. -/
theorem cc_step_mss {od nw : congestion.Congestion} {bytes una next : U64}
    {alg : congestion.Algorithm}
    (h : congestion.open_ack od bytes una next = ok nw ∨ (alg = .Cubic ∧ CubicShape od nw)) :
    nw.mss = od.mss := by
  rcases h with h | ⟨-, h⟩
  · rw [(open_ack_step h).1]
  · exact h.mss

private theorem adv_ack_in_range {c : conn.Conn B E} {ack : U64}
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val) :
    ∃ low, seq.sub0 c.send.una c.send.max_window = ok low ∧
      ((ack < low) || (ack > c.send.max)) = false := by
  obtain ⟨low, lowRun, lowVal⟩ := TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.una
    c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  exact ⟨low, lowRun, inside⟩

/-- When the first advancing ACK arrives outside SYN-RECEIVED, it seeds the
send window before the ordinary congestion walk. The seed keeps the send
cursors and congestion fields that walk reads. -/
theorem initial_adv_ack_accept
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack : U64}
    {step : arrive.Step}
    (notSynReceived : c.state ≠ .SynReceived)
    (initial : c.send.una = c.send.iss)
    (advances : c.send.una.val < ack.val) (within : ack.val ≤ c.send.max.val)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (liftAck : seq.lift_seq c.send.una seg.ack = ok ack)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (step, c2)) :
    ∃ (wnd pos : U64) (mask : U8),
      let send := { c.send with
        window := wnd
        wl1 := pos
        wl2 := ack
        max_window := if wnd > c.send.max_window then wnd else c.send.max_window }
      let seed := { c with incarnation.cold_mask := mask, incarnation.send := send }
      ColdMaskSound seed ∧
        arrive.Conn.accept_ack iR iM eR eM seed seg sack sackLen ack = ok (step, c2) := by
  obtain ⟨low, lowRun, inside⟩ := adv_ack_in_range (c := c) advances within
  have limitValue : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨pos, liftPos, _⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next seg.seq (by rwa [limitValue] at recvLimit))
  obtain ⟨wnd, windowRun, _⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift shift
  obtain ⟨_, seedRun⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sackLen ack low liftAck lowRun inside notSynReceived
  obtain ⟨mask, _, _, sound, accept⟩ := seedRun ⟨initial, advances⟩ wnd pos liftPos windowRun
  exact ⟨wnd, pos, mask, sound, accept.symm.trans run⟩

/-- The advancing ACK, for either controller, first applies `open_ack` (or
CUBIC's new ACK) to the acknowledged octets. The subsequent SACK check either
keeps that row or enters recovery from the scoreboard. Window and timer
processing preserve the selected congestion state and cold send fields. -/
theorem accept_ack_congestion_cases_cc (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (notTimeWait : c.state ≠ .TimeWait) {step : arrive.Step}
    (hgo : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c2))
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false)
    (hcms : ColdMaskSound c) :
    ∃ (bytes : U64) (cg : congestion.Congestion) (beforeEntry afterEntry : conn.Conn B E),
      (congestion.open_ack c.congestion bytes c.send.una c.send.max = ok cg ∨
        (c.settings.algorithm = .Cubic ∧ CubicShape c.congestion cg)) ∧
      beforeEntry.congestion = cg ∧ LossKeep c beforeEntry ack c.send.max ∧
      beforeEntry.ecn = c.ecn ∧
      beforeEntry.send.una = ack ∧ beforeEntry.send.max = c.send.max ∧
      afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      (afterEntry = beforeEntry ∨
        (arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry false true = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            beforeEntry beforeEntry.sacked afterEntry.congestion)) ∧
      c2.cc = afterEntry.cc ∧
      (c.settings.algorithm = .Cubic → bytes.val ≤ ack.val - c.send.una.val ∧
        CubicCall c.congestion c.cc.cubic bytes cg beforeEntry.cc.cubic) ∧
      (c.settings.algorithm = .Reno → beforeEntry.cc.cubic = c.cc.cubic) ∧
      ((c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true → afterEntry = beforeEntry) ∧
      beforeEntry.send.fin = c.send.fin := by
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨⟨st, timeWait⟩, stateRun, hgo⟩ := bind_ok_inv hgo
  have stateResult : (st, timeWait) = (c.incarnation.state, false) := by
    cases read : c.incarnation.state <;> rw [read] at stateRun <;>
      first | exact False.elim (notTimeWait read) | exact (ok_inj stateRun).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stateResult
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.congestion = c.congestion ∧ ColdKeep c self1 ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.settings = c.settings ∧
      self1.state = c.state ∧ self1.agreed.ecn = c.agreed.ecn ∧ self1.ecn = c.ecn ∧
      (coldRx self1 = true → (self1.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) ∧
      self1.cc = c.cc ∧ self1.send.fin = c.send.fin := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      obtain ⟨learned', sk, segments, mask, hrun, _, _, _, sound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, sound.2, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hcms.2, rfl, rfl⟩
  obtain ⟨s1Cong, s1Cold, s1Una, s1Max, s1Settings, _, s1Ecn, s1Echo, s1Rx, s1Cc, s1Fin⟩ := hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hb2 : e = c.agreed.ecn ∧
      b2 = (match c.agreed.ecn with | .Off => false | .On => true) := by
    rw [show self1.incarnation.agreed.ecn = c.agreed.ecn from s1Ecn] at he
    revert he
    cases c.agreed.ecn <;> intro he <;>
      exact ⟨(Prod.mk.inj (ok_inj he)).1.symm, (Prod.mk.inj (ok_inj he)).2.symm⟩
  obtain ⟨rfl, hb2v⟩ := hb2
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  -- no ECN-Echo is taken: ECN is off or the segment carries none (RFC 3168 section 6.1.2)
  have hblock : (b2 && b3) = false := by
    rcases hnoece with hoff | hnoe
    · rw [hb2v, hoff]; rfl
    · have hb3' : b3 = (TcpProtoSpec.Flags.ofNat seg.flags.val).ece := by
        rw [TcpLayerTopCloseArriveSpec.arrive_has_spec seg.flags arrive.ECE] at hb3
        rw [← TcpLayerTopDataGeneralGoSameAckFields.ece_bit]
        exact (ok_inj hb3).symm
      rw [hb3', hnoe, Bool.and_false]
  rw [hblock] at hgo
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h2
  have hs2 := ok_inj h2
  subst hs2
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hadv3 : ((self1.incarnation.send.una < ack) && (ack <= self1.incarnation.send.max)) = true := by
    rw [show self1.incarnation.send.una = c.send.una from s1Una,
      show self1.incarnation.send.max = c.send.max from s1Max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte, Bool.false_and] at h3
  obtain ⟨bytes, cg, hcg, hc3, hk3, he3, hbytes3, -, hcall3, reno3, -⟩ := advance_una_inner_cc (iR := iR)
    (iM := iM) (eR := eR) (eM := eM) h3 (by rw [s1Cong]; exact hmss) (by rw [s1Cong]; exact hnf)
    (fun hcr => s1Rx (by simpa only [coldRx, s1Ecn] using hcr))
  have hcall : c.settings.algorithm = .Cubic → bytes.val ≤ ack.val - c.send.una.val ∧
      CubicCall c.congestion c.cc.cubic bytes cg self3.cc.cubic := by
    intro hcub
    have hcub1 : self1.settings.algorithm = .Cubic := by rw [s1Settings]; exact hcub
    have k : CubicCall self1.congestion self1.cc.cubic bytes cg self3.cc.cubic := hcall3 hcub1
    rw [s1Cong, s1Cc] at k
    refine ⟨?_, k⟩
    have hb : bytes.val ≤ ack.val - max self1.send.una.val (self1.send.iss.val + 1) := hbytes3
    have hu : self1.send.una.val = c.send.una.val := congrArg UScalar.val s1Una
    omega
  have hk3c : LossKeep c self3 ack c.send.max := by
    have k := LossKeep.cold_left s1Cold hk3
    rwa [s1Max] at k
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have entryMss : self3.congestion.mss.val ≤ 65535 := by
    rw [hc3, cc_step_mss hcg]
    exact s1Cong ▸ hmss
  have self3Settings : self3.settings = c.settings :=
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_full_keeps _ _ _ _ _ _ _ _ false
      h3).2.2.2.2.2.2.2.trans s1Settings
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  rw [((Bool.and_eq_true _ _).mp hadv3).1] at entryRun
  have entry : entered.state = self3.state ∧ entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
      (entered = self3 ∨
        (arrive.Conn.enter_sack_recovery iR iM eR eM self3 false true = ok entered ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            self3 self3.sacked entered.congestion)) ∧
      (entered.cc.cubic.epoch_active = true →
        entered = self3 ∨ (self3.settings.algorithm = .Reno ∧ entered.cc.cubic = self3.cc.cubic)) := by
    have keep (same : entered = self3) :
        entered.state = self3.state ∧ entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
        (entered = self3 ∨
          (arrive.Conn.enter_sack_recovery iR iM eR eM self3 false true = ok entered ∧
            TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
              self3 self3.sacked entered.congestion)) ∧
        (entered.cc.cubic.epoch_active = true →
          entered = self3 ∨ (self3.settings.algorithm = .Reno ∧ entered.cc.cubic = self3.cc.cubic)) :=
      ⟨congrArg conn.Conn.state same, congrArg conn.Conn.send same, congrArg conn.Conn.sacked same,
        Or.inl same, fun _ => Or.inl same⟩
    split at entryRun
    · split at entryRun
      · split at entryRun
        · obtain ⟨sacked, send, _, state, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong_with_epoch entryMss entryRun
          refine ⟨state, send, sacked, outcome.imp id (fun taken => ⟨entryRun, taken.1⟩), ?_⟩
          intro active
          rcases outcome with same | ⟨_, stopped | ⟨reno, cc⟩⟩
          · exact Or.inl same
          · rw [stopped] at active
            cases active
          · exact Or.inr ⟨reno, cc⟩
        · exact keep (ok_inj entryRun).symm
      · exact keep (ok_inj entryRun).symm
    · exact keep (ok_inj entryRun).symm
  have hrest : CcKeep entered c2 ∧ c2.sacked = entered.sacked ∧ c2.cc = entered.cc := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have e4 : CcKeep entered self4 ∧ self4.sacked = entered.sacked ∧ self4.cc = entered.cc := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        have frame := take_window_cc h4
        have keepCc := take_window_cubic h4
        exact ⟨frame,
          (TcpLayerTopDataGeneralGoReactCong.take_window_cong h4).2.1, keepCc⟩
      · rw [← ok_inj h4]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : CcKeep self4 self5 ∧ self5.sacked = self4.sacked ∧ self5.cc = self4.cc := by
      split at h5
      · have keepCc := zwp_acked_cubic h5
        exact ⟨zwp_acked_cc h5, (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong h5).2.1, keepCc⟩
      · rw [← ok_inj h5]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : CcKeep self5 self6 ∧ self6.state = self5.state ∧ self6.sacked = self5.sacked ∧
        self6.cc = self5.cc := by
      split at h6
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      · rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    have final := after_ack_cc hgo
    exact ⟨((e4.1.trans e5.1).trans e6.1).trans final.1,
      final.2.trans (e6.2.2.1.trans (e5.2.1.trans e4.2.1)),
      (after_ack_cubic hgo).trans (e6.2.2.2.trans (e5.2.2.trans e4.2.2))⟩
  refine ⟨bytes, cg, self3, entered, ?_, hc3, hk3c, he3.trans s1Echo,
    advanceFrame.2.2,
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.2.2.2.2.2.trans
      s1Max,
    entry.2.1, hrest.2.1.trans entry.2.2.1, hrest.1, entry.2.2.2.1, hrest.2.2, hcall, ?_, ?_,
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.1.trans s1Fin⟩
  · rwa [s1Cong, s1Una, s1Max, s1Settings] at hcg
  · intro reno
    simpa only [s1Cc] using reno3 (by rw [s1Settings]; exact reno)
  · intro oldController active
    rw [hrest.2.2] at active
    rcases entry.2.2.2.2 active with same | ⟨reno, cc⟩
    · exact same
    · have beforeAlg : self1.settings.algorithm = .Reno := by
        rw [s1Settings, ← self3Settings]
        exact reno
      rw [cc, reno3 beforeAlg, s1Cc] at active
      have cubic := oldController active
      rw [self3Settings, cubic] at reno
      cases reno

/-- The advancing ACK's congestion readback in every state but SYN-RECEIVED and TIME-WAIT,
whether or not the SYN was acknowledged earlier: when SND.UNA is still ISS the ACK check first
seeds the send window (`initial_adv_ack_accept`), which keeps every field the congestion walk
reads, and then runs the same `accept_ack`. -/
theorem adv_ack_congestion_cases_cc (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    {step : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false)
    (hcms : ColdMaskSound c) :
    ∃ (bytes : U64) (cg : congestion.Congestion) (beforeEntry afterEntry : conn.Conn B E),
      (congestion.open_ack c.congestion bytes c.send.una c.send.max = ok cg ∨
        (c.settings.algorithm = .Cubic ∧ CubicShape c.congestion cg)) ∧
      beforeEntry.congestion = cg ∧ LossKeep c beforeEntry ack c.send.max ∧
      beforeEntry.ecn = c.ecn ∧
      beforeEntry.send.una = ack ∧ beforeEntry.send.max = c.send.max ∧
      afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      (afterEntry = beforeEntry ∨
        (arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry false true = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            beforeEntry beforeEntry.sacked afterEntry.congestion)) ∧
      c2.cc = afterEntry.cc ∧
      (c.settings.algorithm = .Cubic → bytes.val ≤ ack.val - c.send.una.val ∧
        CubicCall c.congestion c.cc.cubic bytes cg beforeEntry.cc.cubic) ∧
      (c.settings.algorithm = .Reno → beforeEntry.cc.cubic = c.cc.cubic) ∧
      ((c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true → afterEntry = beforeEntry) ∧
      beforeEntry.send.fin = c.send.fin := by
  by_cases initial : c.send.una = c.send.iss
  · obtain ⟨wnd, pos, mask, sound, accept⟩ :=
      initial_adv_ack_accept (iR := iR) (iM := iM) (eR := eR) (eM := eM) notSynReceived initial
        hadv hle recvLimit shift hlift hgo
    exact accept_ack_congestion_cases_cc
      (c := { c with
        incarnation.cold_mask := mask
        incarnation.send := { c.send with
          window := wnd
          wl1 := pos
          wl2 := ack
          max_window := if wnd > c.send.max_window then wnd else c.send.max_window } })
      lwE hsacked hlim hmss notTimeWait accept hadv hle hnf hnoece sound
  obtain ⟨low, lowRun, inside⟩ := adv_ack_in_range (c := c) hadv hle
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) :=
    fun ⟨same, _⟩ => initial same
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low hlift lowRun inside notSynReceived
  rw [wrapper notInitial] at hgo
  exact accept_ack_congestion_cases_cc lwE hsacked hlim hmss notTimeWait hgo hadv hle hnf hnoece hcms

#print axioms adv_ack_congestion_cases_cc

/-- The ordinary advancing ACK, for either controller, with explicit evidence
that the final row did not enter fast recovery. -/
theorem adv_open_congestion_cc (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false)
    (hcms : ColdMaskSound c)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    ∃ bytes cg, (congestion.open_ack c.congestion bytes c.send.una c.send.max = ok cg ∨
        (c.settings.algorithm = .Cubic ∧ CubicShape c.congestion cg)) ∧
      c2.congestion = cg ∧ LossKeep c c2 ack c.send.max ∧ c2.ecn = c.ecn ∧
      (c.settings.algorithm = .Cubic → bytes.val ≤ ack.val - c.send.una.val ∧
        CubicCall c.congestion c.cc.cubic bytes cg c2.cc.cubic) ∧
      (c.settings.algorithm = .Reno → c2.cc.cubic = c.cc.cubic) := by
  obtain ⟨bytes, cg, beforeEntry, afterEntry, openAck, beforeCong, beforeCold, beforeEcn, _, _, _, _,
    tail, hentry, tailCc, call, reno, _⟩ :=
    adv_ack_congestion_cases_cc lwE hsacked hlim hmss
      notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hnf hnoece hcms
  rcases hentry with same | ⟨_, entered⟩
  · subst afterEntry
    exact ⟨bytes, cg, openAck, tail.1.trans beforeCong,
      LossKeep.cold_right beforeCold (ColdKeep.of_eq tail.2.1), tail.2.2.1.trans beforeEcn,
      (fun hcub => ⟨(call hcub).1, by rw [tailCc]; exact (call hcub).2⟩),
      fun hreno => by rw [tailCc]; exact reno hreno⟩
  · exact (quiet ((congrArg congestion.Congestion.recovery tail.1).trans entered.2.2.2.2.1)).elim

#print axioms adv_open_congestion_cc

/-! ### An ACK whose ECN-Echo is taken (RFC 3168 section 6.1.2) -/

open TcpLayerTopCloseArriveAckSpec (EceAckFrame)

/-- `handle_ece` (RFC 3168 section 6.1.2): SMSS, `recover`, the recovery flag
and the duplicate count kept, cwnd and ssthresh not raised, `round_end` kept
or at SND.MAX, and the rest of the row but the ECN state, the timers, the
cold mask and CUBIC's state kept. -/
theorem handle_ece_cc {c d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok d)
    (hwf : CongestionWf c.congestion c.cc.cubic) :
    EceAckFrame c.congestion d.congestion ∧
      (d.congestion.round_end = c.congestion.round_end ∨ d.congestion.round_end = c.send.max) ∧
      d.send_cold = c.send_cold ∧ d.send = c.send ∧ d.settings = c.settings ∧
      d.state = c.state ∧ d.agreed = c.agreed ∧ d.sacked = c.sacked ∧
      CongestionWf d.congestion d.cc.cubic := by
  obtain ⟨cm, tm, cg, ecn', cb, hrun, hwf', -, -, -, -, -, -, -, -, -, -, -, hframe⟩ :=
    TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM c hwf
  have hround := (TcpLayerTopDataGeneralGoReactCong.handle_ece_round_cold hwf.1 hrun).1
  rw [hrun] at h
  obtain rfl := ok_inj h
  exact ⟨hframe, hround, rfl, rfl, rfl, rfl, rfl, rfl, hwf'⟩

#print axioms handle_ece_cc

/-- `advance_una_cold` with ECN-Echo taken, outside fast recovery: the
duplicate count cleared and fast recovery off, cwnd held (RFC 3168 section
6.1.2), and the cold send state's loss fields as `LossKeep` has them. -/
theorem advance_una_cold_ece_with_epoch {x d : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps true = ok d)
    (hnf : x.congestion.recovery ≠ .Fast) :
    d.congestion = { x.congestion with duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep x d ack x.send.max ∧ d.cc.cubic = x.cc.cubic := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFrame : cleared.congestion = x.congestion ∧ cleared.send = x.send ∧
      cleared.settings = x.settings ∧ ColdKeep x cleared ∧ cleared.cc.cubic = x.cc.cubic := by
    unfold conn.Conn.clear_limited_transmit at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;>
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨clearCong, clearSend, -, clearCold, clearEpoch⟩ := clearFrame
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨tws, b1⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  obtain ⟨hk1, hs1, -⟩ := sample_from_ack_cc hx1
  have sampleEpoch := congrArg (·.cubic) (sample_from_ack_cubic hx1)
  have hmx1 : x1.send.max = x.send.max := by rw [hs1, clearSend]
  have cong : x1.congestion = x.congestion := hk1.1.trans clearCong
  have cold : ColdKeep x x1 := by
    unfold ColdKeep
    rw [hk1.2.1]
    exact clearCold
  have hrec1 : x1.congestion.recovery = x.congestion.recovery :=
    congrArg congestion.Congestion.recovery cong
  obtain ⟨⟨r1, wf⟩, hr1, h⟩ := bind_ok_inv h
  have hwf : wf = false ∧ r1 = x1.congestion.recovery := by
    revert hr1
    cases hk : x1.congestion.recovery <;> intro hr1
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
    · rw [hrec1] at hk; exact absurd hk hnf
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
  obtain ⟨rfl, rfl⟩ := hwf
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, eq_self_iff_true, ite_true,
    ↓reduceIte, bind_ok] at h
  have hpl : x1.send_cold.prev_loss_end = x.send_cold.prev_loss_end := cold.2.2.2.2.2
  simp only [hpl, hmx1] at h
  obtain ⟨v, row, h, hv, rcong, rcold, epoch⟩ : ∃ (v : U64) (row : conn.Conn B E),
      conn.Conn.refresh_cold_mask iR iM eR eM row = ok d ∧
      v = prevAfter x.send_cold.prev_loss_end ack x.send.max ∧
      row.congestion = { x1.congestion with duplicate_acks := 0#u64, recovery := .None } ∧
      row.send_cold = { x1.send_cold with prev_loss_end := v } ∧ row.cc.cubic = x1.cc.cubic := by
    split at h
    · rename_i hc
      simp only [bind_ok] at h
      refine ⟨0#u64, _, h, ?_, rfl, rfl, rfl⟩
      unfold prevAfter
      rw [ite_eq_left (by simpa using hc)]
    · rename_i hc
      simp only [bind_ok] at h
      refine ⟨x.send_cold.prev_loss_end, _, h, ?_, rfl, rfl, rfl⟩
      unfold prevAfter
      rw [ite_eq_right (by simpa using hc)]
  have hd := refresh_cold_mask_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
  refine ⟨?_, ?_, ?_⟩
  · rw [hd.1, rcong, cong]
  · unfold LossKeep
    rw [hd.2.1, rcold]
    obtain ⟨flight, budget, last, -, start, _⟩ := cold
    exact ⟨flight, budget, last, start, hv⟩
  · obtain ⟨_, updated⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM row d h
    rw [updated]
    exact epoch.trans (sampleEpoch.trans clearEpoch)

#print axioms advance_una_cold_ece_with_epoch

/-- `advance_una_inner` with ECN-Echo taken, outside fast recovery: always
the cold path, which clears the duplicate count and fast recovery and holds
cwnd, and the cold send state's loss fields as `LossKeep` has them. -/
theorem advance_una_inner_ece_with_epoch {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps true = ok d)
    (hnf : x.congestion.recovery ≠ .Fast) :
    d.congestion = { x.congestion with duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep x d ack x.send.max ∧ d.cc.cubic = x.cc.cubic := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨acked, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy1 : CcKeep x y ∧ y.settings = x.settings ∧ y.send.max = x.send.max := by
    split at hy
    · have e := left_handshake_edge_cc hy
      exact ⟨e.1, e.2.1, e.2.2.1⟩
    · rw [← ok_inj hy]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have leftEpoch : y.cc.cubic = x.cc.cubic := by
    split at hy
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      iterate 3 (obtain ⟨_, _, hy⟩ := bind_ok_inv hy)
      rw [← ok_inj hy]
    · rw [← ok_inj hy]
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : x1.congestion = { x.congestion with duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep x x1 ack x.send.max ∧ x1.cc.cubic = x.cc.cubic := by
    split at hx1
    · obtain ⟨hc, hk, epoch⟩ := advance_una_cold_ece_with_epoch hx1 (by rw [hy1.1.1]; exact hnf)
      rw [hy1.1.1] at hc
      rw [hy1.2.2] at hk
      exact ⟨hc, LossKeep.cold_left (ColdKeep.of_eq hy1.1.2.1) hk, epoch.trans leftEpoch⟩
    · rename_i hcond
      simp at hcond
  obtain ⟨hc1, hk1, epoch⟩ := h1
  let frame := fun row : conn.Conn B E =>
    row.congestion = x1.congestion ∧ ColdKeep x1 row ∧ row.ecn = x1.ecn ∧ row.cc.cubic = x1.cc.cubic
  have retime {before after : conn.Conn B E} {at_ : U64}
      (run : conn.Conn.set_retransmit iR iM eR eM before at_ = ok after)
      (prior : frame before) : frame after := by
    have timer := set_retransmit_cc run
    have cubic : after.cc.cubic = before.cc.cubic := by
      unfold conn.Conn.set_retransmit at run
      obtain ⟨_, _, run⟩ := bind_ok_inv run
      rw [← ok_inj run]
    exact ⟨timer.1.trans prior.1, prior.2.1.trans (ColdKeep.of_eq timer.2.1),
      timer.2.2.1.trans prior.2.2.1, cubic.trans prior.2.2.2⟩
  have hfin : frame d := by
    split at h
    · split at h
      · obtain ⟨after, timer, done⟩ := bind_ok_inv h
        rw [← ok_inj done]
        exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨after, timer, done⟩ := bind_ok_inv h
            rw [← ok_inj done]
            exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · rw [← ok_inj h]
            exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · obtain ⟨after, timer, done⟩ := bind_ok_inv h
          rw [← ok_inj done]
          exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨after, timer, done⟩ := bind_ok_inv h
      have timed : frame after := by
        split at timer
        · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · split at timer
          · split at timer
            · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
            · split at timer
              · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
              · rw [← ok_inj timer]
                exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      obtain ⟨_, _, done⟩ := bind_ok_inv done
      split at done <;> (rw [← ok_inj done]; exact timed)
  exact ⟨hfin.1.trans hc1, LossKeep.cold_right hk1 hfin.2.1, hfin.2.2.2.trans epoch⟩

theorem advance_una_inner_ece {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps true = ok d)
    (hnf : x.congestion.recovery ≠ .Fast) :
    d.congestion = { x.congestion with duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep x d ack x.send.max := by
  obtain ⟨congestion, loss, _⟩ := advance_una_inner_ece_with_epoch h hnf
  exact ⟨congestion, loss⟩

#print axioms advance_una_inner_ece_with_epoch
#print axioms advance_una_inner_ece

open TcpLayerTopDataGeneralGoTextRecv (ecnOn) in
open TcpLayerTopDataGeneralGoSameAckFields (eceCut eceBlock eceGuard ece_bit) in
/-- `accept_ack` in any state but TIME-WAIT, with `c.agreed.ecn = .On`, `ECE = true`,
`¬ eceCut c seg`, outside fast recovery (`c.congestion.recovery ≠ .Fast`,
`c2.congestion.recovery ≠ .Fast`): `handle_ece` is a no-op (`self2 = self1`) and
`advance_una_inner_ece` leaves `c2.congestion = { c.congestion with duplicate_acks := 0#u64,
recovery := .None }`; the SACK check keeps that row, and window, timer and finish-state
processing keep its congestion state and CUBIC epoch. -/
theorem accept_ack_ece_no_eceCut_congestion {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {step : arrive.Step}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notTimeWait : c.state ≠ .TimeWait)
    (hgo : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c2))
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true)
    (hnc : ¬ eceCut c seg)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    c2.congestion = { c.congestion with duplicate_acks := 0#u64, recovery := .None } ∧
      c2.cc.cubic = c.cc.cubic := by
  have hmss : c.congestion.mss.val ≤ 65535 := hwfc.1
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨⟨st, timeWait⟩, stateRun, hgo⟩ := bind_ok_inv hgo
  have stateResult : (st, timeWait) = (c.incarnation.state, false) := by
    cases read : c.incarnation.state <;> rw [read] at stateRun <;>
      first | exact False.elim (notTimeWait read) | exact (ok_inj stateRun).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stateResult
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.ecn = c.ecn ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.send.fin = c.send.fin ∧
      self1.agreed.ecn = c.agreed.ecn ∧ self1.cc.cubic = c.cc.cubic ∧
      self1.send.iss = c.send.iss := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      obtain ⟨_, _, _, _, hrun, _, _, _, _⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1EcnField, s1Cong, s1Una, s1Max, s1Fin, s1Ecn, s1Cubic, s1Iss⟩ := hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hb2 : e = .On ∧ b2 = true := by
    rw [show self1.incarnation.agreed.ecn = .On from s1Ecn.trans hon] at he
    exact ⟨(Prod.mk.inj (ok_inj he)).1.symm, (Prod.mk.inj (ok_inj he)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hb2
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  have hb3t : b3 = true := by
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec seg.flags arrive.ECE] at hb3
    rw [← (ok_inj hb3), ece_bit]
    exact hece
  subst hb3t
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  simp only [Bool.and_self, eq_self_iff_true, ite_true, ↓reduceIte] at h2
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := .On } } :
      conn.Conn B E) = self1 := by
    have : self1.agreed.ecn = .On := s1Ecn.trans hon
    rw [← this]
  rw [hs1eta] at h2
  have hbc : eceBlock c seg = true := by
    unfold eceBlock ecnOn
    rw [hon, ece_bit, hece]; rfl
  have hg : eceGuard c := by
    by_contra hng; exact hnc ⟨hbc, hng⟩
  have hg1 : self1.incarnation.send.una.val = self1.incarnation.send.iss.val ∨
      self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd self1.incarnation.send).val ≤ self1.incarnation.ecn.reduced_until.val := by
    change self1.send.una.val = self1.send.iss.val ∨ self1.send.una.val < self1.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd self1.send).val ≤ self1.ecn.reduced_until.val
    rw [s1Una, s1Iss, s1EcnField, TcpLayerTier1.eceDataEnd_congr s1Fin s1Max]
    exact hg
  have hs2eq : self1 = self2 := by
    obtain ⟨rg, -, rsame⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM self1 self2 h2
    exact (hg1.elim (fun e => rsame (UScalar.eq_of_val_eq e)) rg).symm
  subst hs2eq
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hadv3 : ((self1.incarnation.send.una < ack) && (ack <= self1.incarnation.send.max)) =
      true := by
    rw [show self1.incarnation.send.una = c.send.una from s1Una,
      show self1.incarnation.send.max = c.send.max from s1Max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte, Bool.and_self] at h3
  obtain ⟨hc3, -, cubic3⟩ := advance_una_inner_ece_with_epoch (iR := iR) (iM := iM) (eR := eR) (eM := eM) h3
    (by rw [s1Cong]; exact hnf)
  rw [s1Cong] at hc3
  have entryMss : self3.congestion.mss.val ≤ 65535 := by
    rw [hc3]; exact hmss
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  rw [((Bool.and_eq_true _ _).mp hadv3).1] at entryRun
  have entry : entered = self3 ∨
      TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
        self3 self3.sacked entered.congestion := by
    split at entryRun
    · split at entryRun
      · split at entryRun
        · exact (TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong entryMss
            entryRun).2.2.2.2
        · exact Or.inl (ok_inj entryRun).symm
      · exact Or.inl (ok_inj entryRun).symm
    · exact Or.inl (ok_inj entryRun).symm
  have hrest : c2.congestion = entered.congestion ∧ c2.cc.cubic = entered.cc.cubic := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have e4 : self4.congestion = entered.congestion ∧ self4.cc.cubic = entered.cc.cubic := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        exact ⟨(take_window_cc h4).1, congrArg (·.cubic) (take_window_cubic h4)⟩
      · rw [← ok_inj h4]
        exact ⟨rfl, rfl⟩
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : self5.congestion = self4.congestion ∧ self5.cc.cubic = self4.cc.cubic := by
      split at h5
      · exact ⟨(zwp_acked_cc h5).1, congrArg (·.cubic) (zwp_acked_cubic h5)⟩
      · rw [← ok_inj h5]
        exact ⟨rfl, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : self6.congestion = self5.congestion ∧ self6.cc.cubic = self5.cc.cubic := by
      split at h6
      · obtain ⟨_, _, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]
        exact ⟨rfl, rfl⟩
      · rw [← ok_inj h6]
        exact ⟨rfl, rfl⟩
    exact ⟨(after_ack_cc hgo).1.1.trans (e6.1.trans (e5.1.trans e4.1)),
      (congrArg (·.cubic) (after_ack_cubic hgo)).trans (e6.2.trans (e5.2.trans e4.2))⟩
  rcases entry with rfl | hsec
  · exact ⟨hrest.1.trans hc3, hrest.2.trans (cubic3.trans s1Cubic)⟩
  · exact (quiet ((congrArg congestion.Congestion.recovery hrest.1).trans hsec.2.2.2.2.1)).elim

open TcpLayerTopDataGeneralGoSameAckFields (eceCut) in
/-- On an advancing ACK in any state but SYN-RECEIVED and TIME-WAIT with
`c.agreed.ecn = .On`, `ECE = true`, `¬ eceCut c seg`, outside fast recovery
(`c.congestion.recovery ≠ .Fast`, `c2.congestion.recovery ≠ .Fast`), whether or not the SYN was
acknowledged earlier (`initial_adv_ack_accept` seeds the send window first when SND.UNA is still
ISS): `c2.congestion = { c.congestion with duplicate_acks := 0#u64, recovery := .None }`
and the CUBIC epoch is kept. -/
theorem adv_ece_no_eceCut_congestion {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true)
    (hnc : ¬ eceCut c seg)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    c2.congestion = { c.congestion with duplicate_acks := 0#u64, recovery := .None } ∧
      c2.cc.cubic = c.cc.cubic := by
  by_cases initial : c.send.una = c.send.iss
  · obtain ⟨wnd, pos, mask, -, accept⟩ :=
      initial_adv_ack_accept (iR := iR) (iM := iM) (eR := eR)
        (eM := eM) notSynReceived initial hadv hle recvLimit shift hlift hgo
    exact accept_ack_ece_no_eceCut_congestion
      (c := { c with
        incarnation.cold_mask := mask
        incarnation.send := { c.send with
          window := wnd
          wl1 := pos
          wl2 := ack
          max_window := if wnd > c.send.max_window then wnd else c.send.max_window } })
      lwE hsacked hlim hwfc notTimeWait accept hadv hle hnf hon hece hnc quiet
  obtain ⟨low, lowRun, lowVal⟩ := TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.una
    c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by change ¬ ack.val < low.val; omega
    have above : ¬ ack > c.send.max := by change ¬ c.send.max.val < ack.val; omega
    simp [below, above]
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) :=
    fun ⟨same, _⟩ => initial same
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low hlift lowRun inside notSynReceived
  rw [wrapper notInitial] at hgo
  exact accept_ack_ece_no_eceCut_congestion lwE hsacked hlim hwfc notTimeWait hgo hadv hle hnf
    hon hece hnc quiet

#print axioms accept_ack_ece_no_eceCut_congestion
#print axioms adv_ece_no_eceCut_congestion

open TcpLayerTopDataGeneralGoSameAckFields (eceCut) in
/-- Read the CUBIC state of an advancing ACK without a cut or a recovery entry. -/
theorem adv_open_epoch (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (nonFast : c.congestion.recovery ≠ .Fast) (quiet : c2.congestion.recovery ≠ .Fast)
    (cold : ColdMaskSound c) (noCut : ¬ eceCut c seg) :
    (c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd) ∨
    (c.settings.algorithm = .Reno ∧ c2.cc.cubic = c.cc.cubic) ∨
    ∃ acked, c.settings.algorithm = .Cubic ∧ acked.val ≤ ack.val - c.send.una.val ∧
      CubicCall c.congestion c.cc.cubic acked c2.congestion c2.cc.cubic := by
  by_cases echo : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true
  · obtain ⟨kept, epoch⟩ := adv_ece_no_eceCut_congestion lwE hsacked hlim hwfc
      notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle nonFast echo.1 echo.2 noCut quiet
    have window := congrArg congestion.Congestion.cwnd kept
    exact Or.inl ⟨epoch, window⟩
  · have noEcho : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false := by
      cases enabled : c.agreed.ecn
      · exact Or.inl rfl
      · cases ece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece
        · exact Or.inr rfl
        · exact (echo ⟨enabled, ece⟩).elim
    obtain ⟨acked, cg, _, actual, _, _, cubic, reno⟩ := adv_open_congestion_cc lwE hsacked
      hlim hwfc.1 notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle nonFast noEcho cold quiet
    by_cases isReno : c.settings.algorithm = .Reno
    · exact Or.inr (Or.inl ⟨isReno, reno isReno⟩)
    · have isCubic : c.settings.algorithm = .Cubic := by
        cases value : c.settings.algorithm
        · exact (isReno value).elim
        · rfl
      obtain ⟨count, call⟩ := cubic isCubic
      exact Or.inr (Or.inr ⟨acked, isCubic, count, by rw [actual]; exact call⟩)

/-- The advancing ACK whose ECN-Echo is taken (ECN agreed, ECE set): first
`handle_ece` (RFC 3168 section 6.1.2), whose congestion state `ce` keeps SMSS
and `recover` and raises neither cwnd nor ssthresh, then the cold path of
`advance_una_inner`, which clears the duplicate count and fast recovery and
holds cwnd. The SACK check either keeps that row or enters recovery from the
scoreboard; window and timer processing keep the congestion and cold send
state. -/
theorem accept_ack_congestion_cases_ece (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notTimeWait : c.state ≠ .TimeWait) {step : arrive.Step}
    (hgo : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c2))
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true) :
    ∃ (ce : congestion.Congestion) (beforeEntry afterEntry : conn.Conn B E),
      EceAckFrame c.congestion ce ∧
      ((c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) → ce = c.congestion) ∧
      (ce.round_end = c.congestion.round_end ∨ ce.round_end = c.send.max) ∧
      beforeEntry.congestion = { ce with duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep c beforeEntry ack c.send.max ∧
      beforeEntry.send.una = ack ∧ beforeEntry.send.max = c.send.max ∧
      afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      (afterEntry = beforeEntry ∨
        (arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry true true = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            beforeEntry beforeEntry.sacked afterEntry.congestion)) ∧
      ((c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true → c2.cc.cubic = c.cc.cubic ∧
          c2.congestion.cwnd = c.congestion.cwnd ∧ c2.congestion.recovery ≠ .Fast) ∧
      beforeEntry.send.fin = c.send.fin ∧
      (¬ (c.send.una.val < c.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
        c.send.una.val ≠ c.send.iss.val →
        ce.mss = c.congestion.mss ∧
        ce.cwnd.val ≤ TcpLayerTopStreamClosedRxCutBase.cutCwnd c.settings.algorithm
          c.congestion.cwnd.val (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
        ce.ssthresh.val ≤ lossThresholdFor (TcpLayerTopCloseArriveUnaSpec.isCubic c.settings.algorithm)
          (c.send.max.val - c.send.una.val) c.congestion.mss.val) ∧
      (c.congestion.mss.val ≤ c.congestion.cwnd.val →
        c.congestion.mss.val ≤ c.congestion.ssthresh.val →
        ce.mss.val ≤ ce.cwnd.val ∧ ce.mss.val ≤ ce.ssthresh.val) := by
  have hmss : c.congestion.mss.val ≤ 65535 := hwfc.1
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨⟨st, timeWait⟩, stateRun, hgo⟩ := bind_ok_inv hgo
  have stateResult : (st, timeWait) = (c.incarnation.state, false) := by
    cases read : c.incarnation.state <;> rw [read] at stateRun <;>
      first | exact False.elim (notTimeWait read) | exact (ok_inj stateRun).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stateResult
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.congestion = c.congestion ∧ ColdKeep c self1 ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.settings = c.settings ∧
      self1.state = c.state ∧ self1.agreed.ecn = c.agreed.ecn ∧
      self1.cc = c.cc ∧ self1.send.fin = c.send.fin ∧
      self1.ecn.reduced_until = c.ecn.reduced_until ∧ self1.send.iss = c.send.iss := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      obtain ⟨learned', sk, segments, mask, hrun, _, _, _, _⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1Cong, s1Cold, s1Una, s1Max, s1Settings, s1State, s1Ecn, s1Cc, s1Fin, s1Ru, s1Iss⟩ :=
    hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hb2 : e = .On ∧ b2 = true := by
    rw [show self1.incarnation.agreed.ecn = .On from s1Ecn.trans hon] at he
    exact ⟨(Prod.mk.inj (ok_inj he)).1.symm, (Prod.mk.inj (ok_inj he)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hb2
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  have hb3t : b3 = true := by
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec seg.flags arrive.ECE] at hb3
    rw [← (ok_inj hb3), TcpLayerTopDataGeneralGoSameAckFields.ece_bit]
    exact hece
  subst hb3t
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  simp only [Bool.and_self, eq_self_iff_true, ite_true, ↓reduceIte] at h2
  -- `handle_ece` on the row with ECN agreed
  let prepared : conn.Conn B E := { self1 with incarnation.agreed.ecn := .On }
  change arrive.Conn.handle_ece iR iM eR eM prepared = ok self2 at h2
  have sourceWf : CongestionWf prepared.congestion prepared.cc.cubic := by
    change CongestionWf self1.congestion self1.cc.cubic
    rw [s1Cong, s1Cc]
    exact hwfc
  obtain ⟨frame2, round2, cold2, send2, settings2, state2, -, -, -⟩ :=
    handle_ece_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h2 sourceWf
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hadv3 : ((self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max)) =
      true := by
    rw [show self2.incarnation.send.una = c.send.una from
        (congrArg conn.Sending.una send2).trans s1Una,
      show self2.incarnation.send.max = c.send.max from
        (congrArg conn.Sending.max send2).trans s1Max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte, Bool.and_self] at h3
  obtain ⟨hc3, hk3, epoch3⟩ := advance_una_inner_ece_with_epoch (iR := iR) (iM := iM) (eR := eR) (eM := eM) h3
    (by rw [frame2.2.2.1]; exact (show self1.congestion.recovery ≠ .Fast by rw [s1Cong]; exact hnf))
  have hk3c : LossKeep c self3 ack c.send.max := by
    have k := LossKeep.cold_left
      (s1Cold.trans (ColdKeep.of_eq (show self2.send_cold = self1.send_cold from cold2))) hk3
    rwa [show self2.send.max = c.send.max from
      (congrArg conn.Sending.max send2).trans s1Max] at k
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have entryMss : self3.congestion.mss.val ≤ 65535 := by
    rw [hc3]
    show self2.congestion.mss.val ≤ 65535
    rw [frame2.1]
    exact (show self1.congestion.mss.val ≤ 65535 by rw [s1Cong]; exact hmss)
  have self3Settings : self3.settings = c.settings :=
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_full_keeps _ _ _ _ _ _ _ _ true
      h3).2.2.2.2.2.2.2.trans (settings2.trans s1Settings)
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  rw [((Bool.and_eq_true _ _).mp hadv3).1] at entryRun
  have entry : entered.state = self3.state ∧ entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
      (entered = self3 ∨
      (arrive.Conn.enter_sack_recovery iR iM eR eM self3 true true = ok entered ∧
        TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
          self3 self3.sacked entered.congestion)) ∧
      (entered.cc.cubic.epoch_active = true →
        entered = self3 ∨ (self3.settings.algorithm = .Reno ∧ entered.cc.cubic = self3.cc.cubic)) := by
    have keep (same : entered = self3) : entered.state = self3.state ∧
        entered.send = self3.send ∧ entered.sacked = self3.sacked ∧ (entered = self3 ∨
          (arrive.Conn.enter_sack_recovery iR iM eR eM self3 true true = ok entered ∧
            TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
              self3 self3.sacked entered.congestion)) ∧
        (entered.cc.cubic.epoch_active = true →
          entered = self3 ∨ (self3.settings.algorithm = .Reno ∧ entered.cc.cubic = self3.cc.cubic)) :=
      ⟨congrArg conn.Conn.state same, congrArg conn.Conn.send same, congrArg conn.Conn.sacked same,
        Or.inl same, fun _ => Or.inl same⟩
    split at entryRun
    · split at entryRun
      · split at entryRun
        · obtain ⟨sacked, send, _, state, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong_with_epoch entryMss entryRun
          refine ⟨state, send, sacked, outcome.imp id (fun taken => ⟨entryRun, taken.1⟩), ?_⟩
          intro active
          rcases outcome with same | ⟨_, stopped | ⟨reno, cc⟩⟩
          · exact Or.inl same
          · rw [stopped] at active
            cases active
          · exact Or.inr ⟨reno, cc⟩
        · exact keep (ok_inj entryRun).symm
      · exact keep (ok_inj entryRun).symm
    · exact keep (ok_inj entryRun).symm
  have hrest : CcKeep entered c2 ∧ c2.sacked = entered.sacked ∧ c2.cc = entered.cc := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have e4 : CcKeep entered self4 ∧ self4.sacked = entered.sacked ∧ self4.cc = entered.cc := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        have frame := take_window_cc h4
        have controller := take_window_cubic h4
        exact ⟨frame,
          (TcpLayerTopDataGeneralGoReactCong.take_window_cong h4).2.1, controller⟩
      · rw [← ok_inj h4]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : CcKeep self4 self5 ∧ self5.sacked = self4.sacked ∧ self5.cc = self4.cc := by
      split at h5
      · exact ⟨zwp_acked_cc h5, (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong h5).2.1, zwp_acked_cubic h5⟩
      · rw [← ok_inj h5]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : CcKeep self5 self6 ∧ self6.state = self5.state ∧ self6.sacked = self5.sacked ∧
        self6.cc = self5.cc := by
      split at h6
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      · rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    have final := after_ack_cc hgo
    exact ⟨((e4.1.trans e5.1).trans e6.1).trans final.1,
      final.2.trans (e6.2.2.1.trans (e5.2.1.trans e4.2.1)),
      (after_ack_cubic hgo).trans (e6.2.2.2.trans (e5.2.2.trans e4.2.2))⟩
  refine ⟨self2.congestion, self3, entered, ?_, ?_, ?_, hc3, hk3c,
    advanceFrame.2.2,
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.2.2.2.2.2.trans
      ((congrArg conn.Sending.max send2).trans s1Max),
    entry.2.1, hrest.2.1.trans entry.2.2.1, hrest.1, entry.2.2.2.1, ?_,
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.1.trans ((congrArg conn.Sending.fin send2).trans s1Fin), ?_, ?_⟩
  · rw [← s1Cong]; exact frame2
  · -- inside the reduced window `handle_ece` returns at its guard
    intro hg
    have hg1 : self1.send.una.val < self1.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd self1.send).val ≤ self1.ecn.reduced_until.val := by
      rw [s1Una, s1Ru, TcpLayerTier1.eceDataEnd_congr s1Fin s1Max]
      exact hg
    rw [TcpLayerTopCloseArriveAckSpec.handle_ece_guard_same h2 hg1, s1Cong]
  · rw [← s1Cong, ← s1Max]
    exact round2
  · intro oldController active
    rw [hrest.2.2] at active
    have beforeEntry : self3.cc.cubic.epoch_active = true := by
      rcases entry.2.2.2.2 active with same | ⟨_, cc⟩
      · rwa [same] at active
      · rwa [cc] at active
    rw [epoch3] at beforeEntry
    rcases TcpLayerTopDataGeneralGoReactCong.handle_ece_epoch h2 with stopped | ⟨epoch2, kept⟩
    · rw [stopped] at beforeEntry
      cases beforeEntry
    · rw [epoch2, s1Cc] at beforeEntry
      have cubic := oldController beforeEntry
      have same : entered = self3 := by
        rcases entry.2.2.2.2 active with same | ⟨reno, _⟩
        · exact same
        · rw [self3Settings, cubic] at reno
          cases reno
      have window := kept (by rw [s1Settings]; exact cubic)
      rw [s1Cong] at window
      rw [hrest.2.2, hrest.1.1, same, epoch3, epoch2, s1Cc, hc3]
      exact ⟨rfl, window, nofun⟩
  · -- past the guard `handle_ece` cuts (RFC 3168 section 6.1.2)
    intro hng hne
    obtain ⟨cm, cw, css⟩ := TcpLayerTopStreamClosedRxCutBase.handle_ece_cut_cong
      (c := prepared) (h := h2)
      (hwf := sourceWf)
      (hne := by
        show self1.send.una.val ≠ self1.send.iss.val
        rw [s1Una, s1Iss]; exact hne)
      (h1 := by
        show self1.ecn.reduced_until.val ≤ self1.send.una.val
        rw [s1Ru, s1Una]; omega)
      (h2 := by
        show self1.ecn.reduced_until.val < (TcpLayerTier1.eceDataEnd self1.send).val
        rw [s1Ru, TcpLayerTier1.eceDataEnd_congr s1Fin s1Max]; omega)
    have cm' : self2.congestion.mss = self1.congestion.mss := cm
    have cw' : self2.congestion.cwnd.val ≤ TcpLayerTopStreamClosedRxCutBase.cutCwnd
        self1.settings.algorithm self1.congestion.cwnd.val
        (self1.send.max.val - self1.send.una.val) self1.congestion.mss.val := cw
    have css' : self2.congestion.ssthresh.val ≤ lossThresholdFor
        (TcpLayerTopCloseArriveUnaSpec.isCubic self1.settings.algorithm)
        (self1.send.max.val - self1.send.una.val) self1.congestion.mss.val := css
    rw [s1Cong] at cm'
    rw [s1Settings, s1Cong, s1Max, s1Una] at cw' css'
    exact ⟨cm', cw', css'⟩
  · intro window threshold
    have windowBefore : self1.congestion.mss.val ≤ self1.congestion.cwnd.val := by
      rw [s1Cong]; exact window
    have thresholdBefore : self1.congestion.mss.val ≤ self1.congestion.ssthresh.val := by
      rw [s1Cong]; exact threshold
    obtain ⟨mss, _, floor⟩ :=
      TcpLayerTopCongFloor.handle_ece_floor iR iM eR eM h2 sourceWf windowBefore thresholdBefore
    change self2.incarnation.congestion.mss.val ≤ self2.incarnation.congestion.cwnd.val ∧
      self2.incarnation.congestion.mss.val ≤ self2.incarnation.congestion.ssthresh.val
    rw [mss]
    exact floor

/-- The ECN-Echo advancing ACK's congestion readback in every state but SYN-RECEIVED and
TIME-WAIT, whether or not the SYN was acknowledged earlier (`initial_adv_ack_accept` seeds the
send window first when SND.UNA is still ISS). -/
theorem adv_ack_congestion_cases_ece (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    {step : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true) :
    ∃ (ce : congestion.Congestion) (beforeEntry afterEntry : conn.Conn B E),
      EceAckFrame c.congestion ce ∧
      ((c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) → ce = c.congestion) ∧
      (ce.round_end = c.congestion.round_end ∨ ce.round_end = c.send.max) ∧
      beforeEntry.congestion = { ce with duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep c beforeEntry ack c.send.max ∧
      beforeEntry.send.una = ack ∧ beforeEntry.send.max = c.send.max ∧
      afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      (afterEntry = beforeEntry ∨
        (arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry true true = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            beforeEntry beforeEntry.sacked afterEntry.congestion)) ∧
      ((c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true → c2.cc.cubic = c.cc.cubic ∧
          c2.congestion.cwnd = c.congestion.cwnd ∧ c2.congestion.recovery ≠ .Fast) ∧
      beforeEntry.send.fin = c.send.fin ∧
      (¬ (c.send.una.val < c.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
        c.send.una.val ≠ c.send.iss.val →
        ce.mss = c.congestion.mss ∧
        ce.cwnd.val ≤ TcpLayerTopStreamClosedRxCutBase.cutCwnd c.settings.algorithm
          c.congestion.cwnd.val (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
        ce.ssthresh.val ≤ lossThresholdFor (TcpLayerTopCloseArriveUnaSpec.isCubic c.settings.algorithm)
          (c.send.max.val - c.send.una.val) c.congestion.mss.val) ∧
      (c.congestion.mss.val ≤ c.congestion.cwnd.val →
        c.congestion.mss.val ≤ c.congestion.ssthresh.val →
        ce.mss.val ≤ ce.cwnd.val ∧ ce.mss.val ≤ ce.ssthresh.val) := by
  by_cases initial : c.send.una = c.send.iss
  · obtain ⟨wnd, pos, mask, -, accept⟩ :=
      initial_adv_ack_accept (iR := iR) (iM := iM) (eR := eR) (eM := eM) notSynReceived initial
        hadv hle recvLimit shift hlift hgo
    obtain ⟨ce, bE, aE, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, _, floor⟩ :=
      accept_ack_congestion_cases_ece
      (c := { c with
        incarnation.cold_mask := mask
        incarnation.send := { c.send with
          window := wnd
          wl1 := pos
          wl2 := ack
          max_window := if wnd > c.send.max_window then wnd else c.send.max_window } })
      lwE hsacked hlim hwfc notTimeWait accept hadv hle hnf hon hece
    -- our SYN unacknowledged (SND.UNA = ISS): `handle_ece` returns at its guard
    exact ⟨ce, bE, aE, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13,
      (fun _ hne => absurd (congrArg UScalar.val initial) hne), floor⟩
  obtain ⟨low, lowRun, inside⟩ := adv_ack_in_range (c := c) hadv hle
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) :=
    fun ⟨same, _⟩ => initial same
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low hlift lowRun inside notSynReceived
  rw [wrapper notInitial] at hgo
  exact accept_ack_congestion_cases_ece lwE hsacked hlim hwfc notTimeWait hgo hadv hle hnf hon hece

#print axioms adv_ack_congestion_cases_ece

/-- The advancing ACK whose ECN-Echo is taken, with explicit evidence that the
final row did not enter fast recovery. -/
theorem adv_ece_congestion (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    ∃ ce : congestion.Congestion, EceAckFrame c.congestion ce ∧
      ((c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) → ce = c.congestion) ∧
      (ce.round_end = c.congestion.round_end ∨ ce.round_end = c.send.max) ∧
      c2.congestion = { ce with duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep c c2 ack c.send.max := by
  obtain ⟨ce, beforeEntry, afterEntry, frame, guard, round, beforeCong, beforeCold, _, _, _, _, tail,
    branch, _⟩ :=
    adv_ack_congestion_cases_ece lwE hsacked hlim hwfc
      notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hnf hon hece
  rcases branch with same | ⟨_, entered⟩
  · subst afterEntry
    exact ⟨ce, frame, guard, round, tail.1.trans beforeCong,
      LossKeep.cold_right beforeCold (ColdKeep.of_eq tail.2.1)⟩
  · exact (quiet ((congrArg congestion.Congestion.recovery tail.1).trans entered.2.2.2.2.1)).elim

#print axioms adv_ece_congestion

/-- The advancing ACK whose ECN-Echo falls in the reduced window, outside fast
recovery and not entering it, keeps cwnd: `handle_ece` returns at its guard
(RFC 3168 section 6.1.2) and the cold path of `advance_una_inner` holds cwnd
under ECN-Echo. -/
theorem adv_ece_guard_cwnd (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true)
    (quiet : c2.congestion.recovery ≠ .Fast)
    (hg : c.send.una.val < c.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) :
    c2.congestion.cwnd = c.congestion.cwnd := by
  obtain ⟨ce, -, guard, -, hc2, -⟩ :=
    adv_ece_congestion lwE hsacked hlim hwfc notSynReceived notTimeWait recvLimit shift hgo
      hlift hadv hle hnf hon hece quiet
  rw [hc2, guard hg]

#print axioms adv_ece_guard_cwnd

/-- `finish_fast_recovery` at the ACK `ack` that ends an episode (RFC 6582
section 3.2 step 3): `round_end` at SND.MAX, the per-episode counts cleared,
and the previous loss window from `ack` to one loss flight past it or SND.MAX,
whichever is later, or none when the ACK reaches SND.MAX. -/
theorem finish_fast_recovery_window {x d : conn.Conn B E} {ack : U64}
    (h : arrive.Conn.finish_fast_recovery iR iM eR eM x ack = ok d)
    (hsum : ack.val + max x.send_cold.loss_flight.val 1 < 2 ^ 64) :
    d.send_cold.prev_loss_start = ack ∧
    d.send_cold.prev_loss_end.val =
      (if ack.val < x.send.max.val then
        max (ack.val + max x.send_cold.loss_flight.val 1) x.send.max.val else 0) ∧
    d.send_cold.loss_flight = x.send_cold.loss_flight ∧
    d.send_cold.ep_seg_budget = 0#u64 ∧ d.send_cold.ep_seg_sent = 0#u64 ∧
    d.congestion = { x.congestion with round_end := x.send.max } ∧
    d.send = x.send ∧ d.ecn = x.ecn := by
  unfold arrive.Conn.finish_fast_recovery at h
  split at h
  · rename_i hlt
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    have hiv := TcpLayerCongestion.max64_val hi
    have hi2v := TcpLayerCongestion.max64_val hi2
    have hmax : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have h1 : (1#u64).val = 1 := rfl
    rw [core.num.U64.saturating_add_val_eq, hmax, hiv, h1] at hi2v
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hlt' : ack.val < x.send.max.val := hlt
    have hsum' : ack.val + max x.incarnation.send_cold.loss_flight.val 1 < 2 ^ 64 := hsum
    show i2.val = _
    rw [ite_eq_left hlt', hi2v, Nat.min_eq_right (by omega)]
  · rename_i hge
    rw [← ok_inj h]
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hge' : ¬ ack.val < x.send.max.val := hge
    rw [ite_eq_right hge']
    rfl

#print axioms finish_fast_recovery_window

end Inner

/-! ## `cong_sync` after an advancing ACK with CUBIC -/

section CongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep get_at_arrival get_after_arrival index_split)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The congestion state an advancing ACK outside fast recovery leaves, for
either controller: `congestion.open_ack`'s, or CUBIC's new ACK. -/
def CcAck (alg : congestion.Algorithm) (od nw : congestion.Congestion) (una next : Nat) : Prop :=
  OpenAck od nw una next ∨ (alg = .Cubic ∧ CubicShape od nw)

theorem cc_ack_of {od nw : congestion.Congestion} {bytes una next : U64}
    {alg : congestion.Algorithm}
    (h : congestion.open_ack od bytes una next = ok nw ∨ (alg = .Cubic ∧ CubicShape od nw)) :
    CcAck alg od nw una.val next.val :=
  h.imp open_ack_step id

/-- The cubicOn reading of the log after a receive and its RTT sample and
urgent report: no user call among them. -/
theorem cubicOn_head (tr : List (Entry Msg)) (x : Rx) (m : RecvMore) (t : Nat)
    (optRtt optUrg : Option Nat) :
    cubicOn (tr ++ Entry.received x m :: headEs t optRtt optUrg) = cubicOn tr := by
  dsimp only [cubicOn, Settings.read]
  rw [lastCall_append_noUser]
  intro e he t' c0 h
  subst h
  rcases List.mem_cons.mp he with h | h
  · cases h
  · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- `avoid_tail` for a final record that grows nothing, with `round_end` kept
or moved past the position `y`. -/
theorem avoid_tail_zero (n L0 L i y re re' Mx Mx' : Nat) (F G : Nat → Nat) (hL : L = L0 + 1)
    (hi : i < n) (hn : n ≤ L0)
    (hFG : ∀ k < n, F k = G k) (hz : ∀ k, n ≤ k → k < L0 → F k = 0)
    (old : (re ≤ y → (((List.range n).filter (fun k => decide (i < k ∧ k ≤ n - 1))).map G).sum = 0) ∧
      (y < re → (((List.range n).filter (fun k => decide (i < k ∧ k ≤ n - 1))).map G).sum ≤ Mx))
    (hM : Mx ≤ Mx') (hF : F L0 = 0) (hre : re' = re ∨ y < re') :
    (re' ≤ y → (((List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1))).map F).sum = 0) ∧
      (y < re' → (((List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1))).map F).sum ≤
        Mx') := by
  have base := avoid_tail n L0 L i y re re Mx Mx' F G hL hi hn hFG hz old hM (Or.inl ⟨rfl, hF⟩)
  rcases hre with rfl | hlt
  · exact base
  · refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
    by_cases hry : re ≤ y
    · rw [base.1 hry]; exact Nat.zero_le _
    · exact base.2 (by omega)

#print axioms avoid_tail_zero

/-- The congestion-avoidance growth answers an ordinary ACK of new data: a
record after a receive that arrives in a loss episode counts none (RFC 6582
section 3.2 keeps fast recovery across partial ACKs, and the ACK that ends it
ends recovery, not congestion avoidance). -/
theorem caGrowth_in_episode {M : Type} (a : Agreed) (tr q : List (Entry M)) (x : Rx)
    (m : RecvMore) (hep : (lossEpisode a tr).1.isSome = true)
    (hq : ∀ e ∈ q, e.isReaction = true) :
    caGrowth a (tr ++ Entry.received x m :: q) = false := by
  unfold caGrowth
  rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react tr _ q rfl hq]
  dsimp only
  rw [TcpLayerTopDataProcTail.take_append_head_react]
  cases h : (lossEpisode a tr).1 with
  | none => rw [h] at hep; cases hep
  | some _ => simp

#print axioms caGrowth_in_episode

/-- `rowAvoidanceHistory` across an advancing ACK whose congestion record grows
nothing counted (CUBIC's growth is not counted, `cubicOn`; otherwise cwnd does
not rise, or the ACK arrives in a loss episode, `caGrowth`), with `round_end`
kept or moved to SND.MAX, for a send of
the old log occupying a position `y` outstanding before the ACK: `round_end`
is kept and the CUBIC record's growth is not counted (`cubicOn`), so the sum
over the new log is the old one. -/
theorem adv_avoid_quiet (c : conn.Conn Bf Rn) (inc : Inc Msg)
    (nw : congestion.Congestion) (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hcw : cubicOn (entries inc.log) = true ∨ nw.cwnd.val ≤ c.congestion.cwnd.val ∨
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (hre : nw.round_end = c.congestion.round_end ∨ nw.round_end = c.send.max)
    (avoid : rowAvoidanceHistory c inc)
    {i : Nat} {s : Tx} {n : SendMore} {y : Nat}
    (hi : i < (entries inc.log).length) (hget : (entries inc.log)[i]? = some (.sent s n))
    (hss : streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true)
    (hy1 : c.send.una.val ≤ y) (hy2 : y < c.send.max.val)
    (hocc : occupies s.seg (UInt32.ofNat y) = true)
    (hstay : ∀ k, i < k → k ≤ (entries inc.log).length →
      outstanding (sndState inc.agreed (proj ((entries inc.log).take k))) (UInt32.ofNat y) = true) :
    let tr4 := (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩]
    let caSum := (((List.range tr4.length).filter (fun k => i < k ∧ k ≤ tr4.length - 1)).map
      fun k => match tr4[k]?, congestionNow (tr4.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (tr4.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
             caGrowth inc.agreed (tr4.take k) = true
          then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum
    (nw.round_end.val ≤ y → caSum = 0) ∧
      (y < nw.round_end.val → caSum ≤ maxSmssInRange tr4 i (tr4.length - 1)) := by
  dsimp only
  unfold rowAvoidanceHistory at avoid
  dsimp only at avoid
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have old := avoid i s n hi hget hss y hy1 hy2 hocc hstay
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcub0 : cubicOn (tr ++ Entry.received x m :: hs) = cubicOn tr := cubicOn_head tr x m t _ _
  refine avoid_tail_zero tr.length (tr ++ Entry.received x m :: hs).length _ i y
    c.congestion.round_end.val nw.round_end.val _ _ _ _ (by simp; omega) hi
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i |>.trans
      (by rw [List.append_assoc])) ?_
    (hre.imp (congrArg UScalar.val) (fun h => by rw [h]; exact hy2))
  · rw [List.append_assoc, List.getElem?_append_left hk,
      List.take_append_of_le_length (Nat.le_of_lt hk)]
    rfl
  · rw [List.getElem?_append_left hk2]
    rcases index_split hk1 with rfl | ⟨j, rfl⟩
    · rw [get_at_arrival]
    · rw [get_after_arrival]
      rw [hlen0] at hk2
      have hj : j < hs.length := by omega
      obtain ⟨e, he⟩ : ∃ e, hs[j]? = some e := ⟨hs[j], List.getElem?_eq_getElem hj⟩
      rw [he]
      rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ (List.mem_of_getElem? he)).1 with
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h⟩
      · rfl
      · rfl
      · exact absurd h ((headEs_quiet3 (M := Msg) t optRtt optUrg _
          (List.mem_of_getElem? he)).2 _ _)
  · -- the record's term at index `(tr ++ .received x m :: hs).length`
    have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[
        (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion t cv) := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
        (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
      List.take_left' rfl
    simp only [hgetL, htakeL, hnow0, hcub0]
    split_ifs with hc
    · rcases hcw with hcub | hle | hep
      · simp [hcub] at hc
      · show nw.cwnd.val - pc.cwnd = 0
        rw [hpcw]; omega
      · have hcg := caGrowth_in_episode inc.agreed tr hs x m hep (headEs_react t optRtt optUrg)
        rw [hcg] at hc
        exact absurd hc.2.2 Bool.false_ne_true
    · rfl

#print axioms adv_avoid_quiet

/-- `rowRepairHistory` across an advancing ACK with CUBIC outside a loss
episode: the ACK is no repair (no episode runs), and the CUBIC record's
growth is not counted (`cubicOn`) with `round_end` kept. If the record lowers
cwnd, no old repair's premise holds any longer; otherwise ssthresh, kept, is
still at most cwnd. -/
theorem adv_repair_quiet (c c' : conn.Conn Bf Rn) (inc : Inc Msg)
    (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hss : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hcw : cubicOn (entries inc.log) = true ∨ c'.congestion.cwnd.val ≤ c.congestion.cwnd.val)
    (hre : c'.congestion.round_end = c.congestion.round_end ∨
      c'.congestion.round_end = c.send.max)
    (rep : rowRepairHistory c inc)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (huna : c.send.una.val ≤ c'.send.una.val) (hmax : c'.send.max = c.send.max)
    (hnotw : c.state ≠ .TimeWait) :
    rowRepairHistory c' (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
      [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
        c'.congestion.mss.val⟩]))) := by
  unfold rowRepairHistory at rep ⊢
  dsimp only at rep ⊢
  set cv : CongestionVars := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
    c'.congestion.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have hent : entries (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).log =
      (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] := by
    rw [procInc_entries, htr]; simp
  have hagr : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).agreed =
      inc.agreed := rfl
  rw [hent, hagr]
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  have htail : (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      tr ++ (Entry.received x m :: (hs ++ [Entry.congestion t cv])) := by simp
  have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[
      (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion t cv) := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
      (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
    List.take_left' rfl
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcub0 : cubicOn (tr ++ Entry.received x m :: hs) = cubicOn tr := cubicOn_head tr x m t _ _
  intro i x0 m0 hi hget hrep hprem
  -- the repair is one of the old log's receives
  have hiL : i < tr.length := by
    by_contra hge
    rcases index_split (Nat.le_of_not_lt hge) with rfl | ⟨j, rfl⟩
    · rw [htail, get_at_arrival] at hget
      obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj hget)
      rw [htail, List.take_left' rfl] at hrep
      unfold repairs at hrep
      rw [hep] at hrep
      cases hrep
    · rw [htail, get_after_arrival] at hget
      rcases List.mem_append.mp (List.mem_of_getElem? hget) with h | h
      · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · rw [List.mem_singleton] at h; cases h
  have hget' : tr[i]? = some (.received x0 m0) := by
    rw [htail, List.getElem?_append_left hiL] at hget; exact hget
  have hrep' : repairs inc.agreed (tr.take i) x0 = true := by
    rw [htail, List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep; exact hrep
  have hprem' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True) := by
    intro k hk1 hk2 e' he
    have h := hprem k hk1 (by rw [htail, List.length_append]; omega) e'
      (by rw [htail, List.getElem?_append_left hk2]; exact he)
    cases e' <;> try exact h
    intro hre' pc' hpc'
    exact h (by rw [htail, repairHist_reactionEnd_append _ _ _ (by omega)]; exact hre') pc'
      (by rw [htail, List.take_append_of_le_length (by omega)]; exact hpc')
  obtain ⟨hssOld, hsum⟩ := rep i x0 m0 hiL hget' hrep' hprem'
  have hssC := hssOld hnotw
  -- the record keeps cwnd at or above the old one: otherwise the premise fails at it
  have hgrow : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val := by
    have hk := hprem (tr ++ Entry.received x m :: hs).length (by rw [hlen0]; omega)
      (by simp only [List.length_append, List.length_singleton]; omega)
      (Entry.congestion t cv) hgetL
    have hre : reactionEnd ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) i ≤
        (tr ++ Entry.received x m :: hs).length := by
      rw [htail]
      have := reactionEnd_le_last tr (hs ++ [Entry.congestion t cv]) x m i hiL
      rw [hlen0]; omega
    have hk' : reactionEnd ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) i ≤
        (tr ++ Entry.received x m :: hs).length →
        ∀ pc', congestionNow (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
          (tr ++ Entry.received x m :: hs).length) = some pc' → pc'.cwnd ≤ cv.cwnd := hk
    have hle := hk' hre pc (by rw [htakeL]; exact hnow0)
    rw [hpcw] at hle
    exact hle
  refine ⟨fun _ => by omega, ?_⟩
  intro i' s n hii' hi' hget2 hstream y hy1 hy2 hocc hstay
  -- the send is one of the old log's
  have hi'L : i' < tr.length := by
    by_contra hge
    rcases index_split (Nat.le_of_not_lt hge) with rfl | ⟨j, rfl⟩
    · rw [htail, get_at_arrival] at hget2; cases hget2
    · rw [htail, get_after_arrival] at hget2
      rcases List.mem_append.mp (List.mem_of_getElem? hget2) with h | h
      · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · rw [List.mem_singleton] at h; cases h
  have hget2' : tr[i']? = some (.sent s n) := by
    rw [htail, List.getElem?_append_left hi'L] at hget2; exact hget2
  have hstream' : streamSend inc.agreed (proj (tr.take i')) s.seg = true := by
    rw [htail, List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hstream; exact hstream
  have hcy2 : y < c.send.max.val := by rw [← hmax]; exact hy2
  have old := hsum i' s n hii' hi'L hget2' hstream' y (by omega) hcy2 hocc (stay_of_prefix (by simp) hstay)
  refine avoid_tail_zero tr.length (tr ++ Entry.received x m :: hs).length _ i' y
    c.congestion.round_end.val c'.congestion.round_end.val _ _ _ _ (by simp; omega) hi'L
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i' |>.trans
      (by rw [List.append_assoc])) ?_
    (hre.imp (congrArg UScalar.val) (fun h => by rw [h]; exact hcy2))
  · rw [List.append_assoc, List.getElem?_append_left hk,
      List.take_append_of_le_length (Nat.le_of_lt hk)]
  · rw [List.getElem?_append_left hk2]
    rcases index_split hk1 with rfl | ⟨j, rfl⟩
    · rw [get_at_arrival]
    · rw [get_after_arrival]
      rw [hlen0] at hk2
      have hj : j < hs.length := by omega
      obtain ⟨e, he⟩ : ∃ e, hs[j]? = some e := ⟨hs[j], List.getElem?_eq_getElem hj⟩
      rw [he]
      rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ (List.mem_of_getElem? he)).1 with
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h⟩
      · rfl
      · rfl
      · exact absurd h ((headEs_quiet3 (M := Msg) t optRtt optUrg _
          (List.mem_of_getElem? he)).2 _ _)
  · simp only [hgetL, htakeL, hnow0, hcub0]
    split_ifs with hc
    · rcases hcw with hcub | hle
      · simp [hcub] at hc
      · show c'.congestion.cwnd.val - pc.cwnd = 0
        rw [hpcw]; omega
    · rfl

#print axioms adv_repair_quiet

/-! ### The previous loss window across an advancing ACK -/

theorem le32_ofNat_of_le (a b : Nat) (hab : a ≤ b) (hd : b - a < 2147483648) :
    le32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.le32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

theorem le32_ofNat_of_lt (a b : Nat) (hab : b < a) (hd : a - b < 2147483648) :
    le32 (UInt32.ofNat a) (UInt32.ofNat b) = false := by
  rw [TcpLayerArrive.le32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_false_iff_not, Nat.not_lt]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

theorem ofNat32_beq (a b : Nat) (hab : a ≤ b) (hd : b - a < 4294967296) :
    (UInt32.ofNat a == UInt32.ofNat b) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · have hne : UInt32.ofNat a ≠ UInt32.ofNat b := by
      intro he
      have hv := congrArg UInt32.toNat he
      simp only [UInt32.toNat_ofNat'] at hv
      have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
      rw [h32] at hv
      omega
    simp [h, hne]

/-- An ACK outside a loss episode opens none. -/
theorem lossEpisode_fst_snoc_received_none {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) (h : (lossEpisode a tr).1 = none) :
    (lossEpisode a (tr ++ [.received x m])).1 = none := by
  rw [TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_received]
  simp only [h]
  split <;> (try split) <;> simp [h]

/-- The previous loss window after an advancing ACK outside fast recovery
(RFC 6582 section 4.2's window after an episode): the log clears it once the
ACK reaches its end or SND.NXT, the row once SND.UNA reaches `prev_loss_end`
or SND.MAX (`prevAfter`). They agree because the window ends within 2^31 of
SND.UNA (`rowPreviousLoss`) and the flight is below 2^31. -/
theorem adv_prev_loss {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    {rs : List (Entry Msg)}
    (prevL : rowPreviousLoss c inc)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (huna : c.send.una.val < c'.send.una.val) (hle' : c'.send.una.val ≤ c.send.max.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hstart : c'.send_cold.prev_loss_start = c.send_cold.prev_loss_start)
    (hend : c'.send_cold.prev_loss_end =
      prevAfter c.send_cold.prev_loss_end c'.send.una c.send.max)
    (hneu : ∀ e ∈ rs, Neutral e)
    (hents : entries inc'.log = (entries inc.log ++ [.received x m]) ++ rs)
    (hagr : inc'.agreed = inc.agreed) :
    rowPreviousLoss c' inc' := by
  have hnxt' : (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
      UInt32.ofNat c.send.max.val := by
    rw [(TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).2, hnxt]
  have hstep := TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_received inc.agreed
    (entries inc.log) x m
  have hproj : proj (entries inc.log) = inc.proto := rfl
  rw [hproj] at hstep
  unfold rowPreviousLoss at prevL ⊢
  generalize hw : (lossEpisode inc.agreed (entries inc.log)).2 = ow at prevL
  have hL : lossEpisode inc.agreed (entries inc.log) = (none, ow) := Prod.ext hep hw
  rw [hagr, hents, lossEpisode_append_neutral _ _ _ hneu, hstep, hL]
  dsimp only
  cases ow with
  | none =>
    dsimp only
    rw [hend, prevL, prevAfter_zero]
  | some w =>
    dsimp only
    obtain ⟨hne, hs, he, hlt, hue0, hes, hsu, heu⟩ := prevL
    have hue := hue0 hep
    rw [hnew, huna', hnxt', ← he, Bool.true_and]
    rcases prevAfter_cases c.send_cold.prev_loss_end c'.send.una c.send.max with
      ⟨hz, -, hclr⟩ | ⟨hk, hkeep⟩
    · have hb : (le32 (UInt32.ofNat c.send_cold.prev_loss_end.val)
            (UInt32.ofNat c'.send.una.val) ||
          (UInt32.ofNat c'.send.una.val == UInt32.ofNat c.send.max.val)) = true := by
        rcases hclr with hclr | hclr
        · rw [le32_ofNat_of_le _ _ hclr (by omega), Bool.true_or]
        · rw [ofNat32_beq _ _ hle' (by omega), Bool.or_eq_true]
          right
          exact decide_eq_true (by omega)
      rw [ite_eq_left hb]
      dsimp only
      rw [hend, hz]
    · rcases hkeep with hz0 | ⟨hbelow, hmaxb⟩
      · exact absurd hz0 hne
      have hb : (le32 (UInt32.ofNat c.send_cold.prev_loss_end.val)
            (UInt32.ofNat c'.send.una.val) ||
          (UInt32.ofNat c'.send.una.val == UInt32.ofNat c.send.max.val)) = false := by
        rw [le32_ofNat_of_lt _ _ hbelow (by omega), ofNat32_beq _ _ hle' (by omega),
          Bool.false_or]
        exact decide_eq_false (by omega)
      rw [ite_eq_right (by rw [hb]; exact Bool.false_ne_true)]
      dsimp only
      rw [hend, hk, hstart]
      exact ⟨hne, hs, he, hlt, fun _ => hbelow, hes, by omega, by omega⟩

#print axioms adv_prev_loss

theorem lt32_ofNat_true (a b : Nat) (hab : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

theorem lt32_ofNat_false (a b : Nat) (hab : b ≤ a) (hd : a - b < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = false := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_false_iff_not, not_and, Nat.not_lt]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

/-- The previous loss window an advancing ACK that ends fast recovery leaves
(RFC 6582 section 3.2 step 3 full acknowledgment; section 4.2's window). The
log opens it at SND.UNA with its end one loss flight past SND.UNA or SND.NXT,
whichever is later (none when SND.UNA reaches SND.NXT); `finish_fast_recovery`
writes `ack` and `max(ack + max(loss_flight, 1), SND.MAX)` (0 at SND.MAX).
The end lies within 2^31 of SND.UNA, since the saved flight and the flight
are both below 2^30 + 3. -/
theorem adv_prev_loss_finish {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx}
    {m : RecvMore} {rs : List (Entry Msg)} {ep : LossEpisode}
    (hep : (lossEpisode inc.agreed (entries inc.log)).1 = some ep)
    (hrec : ep.recover = UInt32.ofNat (c.congestion.recover.val + 1))
    (hfl : ep.flight = c.send_cold.loss_flight.val)
    (hsaved : c.send_cold.loss_flight.val ≤ 1073741821)
    (hunarec : c.send.una.val ≤ c.congestion.recover.val + 1)
    (hfull : c.congestion.recover.val < c'.send.una.val)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle' : c'.send.una.val ≤ c.send.max.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hstart : c'.send_cold.prev_loss_start = c'.send.una)
    (hend : c'.send_cold.prev_loss_end.val =
      (if c'.send.una.val < c.send.max.val then
        max (c'.send.una.val + max c.send_cold.loss_flight.val 1) c.send.max.val else 0))
    (hneu : ∀ e ∈ rs, Neutral e)
    (hents : entries inc'.log = (entries inc.log ++ [.received x m]) ++ rs)
    (hagr : inc'.agreed = inc.agreed) :
    rowPreviousLoss c' inc' := by
  have hnxt' : (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
      UInt32.ofNat c.send.max.val := by
    rw [(TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).2, hnxt]
  have hstep := TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_received inc.agreed
    (entries inc.log) x m
  have hproj : proj (entries inc.log) = inc.proto := rfl
  rw [hproj] at hstep
  unfold rowPreviousLoss
  rw [hagr, hents, lossEpisode_append_neutral _ _ _ hneu, hstep]
  dsimp only
  rw [hep]
  dsimp only
  have hcov : le32 ep.recover (sndState inc.agreed (inc.proto ++ [.received x])).una = true := by
    rw [hrec, huna']
    exact le32_ofNat_of_le _ _ (by omega) (by omega)
  rw [hcov, hnew, Bool.and_self, ite_eq_left rfl, huna', hnxt', ofNat32_beq _ _ hle' (by omega), hfl]
  have zero : (0#u64 : U64).val = 0 := rfl
  by_cases hat : c'.send.una.val = c.send.max.val
  · rw [decide_eq_true hat, ite_eq_left rfl]
    dsimp only
    apply UScalar.eq_of_val_eq
    rw [hend, ite_eq_right (by omega), zero]
  · rw [decide_eq_false hat, ite_eq_right Bool.false_ne_true]
    dsimp only
    have hlt : c'.send.una.val < c.send.max.val := by omega
    rw [ite_eq_left hlt] at hend
    have hs1 : 1 ≤ max c.send_cold.loss_flight.val 1 := Nat.le_max_right _ _
    have hs2 : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    refine ⟨fun hz => by rw [hz, zero] at hend; omega, by rw [hstart], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← UInt32.ofNat_add]
      by_cases hbelow : c'.send.una.val + max c.send_cold.loss_flight.val 1 < c.send.max.val
      · rw [ite_eq_left (lt32_ofNat_true _ _ hbelow (by omega)), hend]
        congr 1
        omega
      · rw [ite_eq_right (by rw [lt32_ofNat_false _ _ (by omega) (by omega)]; exact Bool.false_ne_true),
          hend]
        congr 1
        omega
    · rw [hstart]; omega
    · intro _; omega
    · rw [hstart]; omega
    · rw [hstart]; omega
    · omega

#print axioms adv_prev_loss_finish

/-- `cong_sync` of the processed row after an advancing ACK outside fast
recovery, whose congestion record grows nothing counted: SMSS and `recover`
kept, the duplicate count cleared, the final row outside fast recovery,
ssthresh not raised, cwnd not raised unless by CUBIC (whose growth `cubicOn`
does not count), and `round_end` kept or moved to SND.MAX, given the final
row's previous loss window (`adv_prev_loss`). CUBIC's new ACK and an ACK
whose ECN-Echo holds or cuts cwnd (RFC 3168 section 6.1.2) are such
records. -/
theorem adv_cong_sync_quiet
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hms' : c'.congestion.mss = c.congestion.mss)
    (hdup' : c'.congestion.duplicate_acks = 0#u64)
    (hrecover' : c'.congestion.recover = c.congestion.recover)
    (hq : c'.congestion.recovery ≠ .Fast)
    (hss : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hcw : cubicOn (entries inc.log) = true ∨ c'.congestion.cwnd.val ≤ c.congestion.cwnd.val)
    (hre : c'.congestion.round_end = c.congestion.round_end ∨
      c'.congestion.round_end = c.send.max)
    (huna : c.send.una.val < c'.send.una.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hle' : c'.send.una.val ≤ c.send.max.val)
    (hmax : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hprevL : rowPreviousLoss c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))))
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hnotw : c.state ≠ .TimeWait) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  dsimp only [Fld.holds]
  intro _ _
  set cv : CongestionVars := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
    c'.congestion.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have hent : entries (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).log =
      (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] := by
    rw [procInc_entries, htr]; simp
  have hagr : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).agreed =
      inc.agreed := rfl
  have hq3 : ∀ e ∈ hs ++ [Entry.congestion t cv], Quiet3 e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inr ⟨t, cv, he⟩)
  have hneu : ∀ e ∈ hs ++ [Entry.congestion t cv], Neutral e :=
    fun e he => (hq3 e he).neutral
  have hprojE : proj (hs ++ [Entry.congestion t cv]) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hproto : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).proto =
      inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojE, List.append_nil]
  rw [hent, hproto, hagr]
  have hproj : proj tr = inc.proto := rfl
  have htr' : (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      (tr ++ [Entry.received x m]) ++ (hs ++ [Entry.congestion t cv]) := by simp
  -- the old row's field
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, o2, o3, -, -, o6, -, -, o9, -, -, o12⟩ :=
    hm.cong_sync hft hestL
  have hnot : ¬ (inRecovery inc.agreed tr = true ∨
      (lossEpisode inc.agreed tr).1.isSome = true) := fun h => hnf (o6.mpr h)
  have hep : (lossEpisode inc.agreed tr).1 = none := by
    cases h : (lossEpisode inc.agreed tr).1
    · rfl
    · exact absurd (Or.inr (by rw [h]; rfl)) hnot
  obtain ⟨-, avoid, rep⟩ := o12
  -- the log observers after the receive and its reaction
  have hdupE : dupAcks inc.agreed ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) =
      0 := by
    rw [htr', dupAcks_append_neutral _ _ _ hneu, TcpLayerTopDataProcSnd.dupAcks_snoc_rx, hproj,
      hnew]
    rfl
  have hlossE : (lossEpisode inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv])).1 = none := by
    rw [htr', lossEpisode_append_neutral _ _ _ hneu]
    exact lossEpisode_fst_snoc_received_none _ _ _ _ hep
  have hrecE : inRecovery inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) = false := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_congestion,
      show tr ++ Entry.received x m :: hs = (tr ++ [Entry.received x m]) ++ hs by simp,
      hhs, inRecovery_append_headEs _ _ _ (headEs_quiet3 t optRtt optUrg),
      TcpLayerTopDataProcSnd.inRecovery_snoc_rx, hproj, hnew]
    have oldAck : isDuplicateAck inc.agreed inc.proto x = false := by
      cases duplicate : isDuplicateAck inc.agreed inc.proto x
      · rfl
      · rw [acksNew_false_of_duplicate duplicate] at hnew
        cases hnew
    have frame (base : List (Entry Msg)) (rs : List (Entry Msg))
        (reacts : ∀ e ∈ rs, e.isReaction = true) :
        fastRetransmitRecord inc.agreed (base ++ rs) = fastRetransmitRecord inc.agreed base := by
      induction rs generalizing base with
      | nil => rw [List.append_nil]
      | cons entry rest ih =>
        rw [show base ++ entry :: rest = (base ++ [entry]) ++ rest by simp,
          ih (base ++ [entry]) (fun e member => reacts e (List.mem_cons_of_mem _ member)),
          fastRetransmitRecord_snoc_reaction inc.agreed base entry (reacts entry List.mem_cons_self)]
    rw [frame _ _ (headEs_react t optRtt optUrg), fastRetransmitRecord_snoc_received]
    simp [entersFastRecovery, hproj, oldAck]
  have hrxs : (rxs (inc.proto ++ [.received x])).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨cv, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _, rfl, rfl, rfl⟩
  · rw [hagreed, hms']; exact o2
  · rw [hagreed, hms', hends]; exact o3
  · rw [hdupE, hdup']; exact Iff.rfl
  · intro _; rw [hdupE, hdup']; rfl
  · rw [hrecE, hlossE]; simp [hq]
  · rw [hrecE]; intro h; cases h
  · rw [hlossE]; intro ep h; cases h
  · -- the post-RTO recovery point
    have hrpE : rtoRecoveryPoint inc.agreed ((tr ++ Entry.received x m :: hs) ++
        [Entry.congestion t cv]) = (match rtoRecoveryPoint inc.agreed tr with
        | none => none
        | some rp => if (acksNew inc.agreed (proj tr) x &&
            le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una) = true
            then none else rtoRecoveryPoint inc.agreed tr) := by
      rw [htr', rtoRecoveryPoint_append_neutral _ _ _ hneu]
      unfold rtoRecoveryPoint
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    rw [hrpE, hrecover', hmax]
    refine ⟨fun hne => ?_, fun rp' hrp' => ?_⟩
    · cases hr : rtoRecoveryPoint inc.agreed tr with
      | none => rw [hr] at hne; exact absurd rfl hne
      | some rp =>
        have hR := (o9.2 rp hr).1
        have hge : c.send.una.val ≤ c.congestion.recover.val + 1 := o9.1 (by rw [hr]; simp)
        by_contra hlt
        have hlt' : c.congestion.recover.val + 1 < c'.send.una.val := by omega
        have hle32 : le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una = true := by
          have hp : proj (tr ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
            rw [TcpLayerTopDataRfc.proj_append]; rfl
          rw [hp, huna', hR, TcpLayerArrive.le32_nat]
          simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
          have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
          rw [h32]
          have hd : c'.send.una.val - (c.congestion.recover.val + 1) < 2147483648 := by omega
          have hv : c'.send.una.val = (c.congestion.recover.val + 1) +
              (c'.send.una.val - (c.congestion.recover.val + 1)) := by omega
          have hu := Nat.mod_lt (c.congestion.recover.val + 1) (show 0 < 4294967296 by decide)
          have hm : c'.send.una.val % 4294967296 =
              ((c.congestion.recover.val + 1) % 4294967296 +
                (c'.send.una.val - (c.congestion.recover.val + 1))) % 4294967296 := by
            conv_lhs => rw [hv]
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show c'.send.una.val -
              (c.congestion.recover.val + 1) < 4294967296 by omega)]
          omega
        rw [hr] at hne
        simp only [hproj, hnew, hle32, Bool.and_self, ↓reduceIte] at hne
        exact hne rfl
    · cases hr : rtoRecoveryPoint inc.agreed tr with
      | none => rw [hr] at hrp'; cases hrp'
      | some rp =>
        rw [hr] at hrp'
        dsimp only at hrp'
        split at hrp'
        · cases hrp'
        · obtain rfl := Option.some.inj hrp'
          exact o9.2 rp hr
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast
  · refine ⟨?_, ?_, ?_⟩
    · exact hprevL
    · -- the congestion-avoidance history
      unfold rowAvoidanceHistory at avoid ⊢
      rw [hagr, hent]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      -- the segment is one of the old log's sends
      have hi' : i < tr.length := by
        by_contra hge
        have hge' : tr.length ≤ i := by omega
        by_cases hlast : i = (tr ++ Entry.received x m :: hs).length
        · rw [hlast, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
          cases hget
        have hi0 : i < (tr ++ Entry.received x m :: hs).length := by
          rw [List.length_append, List.length_singleton] at hi; omega
        rw [List.getElem?_append_left hi0] at hget
        rcases index_split hge' with rfl | ⟨j, rfl⟩
        · rw [get_at_arrival] at hget; cases hget
        · rw [get_after_arrival] at hget
          rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ (List.mem_of_getElem? hget)).1 with
            ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      have htake : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take i =
          tr.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi')]
      have hget' : tr[i]? = some (.sent s n) := by
        rw [List.append_assoc, List.getElem?_append_left hi'] at hget; exact hget
      rw [htake] at hss
      have hcy : c.send.una.val ≤ y := by omega
      have hcy2 : y < c.send.max.val := by rw [← hmax]; exact hy2
      exact adv_avoid_quiet c inc c'.congestion x m t optRtt optUrg pc hpc hpcw
        (hcw.imp_right Or.inl) hre
        avoid hi' hget' hss hcy hcy2 hocc (stay_of_prefix (by simp [htr]) hstay)
    · -- the repair history
      exact adv_repair_quiet c c' inc x m t optRtt optUrg pc hpc hpcw hss hcw hre rep hep
        (Nat.le_of_lt huna) hmax hnotw

#print axioms adv_cong_sync_quiet

/-- `cong_sync` of the processed row after an advancing ACK outside fast
recovery with Reno, given the final row's previous loss window
(`adv_prev_loss`). The congestion state is what `congestion.open_ack` left
of the old row's (`hopen`), the cold send state's loss fields are kept,
SND.UNA moved up, SND.MAX, the agreement and the ends are kept, and the window
heard is this segment's. The post-RTO recovery point is the row's
`recover + 1` (`cong_sync`), so the ACK clears it exactly when SND.UNA passes
`recover` (RFC 6675 section 5.1). -/
theorem adv_cong_sync_open_prev
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hopen : OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val)
    (huna : c.send.una.val < c'.send.una.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hle' : c'.send.una.val ≤ c.send.max.val)
    (hmax : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hprevL : rowPreviousLoss c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))))
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hnotw : c.state ≠ .TimeWait) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  dsimp only [Fld.holds]
  intro _ _
  set cv : CongestionVars := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
    c'.congestion.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have hent : entries (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).log =
      (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] := by
    rw [procInc_entries, htr]; simp
  have hagr : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).agreed =
      inc.agreed := rfl
  have hq3 : ∀ e ∈ hs ++ [Entry.congestion t cv], Quiet3 e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inr ⟨t, cv, he⟩)
  have hneu : ∀ e ∈ hs ++ [Entry.congestion t cv], Neutral e :=
    fun e he => (hq3 e he).neutral
  have hprojE : proj (hs ++ [Entry.congestion t cv]) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hproto : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).proto =
      inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojE, List.append_nil]
  rw [hent, hproto, hagr]
  have hproj : proj tr = inc.proto := rfl
  have htr' : (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      (tr ++ [Entry.received x m]) ++ (hs ++ [Entry.congestion t cv]) := by simp
  -- the old row's field
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, o2, o3, -, -, o6, -, -, o9, -, -, o12⟩ :=
    hm.cong_sync hft hestL
  have hnot : ¬ (inRecovery inc.agreed tr = true ∨
      (lossEpisode inc.agreed tr).1.isSome = true) := fun h => hnf (o6.mpr h)
  have hrec : inRecovery inc.agreed tr = false := by
    cases h : inRecovery inc.agreed tr
    · rfl
    · exact absurd (Or.inl h) hnot
  have hep : (lossEpisode inc.agreed tr).1 = none := by
    cases h : (lossEpisode inc.agreed tr).1
    · rfl
    · exact absurd (Or.inr (by rw [h]; rfl)) hnot
  obtain ⟨-, avoid, rep⟩ := o12
  have hopen0 := hopen
  obtain ⟨heq, hcwge, hgrow, hround⟩ := hopen
  have hss' : c'.congestion.ssthresh = c.congestion.ssthresh := by rw [heq]
  have hms' : c'.congestion.mss = c.congestion.mss := by rw [heq]
  have hdup' : c'.congestion.duplicate_acks = 0#u64 := by rw [heq]
  have hrecov' : c'.congestion.recovery = .None := by rw [heq]
  have hrecover' : c'.congestion.recover = c.congestion.recover := by rw [heq]
  -- the log observers after the receive and its reaction
  have hdupE : dupAcks inc.agreed ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) =
      0 := by
    rw [htr', dupAcks_append_neutral _ _ _ hneu, TcpLayerTopDataProcSnd.dupAcks_snoc_rx, hproj,
      hnew]
    rfl
  have hlossE : (lossEpisode inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv])).1 = none := by
    rw [htr', lossEpisode_append_neutral _ _ _ hneu]
    exact lossEpisode_fst_snoc_received_none _ _ _ _ hep
  have hrecE : inRecovery inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) = false := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_congestion,
      show tr ++ Entry.received x m :: hs = (tr ++ [Entry.received x m]) ++ hs by simp,
      hhs, inRecovery_append_headEs _ _ _ (headEs_quiet3 t optRtt optUrg),
      TcpLayerTopDataProcSnd.inRecovery_snoc_rx, hproj, hnew]
    have oldAck : isDuplicateAck inc.agreed inc.proto x = false := by
      cases duplicate : isDuplicateAck inc.agreed inc.proto x
      · rfl
      · rw [acksNew_false_of_duplicate duplicate] at hnew
        cases hnew
    have frame (base : List (Entry Msg)) (rs : List (Entry Msg))
        (reacts : ∀ e ∈ rs, e.isReaction = true) :
        fastRetransmitRecord inc.agreed (base ++ rs) = fastRetransmitRecord inc.agreed base := by
      induction rs generalizing base with
      | nil => rw [List.append_nil]
      | cons entry rest ih =>
        rw [show base ++ entry :: rest = (base ++ [entry]) ++ rest by simp,
          ih (base ++ [entry]) (fun e member => reacts e (List.mem_cons_of_mem _ member)),
          fastRetransmitRecord_snoc_reaction inc.agreed base entry (reacts entry List.mem_cons_self)]
    rw [frame _ _ (headEs_react t optRtt optUrg), fastRetransmitRecord_snoc_received]
    simp [entersFastRecovery, hproj, oldAck]
  have hrxs : (rxs (inc.proto ++ [.received x])).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨cv, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _, rfl, rfl, rfl⟩
  · rw [hagreed, hms']; exact o2
  · rw [hagreed, hms', hends]; exact o3
  · rw [hdupE, hdup']; exact Iff.rfl
  · intro _; rw [hdupE, hdup']; rfl
  · rw [hrecov', hrecE, hlossE]; simp
  · rw [hrecE]; intro h; cases h
  · rw [hlossE]; intro ep h; cases h
  · -- the post-RTO recovery point
    have hrpE : rtoRecoveryPoint inc.agreed ((tr ++ Entry.received x m :: hs) ++
        [Entry.congestion t cv]) = (match rtoRecoveryPoint inc.agreed tr with
        | none => none
        | some rp => if (acksNew inc.agreed (proj tr) x &&
            le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una) = true
            then none else rtoRecoveryPoint inc.agreed tr) := by
      rw [htr', rtoRecoveryPoint_append_neutral _ _ _ hneu]
      unfold rtoRecoveryPoint
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    rw [hrpE, hrecover', hmax]
    refine ⟨fun hne => ?_, fun rp' hrp' => ?_⟩
    · cases hr : rtoRecoveryPoint inc.agreed tr with
      | none => rw [hr] at hne; exact absurd rfl hne
      | some rp =>
        have hR := (o9.2 rp hr).1
        have hge : c.send.una.val ≤ c.congestion.recover.val + 1 := o9.1 (by rw [hr]; simp)
        by_contra hlt
        have hlt' : c.congestion.recover.val + 1 < c'.send.una.val := by omega
        have hle32 : le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una = true := by
          have hp : proj (tr ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
            rw [TcpLayerTopDataRfc.proj_append]; rfl
          rw [hp, huna', hR, TcpLayerArrive.le32_nat]
          simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
          have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
          rw [h32]
          have hd : c'.send.una.val - (c.congestion.recover.val + 1) < 2147483648 := by omega
          have hv : c'.send.una.val = (c.congestion.recover.val + 1) +
              (c'.send.una.val - (c.congestion.recover.val + 1)) := by omega
          have hu := Nat.mod_lt (c.congestion.recover.val + 1) (show 0 < 4294967296 by decide)
          have hm : c'.send.una.val % 4294967296 =
              ((c.congestion.recover.val + 1) % 4294967296 +
                (c'.send.una.val - (c.congestion.recover.val + 1))) % 4294967296 := by
            conv_lhs => rw [hv]
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show c'.send.una.val -
              (c.congestion.recover.val + 1) < 4294967296 by omega)]
          omega
        rw [hr] at hne
        simp only [hproj, hnew, hle32, Bool.and_self, ↓reduceIte] at hne
        exact hne rfl
    · cases hr : rtoRecoveryPoint inc.agreed tr with
      | none => rw [hr] at hrp'; cases hrp'
      | some rp =>
        rw [hr] at hrp'
        dsimp only at hrp'
        split at hrp'
        · cases hrp'
        · obtain rfl := Option.some.inj hrp'
          exact o9.2 rp hr
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast
  · refine ⟨?_, ?_, ?_⟩
    · exact hprevL
    · -- the congestion-avoidance history
      unfold rowAvoidanceHistory at avoid ⊢
      rw [hagr, hent]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
        simp only [List.length_append, List.length_cons]; omega
      -- the segment is one of the old log's sends
      have hi' : i < tr.length := by
        by_contra hge
        have hge' : tr.length ≤ i := by omega
        by_cases hlast : i = (tr ++ Entry.received x m :: hs).length
        · rw [hlast, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
          cases hget
        have hi0 : i < (tr ++ Entry.received x m :: hs).length := by
          rw [List.length_append, List.length_singleton] at hi; omega
        rw [List.getElem?_append_left hi0] at hget
        rcases index_split hge' with rfl | ⟨j, rfl⟩
        · rw [get_at_arrival] at hget; cases hget
        · rw [get_after_arrival] at hget
          rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ (List.mem_of_getElem? hget)).1 with
            ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      have htake : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take i =
          tr.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi')]
      have hget' : tr[i]? = some (.sent s n) := by
        rw [List.append_assoc, List.getElem?_append_left hi'] at hget; exact hget
      rw [htake] at hss
      have hcy : c.send.una.val ≤ y := by omega
      have hcy2 : y < c.send.max.val := by rw [← hmax]; exact hy2
      exact adv_avoid_old c inc c'.congestion x m t optRtt optUrg pc hpc hpcw hpss hopen0.toShape
        avoid hi' hget' hss hcy hcy2 hocc (stay_of_prefix (by simp [htr]) hstay)
    · -- the repair history
      exact adv_repair_open c c' inc x m t optRtt optUrg pc hpc hpcw hopen0 rep hep
        (Nat.le_of_lt huna) hmax hnotw

#print axioms adv_cong_sync_open_prev

/-- The final row's previous loss window on the processed advancing ACK:
`adv_prev_loss` for the receive, its RTT sample and urgent report, and its
congestion record. -/
theorem adv_prev_loss_proc
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (huna : c.send.una.val < c'.send.una.val) (hle' : c'.send.una.val ≤ c.send.max.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hloss : LossKeep c c' c'.send.una c.send.max) :
    rowPreviousLoss c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t cv]))) := by
  obtain ⟨-, -, -, -, -, o6, -, -, -, -, -, o12⟩ := hm.cong_sync hft hestL
  have hep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1
    · rfl
    · exact absurd (o6.mpr (Or.inr (by rw [h]; rfl))) hnf
  have hneu : ∀ e ∈ (headEs t optRtt optUrg ++ [Entry.congestion t cv] : List (Entry Msg)),
      Neutral e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1.neutral
    · rw [List.mem_singleton] at he
      exact (show Quiet3 e from Or.inr (Or.inr ⟨t, cv, he⟩)).neutral
  exact adv_prev_loss (m := m) o12.1 hep hnew hnxt huna hle' huna' hflight hloss.2.2.2.1 hloss.2.2.2.2
    hneu (by rw [procInc_entries]; simp) rfl

#print axioms adv_prev_loss_proc

/-- `cong_sync` of the processed row after an advancing ACK outside fast
recovery, for either controller: as `adv_cong_sync_open_prev`, with the
congestion state `congestion.open_ack`'s or CUBIC's new ACK's (`CcAck`), the
final row outside fast recovery, and the cold send state's loss fields as
`LossKeep` has them. -/
theorem adv_cong_sync_open_cc
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hcc : CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val)
    (hq : c'.congestion.recovery ≠ .Fast)
    (huna : c.send.una.val < c'.send.una.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hle' : c'.send.una.val ≤ c.send.max.val)
    (hmax : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hloss : LossKeep c c' c'.send.una c.send.max)
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hnotw : c.state ≠ .TimeWait) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  have hprevL := adv_prev_loss_proc (l := l) (nm := nm) (m := m) (t := t) (optRtt := optRtt)
    (optUrg := optUrg)
    (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
    hm hft hestL hnf hnew hnxt huna hle' huna' hflight hloss
  rcases hcc with hopen | ⟨halg, hshape⟩
  · exact adv_cong_sync_open_prev hm hft hestL hact hack hnew hnf hopen huna huna' hle' hmax
      hagreed hends hprevL hwin hlast hflight hnotw
  have hcub : cubicOn (entries inc.log) = true := by
    have h := hm.settings_sync.2.1
    rw [halg] at h
    exact h
  exact adv_cong_sync_quiet hm hft hestL hact hack hnew hnf hshape.mss
    (by rw [hshape.1]) (by rw [hshape.1]) hq (by rw [hshape.1]) (Or.inl hcub)
    (Or.inl (by rw [hshape.1])) huna huna' hle' hmax hagreed hends hprevL hwin hlast hflight hnotw

#print axioms adv_cong_sync_open_cc

end CongSync

/-! ## `cong_sync` on the advancing slice, from the run, for either controller -/

section CongSlice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The ordinary advancing ACK's congestion record, for either controller,
using fields kept by its receive tail. -/
theorem adv_cong_sync_of_ack_view_cc (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg) (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hft : HasFourTuple c.state)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion) (vends : c'.ends = c2.ends)
    (cold : ColdKeep c2 c')
    (vagr : c'.agreed = c2.agreed)
    (vhas : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (vlast : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnoece : c.agreed.ecn = .Off ∨ x.seg.header.flags.ece = false)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the ACK check's row
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (outside (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside range
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  -- the congestion state
  obtain ⟨bytes', cg, hcg, hc2, hk2, -⟩ := adv_open_congestion_cc (iR := iR) (iM := iM) lwE env.sacked
    hlim env.cong.1 notSynReceived notTimeWait env.next_lim env.send_shift hgo hlift hadv range.2 hnf
    (hnoece.imp id (fun h => by rw [← hseg.flags]; exact h)) env.cold quiet
  have hk' : LossKeep c c' c'.send.una c.send.max := by
    have k := LossKeep.cold_right hk2 cold
    rwa [show ack = c'.send.una by rw [vsend, una2']] at k
  -- the log
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna']
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  refine adv_cong_sync_open_cc hm hft hestL hact hack hnew hnf env.snd_nxt
    (by rw [vcong, hc2]; exact cc_ack_of hcg) (by rw [vcong]; exact quiet)
    (by rw [vsend, una2']; exact hadv)
    (by rw [vsend, una2']; exact huna') (by rw [vsend, una2']; exact range.2)
    (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    hk' (by rw [vhas, has2]) ?_
    (by have := env.flight_le; omega) notTimeWait
  rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

#print axioms adv_cong_sync_of_ack_view_cc

/-- The advancing ACK whose ECN-Echo is taken (ECN agreed, ECE set; RFC 3168
section 6.1.2), for either controller: its congestion record, using fields
kept by its receive tail. -/
theorem adv_cong_sync_of_ack_view_ece (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg) (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hft : HasFourTuple c.state)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion) (vends : c'.ends = c2.ends)
    (cold : ColdKeep c2 c')
    (vagr : c'.agreed = c2.agreed)
    (vhas : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (vlast : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : x.seg.header.flags.ece = true)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the ACK check's row
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (outside (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside range
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  -- the congestion state
  obtain ⟨ce, frame, -, round, hc2, hk2⟩ := adv_ece_congestion (iR := iR) (iM := iM) lwE env.sacked
    hlim env.cong notSynReceived notTimeWait env.next_lim env.send_shift hgo hlift hadv range.2 hnf
    hon (by rw [← hseg.flags]; exact hece)
    quiet
  have hk' : LossKeep c c' c'.send.una c.send.max := by
    have k := LossKeep.cold_right hk2 cold
    rwa [show ack = c'.send.una by rw [vsend, una2']] at k
  have hcg' : c'.congestion = { ce with duplicate_acks := 0#u64, recovery := .None } :=
    vcong.trans hc2
  -- the log
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna']
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have hprevL := adv_prev_loss_proc (l := l) (nm := nm) (m := m) (t := t) (optRtt := optRtt)
    (optUrg := optUrg)
    (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
    hm hft hestL hnf hnew env.snd_nxt (by rw [vsend, una2']; exact hadv)
    (by rw [vsend, una2']; exact range.2) (by rw [vsend, una2']; exact huna')
    (by have := env.flight_le; omega) hk'
  refine adv_cong_sync_quiet hm hft hestL hact hack hnew hnf
    (by rw [hcg']; exact frame.1) (by rw [hcg']) (by rw [hcg']; exact frame.2.1)
    (by rw [vcong]; exact quiet) (by rw [hcg']; exact frame.2.2.2.2.2.1)
    (Or.inr (by rw [hcg']; exact frame.2.2.2.2.1)) (by rw [hcg']; exact round)
    (by rw [vsend, una2']; exact hadv)
    (by rw [vsend, una2']; exact huna') (by rw [vsend, una2']; exact range.2)
    (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    hprevL (by rw [vhas, has2]) ?_
    (by have := env.flight_le; omega) notTimeWait
  rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

#print axioms adv_cong_sync_of_ack_view_ece

/-- `cong_sync` of the processed row on the ESTABLISHED, accepted, pre-FIN
slice whose ACK advances SND.UNA to `ack`, outside fast recovery, with or
without a previous loss window, when no ECN-Echo is taken (ECN off, or no ECE on the
segment), for either controller (Reno or CUBIC): the record's new log is the
receive, its RTT sample and urgent report, and the congestion record of the
values the run leaves. From the ACK check (`adv_open_congestion_cc`, the
detail spec) and the receive tail (`go_slice_ack_view_with_retransmit`,
`go_slice_cold_kept`). -/
theorem adv_cong_sync_slice_cc (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnoece : c.agreed.ecn = .Off ∨ x.seg.header.flags.ece = false)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  obtain ⟨cold, agreed, hasAckWindow, lastAckWindow⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  exact adv_cong_sync_of_ack_view_cc lwB lwE env hm hseg hack hgo hest.hasFourTuple
    (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) vsend vcong vends
    (ColdKeep.of_eq cold) agreed hasAckWindow lastAckWindow hiu hact hlift hadv huna' hnf hnoece quiet

#print axioms adv_cong_sync_slice_cc

/-- `cong_sync` of the processed row on the same slice when the ACK's
ECN-Echo is taken (ECN agreed, ECE set; RFC 3168 section 6.1.2), for either
controller. -/
theorem adv_cong_sync_slice_ece (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : x.seg.header.flags.ece = true)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  obtain ⟨cold, agreed, hasAckWindow, lastAckWindow⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  exact adv_cong_sync_of_ack_view_ece lwB lwE env hm hseg hack hgo hest.hasFourTuple
    (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) vsend vcong vends
    (ColdKeep.of_eq cold) agreed hasAckWindow lastAckWindow hiu hact hlift hadv huna' hnf hon hece quiet

#print axioms adv_cong_sync_slice_ece

end CongSlice

end TcpLayerTopDataGeneralGoAdvCongCc
