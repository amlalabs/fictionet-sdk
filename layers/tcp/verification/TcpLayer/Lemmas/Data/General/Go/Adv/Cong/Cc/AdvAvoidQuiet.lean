import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Congestion.OpenAck
import TcpLayer.Effect.Congestion.CubicNewAck
import TcpLayer.Effect.Arrive.ArriveAckWith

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

/-! ## CUBIC's new ACK -/

/-- The congestion state `nw` CUBIC's new ACK outside fast recovery leaves of
`od`: the duplicate count and the recovery flag cleared, ssthresh, SMSS,
`round_end`, `recover` and the repair mode kept; cwnd as `nw` has it, at most one SMSS above
`od`'s in slow start (`cwnd ≤ ssthresh`, `TcpLayerCubic.cubic_new_ack_slow_start_le`). -/
def CubicShape (od nw : congestion.Congestion) : Prop :=
  nw = { od with
    cwnd := nw.cwnd, ssthresh := nw.ssthresh,
    duplicate_acks := 0#u64, recovery := .None, hystart := nw.hystart } ∧
    nw.ssthresh.val ≤ od.ssthresh.val ∧
    (od.cwnd.val ≤ od.ssthresh.val → nw.cwnd.val ≤ od.cwnd.val + od.mss.val)

theorem cubic_shape_of {c c' : congestion.Congestion} (hm : c'.mss = c.mss)
    (hr : c'.recover = c.recover) (hp : c'.repair = c.repair) (hs : c'.ssthresh = c.ssthresh)
    (hre : c'.round_end = c.round_end) (hd : c'.duplicate_acks = 0#u64)
    (hv : c'.recovery = .None) (hhy : c'.hystart = c.hystart)
    (hslow : c.cwnd.val ≤ c.ssthresh.val → c'.cwnd.val ≤ c.cwnd.val + c.mss.val) :
    CubicShape c c' := by
  refine ⟨?_, by rw [hs], hslow⟩
  obtain ⟨cw, ss, ms, da, rc, re, rv, rp, hy⟩ := c
  obtain ⟨cw', ss', ms', da', rc', re', rv', rp', hy'⟩ := c'
  dsimp only at hm hr hp hs hre hd hv hhy
  subst hm hr hp hs hre hd hv hhy
  rfl

theorem CubicShape.of_hyAcked {c nw : congestion.Congestion} {ack next : U64} {r : Option U64}
    (h : CubicShape (TcpEffect.hyAcked c ack next r) nw) :
    CubicShape c nw := by
  obtain ⟨heq, hss, hslow⟩ := h
  have hfr := (TcpEffect.hyAcked_frame c ack next r).1
  have hss_cases := (TcpEffect.hyAcked_frame c ack next r).2
  have hle := hyAcked_ssthresh_le c ack next r
  have hcw := hyAcked_cwnd c ack next r
  have hms := hyAcked_mss c ack next r
  refine ⟨?_, hss.trans hle, fun hle_c => ?_⟩
  · calc nw = { TcpEffect.hyAcked c ack next r with
            cwnd := nw.cwnd, ssthresh := nw.ssthresh, duplicate_acks := 0#u64,
            recovery := .None, hystart := nw.hystart } := heq
      _ = { c with
            cwnd := nw.cwnd, ssthresh := nw.ssthresh, duplicate_acks := 0#u64,
            recovery := .None, hystart := nw.hystart } := by
          conv_lhs => rw [hfr]
  · have hle_hy : (TcpEffect.hyAcked c ack next r).cwnd.val ≤
        (TcpEffect.hyAcked c ack next r).ssthresh.val := by
      rw [hcw]
      rcases hss_cases with same | ⟨lowered, _⟩
      · rw [same]; exact hle_c
      · rw [lowered]
    have := hslow hle_hy
    rwa [hcw, hms] at this

theorem cubic_new_ack_hystart {c : congestion.Congestion} {cb : congestion.Cubic}
    {acked ack rtt now : U64} {app : Bool} {c' : congestion.Congestion} {cb' : congestion.Cubic}
    (hnf : c.recovery ≠ .Fast)
    (h : congestion.cubic_new_ack c cb acked ack rtt now app = ok (c', cb')) :
    c'.hystart = c.hystart := by
  cases (TcpEffect.Congestion.cubic_new_ack_effect c cb acked ack rtt now app (c', cb')).mp h with
  | fast hf => exact absurd hf hnf
  | nothing => rfl
  | appLimited => rfl
  | slow => rfl
  | friendly => rfl
  | concave => rfl
  | flat => rfl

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
  cases (TcpEffect.Congestion.cubic_new_ack_effect c cb acked ack rtt now app (c', cb')).mp h with
  | fast inFast => exact absurd inFast hnf
  | nothing | appLimited | slow | friendly | concave | flat => rfl

#print axioms cubic_new_ack_recovery

/-- RFC 5681 section 3.1: an ACK that acknowledges no octet grows no window.
`congestion.open_ack` with `bytes = 0` keeps cwnd. -/
theorem open_ack_zero_cwnd {c c' : congestion.Congestion} {una next : U64}
    (h : congestion.open_ack c 0#u64 una next = ok c') : c'.cwnd = c.cwnd := by
  rw [TcpEffect.Congestion.open_ack_eq] at h
  obtain rfl := ok_inj h
  unfold TcpEffect.Congestion.openAcked
  rfl

/-- An ACK of no data outside fast recovery preserves the CUBIC epoch and cwnd. -/
theorem cubic_new_ack_zero_state {c : congestion.Congestion} {cb : congestion.Cubic}
    {ack rtt now : U64} {app : Bool} {c' : congestion.Congestion} {cb' : congestion.Cubic}
    (hnf : c.recovery ≠ .Fast)
    (h : congestion.cubic_new_ack c cb 0#u64 ack rtt now app = ok (c', cb')) :
    c'.cwnd = c.cwnd ∧ cb' = cb := by
  cases (TcpEffect.Congestion.cubic_new_ack_effect c cb 0#u64 ack rtt now app (c', cb')).mp h with
  | fast inFast => exact absurd inFast hnf
  | nothing => exact ⟨rfl, rfl⟩
  | appLimited _ nonzero => exact absurd rfl nonzero
  | slow _ nonzero => exact absurd rfl nonzero
  | friendly _ nonzero => exact absurd rfl nonzero
  | concave _ nonzero => exact absurd rfl nonzero
  | flat _ nonzero => exact absurd rfl nonzero

theorem cubic_new_ack_zero_cwnd {c : congestion.Congestion} {cb : congestion.Cubic}
    {ack rtt now : U64} {app : Bool} {c' : congestion.Congestion} {cb' : congestion.Cubic}
    (hnf : c.recovery ≠ .Fast)
    (h : congestion.cubic_new_ack c cb 0#u64 ack rtt now app = ok (c', cb')) :
    c'.cwnd = c.cwnd :=
  (cubic_new_ack_zero_state hnf h).1

section Inner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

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
    have hn : (~~~conn.COLD_IW : U8).val = 247 := by rewrite [conn.COLD_IW_eq]; decide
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

/-- The SMSS a Reno or CUBIC new ACK leaves is the old one. -/
theorem cc_step_mss {od nw : congestion.Congestion} {bytes una next : U64}
    {alg : congestion.Algorithm}
    (h : congestion.open_ack od bytes una next = ok nw ∨ (alg = .Cubic ∧ CubicShape od nw)) :
    nw.mss = od.mss := by
  rcases h with h | ⟨-, h⟩
  · rw [(open_ack_step h).1]
  · exact h.mss

theorem adv_ack_in_range {c : conn.Conn B E} {ack : U64}
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val) :
    TcpEffect.AckInside c ack :=
  TcpEffect.AckInside.of_una_le (Nat.le_of_lt hadv) hle

open TcpLayerTopCloseArriveAckSpec (EceAckFrame)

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
    have hiv := TcpEffect.max64_val hi
    have hi2v := TcpEffect.max64_val hi2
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

section CongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep get_at_arrival get_after_arrival index_split)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-! ## `cong_sync` after an advancing ACK with CUBIC -/

/-- The congestion state an advancing ACK outside fast recovery leaves, for
either controller: `congestion.open_ack`'s, or CUBIC's new ACK. -/
def CcAck (alg : congestion.Algorithm) (od nw : congestion.Congestion) (una next : Nat) : Prop :=
  OpenAck od nw una next ∨ (alg = .Cubic ∧ CubicShape od nw)

theorem cc_ack_of {od nw : congestion.Congestion} {bytes una next : U64}
    {alg : congestion.Algorithm}
    (h : congestion.open_ack od bytes una next = ok nw ∨ (alg = .Cubic ∧ CubicShape od nw)) :
    CcAck alg od nw una.val next.val :=
  h.imp open_ack_step id

theorem cc_ack_hyAcked_of {od nw : congestion.Congestion} {ack bytes una next : U64}
    {r : Option U64} {alg : congestion.Algorithm}
    (h : congestion.open_ack (TcpEffect.hyAcked od ack next r) bytes una next = ok nw ∨
      (alg = .Cubic ∧ CubicShape (TcpEffect.hyAcked od ack next r) nw)) :
    CcAck alg od nw una.val next.val :=
  h.imp open_ack_hyAcked_step (fun ⟨ha, hs⟩ => ⟨ha, hs.of_hyAcked⟩)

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

end CongSync
end TcpLayerTopDataGeneralGoAdvCongCc
