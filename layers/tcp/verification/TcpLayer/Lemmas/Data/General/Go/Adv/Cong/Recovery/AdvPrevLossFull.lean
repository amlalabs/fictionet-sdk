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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Cubic.Sync
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.NewReno.CubicTimeoutNewrenoRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64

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

section FastInner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

/-! # Fast recovery on the advancing ACK (`TcpLayerTopDataGeneralGoAdvCongRecovery`)

An ACK that advances SND.UNA while the row is in fast recovery takes the cold
path of `advance_una_inner` (`COLD_RX` is set in fast recovery). There
`advance_una_cold` runs the recovery round's check (`ep_round_ack`), then
NewReno's or CUBIC's step, both `congestion.recovery_ack` in fast recovery
(RFC 6582 section 3.2 step 3, RFC 6675 section 5 steps A and B, RFC 8312
section 4.7), or with ECN-Echo taken the hold of RFC 3168 section 6.1.2;
then `recovery_acked` (the NewReno retransmission or `sack_recovery`).

* A partial ACK, at or below `recover`, keeps fast recovery: SMSS, `recover`,
  ssthresh and `round_end` kept, the duplicate count cleared, and the cold
  send state's loss fields kept (`PartialAck`).
* A full ACK, past `recover`, ends it: cwnd deflated to ssthresh (RFC 6582
  section 3.2 step 3, "Set cwnd to ssthresh"), `round_end` at SND.MAX, and
  the previous loss window `finish_fast_recovery` opens (`FullAck`).

The readbacks: `advance_una_cold_fast`, `advance_una_inner_fast`,
`adv_ack_fast_cases` (through the ACK check, ECN-Echo taken or not, with the
SACK entry check after it), `adv_fast_congestion`. Then `cong_sync` of the
processed row: `adv_cong_sync_partial`, `adv_cong_sync_full`, and on the
slice `adv_cong_sync_slice_fast` (`adv_cong_sync_slice_any`, which also
covers the SACK entry, is in `TcpLayerTopDataGeneralGoAdvCongEntry`).
-/

/-- What a partial ACK in fast recovery leaves of the row `c`: still in fast
recovery, SMSS and `recover` kept, the duplicate count cleared, ssthresh not
raised, `round_end` kept or at SND.MAX, the cold send state's loss fields
kept, no partial ACK forgotten (`ep_partial` only moves to `Seen`), and
cwnd, for an ACK of `bytes` new octets, raised by at most SMSS (RFC 6675's
SACK repair adds SMSS, RFC 5681 section 3.1) and without SACK deflated by
`bytes` with SMSS added back when `bytes` is at least SMSS (RFC 6582 section
3.2 step 3). -/
def PartialAck (c d : conn.Conn B E) (bytes : Nat) : Prop :=
  d.congestion.recovery = .Fast ∧ d.congestion.recover = c.congestion.recover ∧
  d.congestion.mss = c.congestion.mss ∧ d.congestion.duplicate_acks = 0#u64 ∧
  (d.congestion.round_end = c.congestion.round_end ∨ d.congestion.round_end = c.send.max) ∧
  d.congestion.ssthresh.val ≤ c.congestion.ssthresh.val ∧ ColdKeep c d ∧
  (d.send_cold.ep_partial = .NotYet → c.send_cold.ep_partial = .NotYet) ∧
  d.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∧
  (c.congestion.repair = .Partial → d.congestion.cwnd.val ≤ c.congestion.cwnd.val - bytes +
    (if c.congestion.mss.val ≤ bytes then c.congestion.mss.val else 0)) ∧
  d.congestion.cwnd.val ≤ max (max c.congestion.cwnd.val c.congestion.mss.val) 1073725440

/-- What a full ACK `ack` in fast recovery leaves of the row `c`: fast
recovery over, SMSS and `recover` kept, the duplicate count cleared, cwnd at
ssthresh, ssthresh not raised, `round_end` at SND.MAX, the loss flight kept,
and the previous loss window from `ack` to one loss flight past it or
SND.MAX, whichever is later (none at SND.MAX). -/
def FullAck (c d : conn.Conn B E) (ack : U64) : Prop :=
  d.congestion.recovery = .None ∧ d.congestion.recover = c.congestion.recover ∧
  d.congestion.mss = c.congestion.mss ∧ d.congestion.duplicate_acks = 0#u64 ∧
  d.congestion.round_end = c.send.max ∧
  d.congestion.cwnd = d.congestion.ssthresh ∧
  d.congestion.ssthresh.val ≤ c.congestion.ssthresh.val ∧
  d.send_cold.prev_loss_start = ack ∧
  d.send_cold.prev_loss_end.val =
    (if ack.val < c.send.max.val then
      max (ack.val + max c.send_cold.loss_flight.val 1) c.send.max.val else 0) ∧
  d.send_cold.loss_flight = c.send_cold.loss_flight

theorem PartialAck.cc_right {c d e : conn.Conn B E} {bytes : Nat} (h : PartialAck c d bytes)
    (k : CcKeep d e) : PartialAck c e bytes := by
  obtain ⟨k1, k2, -⟩ := k
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  unfold PartialAck
  rw [k1]
  exact ⟨a1, a2, a3, a4, a5, a6, ColdKeep.trans a7 (ColdKeep.of_eq k2),
    fun h => a8 ((congrArg (·.ep_partial) k2).symm.trans h), a9, a10, a11⟩

theorem FullAck.cc_right {c d e : conn.Conn B E} {ack : U64} (h : FullAck c d ack)
    (k : CcKeep d e) : FullAck c e ack := by
  obtain ⟨k1, k2, -⟩ := k
  unfold FullAck at h ⊢
  rw [k1, k2]
  exact h

/-- What the timer steps after `advance_una_cold` keep: the congestion state,
the cold send state's loss fields and the partial ACK mark. -/
def LossFrame (x d : conn.Conn B E) : Prop :=
  d.congestion = x.congestion ∧ ColdKeep x d ∧ d.send_cold.ep_partial = x.send_cold.ep_partial ∧
    d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∧ d.cc = x.cc

theorem LossFrame.of_cc {x d : conn.Conn B E} (h : CcKeep x d) (cc : d.cc = x.cc) : LossFrame x d :=
  ⟨h.1, ColdKeep.of_eq h.2.1, congrArg (·.ep_partial) h.2.1, congrArg (·.ep_seg_sent) h.2.1, cc⟩

theorem LossFrame.trans {x y z : conn.Conn B E} (h1 : LossFrame x y) (h2 : LossFrame y z) :
    LossFrame x z :=
  ⟨h2.1.trans h1.1, ColdKeep.trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

open TcpLayerTopDataGeneralGoReactCong (RoundKeep ep_round_ack_round ingest_sack_blocks_round)

theorem PartialAck.lf_right {c d e : conn.Conn B E} {bytes : Nat} (h : PartialAck c d bytes)
    (k : LossFrame d e) : PartialAck c e bytes := by
  obtain ⟨k1, k2, k3, -⟩ := k
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  unfold PartialAck
  rw [k1]
  exact ⟨a1, a2, a3, a4, a5, a6, ColdKeep.trans a7 k2, fun h => a8 (k3.symm.trans h), a9, a10, a11⟩

theorem FullAck.lf_right {c d e : conn.Conn B E} {ack : U64} (h : FullAck c d ack)
    (k : LossFrame d e) : FullAck c e ack := by
  obtain ⟨k1, ⟨l1, -, -, -, l4, l5⟩, -⟩ := k
  unfold FullAck at h ⊢
  rw [k1, l1, l4, l5]
  exact h

theorem PartialAck.cc_left {c d e : conn.Conn B E} {bytes : Nat} (k : CcKeep c d)
    (hmax : d.send.max = c.send.max) (h : PartialAck d e bytes) : PartialAck c e bytes := by
  obtain ⟨k1, k2, -⟩ := k
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  rw [k1] at a2 a3 a5 a6 a9 a10 a11
  rw [hmax] at a5
  unfold PartialAck
  exact ⟨a1, a2, a3, a4, a5, a6, ColdKeep.trans (ColdKeep.of_eq k2) a7,
    fun h => (congrArg (·.ep_partial) k2).symm.trans (a8 h), a9, a10, a11⟩

theorem FullAck.cc_left {c d e : conn.Conn B E} {ack : U64} (k : CcKeep c d)
    (hmax : d.send.max = c.send.max) (h : FullAck d e ack) : FullAck c e ack := by
  obtain ⟨k1, k2, -⟩ := k
  unfold FullAck at h ⊢
  rw [k1, k2, hmax] at h
  exact h

/-- `congestion.recovery_ack` on a full acknowledgment (RFC 6582 section 3.2
step 3): cwnd at ssthresh, the duplicate count cleared, fast recovery over. -/
theorem recovery_ack_full {c c' : congestion.Congestion} {bytes ack : U64}
    (h : congestion.recovery_ack c bytes ack = ok c') (hgt : c.recover.val < ack.val) :
    c' = { c with cwnd := c.ssthresh, duplicate_acks := 0#u64, recovery := .None } := by
  unfold congestion.recovery_ack at h
  have hgt' : ack > c.recover := hgt
  simp only [hgt', ↓reduceIte] at h
  exact (ok_inj h).symm

/-- `congestion.recovery_ack` on a partial acknowledgment: SMSS, `recover`,
ssthresh, `round_end` and the recovery flag kept, the duplicate count
cleared. -/
theorem recovery_ack_partial {c c' : congestion.Congestion} {bytes ack : U64}
    (h : congestion.recovery_ack c bytes ack = ok c') (hle : ack.val ≤ c.recover.val) :
    c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.ssthresh = c.ssthresh ∧
      c'.round_end = c.round_end ∧ c'.duplicate_acks = 0#u64 ∧ c'.recovery = c.recovery := by
  obtain ⟨c2, h2, hm, hr, -, hs, hre, hd, -, hpart⟩ :=
    TcpLayerTopCloseArriveCcSpec.recovery_ack_total_spec c bytes ack
  rw [h2] at h
  obtain rfl := ok_inj h
  exact ⟨hm, hr, hs, hre, hd, hpart hle⟩

/-- `congestion.recovery_ack` on a partial acknowledgment of `bytes` octets in
fast recovery: cwnd raised by at most SMSS (with SACK repair it adds SMSS,
RFC 6675 and RFC 5681 section 3.1), and without SACK deflated by `bytes`,
SMSS added back when `bytes` is at least SMSS (RFC 6582 section 3.2 step 3). -/
theorem recovery_ack_partial_cwnd {c c' : congestion.Congestion} {bytes ack : U64}
    (h : congestion.recovery_ack c bytes ack = ok c') (hle : ack.val ≤ c.recover.val)
    (hfast : c.recovery = .Fast) :
    c'.cwnd.val ≤ c.cwnd.val + c.mss.val ∧
      (c.repair = .Partial → c'.cwnd.val ≤ c.cwnd.val - bytes.val +
        (if c.mss.val ≤ bytes.val then c.mss.val else 0)) ∧
      c'.cwnd.val ≤ max (max c.cwnd.val c.mss.val) 1073725440 := by
  have hng : ¬ c.recover.val < ack.val := by omega
  cases hr : c.repair with
  | Sack =>
    obtain ⟨hcw, -⟩ := TcpLayerNewReno.recovery_ack_sack_rfc c c' bytes ack hr hng h
    exact ⟨by rw [hcw]; omega, (fun hp => by cases hp), by rw [hcw]; omega⟩
  | Partial =>
    obtain ⟨hok, -⟩ := TcpLayerNewReno.recovery_ack_rfc c c' bytes ack 0 hfast hr h
    have hcw : c'.cwnd.val = c.cwnd.val - bytes.val +
        (if c.mss.val ≤ bytes.val then c.mss.val else 0) := by
      unfold TcpProtoSpec.NewReno.RecoveryAckOk TcpProtoSpec.NewReno.PartialAckOk at hok
      simp only [hng, ↓reduceIte] at hok
      exact hok.1
    refine ⟨?_, fun _ => Nat.le_of_eq hcw, ?_⟩
    · rw [hcw]
      split <;> omega
    · rw [hcw]
      split <;> omega

#print axioms recovery_ack_partial_cwnd

/-- `recovery_acked` moves the congestion state's cwnd only (`sack_recovery`'s
window), and of the cold send state neither the loss fields nor the round's
send count. -/
theorem recovery_acked_rk {x d : conn.Conn B E}
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    (∃ w, d.congestion = { x.congestion with cwnd := w } ∧ w.val ≤ x.congestion.cwnd.val) ∧ ColdKeep x d ∧
      d.send = x.send ∧ (x.congestion.recovery ≠ .Fast → d.congestion = x.congestion) ∧
      (d.send_cold.ep_partial = x.send_cold.ep_partial ∨ d.send_cold.ep_partial = .Seen) ∧
      d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∧ d.cc = x.cc := by
  obtain ⟨h1, h2, h3⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM x d h
  by_cases hf : x.incarnation.congestion.recovery = .Fast
  · cases hp : x.incarnation.congestion.repair with
    | Partial =>
      rw [h2 hf hp]
      exact ⟨⟨x.congestion.cwnd, rfl, Nat.le_refl _⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun hn => absurd hf hn,
        Or.inr rfl, rfl, rfl⟩
    | Sack =>
      obtain ⟨r, cw, room, e, bound⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM x d (h3 hf hp)
      rw [e]
      exact ⟨⟨cw, rfl, bound⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun hn => absurd hf hn, Or.inl rfl, rfl, rfl⟩
  · rw [h1 hf]
    exact ⟨⟨x.congestion.cwnd, rfl, Nat.le_refl _⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => rfl, Or.inl rfl,
      rfl, rfl⟩

/-- The controller's step of `advance_una_cold` without ECN-Echo in fast
recovery, for either controller: `congestion.new_ack` and CUBIC's
`cubic_new_ack` are both `congestion.recovery_ack` there. -/
theorem fast_controller_step {x d : conn.Conn B E} {ack acked una : U64}
    (hf : x.congestion.recovery = .Fast)
    (h : (match x.settings.algorithm with
      | congestion.Algorithm.Reno => do
        let c ← congestion.new_ack x.incarnation.congestion acked una ack x.incarnation.send.max
        ok { x with incarnation := { x.incarnation with congestion := c } }
      | congestion.Algorithm.Cubic =>
        arrive.Conn.advance_una_cubic iR iM eR eM x ack acked x.incarnation.send.max) = ok d) :
    congestion.recovery_ack x.congestion acked ack = ok d.congestion ∧
      d.send_cold = x.send_cold ∧ d.send = x.send ∧
      (d.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true) := by
  cases halg : x.settings.algorithm
  · rw [halg] at h
    simp only at h
    obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    refine ⟨?_, rfl, rfl, fun active => active⟩
    unfold congestion.new_ack at hcg
    revert hcg
    cases hk : x.incarnation.congestion.recovery
    · exact absurd hk (by rw [show x.incarnation.congestion.recovery = .Fast from hf]; intro h; cases h)
    · intro hcg
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at hcg
      rw [← hk] at hcg
      exact hcg
    · exact absurd hk (by rw [show x.incarnation.congestion.recovery = .Fast from hf]; intro h; cases h)
  · rw [halg] at h
    simp only at h
    unfold arrive.Conn.advance_una_cubic at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨cg, cb⟩, hcg, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    have stopped := TcpLayerTopCubicSync.cubic_new_ack_fast_epoch _ _ _ _ _ _ _ _ _ hcg hf
    refine ⟨?_, rfl, rfl, fun active => ?_⟩
    · unfold congestion.cubic_new_ack at hcg
      revert hcg
      cases hk : x.incarnation.congestion.recovery
      · exact absurd hk (by rw [show x.incarnation.congestion.recovery = .Fast from hf]; intro h; cases h)
      · intro hcg
        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at hcg
        rw [← hk] at hcg
        obtain ⟨c1, hc1, hcg⟩ := bind_ok_inv hcg
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hcg)
        exact hc1
      · exact absurd hk (by rw [show x.incarnation.congestion.recovery = .Fast from hf]; intro h; cases h)
    · change cb.epoch_active = true at active
      rw [stopped] at active
      cases active

#print axioms fast_controller_step

/-- `advance_una_cold` in fast recovery, ECN-Echo taken or not, for either
controller: a partial ACK keeps fast recovery (`PartialAck`), a full one ends
it (`FullAck`; RFC 6582 section 3.2 step 3). -/
theorem advance_una_cold_fast {x d : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)} {ece : Bool}
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps ece = ok d)
    (hf : x.congestion.recovery = .Fast)
    (hsum : x.congestion.recover.val < ack.val → ack.val + max x.send_cold.loss_flight.val 1 < 2 ^ 64) :
    (ack.val ≤ x.congestion.recover.val → PartialAck x d acked.val) ∧
      (x.congestion.recover.val < ack.val → FullAck x d ack) ∧
      (ack.val ≤ x.congestion.recover.val → RoundKeep x d) ∧
      (d.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true) ∧
      (x.congestion.mss.val ≤ x.congestion.ssthresh.val →
        d.congestion.mss.val ≤ d.congestion.ssthresh.val) := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFrame : cleared.congestion = x.congestion ∧ cleared.send = x.send ∧
      ColdKeep x cleared ∧ cleared.send_cold.ep_partial = x.send_cold.ep_partial ∧
      cleared.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∧ cleared.cc = x.cc := by
    unfold conn.Conn.clear_limited_transmit at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;>
      exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨clearCong, clearSend, clearCold, clearPartial, clearSent, clearCc⟩ := clearFrame
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨tws, b1⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  obtain ⟨hk1, hs1, -⟩ := sample_from_ack_cc hx1
  have cong : x1.congestion = x.congestion := hk1.1.trans clearCong
  have send : x1.send = x.send := hs1.trans clearSend
  have cold : ColdKeep x x1 := by
    unfold ColdKeep
    rw [hk1.2.1]
    exact clearCold
  have hrec1 : x1.congestion.recovery = .Fast :=
    (congrArg congestion.Congestion.recovery cong).trans hf
  obtain ⟨⟨r1, wf⟩, hr1, h⟩ := bind_ok_inv h
  have hwf : wf = true ∧ r1 = .Fast := by
    revert hr1
    cases hk : x1.congestion.recovery <;> intro hr1
    · rw [hrec1] at hk; cases hk
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
    · rw [hrec1] at hk; cases hk
  obtain ⟨rfl, rfl⟩ := hwf
  simp only [uncurry_apply_pair, ↓reduceIte, Bool.true_and] at h
  have e1 : ({ x1.incarnation.congestion with recovery := congestion.Recovery.Fast } :
      congestion.Congestion) = x1.incarnation.congestion := by rw [← hrec1]
  obtain ⟨x3, hx3, h⟩ := bind_ok_inv h
  have r3 : RoundKeep x x3 :=
    RoundKeep.trans (RoundKeep.of_eq ((congrArg (·.ep_seg_sent) hk1.2.1).trans clearSent))
      (ep_round_ack_round hx3)
  obtain ⟨cnt, hx3e⟩ := TcpLayerArrive.ep_round_ack_result iR iM eR eM _ x3 ack hx3
  have cc3 : x3.cc = x.cc := by
    rw [hx3e]
    exact (sample_from_ack_cubic hx1).trans clearCc
  have c3 : x3.congestion = x.congestion := by rw [hx3e]; exact e1.trans cong
  have s3 : x3.send = x.send := by rw [hx3e]; exact send
  have k3 : ColdKeep x x3 := by
    refine ColdKeep.trans cold ?_
    rw [hx3e]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrec : x3.congestion.recover = x.congestion.recover := by rw [c3]
  have pa3 : x3.send_cold.ep_partial = x.send_cold.ep_partial := by
    rw [hx3e]
    show x1.send_cold.ep_partial = _
    rw [hk1.2.1]
    exact clearPartial
  have hfast3 : x3.congestion.recovery = .Fast := by rw [c3]; exact hf
  have hrec2 : x1.incarnation.congestion.recover = x.congestion.recover := by
    show x1.congestion.recover = _
    rw [cong]
  -- the step of the controller or the ECN-Echo hold, then `recovery_acked`
  obtain ⟨x4, hx4, h⟩ := bind_ok_inv h
  have step : (ack.val ≤ x.congestion.recover.val → PartialAck x x4 acked.val) ∧
      (x.congestion.recover.val < ack.val →
        x4.congestion.recovery = .None ∧ x4.congestion.recover = x.congestion.recover ∧
        x4.congestion.mss = x.congestion.mss ∧ x4.congestion.duplicate_acks = 0#u64 ∧
        x4.congestion.cwnd = x4.congestion.ssthresh ∧
        x4.congestion.ssthresh.val ≤ x.congestion.ssthresh.val) ∧
      ColdKeep x x4 ∧ x4.send = x.send ∧
      x4.send_cold.ep_seg_sent = x3.send_cold.ep_seg_sent ∧
      (x4.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true) ∧
      (x.congestion.mss.val ≤ x.congestion.ssthresh.val →
        x4.congestion.mss.val ≤ x4.congestion.ssthresh.val) := by
    have np (y : conn.Conn B E) (hy : y.send_cold.ep_partial = x.send_cold.ep_partial ∨
        y.send_cold.ep_partial = .Seen) :
        y.send_cold.ep_partial = .NotYet → x.send_cold.ep_partial = .NotYet := by
      intro h
      rcases hy with hy | hy
      · rw [← hy]; exact h
      · rw [hy] at h; cases h
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx4
      obtain ⟨x5, hx5, hx4⟩ := bind_ok_inv hx4
      obtain ⟨hcg, sc5, sd5, epoch5⟩ := fast_controller_step (iR := iR) (iM := iM) hfast3 hx5
      obtain ⟨⟨w, hw, hwle⟩, k4, sd4, kept, pk4, sent4, cc4⟩ := recovery_acked_rk hx4
      have k35 : ColdKeep x x5 := ColdKeep.trans k3 (ColdKeep.of_eq sc5)
      have pa5 : x5.send_cold.ep_partial = x.send_cold.ep_partial :=
        (congrArg (·.ep_partial) sc5).trans pa3
      refine ⟨fun hle => ?_, fun hgt => ?_, ColdKeep.trans k35 k4, sd4.trans (sd5.trans s3),
        sent4.trans (congrArg (·.ep_seg_sent) sc5), fun active => ?_, fun threshold => ?_⟩
      · obtain ⟨p1, p2, p3, p4, p5, p6⟩ := recovery_ack_partial hcg (by rw [hrec]; exact hle)
        have pcw := recovery_ack_partial_cwnd hcg (by rw [hrec]; exact hle) hfast3
        rw [c3] at pcw
        unfold PartialAck
        rw [hw]
        exact ⟨p6.trans hfast3, p2.trans hrec, p1.trans (congrArg (·.mss) c3), p5,
          Or.inl (p4.trans (congrArg (·.round_end) c3)),
          Nat.le_of_eq (congrArg (·.val) (p3.trans (congrArg (·.ssthresh) c3))),
          ColdKeep.trans k35 k4, np x4 (pk4.imp_left (fun h => h.trans pa5)),
          Nat.le_trans hwle pcw.1, fun hp => Nat.le_trans hwle (pcw.2.1 hp),
          Nat.le_trans hwle pcw.2.2⟩
      · have hfull := recovery_ack_full hcg (by rw [hrec]; exact hgt)
        have hnf5 : x5.congestion.recovery ≠ .Fast := by rw [hfull]; intro h; cases h
        rw [kept hnf5, hfull]
        exact ⟨rfl, hrec, congrArg (·.mss) c3, rfl, rfl,
          Nat.le_of_eq (congrArg (·.val) (congrArg (·.ssthresh) c3))⟩
      · rw [cc4] at active
        have before := epoch5 active
        rwa [cc3] at before
      · by_cases within : ack.val ≤ x.congestion.recover.val
        · obtain ⟨mss, _, thresholdEq, _, _, _⟩ :=
            recovery_ack_partial hcg (by rw [hrec]; exact within)
          rw [hw]
          change x5.congestion.mss.val ≤ x5.congestion.ssthresh.val
          rw [mss, thresholdEq, c3]
          exact threshold
        · have fullShape := recovery_ack_full hcg (by rw [hrec]; exact Nat.lt_of_not_ge within)
          have openPhase : x5.congestion.recovery ≠ .Fast := by rw [fullShape]; intro h; cases h
          rw [kept openPhase, fullShape, c3]
          exact threshold
    · simp only [↓reduceIte] at hx4
      by_cases hgt : x.congestion.recover.val < ack.val
      · have hgt' : ack > x1.incarnation.congestion.recover := by
          show x1.incarnation.congestion.recover.val < ack.val
          rw [hrec2]; exact hgt
        simp only [hgt', ↓reduceIte] at hx4
        obtain ⟨j, hj, hx4⟩ := bind_ok_inv hx4
        obtain ⟨capped, hcap, hx4⟩ := bind_ok_inv hx4
        obtain ⟨i, hi, hiv⟩ := TcpEffect.min64_exists j x3.incarnation.congestion.ssthresh
        rw [hi] at hcap
        obtain rfl := ok_inj hcap
        rw [← ok_inj hx4]
        refine ⟨fun hle => absurd hgt (by omega), fun _ => ?_, ?_, s3, rfl,
          (fun active => by cases active), fun threshold => ?_⟩
        · refine ⟨rfl, hrec, congrArg (·.mss) c3, rfl, rfl, ?_⟩
          show i.val ≤ x.congestion.ssthresh.val
          have hss3 : x3.incarnation.congestion.ssthresh.val = x.congestion.ssthresh.val :=
            congrArg (·.ssthresh.val) c3
          rw [hiv]
          exact (Nat.min_le_right _ _).trans (Nat.le_of_eq hss3)
        · exact ColdKeep.trans k3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · change x3.congestion.mss.val ≤ i.val
          have maximum := TcpEffect.max64_val hj
          change j.val = max x3.congestion.cwnd.val x3.congestion.mss.val at maximum
          have minimum : i.val = min j.val x3.congestion.ssthresh.val := hiv
          rw [minimum, maximum, c3]
          exact le_min (Nat.le_max_right _ _) threshold
      · have hgt' : ¬ (ack > x1.incarnation.congestion.recover) := by
          show ¬ x1.incarnation.congestion.recover.val < ack.val
          rw [hrec2]; exact hgt
        simp only [hgt', ↓reduceIte] at hx4
        obtain ⟨cg, hcg, hx4⟩ := bind_ok_inv hx4
        obtain ⟨i, hi, hx4⟩ := bind_ok_inv hx4
        obtain ⟨⟨w, hw, hwle⟩, k4, sd4, -, pk4, sent4, cc4⟩ := recovery_acked_rk hx4
        have hwi : w.val ≤ i.val := hwle
        have hicg : i.val ≤ cg.cwnd.val := by
          rw [TcpEffect.min64_val hi]; exact Nat.min_le_right _ _
        have pcw : cg.cwnd.val ≤ x3.congestion.cwnd.val + x3.congestion.mss.val ∧
            (x3.congestion.repair = .Partial → cg.cwnd.val ≤ x3.congestion.cwnd.val - acked.val +
              (if x3.congestion.mss.val ≤ acked.val then x3.congestion.mss.val else 0)) ∧
            cg.cwnd.val ≤ max (max x3.congestion.cwnd.val x3.congestion.mss.val) 1073725440 :=
          recovery_ack_partial_cwnd hcg
            (by show ack.val ≤ x3.congestion.recover.val; rw [c3]; omega)
            (by show x3.congestion.recovery = .Fast; exact hfast3)
        rw [c3] at pcw
        refine ⟨fun _ => ?_, fun h => absurd h hgt, ColdKeep.trans k3 k4, sd4.trans s3, sent4,
          fun active => ?_, fun threshold => ?_⟩
        · unfold PartialAck
          rw [hw]
          exact ⟨hfast3, hrec, congrArg (·.mss) c3, rfl, Or.inl (congrArg (·.round_end) c3),
            Nat.le_of_eq (congrArg (·.ssthresh.val) c3), ColdKeep.trans k3 k4,
            np x4 (pk4.imp_left (fun h => h.trans pa3)),
            Nat.le_trans hwi (Nat.le_trans hicg pcw.1),
            fun hp => Nat.le_trans hwi (Nat.le_trans hicg (pcw.2.1 hp)),
            Nat.le_trans hwi (Nat.le_trans hicg pcw.2.2)⟩
        · rwa [cc4, cc3] at active
        · rw [hw]
          change x3.congestion.mss.val ≤ x3.congestion.ssthresh.val
          rw [c3]
          exact threshold
  obtain ⟨stepPart, stepFull, k4, s4, sent4, epoch4, threshold4⟩ := step
  -- `finish_fast_recovery` after a full ACK, then the cold mask
  have hlf4 : x4.send_cold.loss_flight = x.send_cold.loss_flight := k4.1
  obtain ⟨x6, hx6, h⟩ := bind_ok_inv h
  have hd := refresh_cold_mask_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
  have partialRow : ack.val ≤ x.congestion.recover.val → CcKeep x4 x6 := by
    intro hle
    have hgt' : ¬ (ack > x1.incarnation.congestion.recover) := by
      show ¬ x1.incarnation.congestion.recover.val < ack.val
      rw [hrec2]; omega
    simp only [hgt', decide_eq_true_eq, Bool.and_eq_true, not_true_eq_false, false_and,
      and_false, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      bind_ok] at hx6
    rw [← ok_inj hx6]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun hle => ?_, fun hgt => ?_, fun hle => ?_, fun active => ?_, fun threshold => ?_⟩
  · exact PartialAck.cc_right (PartialAck.cc_right (stepPart hle) (partialRow hle)) hd
  · have hgt' : ack > x1.incarnation.congestion.recover := by
      show x1.incarnation.congestion.recover.val < ack.val
      rw [hrec2]; exact hgt
    simp only [hgt', decide_eq_true_eq, Bool.and_self, Bool.true_and, true_and, ↓reduceIte] at hx6
    obtain ⟨f1, f2, f3, -, -, f6, f7, -⟩ := finish_fast_recovery_window hx6
      (by rw [hlf4]; exact hsum hgt)
    obtain ⟨a1, a2, a3, a4, a6, a7⟩ := stepFull hgt
    refine FullAck.cc_right ?_ hd
    unfold FullAck
    rw [f6]
    refine ⟨a1, a2, a3, a4, congrArg (·.max) s4, a6, a7, f1, ?_, f3.trans hlf4⟩
    rw [f2, hlf4, s4]
  · exact RoundKeep.trans r3 (RoundKeep.of_eq ((congrArg (·.ep_seg_sent) hd.2.1).trans
      ((congrArg (·.ep_seg_sent) (partialRow hle).2.1).trans sent4)))

  · rw [refresh_cold_mask_cubic h] at active
    apply epoch4
    split at hx6
    · obtain ⟨_, frame, _⟩ := TcpLayerArrive.finish_fast_recovery_result iR iM eR eM x4 x6 ack hx6
      rwa [frame] at active
    · obtain ⟨_, _, hx6⟩ := bind_ok_inv hx6
      rwa [← ok_inj hx6] at active
  · rw [hd.1]
    split at hx6
    · obtain ⟨_, frame, _⟩ := TcpLayerArrive.finish_fast_recovery_result iR iM eR eM x4 x6 ack hx6
      rw [frame]
      exact threshold4 threshold
    · obtain ⟨_, _, hx6⟩ := bind_ok_inv hx6
      rw [← ok_inj hx6]
      exact threshold4 threshold

#print axioms advance_una_cold_fast

end FastInner

section FastCongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep get_at_arrival get_after_arrival index_split)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-! ## `cong_sync` after an advancing ACK in fast recovery -/

/-- `rowRepairHistory` after a receive that repairs the running loss episode
(RFC 5681 section 4.3, RFC 6582 section 3.2 step 3) and entries that send
nothing and receive nothing: every repair of the old log is followed by the
episode's loss detection, so only the new repair's clause is read; no send
follows it, and it asks ssthresh to be at most cwnd outside TIME-WAIT. -/
theorem rowRepairHistory_full {c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx}
    {m : RecvMore} (es : List (Entry Msg))
    (hlog : entries inc'.log = entries inc.log ++ Entry.received x m :: es)
    (hag : inc'.agreed = inc.agreed)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (hes : ∀ e ∈ es, (∀ s n, e ≠ .sent s n) ∧ (∀ x' m', e ≠ .received x' m'))
    (hss : c'.state ≠ .TimeWait → c'.congestion.ssthresh.val ≤ c'.congestion.cwnd.val) :
    rowRepairHistory c' inc' := by
  unfold rowRepairHistory
  dsimp only
  rw [hlog, hag]
  set tr := entries inc.log with htr
  intro i x0 m0 hi hget hrep hprem
  rcases Nat.lt_or_ge i tr.length with hiL | hge
  · rw [List.getElem?_append_left hiL] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep
    obtain ⟨k, t, y, hik, hk⟩ := lossDetected_after_repair inc.agreed tr i x0 m0 hget hrep hep
    have hkL : k < tr.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
    exact (hprem k hik (by rw [List.length_append]; omega) (.lossDetected t y)
      (by rw [List.getElem?_append_left hkL]; exact hk)).elim
  rcases index_split hge with rfl | ⟨j, rfl⟩
  · refine ⟨hss, ?_⟩
    intro i' s n hii hi' hget'
    exfalso
    obtain ⟨j, rfl⟩ : ∃ j, i' = tr.length + 1 + j := ⟨i' - tr.length - 1, by omega⟩
    rw [get_after_arrival] at hget'
    exact (hes _ (List.mem_of_getElem? hget')).1 s n rfl
  · rw [get_after_arrival] at hget
    exact ((hes _ (List.mem_of_getElem? hget)).2 x0 m0 rfl).elim

#print axioms rowRepairHistory_full

/-- The log observers after an advancing ACK `x`, its RTT sample and urgent
report, and its congestion record: no duplicate ACK counted, no fast
recovery latched (`inRecovery`), and the loss episode, the previous loss
window and the post-RTO recovery point as the receive leaves them. -/
theorem adv_head_observers (inc : Inc Msg) (x : Rx) (m : RecvMore) (t : Nat)
    (optRtt optUrg : Option Nat) (cv : CongestionVars)
    (hnew : acksNew inc.agreed inc.proto x = true) :
    let tr' := (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t cv]
    dupAcks inc.agreed tr' = 0 ∧ inRecovery inc.agreed tr' = false ∧
      lossEpisode inc.agreed tr' = lossEpisode inc.agreed (entries inc.log ++ [.received x m]) ∧
      rtoRecoveryPoint inc.agreed tr' =
        rtoRecoveryPoint inc.agreed (entries inc.log ++ [.received x m]) := by
  dsimp only
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have hq3 : ∀ e ∈ hs ++ [Entry.congestion t cv], Quiet3 e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inr ⟨t, cv, he⟩)
  have hneu : ∀ e ∈ hs ++ [Entry.congestion t cv], Neutral e :=
    fun e he => (hq3 e he).neutral
  have hproj : proj tr = inc.proto := rfl
  have htr' : (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      (tr ++ [Entry.received x m]) ++ (hs ++ [Entry.congestion t cv]) := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htr', dupAcks_append_neutral _ _ _ hneu, TcpLayerTopDataProcSnd.dupAcks_snoc_rx, hproj,
      hnew]
    rfl
  · rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_congestion,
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
  · rw [htr', lossEpisode_append_neutral _ _ _ hneu]
  · rw [htr', rtoRecoveryPoint_append_neutral _ _ _ hneu]

#print axioms adv_head_observers

/-- The final row's previous loss window after a full ACK in fast recovery
(`adv_prev_loss_finish` for the receive, its RTT sample and urgent report,
and its congestion record). -/
theorem adv_prev_loss_full
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hf : c.congestion.recovery = .Fast)
    (hsaved : c.send_cold.loss_flight.val ≤ 1073741821)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hfull : FullAck c c' c'.send.una)
    (hcov : c.congestion.recover.val < c'.send.una.val)
    (hle' : c'.send.una.val ≤ c.send.max.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826) :
    rowPreviousLoss c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t cv]))) := by
  obtain ⟨-, -, -, -, -, o6, o7, o8, -, -, -, -⟩ := hm.cong_sync hft hestL
  have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases o6.mp hf with h | h
    · exact o7 h
    · exact h
  obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
  obtain ⟨e1, e2, e3, -⟩ := o8 ep hep
  obtain ⟨-, -, -, -, -, -, -, f8, f9, -⟩ := hfull
  have hneu : ∀ e ∈ (headEs t optRtt optUrg ++ [Entry.congestion t cv] : List (Entry Msg)),
      Neutral e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1.neutral
    · rw [List.mem_singleton] at he
      exact (show Quiet3 e from Or.inr (Or.inr ⟨t, cv, he⟩)).neutral
  exact adv_prev_loss_finish (m := m) hep e1 e2 hsaved e3 hcov hnew hnxt hle' huna' hflight f8 f9
    hneu (by rw [procInc_entries]; simp) rfl

#print axioms adv_prev_loss_full

end FastCongSync

section FastCongSlice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## `cong_sync` on the advancing slice in fast recovery, from the run -/

theorem PartialAck.view_right {c d e : conn.Conn B E} {bytes : Nat} (h : PartialAck c d bytes)
    (hc : e.congestion = d.congestion) (k : e.send_cold = d.send_cold) : PartialAck c e bytes := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  unfold PartialAck
  rw [hc]
  exact ⟨a1, a2, a3, a4, a5, a6, ColdKeep.trans a7 (ColdKeep.of_eq k),
    fun h => a8 ((congrArg (·.ep_partial) k).symm.trans h), a9, a10, a11⟩

theorem FullAck.view_right {c d e : conn.Conn B E} {ack : U64} (h : FullAck c d ack)
    (hc : e.congestion = d.congestion) (k : e.send_cold = d.send_cold) : FullAck c e ack := by
  unfold FullAck at h ⊢
  rw [hc, k]
  exact h

end FastCongSlice

section FastReaction

open TcpProtoSpec
open TcpLayerTopDataGeneralGoSameAckCong (get_at_arrival get_after_arrival index_split)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## `AdvReactionOk` for the advancing ACK in fast recovery

State-generic: the row's `RowMatchesInc`, the ACK's position and the
congestion state it leaves (`PartialAck` / `FullAck` read as bounds) give
`AdvReactionOk` with that state's record and no window cut. The record meets
`CongestionStepOk`'s loss-episode branch (RFC 5681 section 3.2 step 6,
RFC 6582 section 3.2 step 3, RFC 6675); every repair of the old log is
followed by the running episode's loss detection, so the clauses read after
a repair hold vacuously. -/

/-- An ACK received in a loss recovery episode is no congestion-avoidance
growth (`caGrowth`). -/
theorem caGrowth_head_episode (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (rs : List (Entry Msg)) (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hep : (lossEpisode a tr).1.isSome = true) :
    caGrowth a (tr ++ Entry.received x m :: rs) = false := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hep
  unfold caGrowth
  rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react tr (.received x m) rs rfl hreact]
  dsimp only
  rw [TcpLayerTopDataProcTail.take_append_head_react, he]
  simp

#print axioms caGrowth_head_episode

/-- A receive of the old log that repaired an earlier episode is followed, in
the old log, by the loss detection of the running episode. -/
theorem fast_repair_then_loss (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (hs : List (Entry Msg)) (hep : (lossEpisode a tr).1.isSome = true) {i : Nat} {x0 : Rx}
    {m0 : RecvMore} (hi : i < tr.length)
    (hget : (tr ++ Entry.received x m :: hs)[i]? = some (.received x0 m0))
    (hrep : repairs a ((tr ++ Entry.received x m :: hs).take i) x0 = true) :
    ∃ k t y, i < k ∧ k < tr.length ∧
      (tr ++ Entry.received x m :: hs)[k]? = some (.lossDetected t y) := by
  rw [List.getElem?_append_left hi] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hi)] at hrep
  obtain ⟨k, t, y, hik, hk⟩ := lossDetected_after_repair a tr i x0 m0 hget hrep hep
  have hkL : k < tr.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hk
    cases hk
  exact ⟨k, t, y, hik, hkL, by rw [List.getElem?_append_left hkL]; exact hk⟩

#print axioms fast_repair_then_loss

end FastReaction
end TcpLayerTopDataGeneralGoAdvCongCc
