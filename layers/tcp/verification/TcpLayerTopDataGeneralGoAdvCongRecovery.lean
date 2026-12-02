import TcpLayerTopDataGeneralGoAdvCongCc
import TcpLayerTopCubicSync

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
        obtain ⟨i, hi, hiv⟩ := TcpLayerTopDataUser.min64_spec j x3.incarnation.congestion.ssthresh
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
          have maximum := TcpLayerCongestion.max64_val hj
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
          rw [TcpLayerCongestion.min64_val hi]; exact Nat.min_le_right _ _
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

/-- `advance_una_inner` in fast recovery, ECN-Echo taken or not, for either
controller: with a sound `COLD_RX` bit fast recovery takes the cold path,
whose `advance_una_cold_fast` it reads; the timer steps after it keep the
congestion and cold send state. `hsum` (the loss window past `ack` fits) is
needed only on a full ACK. -/
theorem advance_una_inner_fast {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)} {ece : Bool}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece = ok d)
    (hf : x.congestion.recovery = .Fast)
    (hrx : ece = true ∨ (coldRx x = true → (x.cold_mask.val &&& conn.COLD_RX.val) ≠ 0))
    (hsum : x.congestion.recover.val < ack.val → ack.val + max x.send_cold.loss_flight.val 1 < 2 ^ 64) :
    (ack.val ≤ x.congestion.recover.val →
        PartialAck x d (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt x) - textStart x)) ∧
      (x.congestion.recover.val < ack.val → FullAck x d ack) ∧
      (ack.val ≤ x.congestion.recover.val → RoundKeep x d) ∧
      (d.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true) ∧
      (x.congestion.mss.val ≤ x.congestion.ssthresh.val →
        d.congestion.mss.val ≤ d.congestion.ssthresh.val) := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, hfa, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨ts, hts, h⟩ := bind_ok_inv h
  obtain ⟨te, hte, h⟩ := bind_ok_inv h
  obtain ⟨acked, hacked, h⟩ := bind_ok_inv h
  -- the octets `advance_una_cold` is told the ACK covers
  have hfav : fa.val = TcpLayerTopDataGeneralGoAckBuf.finAt x := by
    unfold TcpLayerTopDataGeneralGoAckBuf.finAt
    cases hk : x.incarnation.send.fin <;> rw [hk] at hfa <;>
      exact congrArg UScalar.val (Prod.mk.inj (ok_inj hfa)).2.symm
  have hi1v : i1.val = x.send.iss.val + 1 := by
    rw [TcpLayerCongestion.add_ok_val hi1]; rfl
  have htsv : ts.val = max x.send.una.val (x.send.iss.val + 1) := by
    rw [TcpLayerCongestion.max64_val hts, hi1v]
  have hackedv : acked.val = min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt x) - textStart x := by
    unfold textStart
    rw [TcpLayerCongestion.sub0_val hacked, TcpLayerCongestion.min64_val hte, htsv, hfav]
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy1 : CcKeep x y ∧ y.settings = x.settings ∧ y.send.max = x.send.max ∧
      y.cold_mask.val &&& 18 = x.cold_mask.val &&& 18 ∧ y.cc = x.cc := by
    split at hy
    · have e := left_handshake_edge_cc hy
      have controller := left_handshake_edge_cubic hy
      exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2, controller⟩
    · rw [← ok_inj hy]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : (ack.val ≤ x.congestion.recover.val → PartialAck x x1 acked.val) ∧
      (x.congestion.recover.val < ack.val → FullAck x x1 ack) ∧
      (ack.val ≤ x.congestion.recover.val → RoundKeep x x1) ∧
      (x1.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true) ∧
      (x.congestion.mss.val ≤ x.congestion.ssthresh.val →
        x1.congestion.mss.val ≤ x1.congestion.ssthresh.val) := by
    split at hx1
    · have hfy : y.congestion.recovery = .Fast := by rw [hy1.1.1]; exact hf
      have hsy : y.congestion.recover.val < ack.val →
          ack.val + max y.send_cold.loss_flight.val 1 < 2 ^ 64 := by
        intro hg
        rw [hy1.1.2.1]
        exact hsum (by rw [hy1.1.1] at hg; exact hg)
      obtain ⟨hp, hq, hr, epoch, threshold⟩ := advance_una_cold_fast hx1 hfy hsy
      have hry : y.congestion.recover = x.congestion.recover := by rw [hy1.1.1]
      refine ⟨fun hle => PartialAck.cc_left hy1.1 hy1.2.2.1 (hp (by rw [hry]; exact hle)),
        fun hgt => FullAck.cc_left hy1.1 hy1.2.2.1 (hq (by rw [hry]; exact hgt)),
        fun hle => RoundKeep.trans (RoundKeep.of_eq (congrArg (·.ep_seg_sent) hy1.1.2.1))
          (hr (by rw [hry]; exact hle)), fun active => by simpa only [hy1.2.2.2.2] using epoch active,
        fun old => threshold (by rw [hy1.1.1]; exact old)⟩
    · rename_i hcond
      have hce : ece = false := by
        cases ece
        · rfl
        · simp at hcond
      subst hce
      have hrx' : coldRx x = true → (x.cold_mask.val &&& conn.COLD_RX.val) ≠ 0 := by
        rcases hrx with h | h
        · cases h
        · exact h
      have m18 : conn.COLD_RX.val ||| conn.COLD_LIMITED.val = 18 := by
        unfold conn.COLD_RX conn.COLD_LIMITED
        decide
      have hz : y.cold_mask.val &&& 18 = 0 := by
        simpa [m18] using hcond
      rw [hy1.2.2.2.1] at hz
      exact absurd hf (quiet_of_mask_clear hrx' hz).2.1
  obtain ⟨hp1, hq1, hr1, epoch1, threshold1⟩ := h1
  have retime {before after : conn.Conn B E} {at_ : U64}
      (run : conn.Conn.set_retransmit iR iM eR eM before at_ = ok after)
      (prior : LossFrame x1 before) : LossFrame x1 after :=
    LossFrame.trans prior (LossFrame.of_cc (set_retransmit_cc run) (set_retransmit_cubic run))
  have hfin : LossFrame x1 d := by
    split at h
    · split at h
      · obtain ⟨after, timer, done⟩ := bind_ok_inv h
        rw [← ok_inj done]
        exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨after, timer, done⟩ := bind_ok_inv h
            rw [← ok_inj done]
            exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
          · rw [← ok_inj h]
            exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        · obtain ⟨after, timer, done⟩ := bind_ok_inv h
          rw [← ok_inj done]
          exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨after, timer, done⟩ := bind_ok_inv h
      have timed : LossFrame x1 after := by
        split at timer
        · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        · split at timer
          · split at timer
            · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
            · split at timer
              · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
              · rw [← ok_inj timer]
                exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
          · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      obtain ⟨_, _, done⟩ := bind_ok_inv done
      split at done <;> (rw [← ok_inj done]; exact timed)
  exact ⟨fun hle => by rw [← hackedv]; exact PartialAck.lf_right (hp1 hle) hfin,
    fun hgt => FullAck.lf_right (hq1 hgt) hfin,
    fun hle => RoundKeep.trans (hr1 hle) (RoundKeep.of_eq hfin.2.2.2.1),
    fun active => epoch1 (by simpa only [hfin.2.2.2.2] using active),
    fun old => by rw [hfin.1]; exact threshold1 old⟩

#print axioms advance_una_inner_fast

set_option maxHeartbeats 400000 in
/-- The advancing ACK in fast recovery, ECN-Echo taken or not (`ece`), for
either controller: after the SACK blocks and `handle_ece` (RFC 3168 section
6.1.2, which keeps SMSS, `recover` and fast recovery, raises neither cwnd nor
ssthresh, and keeps `round_end` or moves it to SND.MAX), `advance_una_inner`
leaves the row of a partial or a full ACK (`advance_una_inner_fast`). The SACK
entry check after it either keeps that row or enters recovery from the
scoreboard; window and timer processing keep the congestion and cold send
state. -/
theorem adv_ack_fast_cases (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val) {step : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hf : c.congestion.recovery = .Fast) (hcms : ColdMaskSound c)
    (hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64) :
    ∃ (ece : Bool) (beforeEntry afterEntry : conn.Conn B E),
      (ack.val ≤ c.congestion.recover.val →
        PartialAck c beforeEntry (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)) ∧
      (c.congestion.recover.val < ack.val → FullAck c beforeEntry ack) ∧
      (ack.val ≤ c.congestion.recover.val → RoundKeep c beforeEntry) ∧
      beforeEntry.send.una = ack ∧ beforeEntry.send.max = c.send.max ∧
      afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      (afterEntry = beforeEntry ∨
        (arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry ece true = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            beforeEntry beforeEntry.sacked afterEntry.congestion)) ∧
      (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) ∧
      beforeEntry.send.fin = c.send.fin ∧
      ((c.agreed.ecn = .On → c.send.una.val < c.ecn.reduced_until.val) →
        c.congestion.mss.val ≤ c.congestion.ssthresh.val →
        beforeEntry.congestion.mss.val ≤ beforeEntry.congestion.ssthresh.val) := by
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
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩
    rw [same] at hiu
    exact Nat.lt_irrefl _ hiu
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low hlift lowRun inside notSynReceived
  rw [wrapper notInitial] at hgo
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
      self1.state = c.state ∧ self1.agreed.ecn = c.agreed.ecn ∧ self1.cc = c.cc ∧
      (coldRx self1 = true → (self1.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) ∧
      self1.send_cold.ep_partial = c.send_cold.ep_partial ∧ RoundKeep c self1 ∧
      self1.send.iss = c.send.iss ∧ self1.send.fin = c.send.fin ∧ self1.ecn = c.ecn := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      have rk := ingest_sack_blocks_round ingested
      obtain ⟨learned', sk, segments, mask, hrun, _, _, _, sound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, sound.2, rfl, rk,
        rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hcms.2, rfl,
        Or.inl rfl, rfl, rfl, rfl⟩
  obtain ⟨s1Cong, s1Cold, s1Una, s1Max, -, s1State, s1Ecn, s1Cc, s1Rx, s1Part, s1Round, s1Iss,
    s1Fin, s1EcnState⟩ := hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hb2 : e = c.agreed.ecn := by
    rw [show self1.incarnation.agreed.ecn = c.agreed.ecn from s1Ecn] at he
    revert he
    cases c.agreed.ecn <;> intro he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
  subst hb2
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  -- the row before `advance_una_inner`: `self1`, or `handle_ece`'s
  have pre : self2.congestion.recovery = .Fast ∧
      self2.congestion.recover = c.congestion.recover ∧
      self2.congestion.mss = c.congestion.mss ∧
      (self2.congestion.round_end = c.congestion.round_end ∨
        self2.congestion.round_end = c.send.max) ∧
      self2.congestion.ssthresh.val ≤ c.congestion.ssthresh.val ∧
      self2.send_cold = self1.send_cold ∧ self2.send = self1.send ∧
      self2.state = c.state ∧
      ((b2 && b3) = true ∨
        (coldRx self2 = true → (self2.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)) ∧
      self2.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      self2.congestion.repair = c.congestion.repair ∧
      (self2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) ∧
      ((c.agreed.ecn = .On → c.send.una.val < c.ecn.reduced_until.val) →
        self2.congestion.ssthresh = c.congestion.ssthresh) := by
    cases hbb : (b2 && b3)
    · rw [hbb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := (ok_inj h2).symm
      refine ⟨by rw [s1Cong]; exact hf, by rw [s1Cong], by rw [s1Cong], Or.inl (by rw [s1Cong]),
        by rw [s1Cong], rfl, rfl, s1State,
        Or.inr (fun hcr => s1Rx (by simpa only [coldRx, s1Ecn] using hcr)),
        by rw [s1Cong], by rw [s1Cong], fun active => by rwa [s1Cc] at active,
        fun _ => congrArg congestion.Congestion.ssthresh s1Cong⟩
    · rw [hbb] at h2
      simp only [↓reduceIte] at h2
      obtain ⟨frame2, round2, cold2, send2, -, state2, -, -, -⟩ :=
        handle_ece_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h2
          (by exact (show CongestionWf self1.congestion self1.cc.cubic by
            rw [s1Cong, s1Cc]; exact hwfc))
      obtain ⟨fm, fr, fy, -, fc, fs, frp⟩ := frame2
      refine ⟨fy.trans (by rw [s1Cong]; exact hf), fr.trans (by rw [s1Cong]),
        fm.trans (by rw [s1Cong]), ?_, fs.trans (by rw [s1Cong]), cold2, send2,
        state2.trans s1State, Or.inl rfl, fc.trans (by rw [s1Cong]), frp.trans (by rw [s1Cong]), ?_, ?_⟩
      · rcases round2 with hr | hr
        · exact Or.inl (hr.trans (by rw [s1Cong]))
        · exact Or.inr (hr.trans s1Max)
      · intro active
        rcases TcpLayerTopDataGeneralGoReactCong.handle_ece_epoch h2 with stopped | ⟨kept, _⟩
        · rw [stopped] at active
          cases active
        · rwa [kept, s1Cc] at active
      · intro guard
        have on : c.agreed.ecn = .On := by
          cases enabled : c.agreed.ecn
          · rw [show self1.incarnation.agreed.ecn = c.agreed.ecn from s1Ecn, enabled] at he
            have disabled : b2 = false := (Prod.mk.inj (ok_inj he)).2.symm
            simp [disabled] at hbb
          · rfl
        have firstGuard : self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val := by
          change self1.send.una.val < self1.ecn.reduced_until.val
          rw [s1Una, s1EcnState]
          exact guard on
        have same := (TcpLayerSackEcn.handle_ece_rfc iR iM eR eM _ _ h2).1 (Or.inl firstGuard)
        have thresholdEq := congrArg (fun row : conn.Conn B E => row.congestion.ssthresh) same
        have oldThreshold := congrArg congestion.Congestion.ssthresh s1Cong
        exact thresholdEq.trans oldThreshold
  obtain ⟨p2rec, p2recover, p2mss, p2round, p2ss, p2cold, p2send, _, p2rx, p2cwnd, p2repair, epoch2,
    threshold2⟩ := pre
  have hfinAt2 : TcpLayerTopDataGeneralGoAckBuf.finAt self2 =
      TcpLayerTopDataGeneralGoAckBuf.finAt c := by
    unfold TcpLayerTopDataGeneralGoAckBuf.finAt
    rw [show self2.send.fin = c.send.fin from (congrArg conn.Sending.fin p2send).trans s1Fin]
  have htext2 : textStart self2 = textStart c := by
    unfold textStart
    rw [show self2.send.una = c.send.una from (congrArg conn.Sending.una p2send).trans s1Una,
      show self2.send.iss = c.send.iss from (congrArg conn.Sending.iss p2send).trans s1Iss]
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hadv3 : ((self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max)) =
      true := by
    rw [show self2.incarnation.send.una = c.send.una from
        (congrArg conn.Sending.una p2send).trans s1Una,
      show self2.incarnation.send.max = c.send.max from
        (congrArg conn.Sending.max p2send).trans s1Max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte] at h3
  have k2 : ColdKeep c self2 := ColdKeep.trans s1Cold (ColdKeep.of_eq p2cold)
  have hmax2 : self2.send.max = c.send.max := (congrArg conn.Sending.max p2send).trans s1Max
  obtain ⟨hp3, hq3, hr3, epoch3, threshold3⟩ := advance_una_inner_fast (iR := iR) (iM := iM) (eR := eR) (eM := eM) h3
    p2rec p2rx (fun _ => by rw [k2.1]; exact hsum)
  have round3 : ack.val ≤ c.congestion.recover.val → RoundKeep c self3 := fun hle' =>
    RoundKeep.trans (RoundKeep.trans s1Round (RoundKeep.of_eq (congrArg (·.ep_seg_sent) p2cold)))
      (hr3 (by rw [p2recover]; exact hle'))
  have part3 : ack.val ≤ c.congestion.recover.val →
      PartialAck c self3 (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c) := by
    intro hle'
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hp3 (by rw [p2recover]; exact hle')
    rw [hfinAt2, htext2] at a10
    rw [p2mss] at a9 a10 a11
    unfold PartialAck
    refine ⟨a1, a2.trans p2recover, a3.trans p2mss, a4, ?_, Nat.le_trans a6 p2ss,
      ColdKeep.trans k2 a7,
      fun h => s1Part.symm.trans ((congrArg (·.ep_partial) p2cold).symm.trans (a8 h)),
      by omega, fun hp => ?_, by omega⟩
    · rcases a5 with h | h
      · rw [h]; exact p2round
      · rw [h]; exact Or.inr hmax2
    · have hb := a10 (p2repair.trans hp)
      split_ifs at hb ⊢ <;> omega
  have full3 : c.congestion.recover.val < ack.val → FullAck c self3 ack := by
    intro hgt
    have hq := hq3 (by rw [p2recover]; exact hgt)
    unfold FullAck at hq ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hq
    rw [hmax2, k2.1] at a9
    exact ⟨a1, a2.trans p2recover, a3.trans p2mss, a4, a5.trans hmax2, a6, Nat.le_trans a7 p2ss,
      a8, a9, a10.trans k2.1⟩
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have entryMss : self3.congestion.mss.val ≤ 65535 := by
    by_cases hp : ack.val ≤ c.congestion.recover.val
    · rw [(part3 hp).2.2.1]; exact hwfc.1
    · have hq := full3 (by omega)
      unfold FullAck at hq
      rw [hq.2.2.1]; exact hwfc.1
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  rw [((Bool.and_eq_true _ _).mp hadv3).1] at entryRun
  have entry : entered.state = self3.state ∧ entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
      (entered = self3 ∨
      (arrive.Conn.enter_sack_recovery iR iM eR eM self3 (b2 && b3) true = ok entered ∧
        TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
          self3 self3.sacked entered.congestion)) ∧
      (entered.cc.cubic.epoch_active = true → self3.cc.cubic.epoch_active = true) := by
    have keep (same : entered = self3) : entered.state = self3.state ∧
        entered.send = self3.send ∧ entered.sacked = self3.sacked ∧ (entered = self3 ∨
          (arrive.Conn.enter_sack_recovery iR iM eR eM self3 (b2 && b3) true = ok entered ∧
            TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
              self3 self3.sacked entered.congestion)) ∧
        (entered.cc.cubic.epoch_active = true → self3.cc.cubic.epoch_active = true) :=
      ⟨congrArg conn.Conn.state same, congrArg conn.Conn.send same, congrArg conn.Conn.sacked same,
        Or.inl same, fun active => by rwa [same] at active⟩
    split at entryRun
    · split at entryRun
      · split at entryRun
        · obtain ⟨sacked, send, _, state, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong_with_epoch entryMss entryRun
          refine ⟨state, send, sacked, outcome.imp id (fun taken => ⟨entryRun, taken.1⟩), ?_⟩
          intro active
          rcases outcome with same | ⟨_, stopped | ⟨_, cc⟩⟩
          · rwa [same] at active
          · rw [stopped] at active
            cases active
          · rwa [cc] at active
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
  exact ⟨b2 && b3, self3, entered, part3, full3, round3, advanceFrame.2.2,
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.2.2.2.2.2.trans
      hmax2,
    entry.2.1, hrest.2.1.trans entry.2.2.1, hrest.1, entry.2.2.2.1,
    fun active => epoch2 (epoch3 (entry.2.2.2.2 (by simpa only [hrest.2.2] using active))),
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.1.trans ((congrArg conn.Sending.fin p2send).trans s1Fin),
    fun guard old => threshold3 (by rw [p2mss, threshold2 guard]; exact old)⟩

#print axioms adv_ack_fast_cases

/-- The advancing ACK in fast recovery, given that the ACK check enters fast
recovery from the SACK scoreboard only on a partial ACK (`quiet`; the SACK
entry after a full ACK is not read here): the row a partial or full ACK
leaves. A partial ACK never takes the SACK entry, since the row is still in
fast recovery. -/
theorem adv_fast_congestion (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hf : c.congestion.recovery = .Fast) (hcms : ColdMaskSound c)
    (hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (quiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val) :
    (ack.val ≤ c.congestion.recover.val →
        PartialAck c c2 (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)) ∧
      (c.congestion.recover.val < ack.val → FullAck c c2 ack) ∧
      (ack.val ≤ c.congestion.recover.val → RoundKeep c c2) := by
  obtain ⟨ece, before, after, part, full, round, -, -, -, -, tail, branch, _⟩ :=
    adv_ack_fast_cases lwE hsacked hlim hwfc notSynReceived notTimeWait
      hiu hgo hlift hadv hle hf hcms hsum
  rcases branch with same | ⟨-, entered⟩
  · subst after
    exact ⟨fun h => PartialAck.cc_right (part h) tail, fun h => FullAck.cc_right (full h) tail,
      fun h => RoundKeep.trans (round h) (RoundKeep.of_eq (congrArg (·.ep_seg_sent) tail.2.1))⟩
  · have hfast2 : c2.congestion.recovery = .Fast :=
      (congrArg congestion.Congestion.recovery tail.1).trans entered.2.2.2.2.1
    refine ⟨fun h => ?_, fun h => absurd (quiet hfast2) (by omega), fun h => ?_⟩
    rotate_left
    · have hb := (part h).1
      rw [entered.1] at hb
      cases hb
    have hb := (part h).1
    rw [entered.1] at hb
    cases hb

#print axioms adv_fast_congestion

/-- The native advancing ACK either preserves an active epoch with its window
or returns the CUBIC new-ACK call that produced that epoch. -/
theorem adv_active_epoch (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (issued : c.send.iss.val < c.send.una.val)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (advances : c.send.una.val < ack.val) (within : ack.val ≤ c.send.max.val)
    (cold : ColdMaskSound c)
    (old : c.cc.cubic.epoch_active = true →
      c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast)
    (sum : c.congestion.recovery = .Fast → ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (active : c2.cc.cubic.epoch_active = true) :
    c.congestion.recovery ≠ .Fast ∧ c2.congestion.recovery ≠ .Fast ∧
      ((c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd) ∨
        ∃ acked, c.settings.algorithm = .Cubic ∧ acked.val ≤ ack.val - c.send.una.val ∧
          CubicCall c.congestion c.cc.cubic acked c2.congestion c2.cc.cubic) := by
  have nonFast : c.congestion.recovery ≠ .Fast := by
    intro fast
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, epoch, -⟩ :=
      adv_ack_fast_cases lwE hsacked hlim hwfc notSynReceived notTimeWait
        issued go lifted advances within fast cold (sum fast)
    exact (old (epoch active)).2 fast
  refine ⟨nonFast, ?_⟩
  have oldAlgorithm : c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic :=
    fun epoch => (old epoch).1
  by_cases echo : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, epoch, -⟩ :=
      adv_ack_congestion_cases_ece lwE hsacked hlim hwfc notSynReceived notTimeWait recvLimit shift
        go lifted advances within nonFast echo.1 echo.2
    obtain ⟨kept, window, quiet⟩ := epoch oldAlgorithm active
    exact ⟨quiet, Or.inl ⟨kept, window⟩⟩
  · have noEcho : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false := by
      cases enabled : c.agreed.ecn
      · exact Or.inl rfl
      · cases ece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece
        · exact Or.inr rfl
        · exact (echo ⟨enabled, ece⟩).elim
    obtain ⟨bytes, cg, before, after, step, beforeCong, _, _, _, _, _, _, tail, _, tailCc,
      call, reno, noEntry, -⟩ :=
      adv_ack_congestion_cases_cc lwE hsacked hlim hwfc.1 notSynReceived notTimeWait recvLimit shift
        go lifted advances within nonFast noEcho cold
    have same := noEntry oldAlgorithm active
    subst after
    have finalCongestion := tail.1.trans beforeCong
    have quiet : c2.congestion.recovery ≠ .Fast := by
      have normal : cg.recovery = .None := by
        rcases step with regular | ⟨_, cubic⟩
        · have recovery := congrArg congestion.Congestion.recovery (open_ack_step regular).1
          exact recovery
        · have recovery := congrArg congestion.Congestion.recovery cubic.1
          exact recovery
      rw [finalCongestion, normal]
      exact nofun
    refine ⟨quiet, Or.inr ?_⟩
    have algorithm : c.settings.algorithm = .Cubic := by
      cases alg : c.settings.algorithm
      · rw [tailCc, reno alg] at active
        have cubic := oldAlgorithm active
        rw [alg] at cubic
        cases cubic
      · rfl
    obtain ⟨count, run⟩ := call algorithm
    exact ⟨bytes, algorithm, count, by rw [tailCc, finalCongestion]; exact run⟩

end FastInner

/-! ## `cong_sync` after an advancing ACK in fast recovery -/

section FastCongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep get_at_arrival get_after_arrival index_split
  filter_length_range_add)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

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

/-- `cong_sync` of the processed row after a partial ACK in fast recovery
(RFC 6582 section 3.2 step 3: "If this ACK does *not* acknowledge all of the
data up to and including recover, then this is a partial ACK"; RFC 6675
section 5): the log keeps the loss episode (the ACK does not reach its
`recover` point), the row stays in fast recovery with `recover`, the loss
flight and the round budget kept. `hround`: the round's send count kept or
the round ended (`ep_round_check` in the SACK blocks or `ep_round_ack`); the
ACK of new data ends every round of the log (`roundEnds`), so either way the
round conjuncts hold. `hprevL`: the final row's previous loss window. -/
theorem adv_cong_sync_partial
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hf : c.congestion.recovery = .Fast)
    {bytes : Nat} (hpart : PartialAck c c' bytes)
    (hround : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      c'.send_cold.ep_seg_sent = 0#u64)
    (huna : c.send.una.val < c'.send.una.val)
    (hunarec : c'.send.una.val ≤ c.congestion.recover.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hmax : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hprevL : rowPreviousLoss c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))))
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hflight : c.send.max.val - c.send.una.val < 2147483648) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  dsimp only [Fld.holds]
  intro _ _
  obtain ⟨hdupE, hrecE, hlossE0, hrtoE0⟩ := adv_head_observers inc x m t optRtt optUrg
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ hnew
  obtain ⟨q1, q2, q3, q4, q5, -, q7, -⟩ := hpart
  obtain ⟨hlf, hbud, hlastSeq, -, -, -⟩ := q7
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
  -- the old row's field
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, o2, o3, -, -, o6, o7, o8, o9, -, -, o12⟩ :=
    hm.cong_sync hft hestL
  have hepS : (lossEpisode inc.agreed tr).1.isSome = true := by
    rcases o6.mp hf with h | h
    · exact o7 h
    · exact h
  obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := o8 ep hep
  -- the ACK does not reach `recover`: the episode runs on
  have hcov : le32 ep.recover (sndState inc.agreed (proj tr ++ [.received x])).una = false := by
    rw [e1, show proj tr = inc.proto from rfl, huna']
    exact le32_ofNat_of_lt _ _ (by omega) (by omega)
  have hloss1 : lossEpisode inc.agreed (tr ++ [.received x m]) = lossEpisode inc.agreed tr := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_received]
    dsimp only
    rw [hep]
    dsimp only
    simp only [hcov, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hlossE : lossEpisode inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) = lossEpisode inc.agreed tr := hlossE0.trans hloss1
  have hrxs : (rxs (inc.proto ++ [.received x])).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  have hmss' : c'.congestion.mss = c.congestion.mss := q3
  have hget_old : ∀ {i : Nat} {e : Entry Msg},
      ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[i]? = some e →
      (∀ s n, e ≠ .sent s n) ∨ (i < tr.length ∧ tr[i]? = some e) := by
    intro i e hget
    by_cases hi : i < tr.length
    · right
      rw [List.append_assoc, List.getElem?_append_left hi] at hget
      exact ⟨hi, hget⟩
    · left
      rw [show (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
        tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv]) by simp] at hget
      rcases index_split (Nat.le_of_not_lt hi) with rfl | ⟨j, rfl⟩
      · rw [get_at_arrival] at hget
        obtain rfl := Option.some.inj hget.symm
        intro s n h; cases h
      · rw [get_after_arrival] at hget
        rcases hq3 _ (List.mem_of_getElem? hget) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
          (intro s n h'; rw [h] at h'; cases h')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨cv, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _, rfl, rfl, rfl⟩
  · rw [hagreed, hmss']; exact o2
  · rw [hagreed, hmss', hends]; exact o3
  · rw [hdupE, q4]; exact Iff.rfl
  · intro _; rw [hdupE, q4]; rfl
  · rw [hrecE, hlossE, hep]; simp [q1]
  · rw [hrecE]; intro h; cases h
  · rw [hlossE, hep]
    intro ep' hep'
    obtain rfl := Option.some.inj hep'
    rw [q2, hlf, hmax, hbud, hlastSeq]
    have hrest : ∀ e ∈ hs ++ [Entry.congestion t cv], ∀ s n, e ≠ Entry.sent s n := by
      intro e he s n h
      rcases hq3 e he with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
    have hsent' : c'.send_cold.ep_seg_sent.val = c.send_cold.ep_seg_sent.val ∨
        c'.send_cold.ep_seg_sent.val = 0 := by
      rcases hround with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h]; rfl)
    rw [show (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv]) by simp]
    exact ⟨e1, e2, by omega, e4, e5,
      round_part_at_arrival hrest hact hack (Or.inr hnew) e6 rfl hsent'⟩
  · -- the post-RTO recovery point
    have hrpE : rtoRecoveryPoint inc.agreed ((tr ++ Entry.received x m :: hs) ++
        [Entry.congestion t cv]) = (match rtoRecoveryPoint inc.agreed tr with
        | none => none
        | some rp => if (acksNew inc.agreed (proj tr) x &&
            le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una) = true
            then none else rtoRecoveryPoint inc.agreed tr) := by
      rw [hrtoE0]
      unfold rtoRecoveryPoint
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    rw [hrpE, q2, hmax]
    refine ⟨fun hne => ?_, fun rp' hrp' => ?_⟩
    · omega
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
  · obtain ⟨-, avoid, -⟩ := o12
    refine ⟨hprevL, ?_, ?_⟩
    · -- the congestion-avoidance history: an ACK in a loss episode grows nothing counted
      unfold rowAvoidanceHistory at avoid ⊢
      rw [hagr, hent]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      rcases hget_old hget with hns | ⟨hi', hget'⟩
      · exact absurd rfl (hns s n)
      have htake : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take i =
          tr.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi')]
      rw [htake] at hss
      exact adv_avoid_quiet c inc c'.congestion x m t optRtt optUrg pc hpc hpcw
        (Or.inr (Or.inr hepS)) q5 avoid hi' hget' hss (by omega) (by rw [← hmax]; exact hy2) hocc (stay_of_prefix (by simp [htr]) hstay)
    · -- the repair history: the ACK repairs nothing, and the episode runs
      refine rowRepairHistory_in_episode (Entry.received x m :: (hs ++ [Entry.congestion t cv]))
        (by rw [hent, htr]; simp) hagr hepS ?_
      intro j x' m' hj
      match j with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [Nat.add_zero, List.take_left' rfl]
        have hep' : (lossEpisode inc.agreed (entries inc.log)).1 = some ep := hep
        have hcov' : le32 ep.recover
            (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = false := hcov
        unfold repairs
        rw [hep']
        dsimp only
        rw [hcov', Bool.false_and]
      | j + 1 =>
        rw [List.getElem?_cons_succ] at hj
        rcases hq3 _ (List.mem_of_getElem? hj) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

#print axioms adv_cong_sync_partial

/-- `cong_sync` of the processed row after a full ACK in fast recovery (RFC 6582
section 3.2 step 3: "If this ACK acknowledges all of the data up to and
including recover, then the ACK acknowledges all the intermediate segments
sent between the original transmission of the lost segment and the receipt
of the third duplicate ACK. Set cwnd to ... ssthresh ... Exit the fast
recovery procedure"; RFC 6675 section 5): the log ends the loss episode
(the ACK covers its `recover` point), the row leaves fast recovery with cwnd
at ssthresh and `round_end` at SND.MAX. The ACK is a repair, so only its own
clause of `rowRepairHistory` is read. `hprevL`: the final row's previous loss
window (`adv_prev_loss_finish`). -/
theorem adv_cong_sync_full
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hf : c.congestion.recovery = .Fast)
    (hfull : FullAck c c' c'.send.una)
    (hcov : c.congestion.recover.val < c'.send.una.val)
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
    (hflight : c.send.max.val - c.send.una.val < 2147483648) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  dsimp only [Fld.holds]
  intro _ _
  obtain ⟨hdupE, hrecE, hlossE0, hrtoE0⟩ := adv_head_observers inc x m t optRtt optUrg
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ hnew
  obtain ⟨f1, f2, f3, f4, f5, f6, -, -, -, -⟩ := hfull
  -- the old row's field
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, o2, o3, -, -, o6, o7, o8, o9, -, -, o12⟩ :=
    hm.cong_sync hft hestL
  have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases o6.mp hf with h | h
    · exact o7 h
    · exact h
  obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
  obtain ⟨e1, -, e3, e4, -⟩ := o8 ep hep
  -- the ACK covers `recover`: it repairs the episode
  have hrep : repairs inc.agreed (entries inc.log) x = true := by
    unfold repairs
    rw [hep]
    dsimp only
    rw [show proj (entries inc.log) = inc.proto from rfl, hnew, e1, huna',
      le32_ofNat_of_le (c.congestion.recover.val + 1) c'.send.una.val (by omega) (by omega)]
    rfl
  have hlossE : (lossEpisode inc.agreed ((entries inc.log ++ Entry.received x m ::
      headEs t optRtt optUrg) ++ [Entry.congestion t ⟨c'.congestion.cwnd.val,
        c'.congestion.ssthresh.val, c'.congestion.mss.val⟩])).1 = none := by
    rw [hlossE0]
    exact lossEpisode_after_repair inc.agreed _ x m hrep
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
  have hprojE : proj (hs ++ [Entry.congestion t cv]) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hproto : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).proto =
      inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojE, List.append_nil]
  rw [hent, hproto, hagr]
  have hrxs : (rxs (inc.proto ++ [.received x])).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  have hmss' : c'.congestion.mss = c.congestion.mss := f3
  have hget_old : ∀ {i : Nat} {e : Entry Msg},
      ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[i]? = some e →
      (∀ s n, e ≠ .sent s n) ∨ (i < tr.length ∧ tr[i]? = some e) := by
    intro i e hget
    by_cases hi : i < tr.length
    · right
      rw [List.append_assoc, List.getElem?_append_left hi] at hget
      exact ⟨hi, hget⟩
    · left
      rw [show (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
        tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv]) by simp] at hget
      rcases index_split (Nat.le_of_not_lt hi) with rfl | ⟨j, rfl⟩
      · rw [get_at_arrival] at hget
        obtain rfl := Option.some.inj hget.symm
        intro s n h; cases h
      · rw [get_after_arrival] at hget
        rcases hq3 _ (List.mem_of_getElem? hget) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
          (intro s n h'; rw [h] at h'; cases h')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨cv, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _, rfl, rfl, rfl⟩
  · rw [hagreed, hmss']; exact o2
  · rw [hagreed, hmss', hends]; exact o3
  · rw [hdupE, f4]; exact Iff.rfl
  · intro _; rw [hdupE, f4]; rfl
  · rw [hrecE, hlossE, f1]; simp
  · rw [hrecE]; intro h; cases h
  · rw [hlossE]; intro ep h; cases h
  · -- the post-RTO recovery point
    have hrpE : rtoRecoveryPoint inc.agreed ((tr ++ Entry.received x m :: hs) ++
        [Entry.congestion t cv]) = (match rtoRecoveryPoint inc.agreed tr with
        | none => none
        | some rp => if (acksNew inc.agreed (proj tr) x &&
            le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una) = true
            then none else rtoRecoveryPoint inc.agreed tr) := by
      rw [hrtoE0]
      unfold rtoRecoveryPoint
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    have hproj : proj tr = inc.proto := rfl
    rw [hrpE, f2, hmax]
    refine ⟨fun hne => ?_, fun rp' hrp' => ?_⟩
    · cases hr : rtoRecoveryPoint inc.agreed tr with
      | none => rw [hr] at hne; exact absurd rfl hne
      | some rp =>
        have hR := (o9.2 rp hr).1
        by_contra hlt
        have hlt' : c.congestion.recover.val + 1 < c'.send.una.val := by omega
        have hle32 : le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una = true := by
          have hp : proj (tr ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
            rw [TcpLayerTopDataRfc.proj_append]; rfl
          rw [hp, huna', hR]
          exact le32_ofNat_of_le _ _ (by omega) (by omega)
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
  · obtain ⟨-, avoid, -⟩ := o12
    refine ⟨hprevL, ?_, ?_⟩
    · -- the congestion-avoidance history: the end of recovery grows nothing counted
      unfold rowAvoidanceHistory at avoid ⊢
      rw [hagr, hent]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      rcases hget_old hget with hns | ⟨hi', hget'⟩
      · exact absurd rfl (hns s n)
      have htake : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take i =
          tr.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi')]
      rw [htake] at hss
      exact adv_avoid_quiet c inc c'.congestion x m t optRtt optUrg pc hpc hpcw
        (Or.inr (Or.inr hepS)) (Or.inr f5) avoid hi' hget' hss (by omega)
        (by rw [← hmax]; exact hy2) hocc (stay_of_prefix (by simp [htr]) hstay)
    · -- the repair history: the ACK is the repair, and no send follows it
      refine rowRepairHistory_full (x := x) (m := m) (hs ++ [Entry.congestion t cv])
        (by rw [hent, htr]; simp) hagr
        hepS ?_ (fun _ => Nat.le_of_eq (by rw [f6]))
      intro e he
      rcases hq3 e he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        (subst h; exact ⟨fun _ _ h' => (by cases h'), fun _ _ h' => (by cases h')⟩)

#print axioms adv_cong_sync_full

/-- The final row's previous loss window after a partial ACK in fast
recovery: the log keeps it (the episode runs on, RFC 6582 section 3.2 step
3), and so does the row; inside the episode SND.UNA may pass its end. -/
theorem adv_prev_loss_partial
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hf : c.congestion.recovery = .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (huna : c.send.una.val < c'.send.una.val)
    (hunarec : c'.send.una.val ≤ c.congestion.recover.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hstart : c'.send_cold.prev_loss_start = c.send_cold.prev_loss_start)
    (hend : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end) :
    rowPreviousLoss c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t cv]))) := by
  obtain ⟨-, -, hlossE0, -⟩ := adv_head_observers inc x m t optRtt optUrg cv hnew
  obtain ⟨-, -, -, -, -, o6, o7, o8, -, -, -, o12⟩ := hm.cong_sync hft hestL
  have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases o6.mp hf with h | h
    · exact o7 h
    · exact h
  obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
  obtain ⟨e1, -, -, e4, -⟩ := o8 ep hep
  have hcov : le32 ep.recover
      (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = false := by
    rw [e1, show proj (entries inc.log) = inc.proto from rfl, huna']
    exact le32_ofNat_of_lt _ _ (by omega) (by omega)
  have hloss1 : lossEpisode inc.agreed (entries inc.log ++ [.received x m]) =
      lossEpisode inc.agreed (entries inc.log) := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_received]
    dsimp only
    rw [hep]
    dsimp only
    simp only [hcov, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have prevL := o12.1
  unfold rowPreviousLoss at prevL ⊢
  rw [show entries (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
      [Entry.congestion t cv]))).log =
    (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t cv] by rw [procInc_entries]; simp]
  rw [show (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
      [Entry.congestion t cv]))).agreed = inc.agreed from rfl, hlossE0, hloss1]
  cases hw : (lossEpisode inc.agreed (entries inc.log)).2 with
  | none =>
    rw [hw] at prevL
    dsimp only at prevL ⊢
    rw [hend]; exact prevL
  | some w =>
    rw [hw] at prevL
    dsimp only at prevL ⊢
    obtain ⟨hne, hs, he, hlt, -, hes, hsu, heu⟩ := prevL
    rw [hstart, hend]
    refine ⟨hne, hs, he, hlt, fun h => ?_, hes, by omega, by omega⟩
    rw [hep] at h
    cases h

#print axioms adv_prev_loss_partial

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

/-! ## `cong_sync` on the advancing slice in fast recovery, from the run -/

section FastCongSlice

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

/-- The advancing ACK in fast recovery, using fields kept by its receive tail:
`cong_sync` of the processed row after a partial ACK (`adv_cong_sync_partial`)
or a full one (`adv_cong_sync_full`). `quiet`: the ACK check enters no fast
recovery from the SACK scoreboard after a full ACK. -/
theorem adv_cong_sync_of_ack_view_fast (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {t : Nat} {optRtt optUrg : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg) (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hft : HasFourTuple c.state)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion) (vends : c'.ends = c2.ends)
    (cold : c'.send_cold = c2.send_cold)
    (vagr : c'.agreed = c2.agreed)
    (vhas : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (vlast : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hf : c.congestion.recovery = .Fast)
    (quiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val)
    (hsaved : c.send_cold.loss_flight.val ≤ 1073741821) :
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
  have hua : c'.send.una = ack := by rw [vsend, una2']
  have hmx : c'.send.max = c.send.max := by rw [vsend, max2]
  -- the congestion state
  have hLv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    have := env.max_lim
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  obtain ⟨part, full, round⟩ := adv_fast_congestion (iR := iR) (iM := iM) lwE env.sacked hlim
    env.cong notSynReceived notTimeWait hiu hgo hlift hadv range.2 hf env.cold hsum quiet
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
  have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
    rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
    have hb : sg.window.val < 65536 := sg.window.hBounds
    exact (Nat.mod_eq_of_lt hb).symm
  have hwin : c'.has_rx_ack_window = true := by rw [vhas, has2]
  have hfl : c.send.max.val - c.send.una.val < 2147483648 := by have := env.flight_le; omega
  have huna'' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by rw [hua]; exact huna'
  by_cases hp : ack.val ≤ c.congestion.recover.val
  · have pa := PartialAck.view_right (part hp) vcong cold
    have k := pa.2.2.2.2.2.2.1
    have hround : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
        c'.send_cold.ep_seg_sent = 0#u64 := by
      rw [show c'.send_cold.ep_seg_sent = c2.send_cold.ep_seg_sent from
        congrArg (·.ep_seg_sent) cold]
      exact round hp
    refine adv_cong_sync_partial hm hft hestL hact hack hnew hf pa hround
      (by rw [hua]; exact hadv) (by rw [hua]; exact hp) huna'' hmx (by rw [vagr, agr2])
      (by rw [vends, ends2]) ?_ hwin hlastw hfl
    exact adv_prev_loss_partial hm hft hestL hf hnew (by rw [hua]; exact hadv)
      (by rw [hua]; exact hp) huna'' hfl k.2.2.2.2.1 k.2.2.2.2.2
  · have hgt : c.congestion.recover.val < ack.val := by omega
    have fa : FullAck c c' c'.send.una := by
      rw [hua]; exact FullAck.view_right (full hgt) vcong cold
    refine adv_cong_sync_full hm hft hestL hact hack hnew hf fa (by rw [hua]; exact hgt)
      huna'' (by rw [hua]; exact range.2) hmx (by rw [vagr, agr2]) (by rw [vends, ends2]) ?_
      hwin hlastw hfl
    exact adv_prev_loss_full hm hft hestL hf hsaved hnew env.snd_nxt fa
      (by rw [hua]; exact hgt) (by rw [hua]; exact range.2) huna'' env.flight_le

#print axioms adv_cong_sync_of_ack_view_fast

/-- `cong_sync` of the processed row on the ESTABLISHED, accepted, pre-FIN
slice whose ACK advances SND.UNA to `ack` while the row is in fast recovery,
for either controller and either ECN agreement, ECN-Echo taken or not: a
partial ACK keeps fast recovery, a full one ends it (RFC 6582 section 3.2
step 3, RFC 6675 section 5). Named inputs: `quiet` (no SACK entry into fast
recovery after a full ACK), `hsaved` (the saved loss flight's bound, which
`adv_cong_sync_slice_any` reads from the log with `saved_flight_from_log`). -/
theorem adv_cong_sync_slice_fast (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hf : c.congestion.recovery = .Fast)
    (quiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val)
    (hsaved : c.send_cold.loss_flight.val ≤ 1073741821) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  obtain ⟨cold, agreed, hasAckWindow, lastAckWindow⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  exact adv_cong_sync_of_ack_view_fast lwB lwE env hm hseg hack hgo hest.hasFourTuple
    (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) vsend vcong vends cold
    agreed hasAckWindow lastAckWindow hiu hact hlift hadv huna' hf quiet hsaved

#print axioms adv_cong_sync_slice_fast

end FastCongSlice

/-! ## `AdvReactionOk` for the advancing ACK in fast recovery

State-generic: the row's `RowMatchesInc`, the ACK's position and the
congestion state it leaves (`PartialAck` / `FullAck` read as bounds) give
`AdvReactionOk` with that state's record and no window cut. The record meets
`CongestionStepOk`'s loss-episode branch (RFC 5681 section 3.2 step 6,
RFC 6582 section 3.2 step 3, RFC 6675); every repair of the old log is
followed by the running episode's loss detection, so the clauses read after
a repair hold vacuously. -/

section FastReaction

open TcpProtoSpec
open TcpLayerTopDataGeneralGoSameAckCong (get_at_arrival get_after_arrival index_split)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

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

/-- `rowAvoidanceHistory` across an advancing ACK in fast recovery, for a send
of the old log occupying a position `y` outstanding before the ACK: the
record `cv` is no congestion-avoidance growth (`caGrowth_head_episode`), so
the sum over the new log is the old one, with `round_end` read from the old
row. -/
theorem adv_avoid_old_fast (c : conn.Conn B E) (inc : Inc Msg) (cv : CongestionVars)
    (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (avoid : rowAvoidanceHistory c inc)
    {i : Nat} {s : Tx} {n : SendMore} {y : Nat}
    (hi : i < (entries inc.log).length) (hget : (entries inc.log)[i]? = some (.sent s n))
    (hss : streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true)
    (hy1 : c.send.una.val ≤ y) (hy2 : y < c.send.max.val)
    (hocc : occupies s.seg (UInt32.ofNat y) = true)
    (hstay : ∀ k, i < k → k ≤ (entries inc.log).length →
      outstanding (sndState inc.agreed (proj ((entries inc.log).take k))) (UInt32.ofNat y) = true) :
    let tr4 := (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t cv]
    let caSum := (((List.range tr4.length).filter (fun k => i < k ∧ k ≤ tr4.length - 1)).map
      fun k => match tr4[k]?, congestionNow (tr4.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (tr4.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
             caGrowth inc.agreed (tr4.take k) = true
          then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum
    (c.congestion.round_end.val ≤ y → caSum = 0) ∧
      (y < c.congestion.round_end.val → caSum ≤ maxSmssInRange tr4 i (tr4.length - 1)) := by
  dsimp only
  unfold rowAvoidanceHistory at avoid
  dsimp only at avoid
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have old := avoid i s n hi hget hss y hy1 hy2 hocc hstay
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcaG : caGrowth inc.agreed (tr ++ Entry.received x m :: hs) = false :=
    caGrowth_head_episode inc.agreed tr x m hs (headEs_react t optRtt optUrg) hep
  refine avoid_tail tr.length (tr ++ Entry.received x m :: hs).length _ i y
    c.congestion.round_end.val c.congestion.round_end.val _ _ _ _ (by simp; omega) hi
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i |>.trans
      (by rw [List.append_assoc])) (Or.inl ⟨rfl, ?_⟩)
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
  · have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[
        (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion t cv) := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
        (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
      List.take_left' rfl
    simp only [hgetL, htakeL, hnow0, hcaG, Bool.false_eq_true, and_false, ↓reduceIte]

#print axioms adv_avoid_old_fast

/-- The congestion-avoidance budget of the record (the fourth clause of
`AdvReactionOk`, its first part) for the advancing ACK in fast recovery:
the record grows nothing in congestion avoidance (`adv_avoid_old_fast`). -/
theorem adv_record_ca_fast {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RecordCaClause inc.agreed (entries inc.log) x m optRtt optUrg cv := by
  unfold RecordCaClause
  intro tr3 i j s n x0 m0 hij hj hgi hgj hre hss hy
  set tr := entries inc.log with htr
  have htr3 : tr3 = tr ++ Entry.received x m :: headEs x.t optRtt optUrg := rfl
  have hjL : j = tr.length := by
    rcases Nat.lt_trichotomy j tr.length with h | h | h
    · have := reactionEnd_le_last tr (headEs x.t optRtt optUrg) x m j h
      rw [← htr3, hre] at this
      rw [htr3, List.length_append, List.length_cons] at this
      omega
    · exact h
    · exfalso
      rw [htr3] at hgj
      obtain ⟨k, rfl⟩ : ∃ k, j = tr.length + 1 + k := ⟨j - tr.length - 1, by omega⟩
      rw [get_after_arrival] at hgj
      rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgj)).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  subst hjL
  have hi : i < tr.length := hij
  have htakeJ : tr3.take tr.length = tr := by rw [htr3]; exact List.take_left' rfl
  have hget : tr[i]? = some (.sent s n) := by
    rw [htr3, List.getElem?_append_left hi] at hgi; exact hgi
  have htakeI : tr3.take i = tr.take i := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hi)]
  rw [htakeI] at hss
  obtain ⟨y, hocc, hstay3, -⟩ := hy
  have hstay : ∀ k, i < k → k ≤ tr.length →
      outstanding (sndState inc.agreed (proj (tr.take k))) y = true := fun k hk1 hk2 => by
    have h := hstay3 k hk1 hk2
    rwa [htr3, List.take_append_of_le_length hk2] at h
  have hout := hstay tr.length hi (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, -, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ :=
    hm.cong_sync hft hestL
  have hA := adv_avoid_old_fast c inc cv x m x.t optRtt optUrg pc hpc hep avoid hi hget hss
    h1 h2 hocc hstay
  dsimp only at hA
  have hS := le_of_round_cases hA
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hS
  rw [htr3]
  refine Nat.le_trans (sum_map_le _ _ _ fun k _ => ?_) hS
  generalize congestionNow (((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv]).take k) = q
  generalize ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv])[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> try exact Nat.le_refl _
    rcases q with _ | pc
    · exact Nat.le_refl _
    · dsimp only
      split_ifs with hp hq
      · exact Nat.le_refl _
      · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
      · exact Nat.zero_le _
      · exact Nat.zero_le _

#print axioms adv_record_ca_fast

/-- **`AdvReactionOk` for an ACK that advances SND.UNA to `ack` in fast
recovery**, for any state with a 4-tuple outside SYN-SENT and TIME-WAIT, with
the congestion record of the state `nw` the receive leaves and no window cut.
`hfull`: past `recover` cwnd is ssthresh (RFC 6582 section 3.2 step 3,
`FullAck`); `hpart`: at or below it cwnd grows by at most SMSS and without
SACK is deflated by the octets acknowledged (`PartialAck` with
`ackedText_eq_before_max`). `hrtt` and `honce` are the RTT witness and the
RTT obligation of a once-sent segment, as `AdvReactionRest` has them. -/
theorem adv_reaction_ok_fast {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion} {ack : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hns : c.state ≠ .SynSent) (hnt : c.state ≠ .TimeWait)
    (hestL : established inc.agreed inc.proto = true)
    (hf : c.congestion.recovery = .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcap : c.congestion.mss.val ≤ smssCap lcfg net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 2147483648)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack)
    (hadv : c.send.una.val < ack) (hack : ack ≤ c.send.max.val)
    (hms : nw.mss = c.congestion.mss) (hss : nw.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hfull : c.congestion.recover.val < ack → nw.cwnd = nw.ssthresh)
    (hpart : ack ≤ c.congestion.recover.val →
      nw.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∧
      (c.congestion.repair = .Partial →
        nw.cwnd.val ≤ c.congestion.cwnd.val - (ack - c.send.una.val) +
          (if c.congestion.mss.val ≤ ack - c.send.una.val then c.congestion.mss.val else 0)))
    (hrtt : ∀ r, optRtt = some r → TcpLayerTopDataProcBurst.ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (honce : ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r) :
    TcpLayerTopDataGeneralGoAdvReact.AdvReactionOk lcfg net inc.agreed (entries inc.log) x m optRtt optUrg
      (some ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩) false := by
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, -, -, -, -, o6, o7, o8, -⟩ := hm.cong_sync hft hestL
  set tr := entries inc.log with htr
  have hproj : proj tr = inc.proto := rfl
  have hepS : (lossEpisode inc.agreed tr).1.isSome = true := by
    rcases o6.mp hf with h | h
    · exact o7 h
    · exact h
  obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
  obtain ⟨e1, -, e3, e4, -⟩ := o8 ep hep
  -- the ACK repairs the episode exactly when it passes `recover`
  have hrep : repairs inc.agreed tr x = decide (c.congestion.recover.val < ack) := by
    unfold repairs
    rw [hep]
    dsimp only
    rw [hproj, hnew, e1, huna']
    by_cases hc : c.congestion.recover.val < ack
    · rw [le32_ofNat_of_le (c.congestion.recover.val + 1) ack (by omega) (by omega)]
      simp [hc]
    · rw [le32_ofNat_of_lt (c.congestion.recover.val + 1) ack (by omega) (by omega)]
      simp [hc]
  have hacked : ((sndState inc.agreed (proj tr ++ [.received x])).una -
      (sndState inc.agreed (proj tr)).una).toNat = ack - c.send.una.val := by
    rw [hproj, huna', hU]
    exact TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv) (by omega)
  have hnow3 : congestionNow (tr ++ Entry.received x m :: headEs x.t optRtt optUrg) = some pc := by
    rw [congestionNow_head]; exact hpc
  -- the record: `CongestionStepOk`'s loss-episode branch
  have hstep : CongestionStepOk inc.agreed (tr ++ Entry.received x m :: headEs x.t optRtt optUrg)
      (some pc) ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
    refine TcpLayerTopDataProcTail.congestionStepOk_of_fast_ack (headEs_react x.t optRtt optUrg)
      (headEs_noCong x.t optRtt optUrg) (by rw [hproj]; exact hnew) hepS
      (show nw.ssthresh.val ≤ pc.ssthresh by rw [hpss]; exact hss) ?_
    rw [hrep, hacked]
    by_cases hc : c.congestion.recover.val < ack
    · simp only [decide_eq_true_eq, hc, ↓reduceIte]
      show nw.cwnd.val ≤ nw.ssthresh.val
      rw [hfull hc]
    · simp only [decide_eq_true_eq, hc, ↓reduceIte]
      obtain ⟨b1, b2⟩ := hpart (by omega)
      split
      · show nw.cwnd.val ≤ pc.cwnd + nw.mss.val
        rw [hpcw, hms]; exact b1
      · rename_i hsack
        have hpartial : c.congestion.repair = .Partial := by
          cases hr : c.congestion.repair with
          | Partial => rfl
          | Sack => exact absurd (hm.sack_agreed_of_repair hft hns hnt hestL hr) hsack
        show nw.cwnd.val ≤ pc.cwnd - (ack - c.send.una.val) +
          (if nw.mss.val ≤ ack - c.send.una.val then nw.mss.val else 0)
        rw [hpcw, hms]; exact b2 hpartial
  have hrecord : CongestionRecordOk lcfg net inc.agreed
      (tr ++ Entry.received x m :: headEs x.t optRtt optUrg)
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
    refine ⟨by rw [hnow3]; exact hstep, by show nw.mss.val ≤ _; rw [hms]; exact hcap, ?_⟩
    intro pc1 hpc1
    rw [hnow3] at hpc1
    obtain rfl := Option.some.inj hpc1
    left
    show nw.mss.val ≤ pc.smss
    rw [hms, hpsm]
  refine ⟨adv_ca_acked hm hft hestL hU hN hle (by omega),
    adv_repair_acked hm hft hestL hU hN hle (by omega), hrtt, fun cv hc => ?_,
    fun h => absurd h (by simp), fun h => ?_, honce⟩
  · obtain rfl := (Option.some.inj hc).symm
    refine ⟨hrecord, adv_record_ca_fast hm hft hestL hepS hU hN hle (by omega), ?_, ?_⟩
    · -- the bound after a repair: no repair of the old log is free of loss since
      intro i x0 m0 hi hgi hrepi hend _ hprem pc0 _
      exfalso
      have hgi' : (tr ++ Entry.received x m :: headEs x.t optRtt optUrg)[i]? =
          some (.received x0 m0) := hgi
      have hrepi' : repairs inc.agreed
          ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg).take i) x0 = true := hrepi
      have hend' : reactionEnd (tr ++ Entry.received x m :: headEs x.t optRtt optUrg) i <
          (tr ++ Entry.received x m :: headEs x.t optRtt optUrg).length := hend
      rcases Nat.lt_trichotomy i tr.length with h | h | h
      · obtain ⟨k, t, y, hik, hkL, hk⟩ := fast_repair_then_loss inc.agreed tr x m _ hepS h hgi'
          hrepi'
        exact (hprem k hik (by simp only [List.length_append, List.length_cons]; omega) _ hk).elim
      · subst h
        rw [TcpLayerTopDataProcNoPend.reactionEnd_at_head_of_all_react
          (headEs_react x.t optRtt optUrg)] at hend'
        simp only [List.length_append, List.length_cons] at hend'
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = tr.length + 1 + k := ⟨i - tr.length - 1, by omega⟩
        rw [get_after_arrival] at hgi'
        rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgi')).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · -- the growth after a repair: the same
      intro i j s n x0 m0 hi hgi hrepi i' hii' hi'j hj hgi_s _ x' m' _ _ _ hprem
      exfalso
      have hgi' : (tr ++ Entry.received x m :: headEs x.t optRtt optUrg)[i]? =
          some (.received x0 m0) := hgi
      have hrepi' : repairs inc.agreed
          ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg).take i) x0 = true := hrepi
      have hgs : (tr ++ Entry.received x m :: headEs x.t optRtt optUrg)[i']? =
          some (.sent s n) := hgi_s
      have hi'L : i' < tr.length := by
        rcases Nat.lt_trichotomy i' tr.length with h | h | h
        · exact h
        · exfalso
          subst h
          rw [get_at_arrival] at hgs
          cases hgs
        · exfalso
          obtain ⟨k, rfl⟩ : ∃ k, i' = tr.length + 1 + k := ⟨i' - tr.length - 1, by omega⟩
          rw [get_after_arrival] at hgs
          rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgs)).1 with
            ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      obtain ⟨k, t, y, hik, hkL, hk⟩ := fast_repair_then_loss inc.agreed tr x m _ hepS
        (by omega) hgi' hrepi'
      exact (hprem k hik (by simp only [List.length_append, List.length_cons]; omega) _ hk).elim
  · rw [hrep] at h
    exact ⟨_, rfl, show nw.cwnd.val ≤ nw.ssthresh.val by rw [hfull (of_decide_eq_true h)]⟩

#print axioms adv_reaction_ok_fast

end FastReaction

end TcpLayerTopDataGeneralGoAdvCongCc
