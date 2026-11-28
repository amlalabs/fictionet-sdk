import TcpLayerTopDataGeneralGoAdvCongCc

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
kept, and no partial ACK forgotten (`ep_partial` only moves to `Seen`). -/
def PartialAck (c d : conn.Conn B E) : Prop :=
  d.congestion.recovery = .Fast ∧ d.congestion.recover = c.congestion.recover ∧
  d.congestion.mss = c.congestion.mss ∧ d.congestion.duplicate_acks = 0#u64 ∧
  (d.congestion.round_end = c.congestion.round_end ∨ d.congestion.round_end = c.send.max) ∧
  d.congestion.ssthresh.val ≤ c.congestion.ssthresh.val ∧ ColdKeep c d ∧
  (d.send_cold.ep_partial = .NotYet → c.send_cold.ep_partial = .NotYet)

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

theorem PartialAck.cc_right {c d e : conn.Conn B E} (h : PartialAck c d) (k : CcKeep d e) :
    PartialAck c e := by
  obtain ⟨k1, k2, -⟩ := k
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  unfold PartialAck
  rw [k1]
  exact ⟨a1, a2, a3, a4, a5, a6, ColdKeep.trans a7 (ColdKeep.of_eq k2),
    fun h => a8 ((congrArg (·.ep_partial) k2).symm.trans h)⟩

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
    d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent

theorem LossFrame.of_cc {x d : conn.Conn B E} (h : CcKeep x d) : LossFrame x d :=
  ⟨h.1, ColdKeep.of_eq h.2.1, congrArg (·.ep_partial) h.2.1, congrArg (·.ep_seg_sent) h.2.1⟩

theorem LossFrame.trans {x y z : conn.Conn B E} (h1 : LossFrame x y) (h2 : LossFrame y z) :
    LossFrame x z :=
  ⟨h2.1.trans h1.1, ColdKeep.trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.trans h1.2.2.2⟩

/-- The recovery round's send count across an ACK step: kept, or the round
ended there (`ep_round_check` sets it to zero; RFC 5681 section 4.3). -/
def RoundKeep (c d : conn.Conn B E) : Prop :=
  d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨ d.send_cold.ep_seg_sent = 0#u64

theorem RoundKeep.of_eq {c d : conn.Conn B E}
    (h : d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent) : RoundKeep c d := Or.inl h

theorem RoundKeep.trans {c d e : conn.Conn B E} (h1 : RoundKeep c d) (h2 : RoundKeep d e) :
    RoundKeep c e := by
  rcases h2 with h2 | h2
  · show _ ∨ _
    rw [h2]; exact h1
  · exact Or.inr h2

/-- `ep_round_check` keeps the round's send count or ends the round. -/
theorem ep_round_check_round {x d : conn.Conn B E} {covered : Bool}
    (h : arrive.Conn.ep_round_check iR iM eR eM x covered = ok d) : RoundKeep x d := by
  unfold arrive.Conn.ep_round_check at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  cases hrepair : x.incarnation.congestion.repair <;> rw [hrepair, bind_ok] at h <;>
    simp only [lift, bind_ok, uncurry_apply_pair] at h <;>
    (obtain ⟨_, _, h⟩ := bind_ok_inv h) <;> split at h <;> rw [← ok_inj h]
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `ep_round_ack` keeps the round's send count or ends the round. -/
theorem ep_round_ack_round {x d : conn.Conn B E} {ack : U64}
    (h : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) : RoundKeep x d := by
  unfold arrive.Conn.ep_round_ack at h
  exact ep_round_check_round h

/-- The SACK blocks keep the round's send count or end the round. -/
theorem ingest_sack_blocks_round {x d : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {insp l : Bool}
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack sack_len insp = ok (l, d)) :
    RoundKeep x d := by
  unfold arrive.Conn.ingest_sack_blocks at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨s1, r1, cv, lr⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨rc, b⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM self1 _ hs2
  split at hs1
  · have h1 := ep_round_check_round hs1
    exact h1
  · rw [← ok_inj hs1]; exact Or.inl rfl

theorem PartialAck.lf_right {c d e : conn.Conn B E} (h : PartialAck c d) (k : LossFrame d e) :
    PartialAck c e := by
  obtain ⟨k1, k2, k3, -⟩ := k
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  unfold PartialAck
  rw [k1]
  exact ⟨a1, a2, a3, a4, a5, a6, ColdKeep.trans a7 k2, fun h => a8 (k3.symm.trans h)⟩

theorem FullAck.lf_right {c d e : conn.Conn B E} {ack : U64} (h : FullAck c d ack)
    (k : LossFrame d e) : FullAck c e ack := by
  obtain ⟨k1, ⟨l1, -, -, -, l4, l5⟩, -⟩ := k
  unfold FullAck at h ⊢
  rw [k1, l1, l4, l5]
  exact h

theorem PartialAck.cc_left {c d e : conn.Conn B E} (k : CcKeep c d)
    (hmax : d.send.max = c.send.max) (h : PartialAck d e) : PartialAck c e := by
  obtain ⟨k1, k2, -⟩ := k
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  rw [k1] at a2 a3 a5 a6
  rw [hmax] at a5
  unfold PartialAck
  exact ⟨a1, a2, a3, a4, a5, a6, ColdKeep.trans (ColdKeep.of_eq k2) a7,
    fun h => (congrArg (·.ep_partial) k2).symm.trans (a8 h)⟩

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

/-- `recovery_acked` moves the congestion state's cwnd only (`sack_recovery`'s
window), and of the cold send state neither the loss fields nor the round's
send count. -/
theorem recovery_acked_rk {x d : conn.Conn B E}
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    (∃ w, d.congestion = { x.congestion with cwnd := w }) ∧ ColdKeep x d ∧
      d.send = x.send ∧ (x.congestion.recovery ≠ .Fast → d.congestion = x.congestion) ∧
      (d.send_cold.ep_partial = x.send_cold.ep_partial ∨ d.send_cold.ep_partial = .Seen) ∧
      d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent := by
  obtain ⟨h1, h2, h3⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM x d h
  by_cases hf : x.incarnation.congestion.recovery = .Fast
  · cases hp : x.incarnation.congestion.repair with
    | Partial =>
      rw [h2 hf hp]
      exact ⟨⟨x.congestion.cwnd, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun hn => absurd hf hn,
        Or.inr rfl, rfl⟩
    | Sack =>
      obtain ⟨r, cw, room, e⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM x d (h3 hf hp)
      rw [e]
      exact ⟨⟨cw, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun hn => absurd hf hn, Or.inl rfl, rfl⟩
  · rw [h1 hf]
    exact ⟨⟨x.congestion.cwnd, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => rfl, Or.inl rfl,
      rfl⟩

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
      d.send_cold = x.send_cold ∧ d.send = x.send := by
  cases halg : x.settings.algorithm
  · rw [halg] at h
    simp only at h
    obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    refine ⟨?_, rfl, rfl⟩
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
    refine ⟨?_, rfl, rfl⟩
    unfold congestion.cubic_new_ack at hcg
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

#print axioms fast_controller_step

/-- `advance_una_cold` in fast recovery, ECN-Echo taken or not, for either
controller: a partial ACK keeps fast recovery (`PartialAck`), a full one ends
it (`FullAck`; RFC 6582 section 3.2 step 3). -/
theorem advance_una_cold_fast {x d : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)} {ece : Bool}
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps ece = ok d)
    (hf : x.congestion.recovery = .Fast)
    (hsum : ack.val + max x.send_cold.loss_flight.val 1 < 2 ^ 64) :
    (ack.val ≤ x.congestion.recover.val → PartialAck x d) ∧
      (x.congestion.recover.val < ack.val → FullAck x d ack) ∧
      (ack.val ≤ x.congestion.recover.val → RoundKeep x d) := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFrame : cleared.congestion = x.congestion ∧ cleared.send = x.send ∧
      ColdKeep x cleared ∧ cleared.send_cold.ep_partial = x.send_cold.ep_partial ∧
      cleared.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent := by
    unfold conn.Conn.clear_limited_transmit at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;>
      exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨clearCong, clearSend, clearCold, clearPartial, clearSent⟩ := clearFrame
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
  have step : (ack.val ≤ x.congestion.recover.val → PartialAck x x4) ∧
      (x.congestion.recover.val < ack.val →
        x4.congestion.recovery = .None ∧ x4.congestion.recover = x.congestion.recover ∧
        x4.congestion.mss = x.congestion.mss ∧ x4.congestion.duplicate_acks = 0#u64 ∧
        x4.congestion.cwnd = x4.congestion.ssthresh ∧
        x4.congestion.ssthresh.val ≤ x.congestion.ssthresh.val) ∧
      ColdKeep x x4 ∧ x4.send = x.send ∧
      x4.send_cold.ep_seg_sent = x3.send_cold.ep_seg_sent := by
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
      obtain ⟨hcg, sc5, sd5⟩ := fast_controller_step (iR := iR) (iM := iM) hfast3 hx5
      obtain ⟨⟨w, hw⟩, k4, sd4, kept, pk4, sent4⟩ := recovery_acked_rk hx4
      have k35 : ColdKeep x x5 := ColdKeep.trans k3 (ColdKeep.of_eq sc5)
      have pa5 : x5.send_cold.ep_partial = x.send_cold.ep_partial :=
        (congrArg (·.ep_partial) sc5).trans pa3
      refine ⟨fun hle => ?_, fun hgt => ?_, ColdKeep.trans k35 k4, sd4.trans (sd5.trans s3),
        sent4.trans (congrArg (·.ep_seg_sent) sc5)⟩
      · obtain ⟨p1, p2, p3, p4, p5, p6⟩ := recovery_ack_partial hcg (by rw [hrec]; exact hle)
        unfold PartialAck
        rw [hw]
        exact ⟨p6.trans hfast3, p2.trans hrec, p1.trans (congrArg (·.mss) c3), p5,
          Or.inl (p4.trans (congrArg (·.round_end) c3)),
          Nat.le_of_eq (congrArg (·.val) (p3.trans (congrArg (·.ssthresh) c3))),
          ColdKeep.trans k35 k4, np x4 (pk4.imp_left (fun h => h.trans pa5))⟩
      · have hfull := recovery_ack_full hcg (by rw [hrec]; exact hgt)
        have hnf5 : x5.congestion.recovery ≠ .Fast := by rw [hfull]; intro h; cases h
        rw [kept hnf5, hfull]
        exact ⟨rfl, hrec, congrArg (·.mss) c3, rfl, rfl,
          Nat.le_of_eq (congrArg (·.val) (congrArg (·.ssthresh) c3))⟩
    · simp only [↓reduceIte] at hx4
      by_cases hgt : x.congestion.recover.val < ack.val
      · have hgt' : ack > x1.incarnation.congestion.recover := by
          show x1.incarnation.congestion.recover.val < ack.val
          rw [hrec2]; exact hgt
        simp only [hgt', ↓reduceIte] at hx4
        obtain ⟨capped, hcap, hx4⟩ := bind_ok_inv hx4
        obtain ⟨i, hi, hiv⟩ := TcpLayerTopDataUser.min64_spec x3.incarnation.congestion.cwnd
          x3.incarnation.congestion.ssthresh
        rw [hi] at hcap
        obtain rfl := ok_inj hcap
        rw [← ok_inj hx4]
        refine ⟨fun hle => absurd hgt (by omega), fun _ => ?_, ?_, s3, rfl⟩
        · refine ⟨rfl, hrec, congrArg (·.mss) c3, rfl, rfl, ?_⟩
          show i.val ≤ x.congestion.ssthresh.val
          have hss3 : x3.incarnation.congestion.ssthresh.val = x.congestion.ssthresh.val :=
            congrArg (·.ssthresh.val) c3
          rw [hiv]
          exact (Nat.min_le_right _ _).trans (Nat.le_of_eq hss3)
        · exact ColdKeep.trans k3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hgt' : ¬ (ack > x1.incarnation.congestion.recover) := by
          show ¬ x1.incarnation.congestion.recover.val < ack.val
          rw [hrec2]; exact hgt
        simp only [hgt', ↓reduceIte] at hx4
        obtain ⟨cg, hcg, hx4⟩ := bind_ok_inv hx4
        obtain ⟨i, hi, hx4⟩ := bind_ok_inv hx4
        obtain ⟨⟨w, hw⟩, k4, sd4, -, pk4, sent4⟩ := recovery_acked_rk hx4
        refine ⟨fun _ => ?_, fun h => absurd h hgt, ColdKeep.trans k3 k4, sd4.trans s3, sent4⟩
        unfold PartialAck
        rw [hw]
        exact ⟨hfast3, hrec, congrArg (·.mss) c3, rfl, Or.inl (congrArg (·.round_end) c3),
          Nat.le_of_eq (congrArg (·.ssthresh.val) c3), ColdKeep.trans k3 k4,
          np x4 (pk4.imp_left (fun h => h.trans pa3))⟩
  obtain ⟨stepPart, stepFull, k4, s4, sent4⟩ := step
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
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨fun hle => ?_, fun hgt => ?_, fun hle => ?_⟩
  · exact PartialAck.cc_right (PartialAck.cc_right (stepPart hle) (partialRow hle)) hd
  · have hgt' : ack > x1.incarnation.congestion.recover := by
      show x1.incarnation.congestion.recover.val < ack.val
      rw [hrec2]; exact hgt
    simp only [hgt', decide_eq_true_eq, Bool.and_self, Bool.true_and, true_and, ↓reduceIte] at hx6
    obtain ⟨f1, f2, f3, -, -, f6, f7, -⟩ := finish_fast_recovery_window hx6
      (by rw [hlf4]; exact hsum)
    obtain ⟨a1, a2, a3, a4, a6, a7⟩ := stepFull hgt
    refine FullAck.cc_right ?_ hd
    unfold FullAck
    rw [f6]
    refine ⟨a1, a2, a3, a4, congrArg (·.max) s4, a6, a7, f1, ?_, f3.trans hlf4⟩
    rw [f2, hlf4, s4]
  · exact RoundKeep.trans r3 (RoundKeep.of_eq ((congrArg (·.ep_seg_sent) hd.2.1).trans
      ((congrArg (·.ep_seg_sent) (partialRow hle).2.1).trans sent4)))

#print axioms advance_una_cold_fast

/-- `advance_una_inner` in fast recovery, ECN-Echo taken or not, for either
controller: with a sound `COLD_RX` bit fast recovery takes the cold path,
whose `advance_una_cold_fast` it reads; the timer steps after it keep the
congestion and cold send state. -/
theorem advance_una_inner_fast {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)} {ece : Bool}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece = ok d)
    (hf : x.congestion.recovery = .Fast)
    (hrx : ece = true ∨ (coldRx x = true → (x.cold_mask.val &&& conn.COLD_RX.val) ≠ 0))
    (hsum : ack.val + max x.send_cold.loss_flight.val 1 < 2 ^ 64) :
    (ack.val ≤ x.congestion.recover.val → PartialAck x d) ∧
      (x.congestion.recover.val < ack.val → FullAck x d ack) ∧
      (ack.val ≤ x.congestion.recover.val → RoundKeep x d) := by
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
  have hy1 : CcKeep x y ∧ y.settings = x.settings ∧ y.send.max = x.send.max ∧
      y.cold_mask.val &&& 18 = x.cold_mask.val &&& 18 := by
    split at hy
    · have e := left_handshake_edge_cc hy
      exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2⟩
    · rw [← ok_inj hy]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : (ack.val ≤ x.congestion.recover.val → PartialAck x x1) ∧
      (x.congestion.recover.val < ack.val → FullAck x x1 ack) ∧
      (ack.val ≤ x.congestion.recover.val → RoundKeep x x1) := by
    split at hx1
    · have hfy : y.congestion.recovery = .Fast := by rw [hy1.1.1]; exact hf
      have hsy : ack.val + max y.send_cold.loss_flight.val 1 < 2 ^ 64 := by
        rw [hy1.1.2.1]; exact hsum
      obtain ⟨hp, hq, hr⟩ := advance_una_cold_fast hx1 hfy hsy
      have hry : y.congestion.recover = x.congestion.recover := by rw [hy1.1.1]
      refine ⟨fun hle => PartialAck.cc_left hy1.1 hy1.2.2.1 (hp (by rw [hry]; exact hle)),
        fun hgt => FullAck.cc_left hy1.1 hy1.2.2.1 (hq (by rw [hry]; exact hgt)),
        fun hle => RoundKeep.trans (RoundKeep.of_eq (congrArg (·.ep_seg_sent) hy1.1.2.1))
          (hr (by rw [hry]; exact hle))⟩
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
      rw [hy1.2.2.2] at hz
      exact absurd hf (quiet_of_mask_clear hrx' hz).2
  obtain ⟨hp1, hq1, hr1⟩ := h1
  have retime {before after : conn.Conn B E} {at_ : U64}
      (run : conn.Conn.set_retransmit iR iM eR eM before at_ = ok after)
      (prior : LossFrame x1 before) : LossFrame x1 after :=
    LossFrame.trans prior (LossFrame.of_cc (set_retransmit_cc run))
  have hfin : LossFrame x1 d := by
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
      have timed : LossFrame x1 after := by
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
  exact ⟨fun hle => PartialAck.lf_right (hp1 hle) hfin,
    fun hgt => FullAck.lf_right (hq1 hgt) hfin,
    fun hle => RoundKeep.trans (hr1 hle) (RoundKeep.of_eq hfin.2.2.2)⟩

#print axioms advance_una_inner_fast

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
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hf : c.congestion.recovery = .Fast) (hcms : ColdMaskSound c)
    (hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64) :
    ∃ (ece : Bool) (beforeEntry afterEntry : conn.Conn B E),
      (ack.val ≤ c.congestion.recover.val → PartialAck c beforeEntry) ∧
      (c.congestion.recover.val < ack.val → FullAck c beforeEntry ack) ∧
      (ack.val ≤ c.congestion.recover.val → RoundKeep c beforeEntry) ∧
      beforeEntry.send.una = ack ∧ beforeEntry.send.max = c.send.max ∧
      afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      (afterEntry = beforeEntry ∨
        (arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry ece = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            beforeEntry beforeEntry.sacked afterEntry.congestion)) := by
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
  have notSynReceived : c.state ≠ .SynReceived := by rw [hest]; intro h; cases h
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
  rw [show c.incarnation.state = .Established from hest] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.congestion = c.congestion ∧ ColdKeep c self1 ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.settings = c.settings ∧
      self1.state = .Established ∧ self1.agreed.ecn = c.agreed.ecn ∧ self1.cc = c.cc ∧
      (coldRx self1 = true → (self1.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) ∧
      self1.send_cold.ep_partial = c.send_cold.ep_partial ∧ RoundKeep c self1 := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      have rk := ingest_sack_blocks_round ingested
      obtain ⟨learned', sk, segments, mask, hrun, _, _, _, sound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.state := conn.State.Established,
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw } } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, sound.2, rfl, rk⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hcms.2, rfl,
        Or.inl rfl⟩
  obtain ⟨s1Cong, s1Cold, s1Una, s1Max, -, s1State, s1Ecn, s1Cc, s1Rx, s1Part, s1Round⟩ := hself1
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
      self2.state = .Established ∧
      ((b2 && b3) = true ∨
        (coldRx self2 = true → (self2.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)) := by
    cases hbb : (b2 && b3)
    · rw [hbb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := (ok_inj h2).symm
      refine ⟨by rw [s1Cong]; exact hf, by rw [s1Cong], by rw [s1Cong], Or.inl (by rw [s1Cong]),
        by rw [s1Cong], rfl, rfl, s1State,
        Or.inr (fun hcr => s1Rx (by simpa only [coldRx, s1Ecn] using hcr))⟩
    · rw [hbb] at h2
      simp only [↓reduceIte] at h2
      obtain ⟨frame2, round2, cold2, send2, -, state2, -, -, -⟩ :=
        handle_ece_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h2
          (by exact (show CongestionWf self1.congestion self1.cc.cubic by
            rw [s1Cong, s1Cc]; exact hwfc))
      obtain ⟨fm, fr, fy, -, -, fs⟩ := frame2
      refine ⟨fy.trans (by rw [s1Cong]; exact hf), fr.trans (by rw [s1Cong]),
        fm.trans (by rw [s1Cong]), ?_, fs.trans (by rw [s1Cong]), cold2, send2,
        state2.trans s1State, Or.inl rfl⟩
      rcases round2 with hr | hr
      · exact Or.inl (hr.trans (by rw [s1Cong]))
      · exact Or.inr (hr.trans s1Max)
  obtain ⟨p2rec, p2recover, p2mss, p2round, p2ss, p2cold, p2send, p2state, p2rx⟩ := pre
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
  obtain ⟨hp3, hq3, hr3⟩ := advance_una_inner_fast (iR := iR) (iM := iM) (eR := eR) (eM := eM) h3
    p2rec p2rx (by rw [k2.1]; exact hsum)
  have round3 : ack.val ≤ c.congestion.recover.val → RoundKeep c self3 := fun hle' =>
    RoundKeep.trans (RoundKeep.trans s1Round (RoundKeep.of_eq (congrArg (·.ep_seg_sent) p2cold)))
      (hr3 (by rw [p2recover]; exact hle'))
  have part3 : ack.val ≤ c.congestion.recover.val → PartialAck c self3 := by
    intro hle'
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hp3 (by rw [p2recover]; exact hle')
    unfold PartialAck
    refine ⟨a1, a2.trans p2recover, a3.trans p2mss, a4, ?_, Nat.le_trans a6 p2ss,
      ColdKeep.trans k2 a7,
      fun h => s1Part.symm.trans ((congrArg (·.ep_partial) p2cold).symm.trans (a8 h))⟩
    rcases a5 with h | h
    · rw [h]; exact p2round
    · rw [h]; exact Or.inr hmax2
  have full3 : c.congestion.recover.val < ack.val → FullAck c self3 ack := by
    intro hgt
    have hq := hq3 (by rw [p2recover]; exact hgt)
    unfold FullAck at hq ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hq
    rw [hmax2, k2.1] at a9
    exact ⟨a1, a2.trans p2recover, a3.trans p2mss, a4, a5.trans hmax2, a6, Nat.le_trans a7 p2ss,
      a8, a9, a10.trans k2.1⟩
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have hst3 : self3.state = .Established := advanceFrame.2.1.trans p2state
  have entryMss : self3.congestion.mss.val ≤ 65535 := by
    by_cases hp : ack.val ≤ c.congestion.recover.val
    · rw [(part3 hp).2.2.1]; exact hwfc.1
    · have hq := full3 (by omega)
      unfold FullAck at hq
      rw [hq.2.2.1]; exact hwfc.1
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  have entry : entered.state = self3.state ∧ entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
      (entered = self3 ∨
      (arrive.Conn.enter_sack_recovery iR iM eR eM self3 (b2 && b3) = ok entered ∧
        TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
          self3 self3.sacked entered.congestion)) := by
    have keep (same : entered = self3) : entered.state = self3.state ∧
        entered.send = self3.send ∧ entered.sacked = self3.sacked ∧ (entered = self3 ∨
          (arrive.Conn.enter_sack_recovery iR iM eR eM self3 (b2 && b3) = ok entered ∧
            TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
              self3 self3.sacked entered.congestion)) :=
      ⟨congrArg conn.Conn.state same, congrArg conn.Conn.send same, congrArg conn.Conn.sacked same, Or.inl same⟩
    split at entryRun
    · split at entryRun
      · split at entryRun
        · obtain ⟨sacked, send, _, state, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong entryMss entryRun
          exact ⟨state, send, sacked, outcome.imp id (fun taken => ⟨entryRun, taken⟩)⟩
        · exact keep (ok_inj entryRun).symm
      · exact keep (ok_inj entryRun).symm
    · exact keep (ok_inj entryRun).symm
  have enteredState : entered.state = .Established := entry.1.trans hst3
  have hrest : CcKeep entered c2 ∧ c2.sacked = entered.sacked := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have s4 : self4.state = .Established := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        exact (TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1.trans enteredState
      · rw [← ok_inj h4]; exact enteredState
    have e4 : CcKeep entered self4 ∧ self4.sacked = entered.sacked := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        have frame := take_window_cc h4
        exact ⟨⟨frame.1, frame.2.1, frame.2.2⟩,
          (TcpLayerTopDataGeneralGoReactCong.take_window_cong h4).2.1⟩
      · rw [← ok_inj h4]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : CcKeep self4 self5 ∧ self5.sacked = self4.sacked := by
      split at h5
      · exact ⟨zwp_acked_cc h5, (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong h5).2.1⟩
      · rw [← ok_inj h5]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : CcKeep self5 self6 ∧ self6.state = self5.state ∧ self6.sacked = self5.sacked := by
      split at h6
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
      · rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    have s5 : self5.state = .Established := by
      split at h5
      · exact (TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1.trans s4
      · rw [← ok_inj h5]; exact s4
    rw [after_ack_est hgo (by rw [e6.2.1]; exact s5)]
    exact ⟨(e4.1.trans e5.1).trans e6.1, e6.2.2.trans (e5.2.trans e4.2)⟩
  exact ⟨b2 && b3, self3, entered, part3, full3, round3, advanceFrame.2.2,
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.2.2.2.2.2.trans
      hmax2,
    entry.2.1, hrest.2.trans entry.2.2.1, hrest.1, entry.2.2.2⟩

#print axioms adv_ack_fast_cases

/-- The advancing ACK in fast recovery, given that the ACK check enters fast
recovery from the SACK scoreboard only on a partial ACK (`quiet`; the SACK
entry after a full ACK is not read here): the row a partial or full ACK
leaves. A partial ACK never takes the SACK entry, since the row is still in
fast recovery. -/
theorem adv_fast_congestion (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hf : c.congestion.recovery = .Fast) (hcms : ColdMaskSound c)
    (hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (quiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val) :
    (ack.val ≤ c.congestion.recover.val → PartialAck c c2) ∧
      (c.congestion.recover.val < ack.val → FullAck c c2 ack) ∧
      (ack.val ≤ c.congestion.recover.val → RoundKeep c c2) := by
  obtain ⟨ece, before, after, part, full, round, -, -, -, -, tail, same | ⟨-, entered⟩⟩ :=
    adv_ack_fast_cases lwE hsacked hlim hwfc hest hiu hgo hlift hadv hle hf hcms hsum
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
    (hpart : PartialAck c c')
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
  obtain ⟨hlf, hbud, hlastSeq, hlastAt, -, -⟩ := q7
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
    rw [q2, hlf, hmax, hbud, hlastSeq, hlastAt]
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
      intro i s n hi hget hss y hy1 hy2 hocc
      rcases hget_old hget with hns | ⟨hi', hget'⟩
      · exact absurd rfl (hns s n)
      have htake : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take i =
          tr.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi')]
      rw [htake] at hss
      exact adv_avoid_quiet c inc c'.congestion x m t optRtt optUrg pc hpc hpcw
        (Or.inr (Or.inr hepS)) q5 avoid hi' hget' hss (by omega) (by rw [← hmax]; exact hy2) hocc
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
      intro i s n hi hget hss y hy1 hy2 hocc
      rcases hget_old hget with hns | ⟨hi', hget'⟩
      · exact absurd rfl (hns s n)
      have htake : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take i =
          tr.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi')]
      rw [htake] at hss
      exact adv_avoid_quiet c inc c'.congestion x m t optRtt optUrg pc hpc hpcw
        (Or.inr (Or.inr hepS)) (Or.inr f5) avoid hi' hget' hss (by omega)
        (by rw [← hmax]; exact hy2) hocc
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

theorem PartialAck.view_right {c d e : conn.Conn B E} (h : PartialAck c d)
    (hc : e.congestion = d.congestion) (k : e.send_cold = d.send_cold) : PartialAck c e := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  unfold PartialAck
  rw [hc]
  exact ⟨a1, a2, a3, a4, a5, a6, ColdKeep.trans a7 (ColdKeep.of_eq k),
    fun h => a8 ((congrArg (·.ep_partial) k).symm.trans h)⟩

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
    (hest : c.state = .Established)
    (view : ackView c' = ackView c2) (cold : c'.send_cold = c2.send_cold)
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
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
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
    env.cong hest hiu hgo hlift hadv range.2 hf env.cold hsum quiet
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
  · have pa : PartialAck c c' := PartialAck.view_right (part hp) vcong cold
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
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
      hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes
  obtain ⟨cold, agreed, hasAckWindow, lastAckWindow⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes
  exact adv_cong_sync_of_ack_view_fast lwB lwE env hm hseg hack hgo hest view cold
    agreed hasAckWindow lastAckWindow hiu hact hlift hadv huna' hf quiet hsaved

#print axioms adv_cong_sync_slice_fast

end FastCongSlice

end TcpLayerTopDataGeneralGoAdvCongCc
