import TcpLayerTopDataGeneralGoAdvReact
import TcpLayerTopDataGeneralGoSameAckFields

/-! # The congestion state an advancing ACK leaves (`TcpLayerTopDataGeneralGoAdvCong`)

The ACK check of the advancing slice (`arrive_ack_with`, SND.UNA < `ack` ≤
SND.MAX) moves the congestion state through `advance_una_inner`. Outside fast
recovery, with Reno, with ECN off and no previous loss window, both of its
paths (the hot one through `congestion.open_ack`, and the cold one through
`advance_una_cold` and `congestion.new_ack`, which is `open_ack` outside fast
recovery) leave the congestion state `congestion.open_ack` gives
(RFC 5681 section 3.1), and the cold send state as it was.

* `OpenAck`, `open_ack_step`: what `congestion.open_ack` leaves: the
  duplicate count cleared, recovery off, ssthresh, SMSS and `recover` kept,
  cwnd grown by at most SMSS, and `round_end` kept (cwnd kept too in
  congestion avoidance) or moved to SND.NXT once SND.UNA passed it.
* `advance_una_inner_open`: the readback of `advance_una_inner` on that
  slice.
* `adv_open_congestion`: the readback through `arrive_ack_with`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCong

open TcpLayerArrive (ok_inj bind_ok_inv)

/-! ## `congestion.open_ack` -/

/-- What `congestion.open_ack` leaves of the congestion state `od` for an ACK
that moves SND.UNA from `una`, with SND.NXT at `next`. -/
def OpenAck (od nw : congestion.Congestion) (una next : Nat) : Prop :=
  nw = { od with
    cwnd := nw.cwnd
    duplicate_acks := 0#u64
    recovery := .None
    round_end := nw.round_end } ∧
  od.cwnd.val ≤ nw.cwnd.val ∧ nw.cwnd.val ≤ od.cwnd.val + od.mss.val ∧
  ((nw.round_end = od.round_end ∧ (od.ssthresh.val ≤ od.cwnd.val → nw.cwnd = od.cwnd)) ∨
    (nw.round_end.val = next ∧ od.round_end.val ≤ una))

theorem open_ack_step {c c' : congestion.Congestion} {bytes una next : U64}
    (h : congestion.open_ack c bytes una next = ok c') : OpenAck c c' una.val next.val := by
  unfold congestion.open_ack at h
  have hsat : ∀ y : U64, y.val ≤ c.mss.val →
      c.cwnd.val ≤ (core.num.U64.saturating_add c.cwnd y).val ∧
      (core.num.U64.saturating_add c.cwnd y).val ≤ c.cwnd.val + c.mss.val := by
    intro y hy
    rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataTick.u64_scalar_max_val]
    have hx : c.cwnd.val < 2 ^ 64 := c.cwnd.bv.isLt
    omega
  by_cases h0 : bytes = 0#u64
  · simp only [h0, ↓reduceIte] at h
    rw [← ok_inj h]
    exact ⟨rfl, Nat.le_refl _, Nat.le_add_right _ _, Or.inl ⟨rfl, fun _ => rfl⟩⟩
  simp only [h0, ↓reduceIte] at h
  by_cases hss : c.cwnd < c.ssthresh
  · simp only [hss, ↓reduceIte] at h
    obtain ⟨i, hi, hiv⟩ := TcpLayerTopDataUser.min64_spec bytes c.mss
    simp only [hi, lift, bind_ok] at h
    rw [← ok_inj h]
    obtain ⟨h1, h2⟩ := hsat i (by omega)
    have hss' : c.cwnd.val < c.ssthresh.val := hss
    exact ⟨rfl, h1, h2, Or.inl ⟨rfl, fun h => absurd h (by omega)⟩⟩
  simp only [hss, ↓reduceIte] at h
  by_cases hrd : una < c.round_end
  · simp only [hrd, ↓reduceIte] at h
    rw [← ok_inj h]
    exact ⟨rfl, Nat.le_refl _, Nat.le_add_right _ _, Or.inl ⟨rfl, fun _ => rfl⟩⟩
  simp only [hrd, ↓reduceIte] at h
  obtain ⟨i, hi, hiv⟩ := TcpLayerTopDataUser.min64_spec bytes c.mss
  simp only [hi, lift, bind_ok] at h
  rw [← ok_inj h]
  obtain ⟨h1, h2⟩ := hsat i (by omega)
  have hrd' : ¬ una.val < c.round_end.val := hrd
  exact ⟨rfl, h1, h2, Or.inr ⟨rfl, by omega⟩⟩

#print axioms open_ack_step

/-! ## `advance_una_inner` outside fast recovery, with Reno -/

section Inner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

/-- The congestion state and the cold send state of `d` are those of `x`. -/
def CcKeep (x d : conn.Conn B E) : Prop :=
  d.congestion = x.congestion ∧ d.send_cold = x.send_cold

theorem CcKeep.refl (x : conn.Conn B E) : CcKeep x x := ⟨rfl, rfl⟩

theorem CcKeep.trans {x y z : conn.Conn B E} (h1 : CcKeep x y) (h2 : CcKeep y z) : CcKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem set_retransmit_cc {x d : conn.Conn B E} {t : U64}
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) : CcKeep x d := by
  obtain ⟨tm, hrun, -⟩ := TcpLayerTopDataArriveAck.conn_set_retransmit_spec iR iM eR eM x t
  rw [hrun] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

theorem refresh_cold_mask_cc {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : CcKeep x d := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  exact ⟨rfl, rfl⟩

theorem sample_from_ack_cc {x d : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    CcKeep x d ∧ d.send = x.send ∧ d.cc = x.cc := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · unfold arrive.Conn.sample_karn at h
      split at h
      · rw [← ok_inj h]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · simp only [↓reduceIte] at h
    cases hs : stamps with
    | none => rw [hs] at h; dsimp only at h; rw [← ok_inj h]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | some p =>
      obtain ⟨v, echo⟩ := p
      rw [hs] at h; dsimp only at h
      unfold arrive.Conn.sample at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · rw [← ok_inj h]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem congestion_eta_recovery (c : congestion.Congestion) :
    ({ c with recovery := c.recovery } : congestion.Congestion) = c := rfl

/-- `advance_una_cold` without ECN-Echo, outside fast recovery, with Reno and
no previous loss window: the congestion state `congestion.new_ack` gives
(`open_ack` outside fast recovery), and the cold send state's loss fields
kept. -/
theorem advance_una_cold_open {x d : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps false = ok d)
    (hreno : x.cc.algorithm = .Reno) (hnf : x.congestion.recovery ≠ .Fast)
    (hprev : x.send_cold.prev_loss_end = 0#u64) :
    ∃ cg, congestion.open_ack x.congestion acked una x.send.max = ok cg ∧
      d.congestion = cg ∧ ColdKeep x d := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨tws, b1⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  obtain ⟨hk1, hs1, hc1⟩ := sample_from_ack_cc hx1
  have hrec1 : x1.congestion.recovery = x.congestion.recovery := by rw [hk1.1]
  obtain ⟨⟨r1, wf⟩, hr1, h⟩ := bind_ok_inv h
  have hwf : wf = false ∧ r1 = x.congestion.recovery := by
    rw [← hrec1]
    revert hr1
    cases hk : x1.congestion.recovery <;> intro hr1
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
    · rw [hrec1] at hk; exact absurd hk hnf
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
  obtain ⟨rfl, rfl⟩ := hwf
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨x3, hx3, h⟩ := bind_ok_inv h
  have hcc1 : x1.cc.algorithm = .Reno := by rw [hc1]; exact hreno
  rw [hcc1] at hx3
  simp only at hx3
  obtain ⟨y3, hy3, hx3⟩ := bind_ok_inv hx3
  have hx3e : x3 = y3 := (ok_inj hx3).symm
  obtain ⟨cg, hcg, hy3⟩ := bind_ok_inv hy3
  rw [hx3e, ← ok_inj hy3] at h
  -- the previous loss window stays empty
  have hpl : x1.send_cold.prev_loss_end = 0#u64 := by rw [hk1.2]; exact hprev
  simp only [hpl, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok] at h
  have hd := refresh_cold_mask_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
  refine ⟨cg, ?_, ?_, ?_⟩
  · unfold congestion.new_ack at hcg
    rw [hk1.1, hs1] at hcg
    revert hcg
    cases hk : x.congestion.recovery
    · intro hcg
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hcg
      rw [← hk] at hcg; exact hcg
    · exact absurd hk hnf
    · intro hcg
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hcg
      rw [← hk] at hcg; exact hcg
  · rw [hd.1]
  · unfold ColdKeep
    rw [hd.2]
    simp only
    rw [hk1.2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, by rw [hprev]⟩

#print axioms advance_una_cold_open

/-- `advance_una_inner` without ECN-Echo, outside fast recovery, with Reno and
no previous loss window: on either path (cold mask's `COLD_RX` set or not),
the congestion state `congestion.open_ack` gives for the octets acknowledged,
SND.UNA before the ACK and SND.MAX, and the cold send state's loss fields
kept. -/
theorem advance_una_inner_open {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps false = ok d)
    (hreno : x.cc.algorithm = .Reno) (hnf : x.congestion.recovery ≠ .Fast)
    (hprev : x.send_cold.prev_loss_end = 0#u64) :
    ∃ bytes cg, congestion.open_ack x.congestion bytes x.send.una x.send.max = ok cg ∧
      d.congestion = cg ∧ ColdKeep x d := by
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
  have hy1 : CcKeep x y ∧ y.cc = x.cc ∧ y.send.max = x.send.max := by
    split at hy
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      rw [← ok_inj hy]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · rw [← ok_inj hy]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : ∃ cg, congestion.open_ack x.congestion acked x.send.una x.send.max = ok cg ∧
      x1.congestion = cg ∧ ColdKeep x x1 := by
    split at hx1
    · obtain ⟨cg, hcg, hc, hk⟩ := advance_una_cold_open hx1 (by rw [hy1.2.1]; exact hreno)
        (by rw [hy1.1.1]; exact hnf) (by rw [hy1.1.2]; exact hprev)
      rw [hy1.1.1, hy1.2.2] at hcg
      exact ⟨cg, hcg, hc, ColdKeep.trans (ColdKeep.of_eq hy1.1.2) hk⟩
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      obtain ⟨hk2, hs2, -⟩ := sample_from_ack_cc hx2
      obtain ⟨⟨r1, b⟩, hr, hx1⟩ := bind_ok_inv hx1
      have hrec2 : x2.congestion.recovery = x.congestion.recovery := by
        rw [hk2.1, hy1.1.1]
      have hb : b = false ∧ r1 = x.congestion.recovery := by
        rw [← hrec2]
        revert hr
        cases hk : x2.congestion.recovery <;> intro hr
        · exact ⟨(Prod.mk.inj (ok_inj hr)).2.symm, (Prod.mk.inj (ok_inj hr)).1.symm⟩
        · rw [hrec2] at hk; exact absurd hk hnf
        · exact ⟨(Prod.mk.inj (ok_inj hr)).2.symm, (Prod.mk.inj (ok_inj hr)).1.symm⟩
      obtain ⟨rfl, rfl⟩ := hb
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hx1
      obtain ⟨cg, hcg, hx1⟩ := bind_ok_inv hx1
      rw [← ok_inj hx1]
      refine ⟨cg, ?_, rfl, ColdKeep.of_eq ?_⟩
      · rw [hk2.1, hs2, hy1.1.1, hy1.2.2] at hcg
        exact hcg
      · show x2.send_cold = x.send_cold
        rw [hk2.2, hy1.1.2]
  obtain ⟨cg, hcg, hc1, hk1⟩ := h1
  refine ⟨acked, cg, hcg, ?_⟩
  -- the timers and flags after the congestion step keep the congestion and cold send state
  have hfin : CcKeep x1 d := by
    split at h
    · split at h
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        rw [← ok_inj h]
        have k := set_retransmit_cc hx2; exact ⟨k.1, k.2⟩
      · split at h
        · split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
              rw [← ok_inj h]
              have k := set_retransmit_cc hx2; exact ⟨k.1, k.2⟩
            · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
          · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          rw [← ok_inj h]
          have k := set_retransmit_cc hx2; exact ⟨k.1, k.2⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      have h2 : CcKeep x1 x2 := by
        split at hx2
        · have k := set_retransmit_cc hx2; exact ⟨k.1, k.2⟩
        · split at hx2
          · split at hx2
            · have k := set_retransmit_cc hx2; exact ⟨k.1, k.2⟩
            · split at hx2
              · have k := set_retransmit_cc hx2; exact ⟨k.1, k.2⟩
              · rw [← ok_inj hx2]; exact ⟨rfl, rfl⟩
          · have k := set_retransmit_cc hx2; exact ⟨k.1, k.2⟩
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h <;> (rw [← ok_inj h]; exact h2)
  refine ⟨hfin.1.trans hc1, ColdKeep.trans hk1 (ColdKeep.of_eq hfin.2)⟩

#print axioms advance_una_inner_open

/-! ## The ACK check of the advancing slice -/

theorem update_window_scaled_cc {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) : CcKeep x d := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl⟩)

theorem zwp_acked_cc {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) : CcKeep x d := by
  obtain ⟨cm, hrun, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

theorem take_window_cc {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) : CcKeep x d := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · have k := zwp_acked_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h; exact a1.trans ⟨k.1, k.2⟩
    · rw [← ok_inj h]; exact a1
  · rw [← ok_inj h]; exact a1

theorem after_ack_est {x d : conn.Conn B E} {st : arrive.Step}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) (hst : x.state = .Established) :
    d = x := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨-, -, -, other⟩ := hfa hf
    exact (other (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h)
      (by rw [hst]; intro h; cases h)).2
  · exact (hnot hf).2

/-- The congestion state the ACK check leaves on an ESTABLISHED row whose
SYN is acknowledged, for an ACK that advances SND.UNA to `ack` ≤ SND.MAX,
outside fast recovery, with Reno, ECN off and no previous loss window:
`congestion.open_ack` of the row's congestion state for the octets
acknowledged, with SND.UNA and SND.MAX before the ACK; the cold send state's
loss fields are kept. Read from the translated `arrive_ack_with`. -/
theorem adv_open_congestion (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hreno : c.cc.algorithm = .Reno) (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off) (hprev : c.send_cold.prev_loss_end = 0#u64) :
    ∃ bytes cg, congestion.open_ack c.congestion bytes c.send.una c.send.max = ok cg ∧
      c2.congestion = cg ∧ ColdKeep c c2 := by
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
  rw [hest] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨self1, h1, hgo⟩ := bind_ok_inv hgo
  have hself1 : self1.congestion = c.congestion ∧ self1.send_cold = c.send_cold ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.cc = c.cc ∧
      self1.state = .Established ∧ self1.agreed.ecn = c.agreed.ecn := by
    split at h1
    · obtain ⟨sk, cm, hrun, -⟩ := TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec
        iR iM eR eM lwE
        ({ c with
            state := conn.State.Established, agreed := { c.agreed with sack := c.agreed.sack },
            send := { c.send with max_window := mw } } : conn.Conn B E) sack sack_len hsacked hlim
      rw [hrun] at h1
      rw [← ok_inj h1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hb2 : e = .Off ∧ b2 = false := by
    rw [hself1.2.2.2.2.2.2, hecn] at he
    exact ⟨(Prod.mk.inj (ok_inj he)).1.symm, (Prod.mk.inj (ok_inj he)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hb2
  obtain ⟨b3, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h2
  have hs2 := ok_inj h2
  subst hs2
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hadv3 : ((self1.send.una < ack) && (ack <= self1.send.max)) = true := by
    rw [hself1.2.2.1, hself1.2.2.2.1]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte, Bool.false_and] at h3
  obtain ⟨bytes, cg, hcg, hc3, hk3⟩ := advance_una_inner_open (iR := iR) (iM := iM) (eR := eR) (eM := eM) h3
    (by rw [hself1.2.2.2.2.1]; exact hreno) (by rw [hself1.1]; exact hnf)
    (by rw [hself1.2.1]; exact hprev)
  have hst3 : self3.state = .Established := by
    rw [(TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3).2.1]
    exact hself1.2.2.2.2.2.1
  -- the rest of the ACK check keeps the congestion and cold send state
  have hrest : CcKeep self3 c2 := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have s4 : self4.state = .Established := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        rw [(TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1]; exact hst3
      · rw [← ok_inj h4]; exact hst3
    have e4 : CcKeep self3 self4 := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        have k := take_window_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h4; exact ⟨k.1, k.2⟩
      · rw [← ok_inj h4]; exact ⟨rfl, rfl⟩
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : CcKeep self4 self5 := by
      split at h5
      · have k := zwp_acked_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h5; exact ⟨k.1, k.2⟩
      · rw [← ok_inj h5]; exact ⟨rfl, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : CcKeep self5 self6 ∧ self6.state = self5.state := by
      split at h6
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨⟨rfl, rfl⟩, rfl⟩
      · rw [← ok_inj h6]; exact ⟨⟨rfl, rfl⟩, rfl⟩
    have s5 : self5.state = .Established := by
      split at h5
      · rw [(TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1]; exact s4
      · rw [← ok_inj h5]; exact s4
    rw [after_ack_est hgo (by rw [e6.2]; exact s5)]
    exact (e4.trans e5).trans e6.1
  refine ⟨bytes, cg, ?_, hrest.1.trans hc3, ?_⟩
  · rw [hself1.1, hself1.2.2.1, hself1.2.2.2.1] at hcg
    exact hcg
  · exact (ColdKeep.of_eq hself1.2.1).trans (hk3.trans (ColdKeep.of_eq hrest.2))

#print axioms adv_open_congestion

end Inner

/-! ## The congestion record of an advancing ACK outside fast recovery -/

section Record

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataProcBurst (optEntry)

/-- The receive's own entries before its congestion record: an RTT sample and
an urgent report. -/
def headEs {M : Type} (t : Nat) (optRtt optUrg : Option Nat) : List (Entry M) :=
  optEntry optRtt (Entry.rtt t) ++ optEntry optUrg (fun n => Entry.report t (.urgent n))

theorem headEs_react {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    ∀ e ∈ (headEs t optRtt optUrg : List (Entry M)), e.isReaction = true := by
  intro e he
  simp only [headEs, List.mem_append] at he
  rcases he with he | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r => simp only [optEntry, List.mem_singleton] at he; rw [he]; rfl
  · cases optUrg with
    | none => simp [optEntry] at he
    | some n => simp only [optEntry, List.mem_singleton] at he; rw [he]; rfl

theorem headEs_noCong {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    (headEs t optRtt optUrg : List (Entry M)).any Entry.isCongestion = false := by
  simp only [headEs, List.any_append]
  cases optRtt <;> cases optUrg <;> rfl

theorem congestionNow_append_noCong {M : Type} (tr es : List (Entry M))
    (hes : ∀ e ∈ es, ∀ t c, e ≠ .congestion t c) :
    congestionNow (tr ++ es) = congestionNow tr := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    rw [← List.append_assoc, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
      (hes e (List.mem_append_right _ (List.mem_singleton_self e)))]
    exact ih (fun e' he' => hes e' (List.mem_append_left _ he'))

theorem congestionNow_head {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) (t : Nat)
    (optRtt optUrg : Option Nat) :
    congestionNow (tr ++ Entry.received x m :: headEs t optRtt optUrg) = congestionNow tr := by
  rw [show tr ++ Entry.received x m :: headEs t optRtt optUrg =
    (tr ++ [Entry.received x m]) ++ headEs t optRtt optUrg by simp,
    congestionNow_append_noCong, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong]
  · intro t c h; cases h
  · intro e he t' c h
    subst h
    have := headEs_noCong (M := M) t optRtt optUrg
    rw [List.any_eq_false] at this
    exact absurd rfl (this _ he)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The congestion record `cv` of the state `nw` that `congestion.open_ack`
leaves of the row's state, after the processed advancing ACK `x` and the
receive's RTT sample and urgent report: `CongestionStepOk` (RFC 5681 section
3.1: outside fast recovery and a loss episode, cwnd grows by at most SMSS and
ssthresh is kept), its SMSS within the send MSS, and cwnd at most the previous
record's plus SMSS (the bound a record after a repaired loss needs). Also:
the old log is neither in fast recovery nor in a loss episode. -/
theorem adv_open_record {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (net : Network) {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    {una next : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hpeer : (peerSyn inc.proto).isSome = true) (hsyn : x.seg.header.flags.syn = false)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hopen : OpenAck c.congestion nw una next) :
    let cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩
    let tr3 := entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg
    CongestionStepOk inc.agreed tr3 (congestionNow tr3) cv ∧
      cv.smss ≤ sendMssNow net.version inc.agreed (proj (entries inc.log) ++ [Event.received x]) ∧
      (∀ pc, congestionNow tr3 = some pc → cv.cwnd ≤ pc.cwnd + cv.smss) ∧
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none := by
  intro cv tr3
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, o2, o3, -, -, o6, -⟩ := hm.cong_sync hft hestL
  have hnot : ¬ (inRecovery inc.agreed (entries inc.log) = true ∨
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) := fun h => hnf (o6.mpr h)
  have hrec : inRecovery inc.agreed (entries inc.log) = false := by
    cases h : inRecovery inc.agreed (entries inc.log)
    · rfl
    · exact absurd (Or.inl h) hnot
  have hep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1
    · rfl
    · exact absurd (Or.inr (by rw [h]; rfl)) hnot
  obtain ⟨heq, -, hgrow, -⟩ := hopen
  have hss : nw.ssthresh = c.congestion.ssthresh := by rw [heq]
  have hms : nw.mss = c.congestion.mss := by rw [heq]
  have hnow : congestionNow tr3 = some pc := by
    show congestionNow (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg) = _
    rw [congestionNow_head]; exact hpc
  have hcw : cv.cwnd ≤ pc.cwnd + cv.smss := by
    show nw.cwnd.val ≤ pc.cwnd + nw.mss.val
    rw [hpcw, hms]; exact hgrow
  refine ⟨?_, ?_, ?_, hrec, hep⟩
  · rw [hnow]
    exact TcpLayerTopDataProcTail.congestionStepOk_of_open_ack (headEs_react _ _ _)
      (headEs_noCong _ _ _) hnew hep hrec
      (by show nw.ssthresh.val ≤ pc.ssthresh; rw [hss, hpss])
      ⟨fun _ => hcw, fun _ _ => hcw⟩
  · have hps : (peerSyn (proj (entries inc.log) ++ [Event.received x])).isSome = true := by
      rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed _ x hsyn).1]
      exact hpeer
    show nw.mss.val ≤ _
    unfold sendMssNow
    rw [hps]
    simp only [↓reduceIte]
    rw [hms]
    omega
  · intro pc' hpc'
    rw [hnow] at hpc'
    obtain rfl := Option.some.inj hpc'
    exact hcw

#print axioms adv_open_record

end Record

/-! ## The congestion-avoidance budget of the segments an advancing ACK acknowledges -/

section CaAcked

open TcpProtoSpec

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- A sum over the entries after send `i` grows when each term does; the
two filters agree below the log's length. -/
theorem sum_filter_le (L i : Nat) (F G : Nat → Nat) (h : ∀ k, F k ≤ G k) :
    (((List.range L).filter (fun k => decide (i < k))).map F).sum ≤
      (((List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1))).map G).sum := by
  have hfil : (List.range L).filter (fun k => decide (i < k)) =
      (List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1)) := by
    apply List.filter_congr
    intro k hk
    rw [List.mem_range] at hk
    simp only [decide_eq_decide]
    omega
  rw [hfil]
  exact sum_map_le _ F G (fun k _ => h k)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The first clause of `AdvReactionOk`: for every segment the ACK newly
acknowledges, the congestion-avoidance growth recorded since its send is at
most the largest SMSS recorded since (RFC 5681 section 3.1, "cwnd MUST NOT be
increased by more than SMSS bytes per RTT"). From the row's
`rowAvoidanceHistory`. -/
theorem adv_ca_acked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {x : Rx}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    let a := inc.agreed
    let tr := entries inc.log
    ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
        lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
      (((List.range tr.length).filter (fun k => decide (i < k))).map fun k =>
        match tr[k]?, congestionNow (tr.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr.take k) = true
          then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange tr i (tr.length - 1) := by
  intro a tr i s n hi hget hss hy
  obtain ⟨y, hocc, hout, -⟩ := hy
  have hproj : proj tr = inc.proto := rfl
  rw [hproj] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, avoid⟩ := hm.cong_sync hft hestL
  have hw := avoid i s n hi hget hss yN h1 h2 hocc
  dsimp only at hw
  obtain ⟨hz, hb⟩ := hw
  by_cases hr : c.congestion.round_end.val ≤ yN
  · refine Nat.le_trans (sum_filter_le tr.length i _ _ ?_)
      (Nat.le_trans (Nat.le_of_eq (hz hr)) (Nat.zero_le _))
    intro k
    generalize congestionNow (tr.take k) = q
    generalize tr[k]? = o
    rcases o with _ | e
    · exact Nat.zero_le _
    · cases e <;> try exact Nat.zero_le _
      rcases q with _ | pc
      · exact Nat.zero_le _
      · dsimp only
        split_ifs with hp hq
        · exact Nat.le_refl _
        · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
        · exact Nat.zero_le _
        · exact Nat.zero_le _
  · refine Nat.le_trans (sum_filter_le tr.length i _ _ ?_) (hb (by omega))
    intro k
    generalize congestionNow (tr.take k) = q
    generalize tr[k]? = o
    rcases o with _ | e
    · exact Nat.zero_le _
    · cases e <;> try exact Nat.zero_le _
      rcases q with _ | pc
      · exact Nat.zero_le _
      · dsimp only
        split_ifs with hp hq
        · exact Nat.le_refl _
        · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
        · exact Nat.zero_le _
        · exact Nat.zero_le _

#print axioms adv_ca_acked

end CaAcked

end TcpLayerTopDataGeneralGoAdvCong
