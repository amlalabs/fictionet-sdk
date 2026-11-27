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
  d.congestion = x.congestion ∧ d.send_cold = x.send_cold ∧ d.ecn = x.ecn

theorem CcKeep.refl (x : conn.Conn B E) : CcKeep x x := ⟨rfl, rfl, rfl⟩

theorem CcKeep.trans {x y z : conn.Conn B E} (h1 : CcKeep x y) (h2 : CcKeep y z) : CcKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem set_retransmit_cc {x d : conn.Conn B E} {t : U64}
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) : CcKeep x d := by
  obtain ⟨tm, hrun, -⟩ := TcpLayerTopDataArriveAck.conn_set_retransmit_spec iR iM eR eM x t
  rw [hrun] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem refresh_cold_mask_cc {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : CcKeep x d := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  exact ⟨rfl, rfl, rfl⟩

theorem sample_from_ack_cc {x d : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    CcKeep x d ∧ d.send = x.send ∧ d.settings = x.settings := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · unfold arrive.Conn.sample_karn at h
      split at h
      · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · simp only [↓reduceIte] at h
    cases hs : stamps with
    | none => rw [hs] at h; dsimp only at h; rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    | some p =>
      obtain ⟨v, echo⟩ := p
      rw [hs] at h; dsimp only at h
      unfold arrive.Conn.sample at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem congestion_eta_recovery (c : congestion.Congestion) :
    ({ c with recovery := c.recovery } : congestion.Congestion) = c := rfl

/-- `advance_una_cold` without ECN-Echo, outside fast recovery, with Reno and
no previous loss window: the congestion state `congestion.new_ack` gives
(`open_ack` outside fast recovery), and the cold send state's loss fields
kept. -/
theorem advance_una_cold_open {x d : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps false = ok d)
    (hreno : x.settings.algorithm = .Reno) (hnf : x.congestion.recovery ≠ .Fast)
    (hprev : x.send_cold.prev_loss_end = 0#u64) :
    ∃ cg, congestion.open_ack x.congestion acked una x.send.max = ok cg ∧
      d.congestion = cg ∧ ColdKeep x d ∧ d.ecn = x.ecn := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFrame : cleared.congestion = x.congestion ∧ cleared.send = x.send ∧
      cleared.settings = x.settings ∧ ColdKeep x cleared ∧ cleared.ecn = x.ecn := by
    unfold conn.Conn.clear_limited_transmit at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;>
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨clearCong, clearSend, clearSettings, clearCold, clearEcn⟩ := clearFrame
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨tws, b1⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  obtain ⟨hk1, hs1, hc1⟩ := sample_from_ack_cc hx1
  have cong : x1.congestion = x.congestion := hk1.1.trans clearCong
  have send : x1.send = x.send := hs1.trans clearSend
  have settings : x1.settings = x.settings := hc1.trans clearSettings
  have ecn : x1.ecn = x.ecn := hk1.2.2.trans clearEcn
  have cold : ColdKeep x x1 := by
    obtain ⟨flight, budget, first, last, start, finish⟩ := clearCold
    unfold ColdKeep
    rw [hk1.2.1]
    exact ⟨flight, budget, first, last, start, finish⟩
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
  have hcc1 : x1.settings.algorithm = .Reno := by rw [settings]; exact hreno
  rw [hcc1] at hx3
  simp only at hx3
  obtain ⟨y3, hy3, hx3⟩ := bind_ok_inv hx3
  have hx3e : x3 = y3 := (ok_inj hx3).symm
  obtain ⟨cg, hcg, hy3⟩ := bind_ok_inv hy3
  rw [hx3e, ← ok_inj hy3] at h
  -- the previous loss window stays empty
  have hpl : x1.send_cold.prev_loss_end = 0#u64 := cold.2.2.2.2.2.trans hprev
  simp only [hpl, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok] at h
  have hd := refresh_cold_mask_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
  refine ⟨cg, ?_, ?_, ?_, hd.2.2.trans ecn⟩
  · change congestion.new_ack x1.congestion acked una ack x1.send.max = ok cg at hcg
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
  · rw [hd.1]
  · unfold ColdKeep
    rw [hd.2.1]
    simp only
    obtain ⟨flight, budget, first, last, start, _⟩ := cold
    exact ⟨flight, budget, first, last, start, hprev.symm⟩

#print axioms advance_una_cold_open

/-- `advance_una_inner` without ECN-Echo, outside fast recovery, with Reno and
no previous loss window: on either path (cold mask's `COLD_RX` set or not),
the congestion state `congestion.open_ack` gives for the octets acknowledged,
SND.UNA before the ACK and SND.MAX, and the cold send state's loss fields
kept. -/
theorem advance_una_inner_open {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps false = ok d)
    (hreno : x.settings.algorithm = .Reno) (hnf : x.congestion.recovery ≠ .Fast)
    (hprev : x.send_cold.prev_loss_end = 0#u64) :
    ∃ bytes cg, congestion.open_ack x.congestion bytes x.send.una x.send.max = ok cg ∧
      d.congestion = cg ∧ ColdKeep x d ∧ d.ecn = x.ecn := by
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
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      rw [← ok_inj hy]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    · rw [← ok_inj hy]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : ∃ cg, congestion.open_ack x.congestion acked x.send.una x.send.max = ok cg ∧
      x1.congestion = cg ∧ ColdKeep x x1 ∧ x1.ecn = x.ecn := by
    split at hx1
    · obtain ⟨cg, hcg, hc, hk, he⟩ := advance_una_cold_open hx1 (by rw [hy1.2.1]; exact hreno)
        (by rw [hy1.1.1]; exact hnf) (by rw [hy1.1.2.1]; exact hprev)
      rw [hy1.1.1, hy1.2.2] at hcg
      exact ⟨cg, hcg, hc, ColdKeep.trans (ColdKeep.of_eq hy1.1.2.1) hk, he.trans hy1.1.2.2⟩
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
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
      refine ⟨cg, ?_, rfl, ColdKeep.of_eq ?_, hk2.2.2.trans hy1.1.2.2⟩
      · change congestion.open_ack x2.congestion acked x.send.una x2.send.max = ok cg at hcg
        rw [hk2.1, hs2, hy1.1.1, hy1.2.2] at hcg
        exact hcg
      · show x2.send_cold = x.send_cold
        rw [hk2.2.1, hy1.1.2.1]
  obtain ⟨cg, hcg, hc1, hk1, he1⟩ := h1
  refine ⟨acked, cg, hcg, ?_⟩
  let frame := fun row : conn.Conn B E =>
    row.congestion = x1.congestion ∧ ColdKeep x1 row ∧ row.ecn = x1.ecn
  have retime {before after : conn.Conn B E} {at_ : U64}
      (run : conn.Conn.set_retransmit iR iM eR eM before at_ = ok after)
      (prior : frame before) : frame after := by
    have timer := set_retransmit_cc run
    exact ⟨timer.1.trans prior.1, prior.2.1.trans (ColdKeep.of_eq timer.2.1),
      timer.2.2.trans prior.2.2⟩
  have hfin : frame d := by
    split at h
    · split at h
      · obtain ⟨after, timer, done⟩ := bind_ok_inv h
        rw [← ok_inj done]
        exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨after, timer, done⟩ := bind_ok_inv h
            rw [← ok_inj done]
            exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          · rw [← ok_inj h]
            exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        · obtain ⟨after, timer, done⟩ := bind_ok_inv h
          rw [← ok_inj done]
          exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨after, timer, done⟩ := bind_ok_inv h
      have timed : frame after := by
        split at timer
        · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        · split at timer
          · split at timer
            · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
            · split at timer
              · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
              · rw [← ok_inj timer]
                exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      obtain ⟨_, _, done⟩ := bind_ok_inv done
      split at done <;> (rw [← ok_inj done]; exact timed)
  exact ⟨hfin.1.trans hc1, hk1.trans hfin.2.1, hfin.2.2.trans he1⟩

#print axioms advance_una_inner_open

/-! ## The ACK check of the advancing slice -/

theorem update_window_scaled_cc {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) : CcKeep x d := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩)

theorem zwp_acked_cc {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) : CcKeep x d := by
  obtain ⟨cm, hrun, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem take_window_cc {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) : CcKeep x d := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · have k := zwp_acked_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h; exact a1.trans ⟨k.1, k.2.1, k.2.2⟩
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
    exact (other (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)).2
  · exact (hnot hf).2

/-- The advancing Reno ACK first applies `open_ack` to the acknowledged
octets. The subsequent SACK check either keeps that row or enters recovery
from the scoreboard. Window and timer processing preserve the selected
congestion state and cold send fields. -/
theorem adv_ack_congestion_cases (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hreno : c.settings.algorithm = .Reno) (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off) (hprev : c.send_cold.prev_loss_end = 0#u64) :
    ∃ (bytes : U64) (cg : congestion.Congestion) (beforeEntry afterEntry : conn.Conn B E),
      congestion.open_ack c.congestion bytes c.send.una c.send.max = ok cg ∧
      beforeEntry.congestion = cg ∧ ColdKeep c beforeEntry ∧ beforeEntry.ecn = c.ecn ∧
      beforeEntry.send.una = ack ∧ afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      (afterEntry = beforeEntry ∨
        (arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry false = ok afterEntry ∧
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
      self1.state = .Established ∧ self1.agreed.ecn = c.agreed.ecn ∧ self1.ecn = c.ecn := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      obtain ⟨learned', sk, segments, mask, hrun, _, _, _, _⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.state := conn.State.Established,
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw } } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1Cong, s1Cold, s1Una, s1Max, s1Settings, s1State, s1Ecn, s1Echo⟩ := hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hb2 : e = .Off ∧ b2 = false := by
    rw [show self1.incarnation.agreed.ecn = .Off from s1Ecn.trans hecn] at he
    exact ⟨(Prod.mk.inj (ok_inj he)).1.symm, (Prod.mk.inj (ok_inj he)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hb2
  obtain ⟨b3, -, hgo⟩ := bind_ok_inv hgo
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
  obtain ⟨bytes, cg, hcg, hc3, hk3, he3⟩ := advance_una_inner_open (iR := iR) (iM := iM) (eR := eR) (eM := eM) h3
    (by rw [s1Settings]; exact hreno) (by rw [s1Cong]; exact hnf)
    (s1Cold.2.2.2.2.2.trans hprev)
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have hst3 : self3.state = .Established := advanceFrame.2.1.trans s1State
  have entryMss : self3.congestion.mss.val ≤ 65535 := by
    rw [hc3, (open_ack_step hcg).1]
    exact s1Cong ▸ hmss
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  have entry : entered.state = self3.state ∧ entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
      (entered = self3 ∨
      (arrive.Conn.enter_sack_recovery iR iM eR eM self3 false = ok entered ∧
        TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
          self3 self3.sacked entered.congestion)) := by
    have keep (same : entered = self3) : entered.state = self3.state ∧
        entered.send = self3.send ∧ entered.sacked = self3.sacked ∧ (entered = self3 ∨
          (arrive.Conn.enter_sack_recovery iR iM eR eM self3 false = ok entered ∧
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
  refine ⟨bytes, cg, self3, entered, ?_, hc3, s1Cold.trans hk3, he3.trans s1Echo,
    advanceFrame.2.2, entry.2.1, hrest.2.trans entry.2.2.1, hrest.1, entry.2.2.2⟩
  rw [s1Cong, s1Una, s1Max] at hcg
  exact hcg

#print axioms adv_ack_congestion_cases

/-- The ordinary advancing Reno ACK with explicit evidence that the final row did not enter fast recovery. -/
theorem adv_open_congestion (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hreno : c.settings.algorithm = .Reno) (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    ∃ bytes cg, congestion.open_ack c.congestion bytes c.send.una c.send.max = ok cg ∧
      c2.congestion = cg ∧ ColdKeep c c2 ∧ c2.ecn = c.ecn := by
  obtain ⟨bytes, cg, beforeEntry, afterEntry, openAck, beforeCong, beforeCold, beforeEcn, _, _, _, tail,
    same | ⟨_, entered⟩⟩ :=
    adv_ack_congestion_cases lwE hsacked hlim hmss hest hiu hgo hlift hadv hle hreno hnf hecn hprev
  · subst afterEntry
    exact ⟨bytes, cg, openAck, tail.1.trans beforeCong,
      beforeCold.trans (ColdKeep.of_eq tail.2.1), tail.2.2.trans beforeEcn⟩
  · exact (quiet ((congrArg congestion.Congestion.recovery tail.1).trans entered.2.2.2.2.1)).elim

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
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    {una next : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcubic_off : cubicOn (entries inc.log) = false)
    (hopen : OpenAck c.congestion nw una next)
    (hcap : c.congestion.mss.val ≤ smssCap lcfg net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)) :
    let cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩
    let tr3 := entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg
    CongestionRecordOk lcfg net inc.agreed tr3 cv ∧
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
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hrec, hep⟩
  · rw [hnow]
    exact TcpLayerTopDataProcTail.congestionStepOk_of_open_ack (headEs_react _ _ _)
      (headEs_noCong _ _ _) hnew hep hrec
      (by show nw.ssthresh.val ≤ pc.ssthresh; rw [hss, hpss])
      hcw (by simp [hcubic_off])
  · change nw.mss.val ≤ _
    rwa [hms]
  · intro prior seen
    rw [hnow] at seen
    obtain rfl := Option.some.inj seen
    left
    change nw.mss.val ≤ pc.smss
    rw [hms, hpsm]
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

/-- The first clause of `AdvReactionOk`, in its words. -/
def CaAckedClause {Message : Type} (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Prop :=
  (∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    (((List.range tr.length).filter (fun k => decide (i < k))).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr.take k) = true then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i (tr.length - 1))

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
    CaAckedClause inc.agreed (entries inc.log) x := by
  unfold CaAckedClause
  intro i s n hi hget hss hy
  set tr := entries inc.log with htr
  obtain ⟨y, hocc, hout, -⟩ := hy
  have hproj : proj tr = inc.proto := rfl
  rw [hproj] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ := hm.cong_sync hft hestL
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

/-! ## `cong_sync` after an advancing ACK outside fast recovery -/

section CongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep sum_range_add foldl_max_range_add
  get_at_arrival get_after_arrival take_after_arrival index_split)

/-- The entries a receive makes beside its records: an RTT sample, a report, a
congestion record, `cwndReduced`. -/
def Neutral {M : Type} (e : Entry M) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t c, e = .congestion t c) ∨
    (∃ t rep, e = .report t rep) ∨ (∃ t, e = .wire (.cwndReduced t))

theorem headEs_neutral {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    ∀ e ∈ (headEs t optRtt optUrg : List (Entry M)), Neutral e := by
  intro e he
  simp only [headEs, List.mem_append] at he
  rcases he with he | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r => simp only [optEntry, List.mem_singleton] at he; exact Or.inl ⟨t, r, he⟩
  · cases optUrg with
    | none => simp [optEntry] at he
    | some n =>
      simp only [optEntry, List.mem_singleton] at he
      exact Or.inr (Or.inr (Or.inl ⟨t, _, he⟩))

theorem dupAcks_append_neutral {M : Type} (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, Neutral e) : dupAcks a (tr ++ rs) = dupAcks a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    exact TcpLayerTopCloseArriveOpenFinRfc.dupAcks_snoc_reaction a tr e (hrs e List.mem_cons_self)

theorem lossEpisode_append_neutral {M : Type} (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, Neutral e) : lossEpisode a (tr ++ rs) = lossEpisode a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    exact TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_reaction a tr e
      (hrs e List.mem_cons_self)

theorem rtoRecoveryPoint_append_neutral {M : Type} (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, Neutral e) : rtoRecoveryPoint a (tr ++ rs) = rtoRecoveryPoint a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    unfold rtoRecoveryPoint
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases hrs e List.mem_cons_self with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, rfl⟩ <;>
      rfl

/-- Entries a receive makes before its congestion record (an RTT sample, a
report) and the record itself. -/
def Quiet3 {M : Type} (e : Entry M) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t rep, e = .report t rep) ∨ (∃ t c, e = .congestion t c)

theorem Quiet3.neutral {M : Type} {e : Entry M} (h : Quiet3 e) : Neutral e := by
  rcases h with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩
  · exact Or.inl ⟨t, r, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨t, rep, rfl⟩))
  · exact Or.inr (Or.inl ⟨t, c, rfl⟩)

theorem headEs_quiet3 {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    ∀ e ∈ (headEs t optRtt optUrg : List (Entry M)), Quiet3 e ∧ ∀ t c, e ≠ .congestion t c := by
  intro e he
  simp only [headEs, List.mem_append] at he
  rcases he with he | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r =>
      simp only [optEntry, List.mem_singleton] at he
      subst he; exact ⟨Or.inl ⟨t, r, rfl⟩, fun _ _ h => by cases h⟩
  · cases optUrg with
    | none => simp [optEntry] at he
    | some n =>
      simp only [optEntry, List.mem_singleton] at he
      subst he; exact ⟨Or.inr (Or.inl ⟨t, _, rfl⟩), fun _ _ h => by cases h⟩

/-- An RTT sample and a report keep fast recovery as it was. -/
theorem inRecovery_append_headEs {M : Type} (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, Quiet3 e ∧ ∀ t c, e ≠ .congestion t c) :
    inRecovery a (tr ++ rs) = inRecovery a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    obtain ⟨hq, hnc⟩ := hrs e List.mem_cons_self
    rcases hq with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩
    · exact TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_nonCong_reaction a tr _
        (Or.inl ⟨t, r, rfl⟩)
    · exact TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_nonCong_reaction a tr _
        (Or.inr (Or.inl ⟨t, rep, rfl⟩))
    · exact absurd rfl (hnc t c)

theorem lastCall_append_noUser {M α : Type} (tr es : List (Entry M)) (f : UserCall → Option α)
    (hes : ∀ e ∈ es, ∀ t c, e ≠ .user t c) : lastCall (tr ++ es) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append, List.filterMap_eq_nil_iff.mpr ?_,
    List.nil_append]
  intro e he
  have hne := hes e (List.mem_reverse.mp he)
  cases e <;> first | rfl | exact absurd rfl (hne _ _)

theorem foldl_max_ge_mem (l : List Nat) (a v : Nat) (h : v ∈ l) : v ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases h
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : ∀ (l : List Nat) (b : Nat), b ≤ l.foldl max b := by
        intro l; induction l with
        | nil => intro b; exact Nat.le_refl _
        | cons z l ih' => intro b; exact Nat.le_trans (Nat.le_max_left b z) (ih' (max b z))
      exact Nat.le_trans (Nat.le_max_right a v) (this l (max a v))
    · exact ih (max a y) h

/-- `rowAvoidanceHistory` for one segment across a receive, its reactions and a
final congestion record at index `L0`: the sum over the new log is the old sum
(the entries before `n` are the old log's, those from `n` to `L0` add nothing)
plus the record's term. Either `round_end` is kept and the record adds nothing,
or the old sum was already zero (the segment is past the old `round_end`) and
the record's term is at most the new largest SMSS. -/
theorem avoid_tail (n L0 L i y re re' Mx Mx' : Nat) (F G : Nat → Nat) (hL : L = L0 + 1)
    (hi : i < n) (hn : n ≤ L0)
    (hFG : ∀ k < n, F k = G k) (hz : ∀ k, n ≤ k → k < L0 → F k = 0)
    (old : (re ≤ y → (((List.range n).filter (fun k => decide (i < k ∧ k ≤ n - 1))).map G).sum = 0) ∧
      (y < re → (((List.range n).filter (fun k => decide (i < k ∧ k ≤ n - 1))).map G).sum ≤ Mx))
    (hM : Mx ≤ Mx')
    (hcase : (re' = re ∧ F L0 = 0) ∨ (re ≤ y ∧ y < re' ∧ F L0 ≤ Mx')) :
    (re' ≤ y → (((List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1))).map F).sum = 0) ∧
      (y < re' → (((List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1))).map F).sum ≤
        Mx') := by
  subst hL
  obtain ⟨m, rfl⟩ : ∃ m, L0 = n + m := ⟨L0 - n, by omega⟩
  have hsplit : (((List.range (n + m + 1)).filter
      (fun k => decide (i < k ∧ k ≤ n + m + 1 - 1))).map F).sum =
      (((List.range n).filter (fun k => decide (i < k ∧ k ≤ n - 1))).map G).sum + F (n + m) := by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
    have hlast : ([n + m].filter (fun k => decide (i < k ∧ k ≤ n + m + 1 - 1))) = [n + m] := by
      rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega), List.filter_nil]
    rw [hlast, List.map_singleton, List.sum_singleton]
    congr 1
    exact sum_range_add n m _ _ F G (fun k hk => by simp only [decide_eq_decide]; omega) hFG
      (fun k h1 h2 => hz k h1 h2)
  rw [hsplit]
  obtain ⟨o1, o2⟩ := old
  rcases hcase with ⟨hre, hF⟩ | ⟨h1, h2, hF⟩
  · rw [hF, Nat.add_zero, hre]
    refine ⟨o1, fun h => Nat.le_trans (o2 h) hM⟩
  · rw [o1 h1, Nat.zero_add]
    exact ⟨fun h => absurd h (by omega), fun _ => hF⟩

theorem maxSmss_append_le {M : Type} (tr es : List (Entry M)) (i : Nat) :
    maxSmssInRange tr i (tr.length - 1) ≤ maxSmssInRange (tr ++ es) i ((tr ++ es).length - 1) := by
  unfold maxSmssInRange
  rw [List.length_append]
  exact foldl_max_range_add tr.length es.length _ _ _ _
    (fun k hk => by simp only [decide_eq_decide]; omega)
    (fun k hk => by rw [List.getElem?_append_left hk])

theorem smss_le_maxSmss_last {M : Type} (tr : List (Entry M)) (t : Nat) (cv : CongestionVars)
    (i : Nat) (hi : i < tr.length) :
    cv.smss ≤ maxSmssInRange (tr ++ [Entry.congestion t cv]) i
      ((tr ++ [Entry.congestion t cv]).length - 1) := by
  unfold maxSmssInRange
  apply foldl_max_ge_mem
  rw [List.mem_filterMap]
  refine ⟨tr.length, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    simp only [List.length_append, List.length_singleton, decide_eq_true_eq]
    omega
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `rowAvoidanceHistory` across an advancing ACK outside fast recovery, for a
send of the old log occupying a position `y` that was outstanding before the
ACK: the congestion-avoidance sum over the new log (the receive, its RTT
sample and urgent report, and the congestion record of the state `nw` that
`congestion.open_ack` leaves) is zero at or past the new `round_end`, and at
most the largest SMSS recorded since the send before it. Either `round_end`
is kept and the record grows nothing in congestion avoidance, or `round_end`
moved to SND.MAX past SND.UNA, where the old sum was zero, and the record
grows cwnd by at most SMSS. -/
theorem adv_avoid_old {Bf Rn : Type} (c : conn.Conn Bf Rn) (inc : Inc Msg)
    (nw : congestion.Congestion) (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hpcw : pc.cwnd = c.congestion.cwnd.val) (hpss : pc.ssthresh = c.congestion.ssthresh.val)
    (hopen : OpenAck c.congestion nw c.send.una.val c.send.max.val)
    (avoid : rowAvoidanceHistory c inc)
    {i : Nat} {s : Tx} {n : SendMore} {y : Nat}
    (hi : i < (entries inc.log).length) (hget : (entries inc.log)[i]? = some (.sent s n))
    (hss : streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true)
    (hy1 : c.send.una.val ≤ y) (hy2 : y < c.send.max.val)
    (hocc : occupies s.seg (UInt32.ofNat y) = true) :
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
  have old := avoid i s n hi hget hss y hy1 hy2 hocc
  obtain ⟨heq, -, hgrow, hround⟩ := hopen
  have hms' : nw.mss = c.congestion.mss := by rw [heq]
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  -- the record's term
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcub0 : cubicOn (tr ++ Entry.received x m :: hs) = cubicOn tr := by
    dsimp only [cubicOn, Settings.read]
    rw [lastCall_append_noUser]
    intro e he t' c0 h
    subst h
    rcases List.mem_cons.mp he with h | h
    · cases h
    · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  refine avoid_tail tr.length (tr ++ Entry.received x m :: hs).length _ i y
    c.congestion.round_end.val nw.round_end.val _ _ _ _ (by simp; omega) hi
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i |>.trans
      (by rw [List.append_assoc])) ?_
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
    rcases hround with ⟨hre, hca⟩ | ⟨hre, hre0⟩
    · left
      refine ⟨congrArg UScalar.val hre, ?_⟩
      split_ifs with hc
      · rw [hpss, hpcw] at hc
        rw [hpcw, show cv.cwnd = nw.cwnd.val from rfl, hca hc.2.1]
        exact Nat.sub_self _
      · rfl
    · right
      refine ⟨by omega, by omega, ?_⟩
      refine Nat.le_trans ?_ (smss_le_maxSmss_last _ t cv i (by rw [hlen0]; omega))
      split_ifs with hc
      · show nw.cwnd.val - pc.cwnd ≤ nw.mss.val
        rw [hpcw, hms']; omega
      · exact Nat.zero_le _

#print axioms adv_avoid_old

/-- `rowRepairHistory` across an advancing ACK outside a loss episode: the ACK
is no repair (no episode runs), the entries before its congestion record grow
nothing, and the record grows cwnd only in congestion avoidance (ssthresh at
most cwnd after the repair): either `round_end` is kept and cwnd with it, or
`round_end` moved to SND.MAX past SND.UNA, where the old sum was zero, and the
growth is at most SMSS. -/
theorem adv_repair_open {Bf Rn : Type} (c c' : conn.Conn Bf Rn) (inc : Inc Msg)
    (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hopen : OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val)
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
  obtain ⟨heq, hcwge, hgrow, hround⟩ := hopen
  have hss' : c'.congestion.ssthresh = c.congestion.ssthresh := by rw [heq]
  have hms' : c'.congestion.mss = c.congestion.mss := by rw [heq]
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  have htail : (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      tr ++ (Entry.received x m :: (hs ++ [Entry.congestion t cv])) := by simp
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
       | .lossDetected _ _ | .timerExpired _ => False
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
  refine ⟨fun _ => by rw [hss']; omega, ?_⟩
  intro i' s n hii' hi' hget2 hstream y hy1 hy2 hocc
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
  have old := hsum i' s n hii' hi'L hget2' hstream' y (by omega) hcy2 hocc
  -- the record's term
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcub0 : cubicOn (tr ++ Entry.received x m :: hs) = cubicOn tr := by
    dsimp only [cubicOn, Settings.read]
    rw [lastCall_append_noUser]
    intro e he t' c0 h
    subst h
    rcases List.mem_cons.mp he with h | h
    · cases h
    · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  refine avoid_tail tr.length (tr ++ Entry.received x m :: hs).length _ i' y
    c.congestion.round_end.val c'.congestion.round_end.val _ _ _ _ (by simp; omega) hi'L
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i' |>.trans
      (by rw [List.append_assoc])) ?_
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
  · have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[
        (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion t cv) := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
        (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
      List.take_left' rfl
    simp only [hgetL, htakeL, hnow0, hcub0]
    rcases hround with ⟨hre, hca⟩ | ⟨hre, hre0⟩
    · left
      refine ⟨congrArg UScalar.val hre, ?_⟩
      split_ifs
      · rw [hpcw, show cv.cwnd = c'.congestion.cwnd.val from rfl, hca hssC]
        exact Nat.sub_self _
      · rfl
    · right
      refine ⟨by omega, by rw [hre]; exact hcy2, ?_⟩
      refine Nat.le_trans ?_ (smss_le_maxSmss_last _ t cv i' (by rw [hlen0]; omega))
      split_ifs
      · show c'.congestion.cwnd.val - pc.cwnd ≤ c'.congestion.mss.val
        rw [hpcw, hms']; omega
      · exact Nat.zero_le _

#print axioms adv_repair_open


/-- `cong_sync` of the processed row after an advancing ACK outside fast
recovery with no previous loss window, from row facts: the congestion state
is what `congestion.open_ack` left of the old row's (`hopen`), the cold send
state's loss fields are kept, SND.UNA moved up to `ack`, SND.MAX, the
agreement and the ends are kept, and the window heard is this segment's. The
record's new log is the receive, its RTT sample and urgent report, and the
congestion record of the row's values. The post-RTO recovery point is the
row's `recover + 1` (`cong_sync`), so the ACK clears it exactly when SND.UNA
passes `recover` (RFC 6675 section 5.1). -/
theorem adv_cong_sync_open
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnf : c.congestion.recovery ≠ .Fast) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hopen : OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val)
    (huna : c.send.una.val < c'.send.una.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hle' : c'.send.una.val ≤ c.send.max.val)
    (hmax : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hcold : ColdKeep c c')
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
  obtain ⟨prevL, avoid, rep⟩ := o12
  have hep2 : (lossEpisode inc.agreed tr).2 = none := by
    unfold rowPreviousLoss at prevL
    revert prevL
    cases (lossEpisode inc.agreed tr).2
    · intro _; rfl
    · intro h; exact absurd hprev h.1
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
  have hlossE : lossEpisode inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) = (none, none) := by
    rw [htr', lossEpisode_append_neutral _ _ _ hneu,
      TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_received]
    dsimp only
    rw [hep, hep2]
    exact Prod.ext hep hep2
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
    · unfold rowPreviousLoss
      rw [hagr, hent, hlossE]
      rw [hcold.2.2.2.2.2]; exact hprev
    · -- the congestion-avoidance history
      unfold rowAvoidanceHistory at avoid ⊢
      rw [hagr, hent]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc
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
      exact adv_avoid_old c inc c'.congestion x m t optRtt optUrg pc hpc hpcw hpss hopen0
        avoid hi' hget' hss hcy hcy2 hocc
    · -- the repair history
      exact adv_repair_open c c' inc x m t optRtt optUrg pc hpc hpcw hopen0 rep hep
        (Nat.le_of_lt huna) hmax hnotw

#print axioms adv_cong_sync_open

end CongSync

/-! ## `cong_sync` on the advancing slice, from the run -/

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

/-- The ordinary advancing ACK's congestion record, using fields kept by its receive tail. -/
theorem adv_cong_sync_of_ack_view (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg) (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : c.state = .Established)
    (view : ackView c' = ackView c2) (cold : ColdKeep c2 c')
    (vagr : c'.agreed = c2.agreed)
    (vhas : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (vlast : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hreno : c.settings.algorithm = .Reno) (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (quiet : c2.congestion.recovery ≠ .Fast) :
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
  -- the congestion state
  obtain ⟨bytes', cg, hcg, hc2, hk2, -⟩ := adv_open_congestion (iR := iR) (iM := iM) lwE env.sacked
    hlim env.cong.1 hest hiu hgo hlift hadv range.2 hreno hnf hecn hprev quiet
  have hopen := open_ack_step hcg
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
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ColdKeep.trans hk2 cold
  refine adv_cong_sync_open hm hft hestL hact hack hnew hnf hprev
    (by rw [vcong, hc2]; exact hopen) (by rw [vsend, una2']; exact hadv)
    (by rw [vsend, una2']; exact huna') (by rw [vsend, una2']; exact range.2)
    (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    ⟨k1, k2, k3, k4, k5, k6⟩ (by rw [vhas, has2]) ?_
    (by have := env.flight_le; omega) (by rw [hest]; intro h; cases h)
  rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm


#print axioms adv_cong_sync_of_ack_view

/-- `cong_sync` of the processed row on the ESTABLISHED, accepted, pre-FIN
slice whose ACK advances SND.UNA to `ack`, outside fast recovery, with Reno,
ECN off and no previous loss window: the record's new log is the receive,
its RTT sample and urgent report, and the congestion record of the values
the run leaves. From the ACK check (`adv_open_congestion`, the detail spec)
and the receive tail (`go_slice_ack_view_with_retransmit`,
`go_slice_cold_kept`). -/
theorem adv_cong_sync_slice (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hreno : c.settings.algorithm = .Reno) (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (quiet : c2.congestion.recovery ≠ .Fast) :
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
  exact adv_cong_sync_of_ack_view lwB lwE env hm hseg hack hgo hest view (ColdKeep.of_eq cold)
    agreed hasAckWindow lastAckWindow hiu hact hlift hadv huna' hreno hnf hecn hprev quiet

#print axioms adv_cong_sync_slice

end CongSlice

/-! ## `ecn_sync` after an advancing ACK with ECN off -/

section EcnOff

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `RowMatchesInc.ecn_sync` of the processed row after an advancing ACK on a
row with ECN off, from row facts: the run keeps the agreement and the ECN
state, SND.UNA does not go back and SND.MAX is kept. The record's new log is
the receive, its RTT sample and urgent report, and a congestion record. Three
premises are facts of a row with ECN off that `RowMatchesInc` does not state:
no ECN-Echo owed (`hoff`), no RFC 3168 hold timer (`hhold0`), and no
reduction window running (`hru`; `reduced_until` only moves when ECN is on). -/
theorem adv_ecn_sync_open {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hest : c.state = .Established)
    (hsynx : x.seg.header.flags.syn = false) (hce0 : x.d.ceHonored = false)
    (hecn : c.agreed.ecn = .Off) (hoff : c.ecn.ece_owed = false)
    (hhold0 : c.ecn.timer_hold = false)
    (hru : ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
      c.send.max.val ≤ c.ecn.reduced_until.val))
    (hagr : c'.agreed = c.agreed) (hecnK : c'.ecn = c.ecn) (hst : c'.state = .Established)
    (huna : c.send.una.val ≤ c'.send.una.val) (hmax : c'.send.max = c.send.max) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t cv]))) := by
  dsimp only [Fld.holds]
  intro _
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have hq3 : ∀ e ∈ hs ++ [Entry.congestion t cv], Quiet3 e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inr ⟨t, cv, he⟩)
  have hent : entries (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).log =
      tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv]) := by
    rw [procInc_entries, htr]
  have hprojE : proj (hs ++ [Entry.congestion t cv]) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hproto : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).proto =
      inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojE, List.append_nil]
  have hagrI : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).agreed =
      inc.agreed := rfl
  have hproj : proj tr = inc.proto := rfl
  rw [hent, hproto, hagrI, hagr, hst, hecnK]
  obtain ⟨o1, o2, o3, o4, o5, o6, -, -, o9⟩ := hm.ecn_sync hft
  have hntw : c.state ≠ .TimeWait := by rw [hest]; intro h; cases h
  have hece0 : eceOn inc.proto = false := by
    cases h : eceOn inc.proto
    · rfl
    · rw [o4.mp h] at hoff; cases hoff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received]; exact o1
  · rw [TcpLayerTopDataGeneralGoSameAckFields.ecnMayMark_snoc_nonsyn _ _ hsynx]; exact o2
  · rw [TcpLayerTopDataGeneralGoSameAckFields.ecnRequired_snoc_nonsyn _ _ hsynx]; exact o3
  · rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open, hce0, hoff, hece0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  · rw [TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_received]; exact o5
  · intro hc hev
    rw [TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received] at hev
    rw [TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_received]
    exact o6 hc hev
  · intro hg
    exfalso; apply hru
    rw [hmax] at hg
    rcases hg with h | h
    · left; omega
    · right; exact h
  · intro _ hh
    rw [hhold0] at hh; cases hh
  · intro _ i y my hi hpr hecey hmay hred cv0 hcv hcw hnote
    by_cases hlt : i < tr.length
    · have hi' : tr[i]? = some (.received y my) := by
        rw [List.getElem?_append_left hlt] at hi; exact hi
      have htake : (tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv])).take i =
          tr.take i := List.take_append_of_le_length (le_of_lt hlt)
      rw [htake] at hmay hred hcv
      obtain ⟨h1, -⟩ := o9 hntw i y my hi' hpr hecey hmay hred cv0 hcv hcw
        (fun j hij hjlt e' hj => hnote j hij
          (by have h' : j < tr.length := hjlt; rw [List.length_append]; omega) e'
          (by rw [List.getElem?_append_left hjlt]; exact hj))
      rw [hhold0] at h1; cases h1
    · have hge : tr.length ≤ i := Nat.le_of_not_lt hlt
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · subst heq
        have htake : (tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv])).take
            tr.length = tr := List.take_left' rfl
        rw [htake, hproj] at hmay
        rw [o2 hmay] at hecn; cases hecn
      · exfalso
        obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + 1 + j := ⟨i - tr.length - 1, by omega⟩
        rw [TcpLayerTopDataGeneralGoSameAckCong.get_after_arrival] at hi
        rcases hq3 _ (List.mem_of_getElem? hi) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

#print axioms adv_ecn_sync_open

end EcnOff

/-! ## `ecn_sync` on the advancing slice with ECN off, from the run -/

theorem bool_cases' {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

section EcnSlice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `ecn_sync` of the processed row on the advancing slice of `adv_cong_sync_slice`
(ECN off): the ACK check keeps the ECN state (`adv_open_congestion`), and with
ECN off the receive tail's `<CWR>` and CE steps do nothing
(`go_slice_ecn_tail`). `hoff`, `hhold0` and `hru` are `adv_ecn_sync_open`'s. -/
theorem adv_ecn_sync_slice (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    {cv : CongestionVars}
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
    (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hreno : c.settings.algorithm = .Reno) (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (quiet : c2.congestion.recovery ≠ .Fast)
    (hoff : c.ecn.ece_owed = false) (hhold0 : c.ecn.timer_hold = false)
    (hru : ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
      c.send.max.val ≤ c.ecn.reduced_until.val)) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t cv]))) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, -, -, -, -, -, -, -, -, -, vst, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, -, agr2, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    a_fa⟩ := inside range
  have hst2 : c2.state = .Established := by
    obtain ⟨hF, hT⟩ := a_fa
    have hne1 : c.state ≠ .FinWait1 := by rw [hest]; intro hh; cases hh
    have hne2 : c.state ≠ .Closing := by rw [hest]; intro hh; cases hh
    have hne3 : c.state ≠ .LastAck := by rw [hest]; intro hh; cases hh
    exact bool_cases' (fun h => (hF h).2.1.trans hest)
      (fun h => ((hT h).2.2.2 hne1 hne2 hne3).2.1.trans hest)
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  obtain ⟨-, -, -, -, -, hecn2⟩ := adv_open_congestion (iR := iR) (iM := iM) lwE env.sacked
    hlim env.cong.1 hest hiu hgo hlift hadv range.2 hreno hnf hecn hprev quiet
  have hoffc : ecnOn c = false := by unfold ecnOn; rw [hecn]
  have hoff2 : ecnOn c2 = false := by unfold ecnOn; rw [agr2, hecn]
  have hecnK : c'.ecn = c.ecn := by
    rw [tecn, ← hecn2]
    unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe
    rw [hoff2, Bool.and_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold TcpLayerTopDataGeneralGo.tailEcn
    have : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = false := by rw [agr2, hecn]; rfl
    rw [this, Bool.false_and]
    rfl
  exact adv_ecn_sync_open hm hft hest hsyn (by rw [hcex, hoffc, Bool.and_false]) hecn hoff
    hhold0 hru (by rw [tagr, agr2]) hecnK (by rw [vst, hst2])
    (by rw [vsend, una2']; exact Nat.le_of_lt hadv) (by rw [vsend, max2])

#print axioms adv_ecn_sync_slice

end EcnSlice

/-! ## `owed_sync` on the advancing slice -/

section Owed

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `RowMatchesInc.owed_sync` of the processed row on the advancing slice, for
the record's new log `inc.log ++ .received x m :: (headEs ++ [record])`: the
processed receive and its reaction owe nothing new
(`ended_and_owed_snoc_process_open`), the run keeps `ack_owed`
(`go_slice_arm`), and without text it keeps RCV.NXT (`go_slice_ecn_tail`).
An ESTABLISHED row with SND.UNA past ISS owes no SYN-ACK (SND.NXT is at
least SND.UNA, `hun_nx`). `hnxt` is the case with text, where RCV.NXT moves:
with `owed_sync` comparing `n` with RCV.NXT as 32-bit serial numbers it does
not follow (the 06:09 ruling moves the comparison to unbounded offsets). -/
theorem adv_owed_sync_slice (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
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
    (hiu : c.send.iss.val < c.send.una.val) (hun_nx : c.send.una.val ≤ c.send.next.val)
    (hact : x.d.action = .process) (haccept : x.d.verdict = .accept)
    (hnxt : sg.text ≠ 0#usize → ∀ n, Reply.ack n ∈ owedReplies inc.agreed inc.proto →
      le32 n (UInt32.ofNat c.recv.next.val) = true →
      le32 n (UInt32.ofNat c'.recv.next.val) = true) :
    Fld.owed_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t cv]))) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]; unfold rowPhase; rw [hest]
  obtain ⟨-, -, -, howed⟩ :=
    TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
      hact haccept hphase hm.not_ended
  obtain ⟨-, -, harm, -⟩ := TcpLayerTopDataGeneralGo.go_slice_arm lwB lwE env hm hwf hruns hroom
    hle hedge hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes
  obtain ⟨-, -, hnext0⟩ := TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail lwB lwE env hm
    hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes
  have hq3 : ∀ e ∈ (headEs t optRtt optUrg ++ [Entry.congestion t cv] : List (Entry Msg)),
      Quiet3 e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inr ⟨t, cv, he⟩)
  have hprojE : proj (headEs t optRtt optUrg ++ [Entry.congestion t cv] : List (Entry Msg)) =
      [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  dsimp only [Fld.holds]
  intro _ r hr
  have hagrI : (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
      [Entry.congestion t cv]))).agreed = inc.agreed := rfl
  rw [hagrI, TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojE, List.append_nil, howed] at hr
  rcases hm.owed_sync hft r hr with ⟨n, rfl, ha, hle32⟩ | ⟨rfl, ha⟩ | ⟨rfl, hn⟩
  · refine Or.inl ⟨n, rfl, harm ha, ?_⟩
    by_cases h0 : sg.text = 0#usize
    · rw [hnext0 h0]; exact hle32
    · exact hnxt h0 n hr hle32
  · exact Or.inr (Or.inl ⟨rfl, harm ha⟩)
  · exfalso
    have := congrArg UScalar.val hn
    omega

#print axioms adv_owed_sync_slice

end Owed

/-! ## `AdvReactionOk` on the slice outside fast recovery -/

section ReactionOk

open TcpProtoSpec
open TcpLayerTopDataProcBurst (optEntry ReceiveRttWitness)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)

/-- The growth budget after a repair of the segments the ACK acknowledges
(the third clause of `AdvReactionOk`), in its words. -/
def RepairAckedClause {Message : Type} (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Prop :=
  ∀ i s n rx0 m0, i < tr.length → tr[i]? = some (.received rx0 m0) →
    repairs a (tr.take i) rx0 = true →
    ∀ i', i < i' → i' < tr.length → tr[i']? = some (.sent s n) →
    streamSend a (proj (tr.take i')) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (((List.range tr.length).filter (fun k => decide (i' < k))).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc => if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i' (tr.length - 1)

/-- The congestion-avoidance budget of the record `c` itself, in the words of
`AdvReactionOk`'s fourth clause. -/
def RecordCaClause {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (optRtt optUrg : Option Nat) (c : CongestionVars) : Prop :=
  let tr3 : List (Entry Message) := tr ++ Entry.received x m ::
      (optEntry optRtt (Entry.rtt x.t) ++ optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
  ∀ i j s n x0 m0, i < j → j < tr3.length → tr3[i]? = some (.sent s n) →
      tr3[j]? = some (.received x0 m0) →
      reactionEnd tr3 j = tr3.length →
      streamSend a (proj (tr3.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr3.take j))) y = true ∧
        lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
      (((List.range (tr3.length + 1)).filter (fun k => decide (i < k ∧ k ≤ tr3.length))).map fun k =>
        match (tr3 ++ [Entry.congestion x.t c])[k]?,
          congestionNow ((tr3 ++ [Entry.congestion x.t c]).take k) with
        | some (Entry.congestion _ c0), some pc =>
          if cubicOn ((tr3 ++ [Entry.congestion x.t c]).take k) = false ∧ pc.ssthresh < pc.cwnd ∧
             caGrowth a ((tr3 ++ [Entry.congestion x.t c]).take k) = true then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion x.t c]) i tr3.length

/-- The clauses of `AdvReactionOk` for the record `c` that the slice outside
fast recovery does not yet prove, in `AdvReactionOk`'s words: the loss
budget of the segments the ACK acknowledges (its second clause), the RTT
witness, the growth budget of the record after a repair, and the RTT
obligation of a once-sent segment. -/
def AdvReactionRest {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (optRtt optUrg : Option Nat) (c : CongestionVars) : Prop :=
  (∀ i s n ep, i < tr.length → tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true → (lossEpisode a (tr.take i)).1 = some ep →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    (((List.range tr.length).filter fun k => decide (i ≤ k) &&
      (match tr[k]? with
       | some (.sent z _) => streamSend a (proj (tr.take k)) z.seg && decide (0 < z.seg.segLen) &&
           (lossEpisode a (tr.take k)).1.isSome
       | _ => false)).length) ≤ max (ep.segments / 2) 1) ∧
  (∀ r, optRtt = some r → ReceiveRttWitness a tr x r) ∧
  (let tr3 : List (Entry Message) := tr ++ Entry.received x m ::
      (optEntry optRtt (Entry.rtt x.t) ++ optEntry optUrg (fun n => Entry.report x.t (.urgent n)));
    (∀ i j s n x0 m0, i < tr3.length → tr3[i]? = some (.received x0 m0) →
      repairs a (tr3.take i) x0 = true →
      ∀ i', i < i' → i' < j → j < tr3.length → tr3[i']? = some (.sent s n) →
      streamSend a (proj (tr3.take i')) s.seg = true →
      ∀ x' m', tr3[j]? = some (.received x' m') →
      reactionEnd tr3 j = tr3.length →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr3.take j))) y = true ∧
        lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
      (∀ k, i < k → k < tr3.length → ∀ e', tr3[k]? = some e' →
        (match e' with | .lossDetected _ _ | .timerExpired _ => False | _ => True)) →
      (((List.range (tr3.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr3.length))).map fun k =>
        match (tr3 ++ [Entry.congestion x.t c])[k]?,
          congestionNow ((tr3 ++ [Entry.congestion x.t c]).take k) with
        | some (Entry.congestion _ c0), some pc =>
          if cubicOn ((tr3 ++ [Entry.congestion x.t c]).take k) = false then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion x.t c]) i' tr3.length)) ∧
  (∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    RttSamplingPossible a (tr ++ [.received x m]) i tr.length →
    (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨ ∃ r, optRtt = some r)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem takeWhile_length_le {α : Type} (p : α → Bool) (l : List α) (k : Nat) (e : α)
    (h : l[k]? = some e) (hp : p e = false) : (l.takeWhile p).length ≤ k := by
  induction l generalizing k with
  | nil => cases h
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [List.takeWhile_cons, hp]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      rw [List.takeWhile_cons]
      split
      · simp only [List.length_cons]; exact Nat.succ_le_succ (ih k h)
      · simp

/-- A receive before the last one in `tr ++ .received x m :: rs` ends its
reaction burst at or before the last receive. -/
theorem reactionEnd_le_last {M : Type} (tr rs : List (Entry M)) (x : Rx) (m : RecvMore)
    (j : Nat) (hj : j < tr.length) :
    reactionEnd (tr ++ Entry.received x m :: rs) j ≤ tr.length := by
  unfold reactionEnd
  dsimp only
  have hget : ((tr ++ Entry.received x m :: rs).drop (j + 1))[tr.length - (j + 1)]? =
      some (Entry.received x m) := by
    rw [List.getElem?_drop, show j + 1 + (tr.length - (j + 1)) = tr.length by omega,
      TcpLayerTopDataGeneralGoSameAckCong.get_at_arrival]
  have := takeWhile_length_le Entry.isReaction _ _ _ hget rfl
  omega

theorem le_of_round_cases {a b S M : Nat} (h : (b ≤ a → S = 0) ∧ (a < b → S ≤ M)) : S ≤ M := by
  by_cases hr : b ≤ a
  · rw [h.1 hr]; exact Nat.zero_le _
  · exact h.2 (by omega)

/-- The congestion-avoidance budget of the record itself (the fourth clause of
`AdvReactionOk`, its first part): for a segment the advancing ACK newly
acknowledges, the growth recorded since its send, the new record's included,
is at most the largest SMSS recorded since (RFC 5681 section 3.1). The only
receive whose reaction burst ends at the new record is this ACK, so the
segment was outstanding before it, and `adv_avoid_old` bounds the sum. -/
theorem adv_record_ca {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hopen : OpenAck c.congestion nw c.send.una.val c.send.max.val)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RecordCaClause inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
  unfold RecordCaClause
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  intro tr3 i j s n x0 m0 hij hj hgi hgj hre hss hy
  set tr := entries inc.log with htr
  have htr3 : tr3 = tr ++ Entry.received x m :: headEs x.t optRtt optUrg := rfl
  -- the receive whose burst ends at the record is this ACK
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
      rw [TcpLayerTopDataGeneralGoSameAckCong.get_after_arrival] at hgj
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
  obtain ⟨y, hocc, hout, -⟩ := hy
  rw [htakeJ] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, hpcw, hpss, -⟩, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ :=
    hm.cong_sync hft hestL
  have hA := adv_avoid_old c inc nw x m x.t optRtt optUrg pc hpc hpcw hpss hopen avoid hi hget hss
    h1 h2 hocc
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

#print axioms adv_record_ca

/-- The third clause of `AdvReactionOk`: for a segment sent after a repair with
no loss, timeout or cwnd cut after the repair's reaction since, which the ACK
newly acknowledges, the cwnd growth recorded since its send is at most the
largest SMSS recorded since (RFC 5681 section 4.3: congestion avoidance after
the repair). From the row's `rowRepairHistory`. -/
theorem adv_repair_acked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {x : Rx}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RepairAckedClause inc.agreed (entries inc.log) x := by
  unfold RepairAckedClause
  intro i s n rx0 m0 hi hget hrep i' hii' hi' hget' hss hy hprem
  obtain ⟨y, hocc, hout, -⟩ := hy
  have hproj : proj (entries inc.log) = inc.proto := rfl
  rw [hproj] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, rep⟩ := hm.cong_sync hft hestL
  unfold rowRepairHistory at rep
  dsimp only at rep
  obtain ⟨-, hsum⟩ := rep i rx0 m0 hi hget hrep (fun k h1 h2 e' he => by
    have := hprem k h1 h2 e' he
    cases e' <;> exact this)
  have hw := hsum i' s n hii' hi' hget' hss yN h1 h2 hocc
  refine Nat.le_trans (sum_filter_le (entries inc.log).length i' _ _ ?_) (le_of_round_cases hw)
  intro k
  generalize congestionNow ((entries inc.log).take k) = q
  generalize (entries inc.log)[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> rcases q with _ | pc <;> exact Nat.le_refl _

#print axioms adv_repair_acked

/-- `AdvReactionOk` for the advancing ACK outside fast recovery with the
congestion record `cv` of the state `congestion.open_ack` leaves and no
window cut: the congestion-avoidance budget of the acknowledged segments
(`adv_ca_acked`), the congestion step, SMSS and the bound after a repair
(`adv_open_record`), the record's own congestion-avoidance budget
(`adv_record_ca`), no `cwndReduced`, and no repair (no loss episode); the
other clauses are `AdvReactionRest`. -/
theorem adv_reaction_ok_open {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcubic_off : cubicOn (entries inc.log) = false)
    (hopen : OpenAck c.congestion nw c.send.una.val c.send.max.val)
    (hcap : c.congestion.mss.val ≤ smssCap lcfg net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296)
    (hrest : AdvReactionRest inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩) :
    AdvReactionOk lcfg net inc.agreed (entries inc.log) x m optRtt optUrg
      (some ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩) false := by
  obtain ⟨r2, r4, r5, r8⟩ := hrest
  obtain ⟨record, hl4, -, hep⟩ := adv_open_record (m := m) (optRtt := optRtt)
    (optUrg := optUrg) lcfg net hm hft hestL hnf hnew hcubic_off hopen hcap
  refine ⟨adv_ca_acked hm hft hestL hU hN hle hspan, r2,
    adv_repair_acked hm hft hestL hU hN hle hspan, r4, fun cv hc => ?_,
    fun h => absurd h (by simp), fun h => ?_, r8⟩
  · obtain rfl := (Option.some.inj hc).symm
    have hca := adv_record_ca (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg)
      hm hft hestL hopen hU hN hle hspan
    exact ⟨record, hca, fun _ _ _ _ _ _ _ _ _ pc hpc => hl4 pc hpc, r5⟩
  · unfold repairs at h
    rw [hep] at h
    cases h

#print axioms adv_reaction_ok_open

end ReactionOk

end TcpLayerTopDataGeneralGoAdvCong
