import TcpLayerTopTimersBurstSentSentWalkPrefix
import TcpLayerTopTimersTickCalmMask
import TcpLayerTopTimersBurstHost
import TcpLayerTopDataGeneralGoAckSeq
import TcpLayerUser

/-! # TcpLayerTopTimersRowEmitResidualCongSent: what `Conn::sent` does to the loss-recovery bookkeeping

`Conn::sent_cold` (output.rs) is the only step of `Conn::sent` that writes the previous
loss window's end (`prev_loss_end`) and the fast-recovery round's count (`ep_seg_sent`,
`ep_last_seq`) and ends (`ep_min_until`, `ep_round_until`; `Conn::round_sent`); `Conn::resent`, the retry block and the steps after it keep
them, the window's start, the loss flight and the round's budget. `sent_cold` runs on a send
that occupies sequence space while `COLD_TX` is set (`sent_cong`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_tail_shape
  ResentCongKeep)

/-- The bookkeeping `Conn::sent_cold` writes, as it writes it on `row` for a send of `plan`
ending at `endSeq` at `now`: the previous loss window's end grows to SND.MAX outside fast
recovery while SND.UNA is at the window's start, and in fast recovery a send that occupies
sequence space is counted in the round and becomes its last. -/
def CongCold (row row' : conn.Conn B E) (plan : output.Plan) (endSeq now : U64) : Prop :=
  row'.incarnation.send_cold.prev_loss_start = row.incarnation.send_cold.prev_loss_start ∧
  row'.incarnation.send_cold.loss_flight = row.incarnation.send_cold.loss_flight ∧
  row'.incarnation.send_cold.ep_seg_budget = row.incarnation.send_cold.ep_seg_budget ∧
  ((row.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
      row.incarnation.congestion.recovery ≠ .Fast ∧
      row.incarnation.send.una = row.incarnation.send_cold.prev_loss_start ∧
      row.incarnation.send_cold.prev_loss_end.val < row.incarnation.send.max.val) →
    row'.incarnation.send_cold.prev_loss_end = row.incarnation.send.max) ∧
  (¬ (row.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
      row.incarnation.congestion.recovery ≠ .Fast ∧
      row.incarnation.send.una = row.incarnation.send_cold.prev_loss_start ∧
      row.incarnation.send_cold.prev_loss_end.val < row.incarnation.send.max.val) →
    row'.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end) ∧
  ((row.incarnation.congestion.recovery = .Fast ∧ plan.seq.val < endSeq.val) →
    row'.incarnation.send_cold.ep_seg_sent =
      core.num.U64.saturating_add row.incarnation.send_cold.ep_seg_sent 1#u64 ∧
    row'.incarnation.send_cold.ep_last_seq = plan.seq) ∧
  (¬ (row.incarnation.congestion.recovery = .Fast ∧ plan.seq.val < endSeq.val) →
    row'.incarnation.send_cold.ep_seg_sent = row.incarnation.send_cold.ep_seg_sent ∧
    row'.incarnation.send_cold.ep_last_seq = row.incarnation.send_cold.ep_last_seq ∧
    row'.incarnation.send_cold.ep_min_until = row.incarnation.send_cold.ep_min_until ∧
    row'.incarnation.send_cold.ep_round_until = row.incarnation.send_cold.ep_round_until)

/-- Nothing written: every field `CongCold` reads is kept. -/
def CongSame (row row' : conn.Conn B E) : Prop :=
  row'.incarnation.send_cold.prev_loss_start = row.incarnation.send_cold.prev_loss_start ∧
  row'.incarnation.send_cold.loss_flight = row.incarnation.send_cold.loss_flight ∧
  row'.incarnation.send_cold.ep_seg_budget = row.incarnation.send_cold.ep_seg_budget ∧
  row'.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
  row'.incarnation.send_cold.ep_seg_sent = row.incarnation.send_cold.ep_seg_sent ∧
  row'.incarnation.send_cold.ep_last_seq = row.incarnation.send_cold.ep_last_seq ∧
  row'.incarnation.send_cold.ep_min_until = row.incarnation.send_cold.ep_min_until ∧
  row'.incarnation.send_cold.ep_round_until = row.incarnation.send_cold.ep_round_until

theorem CongSame.refl (row : conn.Conn B E) : CongSame row row :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CongSame.of_cold {row row' : conn.Conn B E}
    (h : row'.incarnation.send_cold = row.incarnation.send_cold) : CongSame row row' := by
  unfold CongSame; rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem u64_lt_iff (a b : U64) : a < b ↔ a.val < b.val := by
  constructor <;> intro h <;> scalar_tac

/-- `COLD_TX` is one of the cold bits the retry block tests. -/
private theorem tx_in_cold (m : U8) (h : (m &&& conn.COLD_TX) ≠ 0#u8) :
    (m &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8 := by
  intro h0
  apply h
  have e1 : conn.COLD_TX = 1#u8 := by simp [conn.COLD_TX]
  have e2 : conn.COLD_IW = 8#u8 := by simp [conn.COLD_IW]
  have e3 : conn.COLD_LIMITED = 16#u8 := by simp [conn.COLD_LIMITED]
  rw [e1, e2, e3] at h0
  rw [e1]
  have hv := congrArg UScalar.val h0
  simp only [UScalar.val_and, UScalar.val_or] at hv
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and]
  have k : ((1#u8 : U8).val ||| (8#u8 : U8).val ||| (16#u8 : U8).val) &&& (1#u8 : U8).val =
      (1#u8 : U8).val := by decide
  rw [← k, ← Nat.and_assoc, hv]
  decide

theorem CongSame.trans {r1 r2 r3 : conn.Conn B E} (h1 : CongSame r1 r2) (h2 : CongSame r2 r3) :
    CongSame r1 r3 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8⟩

theorem CongCold.trans_same {r1 r2 r3 : conn.Conn B E} {plan : output.Plan} {e now : U64}
    (h1 : CongCold r1 r2 plan e now) (h2 : CongSame r2 r3) : CongCold r1 r3 plan e now := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h2
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, fun c => b4.trans (a4 c), fun c => b4.trans (a5 c),
    fun c => ?_, fun c => ?_⟩
  · obtain ⟨x1, x2⟩ := a6 c; exact ⟨b5.trans x1, b6.trans x2⟩
  · obtain ⟨x1, x2, x3, x4⟩ := a7 c; exact ⟨b5.trans x1, b6.trans x2, b7.trans x3, b8.trans x4⟩

/-- Outside fast recovery and with no previous loss window, `CongCold` writes nothing. -/
theorem CongCold.same_of {r r' : conn.Conn B E} {plan : output.Plan} {e now : U64}
    (h : CongCold r r' plan e now) (h0 : r.incarnation.send_cold.prev_loss_end = 0#u64)
    (hf : r.incarnation.congestion.recovery ≠ .Fast) : CongSame r r' := by
  obtain ⟨a1, a2, a3, -, a5, -, a7⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := a7 (fun c => hf c.1)
  exact ⟨a1, a2, a3, a5 (fun c => c.1 h0), b1, b2, b3, b4⟩

/-- `CongCold` reads of its first row only the send bookkeeping, the send state and the
congestion state. -/
theorem CongCold.of_row {r0 r1 r' : conn.Conn B E} {plan : output.Plan} {e now : U64}
    (hc : r1.incarnation.send_cold = r0.incarnation.send_cold)
    (hs : r1.incarnation.send = r0.incarnation.send)
    (hg : r1.incarnation.congestion = r0.incarnation.congestion)
    (h : CongCold r1 r' plan e now) : CongCold r0 r' plan e now := by
  unfold CongCold at h ⊢; rw [hc, hs, hg] at h; exact h

theorem CongSame.of_row {r0 r1 r' : conn.Conn B E}
    (hc : r1.incarnation.send_cold = r0.incarnation.send_cold)
    (h : CongSame r1 r') : CongSame r0 r' := by
  unfold CongSame at h ⊢; rw [hc] at h; exact h

/-- The cold tail of `Conn::sent_cold` writes `CongCold`. -/
private theorem coldTail_cong (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM row plan pm endSeq now = ok row') :
    CongCold row row' plan endSeq now := by
  unfold TcpLayerTopTimersEmitSent.sentColdTail at h
  obtain ⟨self1, h1, h⟩ := bind_ok_inv h
  have k1 : self1.incarnation.send_cold = row.incarnation.send_cold ∧
      self1.incarnation.send = row.incarnation.send ∧
      self1.incarnation.congestion = row.incarnation.congestion := by
    split at h1
    · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at h1
      obtain rfl := ok_inj h1
      split
      · exact ⟨rfl, rfl, rfl⟩
      · dsimp only
        split <;> exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := ok_inj h1; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  simp only [lift, bind_ok] at h
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  have k2 : self2.incarnation.send_cold = self1.incarnation.send_cold ∧
      self2.incarnation.send = self1.incarnation.send ∧
      self2.incarnation.congestion = self1.incarnation.congestion := by
    split at h2
    · obtain ⟨hrow, _⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM _ _ h2
      rw [hrow]; exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := ok_inj h2; exact ⟨rfl, rfl, rfl⟩
  have cold2 : self2.incarnation.send_cold = row.incarnation.send_cold := k2.1.trans k1.1
  have send2 : self2.incarnation.send = row.incarnation.send := k2.2.1.trans k1.2.1
  have cong2 : self2.incarnation.congestion = row.incarnation.congestion := k2.2.2.trans k1.2.2
  obtain ⟨⟨r, b1⟩, hr, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr_eq : r = row.incarnation.congestion.recovery := by
    rw [← cong2]
    cases hc : self2.incarnation.congestion.recovery <;> rw [hc] at hr <;>
      exact (Prod.mk.inj (ok_inj hr)).1.symm
  have hb1_iff : b1 = true ↔ row.incarnation.congestion.recovery = .Fast := by
    rw [← cong2]
    cases hc : self2.incarnation.congestion.recovery <;> rw [hc] at hr <;>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hr) <;> simp
  obtain ⟨self3, h3, h⟩ := bind_ok_inv h
  have hcr : { self2.incarnation.congestion with recovery := r } = self2.incarnation.congestion := by
    rw [hr_eq, ← cong2]
  -- `round_sent`: the round's send fields only.
  have k3 : self3.incarnation.send = self2.incarnation.send ∧
      self3.incarnation.congestion = self2.incarnation.congestion ∧
      ((row.incarnation.congestion.recovery = .Fast ∧ plan.seq.val < endSeq.val) →
        ∃ mu ru, self3.incarnation.send_cold = { self2.incarnation.send_cold with
          ep_seg_sent := core.num.U64.saturating_add self2.incarnation.send_cold.ep_seg_sent 1#u64,
          ep_last_seq := plan.seq, ep_min_until := mu, ep_round_until := ru }) ∧
      (¬ (row.incarnation.congestion.recovery = .Fast ∧ plan.seq.val < endSeq.val) →
        self3.incarnation.send_cold = self2.incarnation.send_cold) := by
    split at h3
    · rename_i hg
      obtain ⟨mu, ru, hround⟩ := TcpLayerTopTimersEmitSent.round_sent_spec iR iM eR eM
        { self2 with incarnation.congestion := { self2.incarnation.congestion with recovery := r } }
        plan.seq now
      rw [hround] at h3
      obtain rfl := ok_inj h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      refine ⟨rfl, hcr, fun _ => ⟨mu, ru, rfl⟩, fun hn => absurd ⟨hb1_iff.mp hg.1, (u64_lt_iff _ _).mp hg.2⟩ hn⟩
    · rename_i hg
      obtain rfl := ok_inj h3
      refine ⟨rfl, hcr, fun hy => absurd ?_ hg, fun _ => rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hb1_iff.mpr hy.1, (u64_lt_iff _ _).mpr hy.2⟩
  have send3 : self3.incarnation.send = row.incarnation.send := k3.1.trans send2
  have cong3 : self3.incarnation.congestion = row.incarnation.congestion := k3.2.1.trans cong2
  obtain ⟨⟨r1, b2⟩, hr1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr1_eq : r1 = row.incarnation.congestion.recovery := by
    rw [← cong3]
    cases hc : self3.incarnation.congestion.recovery <;> rw [hc] at hr1 <;>
      exact (Prod.mk.inj (ok_inj hr1)).1.symm
  simp only [lift, bind_ok] at h
  obtain ⟨sc, hsc, h⟩ := bind_ok_inv h
  have k4 : sc = { self3.incarnation.send_cold with timer_resent_end := sc.timer_resent_end } := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain rfl := ok_inj hsc; rfl
    · obtain rfl := ok_inj hsc; rfl
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  have hb3_iff : b3 = true ↔ row.incarnation.congestion.recovery = .Fast := by
    rw [← hr1_eq]
    cases r1 <;> obtain rfl := ok_inj hb3 <;> simp
  have hsc_pls : sc.prev_loss_start = row.incarnation.send_cold.prev_loss_start ∧
      sc.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      sc.loss_flight = row.incarnation.send_cold.loss_flight ∧
      sc.ep_seg_budget = row.incarnation.send_cold.ep_seg_budget := by
    by_cases hy : row.incarnation.congestion.recovery = .Fast ∧ plan.seq.val < endSeq.val
    · obtain ⟨mu, ru, h3c⟩ := k3.2.2.1 hy
      rw [k4, h3c, cold2]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [k4, k3.2.2.2 hy, cold2]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  have k5 : ((row.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
        row.incarnation.congestion.recovery ≠ .Fast ∧
        row.incarnation.send.una = row.incarnation.send_cold.prev_loss_start ∧
        row.incarnation.send_cold.prev_loss_end.val < row.incarnation.send.max.val) →
        i4 = row.incarnation.send.max) ∧
      (¬ (row.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
        row.incarnation.congestion.recovery ≠ .Fast ∧
        row.incarnation.send.una = row.incarnation.send_cold.prev_loss_start ∧
        row.incarnation.send_cold.prev_loss_end.val < row.incarnation.send.max.val) →
        i4 = row.incarnation.send_cold.prev_loss_end) := by
    rw [send3] at hi4
    rw [hsc_pls.1, hsc_pls.2.1] at hi4
    split at hi4
    · rename_i hg
      obtain rfl := ok_inj hi4
      refine ⟨fun _ => rfl, fun hn => absurd ?_ hn⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq] at hg
      refine ⟨hg.1.1.1, fun hf => ?_, hg.1.2, (u64_lt_iff _ _).mp hg.2⟩
      have := hb3_iff.mpr hf
      rw [this] at hg; exact absurd hg.1.1.2 (by decide)
    · rename_i hg
      obtain rfl := ok_inj hi4
      refine ⟨fun hy => absurd ?_ hg, fun _ => rfl⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      refine ⟨⟨⟨hy.1, ?_⟩, hy.2.2.1⟩, (u64_lt_iff _ _).mpr hy.2.2.2⟩
      cases hb : b3
      · simp
      · exact absurd (hb3_iff.mp hb) hy.2.1
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hfinal : row'.incarnation.send_cold =
      { sc with
        prev_loss_end := i4,
        ts_bytes := row'.incarnation.send_cold.ts_bytes,
        ts_bytes_at := row'.incarnation.send_cold.ts_bytes_at } := by
    split at h
    · split at h
      · obtain rfl := ok_inj h; rfl
      · obtain rfl := ok_inj h; rfl
    · obtain rfl := ok_inj h; rfl
  refine ⟨?_, ?_, ?_, fun hc => ?_, fun hc => ?_, fun hy => ?_, fun hy => ?_⟩
  · rw [hfinal]; exact hsc_pls.1
  · rw [hfinal]; exact hsc_pls.2.2.1
  · rw [hfinal]; exact hsc_pls.2.2.2
  · rw [hfinal]; exact k5.1 hc
  · rw [hfinal]; exact k5.2 hc
  · obtain ⟨mu, ru, h3c⟩ := k3.2.2.1 hy
    rw [hfinal, k4, h3c, cold2]; exact ⟨rfl, rfl⟩
  · rw [hfinal, k4, k3.2.2.2 hy, cold2]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- `Conn::sent_cold` writes `CongCold`, or nothing; with `COLD_TX` set it writes `CongCold`. -/
private theorem sentCold_cong (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : output.Conn.sent_cold iR iM eR eM row plan pm endSeq now = ok row') :
    ((row.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 → CongCold row row' plan endSeq now) ∧
    (CongCold row row' plan endSeq now ∨ CongSame row row') := by
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
  split at h
  · split at h
    · rename_i _ htx
      obtain rfl := ok_inj h
      exact ⟨fun hne => absurd htx hne, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · have := coldTail_cong iR iM eR eM _ _ _ _ _ _ h
      exact ⟨fun _ => this, Or.inl this⟩
  · have := coldTail_cong iR iM eR eM _ _ _ _ _ _ h
    exact ⟨fun _ => this, Or.inl this⟩

/-- The retry block of `Conn::sent`: without text it keeps the send bookkeeping; with text it
runs `sent_cold` (when a cold bit is set) after raising `largest_flight_segment`. -/
private theorem tup_cong (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    (¬ 0 < plan.text.val → (tupToConn tup).incarnation.send_cold = self5.incarnation.send_cold ∧
      (tupToConn tup).incarnation.send = self5.incarnation.send ∧
      (tupToConn tup).incarnation.congestion = self5.incarnation.congestion ∧
      (tupToConn tup).incarnation.cold_mask = self5.incarnation.cold_mask) ∧
    (0 < plan.text.val →
      ((self5.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 →
        CongCold self5 (tupToConn tup) plan end1 now) ∧
      (CongCold self5 (tupToConn tup) plan end1 now ∨ CongSame self5 (tupToConn tup))) := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨tup2, htup2, run⟩ := bind_ok_inv run
    have hfields : (tupToConn tup).incarnation.send_cold =
          (tupToConn tup2).incarnation.send_cold ∧
        (tupToConn tup).incarnation.send = (tupToConn tup2).incarnation.send ∧
        (tupToConn tup).incarnation.congestion = (tupToConn tup2).incarnation.congestion ∧
        (tupToConn tup).incarnation.cold_mask = (tupToConn tup2).incarnation.cold_mask := by
          as_aux_lemma =>
      rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, snd2, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, s7, _, _, _⟩, hq, run⟩ := bind_ok_inv run; simp only [uncurry_apply_pair] at run
      have hs7 : s7 = snd2 := by tup_send_eq hq
      obtain rfl := ok_inj run
      dsimp only [tupToConn]
      exact ⟨rfl, hs7, rfl, rfl⟩
    have hcold := hfields.1
    have hcong : CongCold self5 (tupToConn tup) plan end1 now ↔
        CongCold self5 (tupToConn tup2) plan end1 now := by
      unfold CongCold; rw [hcold]
    have hsame : CongSame self5 (tupToConn tup) ↔ CongSame self5 (tupToConn tup2) := by
      unfold CongSame; rw [hcold]
    rw [hcong, hsame, hcold, hfields.2.1, hfields.2.2.1, hfields.2.2.2]
    split at htup2
    · rename_i hpos
      obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
      simp only [lift, bind_ok] at htup2
      obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
      obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
      obtain rfl := ok_inj htup2
      have hpos' : 0 < plan.text.val := by
        simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hpos
      refine ⟨fun hn => absurd hpos' hn, fun _ => ?_⟩
      dsimp only [tupToConn]
      split at hs6_t
      · have sc := sentCold_cong iR iM eR eM _ _ _ _ _ _ hs6_t
        exact ⟨fun htx => sc.1 htx, sc.2⟩
      · rename_i hmask
        obtain rfl := ok_inj hs6_t
        refine ⟨fun htx => absurd ?_ hmask, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        exact bne_iff_ne.mpr (tx_in_cold _ htx)
    · rename_i hnpos
      have hnpos' : ¬ 0 < plan.text.val := by
        simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hnpos
      obtain rfl := ok_inj htup2
      exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hp => absurd hp hnpos'⟩
  · rename_i hno
    have hnpos : ¬ 0 < plan.text.val := fun hp =>
      hno (by simp [TcpLayerTopTimersTickRow.uscalar_gt_iff, hp])
    obtain rfl := ok_inj run
    exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hp => absurd hp hnpos⟩

/-- The steps of `Conn::sent` after the retry block: they run `sent_cold` for a send of
SYN or FIN without text while `COLD_TX` is set, and keep the bookkeeping otherwise. -/
private theorem after_tuple_cong (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    (¬ (synFin ≠ 0#u8 ∧ plan.text = 0#u64) → CongSame before sent) ∧
    (synFin ≠ 0#u8 → plan.text = 0#u64 →
      ((before.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 →
        CongCold before sent plan endSeq now) ∧
      ((before.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 → CongSame before sent)) := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.send_cold = coldRow.incarnation.send_cold := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      rfl
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      rfl
  have sentCold : sent.incarnation.send_cold = coldRow.incarnation.send_cold := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  have hc : ∀ r : conn.Conn B E, r.incarnation.send_cold = coldRow.incarnation.send_cold →
      (CongCold before coldRow plan endSeq now → CongCold before r plan endSeq now) ∧
      (CongSame before coldRow → CongSame before r) := by
    intro r hr
    exact ⟨fun h => by unfold CongCold at h ⊢; rw [hr]; exact h,
      fun h => by unfold CongSame at h ⊢; rw [hr]; exact h⟩
  have hk := hc sent sentCold
  split at coldRun
  · rename_i hsf
    have hsf' : synFin ≠ 0#u8 := by simpa using hsf
    split at coldRun
    · rename_i ht
      split at coldRun
      · rename_i htx
        have htx' : (before.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 := by simpa using htx
        have sc := sentCold_cong iR iM eR eM _ _ _ _ _ _ coldRun
        exact ⟨fun hn => absurd ⟨hsf', ht⟩ hn,
          fun _ _ => ⟨fun _ => hk.1 (sc.1 htx'), fun h0 => absurd h0 htx'⟩⟩
      · rename_i htx
        obtain rfl := ok_inj coldRun
        exact ⟨fun hn => absurd ⟨hsf', ht⟩ hn,
          fun _ _ => ⟨fun hne => absurd (Classical.not_not.mp (fun h => htx (bne_iff_ne.mpr h))) hne,
            fun _ => hk.2 (CongSame.refl _)⟩⟩
    · rename_i ht
      obtain rfl := ok_inj coldRun
      exact ⟨fun _ => hk.2 (CongSame.refl _), fun _ h0 => absurd h0 ht⟩
  · rename_i hsf
    obtain rfl := ok_inj coldRun
    exact ⟨fun _ => hk.2 (CongSame.refl _),
      fun hne => absurd (Classical.not_not.mp (fun h => hsf (bne_iff_ne.mpr h))) hne⟩

/-- **`Conn::sent` and the loss-recovery bookkeeping.** With `e1` the end of the segment's
sequence space: the previous loss window's start, the loss flight and the round's budget
are kept; outside fast recovery, a send that occupies sequence space while SND.UNA is at the
window's start takes the window's end to the new SND.MAX when it is past it; in fast
recovery such a send is counted in the round and becomes its last. Nothing else changes
them. (`ColdMaskSound`: with `COLD_TX` clear there is no window and no fast recovery.) -/
theorem sent_cong (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) (sound : ColdMaskSound old) :
    ∃ e1 : U64, e1.val = built.plan.seq.val + built.plan.text.val +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1
          else 0) +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1
          else 0) ∧
      sent.incarnation.send_cold.prev_loss_start = old.incarnation.send_cold.prev_loss_start ∧
      sent.incarnation.send_cold.loss_flight = old.incarnation.send_cold.loss_flight ∧
      sent.incarnation.send_cold.ep_seg_budget = old.incarnation.send_cold.ep_seg_budget ∧
      ((old.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
          old.incarnation.congestion.recovery ≠ .Fast ∧
          old.incarnation.send.una = old.incarnation.send_cold.prev_loss_start ∧
          old.incarnation.send_cold.prev_loss_end.val < max e1.val old.incarnation.send.max.val ∧
          built.plan.seq.val < e1.val) →
        sent.incarnation.send_cold.prev_loss_end.val = max e1.val old.incarnation.send.max.val) ∧
      (¬ (old.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
          old.incarnation.congestion.recovery ≠ .Fast ∧
          old.incarnation.send.una = old.incarnation.send_cold.prev_loss_start ∧
          old.incarnation.send_cold.prev_loss_end.val < max e1.val old.incarnation.send.max.val ∧
          built.plan.seq.val < e1.val) →
        sent.incarnation.send_cold.prev_loss_end = old.incarnation.send_cold.prev_loss_end) ∧
      ((old.incarnation.congestion.recovery = .Fast ∧ built.plan.seq.val < e1.val) →
        sent.incarnation.send_cold.ep_seg_sent =
          core.num.U64.saturating_add old.incarnation.send_cold.ep_seg_sent 1#u64 ∧
        sent.incarnation.send_cold.ep_last_seq = built.plan.seq) ∧
      (¬ (old.incarnation.congestion.recovery = .Fast ∧ built.plan.seq.val < e1.val) →
        sent.incarnation.send_cold.ep_seg_sent = old.incarnation.send_cold.ep_seg_sent ∧
        sent.incarnation.send_cold.ep_last_seq = old.incarnation.send_cold.ep_last_seq ∧
        sent.incarnation.send_cold.ep_min_until = old.incarnation.send_cold.ep_min_until ∧
        sent.incarnation.send_cold.ep_round_until = old.incarnation.send_cold.ep_round_until) := by
  apply TcpLayerTopTimersBurstSent.sent_walk_prefix_karn iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields
    _newState _reopen _established _finState hend hendNe _next hmax _acked _unacked tupleRun
    remainder _cold1 _karn keep
  refine ⟨end1, hend, ?_⟩
  have cold5 : self5.incarnation.send_cold = self1.incarnation.send_cold := by
    rw [shape5, shape4, shape3, shape2]
  have cong5 : self5.incarnation.congestion = old.incarnation.congestion := by
    rw [shape5, shape4, shape3, shape2]; exact keep.2.2.2.2.2.2.2
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have max5 : self5.incarnation.send.max = max1 := by rw [shape5]
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, -⟩ := keep
  -- What `sent_cold` wrote on `self5`, read back on `old`.
  have hend_ge : built.plan.seq.val ≤ end1.val := by rw [hend]; omega
  have occ_iff : built.plan.seq.val < end1.val ↔
      (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := by
    rw [← hendNe]
    constructor
    · intro hlt heq; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
    · intro hne; have : end1.val ≠ built.plan.seq.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      omega
  -- With `COLD_TX` clear: no window and no fast recovery.
  have quiet : (old.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 →
      old.incarnation.send_cold.prev_loss_end = 0#u64 ∧
      old.incarnation.congestion.recovery ≠ .Fast := by
    intro h0
    have hnot : coldTx old = false := by
      cases hct : coldTx old
      · rfl
      · exfalso
        apply sound.1 hct
        have := congrArg UScalar.val h0
        rw [UScalar.val_and] at this
        exact this
    unfold coldTx at hnot
    simp only [Bool.or_eq_false_iff] at hnot
    have hple := hnot.1.1.1.1.2
    have hrec := hnot.1.1.1.2
    refine ⟨?_, fun hf => ?_⟩
    · simpa using hple
    · simp only [conn.Conn.congestion] at hrec
      rw [hf] at hrec
      cases hrec
  have hres : (built.plan.seq.val < end1.val ∧ CongCold self5 sent built.plan end1 now) ∨
      (CongSame self5 sent ∧
        (old.incarnation.send_cold.prev_loss_end = 0#u64 ∧
          old.incarnation.congestion.recovery ≠ .Fast ∨ ¬ built.plan.seq.val < end1.val)) := by
    have T := tup_cong iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1 tuple
      tupleRun
    have A := after_tuple_cong iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
    have cold5' : self5.incarnation.send_cold.prev_loss_end = old.incarnation.send_cold.prev_loss_end :=
      by rw [cold5]; exact k2
    by_cases ht : 0 < built.plan.text.val
    · have ht0 : built.plan.text ≠ 0#u64 := fun h0 => by rw [h0] at ht; exact absurd ht (by decide)
      have same := A.1 (fun c => ht0 c.2)
      by_cases htx : (old.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
      · obtain ⟨q1, q2⟩ := quiet htx
        refine Or.inr ⟨?_, Or.inl ⟨q1, q2⟩⟩
        rcases (T.2 ht).2 with c | c
        · exact (c.same_of (by rw [cold5']; exact q1) (by rw [cong5]; exact q2)).trans same
        · exact c.trans same
      · exact Or.inl ⟨occ_iff.mpr (Or.inl ht),
          ((T.2 ht).1 (by rw [mask5]; exact htx)).trans_same same⟩
    · obtain ⟨tc, ts, tg, tm⟩ := T.1 ht
      by_cases hsf : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
      · have ht0 : built.plan.text = 0#u64 := by
          apply UScalar.eq_of_val_eq; have := Nat.eq_zero_of_not_pos ht; simpa using this
        obtain ⟨a1, a2⟩ := A.2 hsf ht0
        by_cases htx : (old.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
        · refine Or.inr ⟨CongSame.of_row tc (a2 (by rw [tm, mask5]; exact htx)),
            Or.inl (quiet htx)⟩
        · exact Or.inl ⟨occ_iff.mpr (Or.inr hsf),
            CongCold.of_row tc ts tg (a1 (by rw [tm, mask5]; exact htx))⟩
      · have same := A.1 (fun c => hsf c.1)
        refine Or.inr ⟨CongSame.of_row tc same, Or.inr ?_⟩
        rw [occ_iff]
        rintro (h | h)
        · exact ht h
        · exact hsf h
  rcases hres with ⟨hocc, hc⟩ | ⟨hs, hq⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hc
    rw [cold5, k1] at a1; rw [cold5, k3] at a2; rw [cold5, k4] at a3
    rw [cold5, k2, k1, cong5, una5, max5] at a4 a5
    rw [cold5, k5, cong5] at a6
    rw [cold5, k5, k6, k7, k8, cong5] at a7
    refine ⟨a1, a2, a3, fun c => ?_, fun c => a5 ?_, fun c => a6 ⟨c.1, c.2⟩, fun c => a7 ?_⟩
    · rw [a4 ⟨c.1, c.2.1, c.2.2.1, by rw [hmax]; exact c.2.2.2.1⟩, hmax]
    · rintro ⟨c1, c2, c3, c4⟩
      exact c ⟨c1, c2, c3, by rw [← hmax]; exact c4, hocc⟩
    · rintro ⟨c1, -⟩; exact c ⟨c1, hocc⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs
    rw [cold5] at a1 a2 a3 a4 a5 a6 a7 a8
    have hC : ¬ (old.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
          old.incarnation.congestion.recovery ≠ .Fast ∧
          old.incarnation.send.una = old.incarnation.send_cold.prev_loss_start ∧
          old.incarnation.send_cold.prev_loss_end.val < max end1.val old.incarnation.send.max.val ∧
          built.plan.seq.val < end1.val) := by
      rintro ⟨c1, -, -, -, c5⟩
      rcases hq with ⟨q1, -⟩ | q
      · exact c1 q1
      · exact q c5
    have hF : ¬ (old.incarnation.congestion.recovery = .Fast ∧ built.plan.seq.val < end1.val) := by
      rintro ⟨c1, c2⟩
      rcases hq with ⟨-, q2⟩ | q
      · exact q2 c1
      · exact q c2
    exact ⟨a1.trans k1, a2.trans k3, a3.trans k4, fun c => absurd c hC, fun _ => a4.trans k2,
      fun c => absurd c hF, fun _ => ⟨a5.trans k5, a6.trans k6, a7.trans k7, a8.trans k8⟩⟩

end Native


/-! ## The previous loss window across our send -/

section PrevLoss

/-- `lossEpisode` after a send: outside an episode with a window, a stream send that occupies
sequence space with SND.UNA at the window's start takes the window's end to SND.NXT when it
is past it; nothing else changes. -/
theorem lossEpisode_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (x : Tx) (m : SendMore) :
    lossEpisode a (tr ++ [.sent x m]) =
      match (lossEpisode a tr).1, (lossEpisode a tr).2 with
      | none, some w =>
        if streamSend a (proj tr) x.seg then
          if (sndState a (proj (tr ++ [.sent x m]))).una == w.start && decide (0 < x.seg.segLen) &&
              lt32 w.windowEnd (sndState a (proj (tr ++ [.sent x m]))).nxt then
            (none, some { w with windowEnd := (sndState a (proj (tr ++ [.sent x m]))).nxt })
          else lossEpisode a tr
        else lossEpisode a tr
      | _, _ => lossEpisode a tr := by
  unfold lossEpisode
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ (none, none) (prefixes tr) = acc
  obtain ⟨a1, a2⟩ := acc
  cases a1 <;> cases a2 <;> rfl

private theorem lt32_ofNat_true' (a b : Nat) (hab : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

private theorem lt32_ofNat_false' (a b : Nat) (hab : b ≤ a) (hd : a - b < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = false := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_false_iff_not, not_and, Nat.not_lt]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

private theorem ofNat_eq_iff (a b : Nat) (hd1 : a - b < 4294967296) (hd2 : b - a < 4294967296) :
    UInt32.ofNat a = UInt32.ofNat b ↔ a = b := by
  constructor
  · intro h
    have := congrArg UInt32.toNat h
    simp only [UInt32.toNat_ofNat'] at this
    have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
    rw [h32] at this
    omega
  · intro h; rw [h]

/-- **`rowPreviousLoss` across our send** (`hprev_loss_step`): the log's window moves as
`lossEpisode_snoc_sent` says and the row's as `sent_cong` says, and they move together. -/
theorem prev_loss_step {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {tx : Tx} {more : SendMore} {seq e1 M : Nat}
    (h0 : rowPreviousLoss row inc)
    (hfast : row.congestion.recovery = .Fast →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (hnfast : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true →
      row.congestion.recovery = .Fast)
    (hsnd_una : (sndState inc.agreed (inc.proto ++ [.sent tx])).una = UInt32.ofNat row'.send.una.val)
    (hsnd_nxt : (sndState inc.agreed (inc.proto ++ [.sent tx])).nxt = UInt32.ofNat M)
    (huna : row'.send.una = row.send.una)
    (hM_ge : row.send.max.val ≤ M)
    (hspan : M - row.send.una.val < 2147483648)
    (hseqw : tx.seg.header.seq = UInt32.ofNat seq) (hseq_le : seq ≤ row.send.max.val)
    (hseq_ge : row.send.una.val ≤ seq + 1)
    (he1 : e1 = seq + tx.seg.segLen) (hM_e1 : M = max e1 row.send.max.val)
    (hrst : tx.seg.header.flags.rst = false)
    (hsnd_old : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val ∧
      (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hmax_una : row.send.una.val ≤ row.send.max.val)
    (hpls : row'.send_cold.prev_loss_start = row.send_cold.prev_loss_start)
    (hC : (row.send_cold.prev_loss_end ≠ 0#u64 ∧ row.congestion.recovery ≠ .Fast ∧
        row.send.una = row.send_cold.prev_loss_start ∧
        row.send_cold.prev_loss_end.val < M ∧ seq < e1) →
      row'.send_cold.prev_loss_end.val = M)
    (hnC : ¬ (row.send_cold.prev_loss_end ≠ 0#u64 ∧ row.congestion.recovery ≠ .Fast ∧
        row.send.una = row.send_cold.prev_loss_start ∧
        row.send_cold.prev_loss_end.val < M ∧ seq < e1) →
      row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end) :
    rowPreviousLoss row' (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hag : (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  have hproj : proj (entries inc.log ++ [Entry.sent tx more]) = inc.proto ++ [.sent tx] := by
    unfold proj
    rw [List.filterMap_append]
    rfl
  unfold rowPreviousLoss at h0 ⊢
  rw [hent, hag, lossEpisode_snoc_sent, hproj, hsnd_una, hsnd_nxt, huna, hpls]
  have hproj0 : proj (entries inc.log) = inc.proto := rfl
  rw [hproj0]
  cases hep : (lossEpisode inc.agreed (entries inc.log)).1 with
  | some ep =>
    have hf : row.congestion.recovery = .Fast := hnfast (by rw [hep]; rfl)
    have hple := hnC (fun c => c.2.1 hf)
    rw [hep] at h0
    dsimp only
    rw [hple]
    cases hw : (lossEpisode inc.agreed (entries inc.log)).2 with
    | none => rw [hw] at h0; exact h0
    | some w =>
      rw [hw] at h0
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h0
      exact ⟨c1, c2, c3, c4, (fun h => by rw [hep] at h; cases h), c6, c7, c8⟩
  | none =>
    have hnf : row.congestion.recovery ≠ .Fast := fun hf => by
      have := hfast hf; rw [hep] at this; cases this
    cases hw : (lossEpisode inc.agreed (entries inc.log)).2 with
    | none =>
      rw [hep, hw] at h0
      dsimp only
      rw [hep, hw]
      rw [hnC (fun c => c.1 h0)]
      exact h0
    | some w =>
      rw [hep, hw] at h0
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h0
      have hbelow := c5 rfl
      dsimp only
      have hu_eq : (UInt32.ofNat row.send.una.val == w.start) =
          decide (row.send.una = row.send_cold.prev_loss_start) := by
        rw [← c2]
        by_cases he : row.send.una = row.send_cold.prev_loss_start
        · rw [he]; simp
        · have hne : row.send.una.val ≠ row.send_cold.prev_loss_start.val :=
            fun hv => he (UScalar.eq_of_val_eq hv)
          have : UInt32.ofNat row.send.una.val ≠ UInt32.ofNat row.send_cold.prev_loss_start.val :=
            fun hq => hne ((ofNat_eq_iff _ _ (by omega) (by omega)).mp hq)
          simp [this, he]
      have hlt_eq : lt32 w.windowEnd (UInt32.ofNat M) =
          decide (row.send_cold.prev_loss_end.val < M) := by
        rw [← c3]
        by_cases hl : row.send_cold.prev_loss_end.val < M
        · rw [lt32_ofNat_true' _ _ hl (by omega)]; simp [hl]
        · rw [lt32_ofNat_false' _ _ (by omega) (by omega)]; simp [hl]
      have hocc : decide (0 < tx.seg.segLen) = decide (seq < e1) := by
        rw [he1]; simp
      by_cases hstream : streamSend inc.agreed inc.proto tx.seg = true
      · rw [ite_eq_left hstream, hu_eq, hlt_eq, hocc]
        by_cases hc : row.send.una = row.send_cold.prev_loss_start ∧
            row.send_cold.prev_loss_end.val < M ∧ seq < e1
        · have hv := hC ⟨c1, hnf, hc.1, hc.2.1, hc.2.2⟩
          have hd : (decide (row.send.una = row.send_cold.prev_loss_start) &&
              decide (seq < e1) && decide (row.send_cold.prev_loss_end.val < M)) = true := by
            simp [hc.1, hc.2.1, hc.2.2]
          rw [ite_eq_left hd]
          have hne : row'.send_cold.prev_loss_end ≠ 0#u64 := by
            intro hz; rw [hz] at hv; have : (0#u64 : U64).val = 0 := rfl; omega
          have hpu : row.send_cold.prev_loss_start.val = row.send.una.val := by rw [hc.1]
          refine ⟨hne, c2, by rw [hv], by omega, fun _ => by omega, by omega, by omega, by omega⟩
        · have hd : (decide (row.send.una = row.send_cold.prev_loss_start) &&
              decide (seq < e1) && decide (row.send_cold.prev_loss_end.val < M)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_contra hx
            simp only [not_or, not_not] at hx
            exact hc ⟨hx.1.1, hx.2, hx.1.2⟩
          rw [ite_eq_right (by rw [hd]; simp)]
          rw [hep, hw]
          have hple := hnC (fun c => hc ⟨c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩)
          rw [hple]
          exact ⟨c1, c2, c3, c4, fun _ => hbelow, c6, c7, c8⟩
      · rw [ite_eq_right hstream, hep, hw]
        -- not a stream send: not an RST, so a keep-alive, which leaves nothing outstanding
        -- and ends at or before SND.MAX = SND.UNA: no growth natively either.
        have hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true := by
          unfold streamSend at hstream
          rw [hrst] at hstream
          simpa using hstream
        have hple : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end := by
          apply hnC
          rintro ⟨-, -, -, hlt, hsl⟩
          unfold keepAliveForm at hka
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hka
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hun⟩, -⟩, hsyn⟩, hfin⟩, -⟩, -⟩, hs⟩, hdl⟩ := hka
          rw [hsnd_old.1, hsnd_old.2] at hun
          have hum : row.send.una.val = row.send.max.val :=
            (ofNat_eq_iff _ _ (by omega) (by omega)).mp hun
          rw [hsnd_old.2, hseqw] at hs
          have hlen : tx.seg.segLen = tx.seg.data.length := by
            unfold Segment.segLen; simp [hsyn, hfin]
          have hseqv : seq + 1 = row.send.max.val := by
            have := congrArg UInt32.toNat hs
            rw [UInt32.toNat_sub] at this
            simp only [UInt32.toNat_ofNat'] at this
            have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
            have h1 : (1 : UInt32).toNat = 1 := rfl
            rw [h32, h1] at this
            omega
          omega
        rw [hple]
        exact ⟨c1, c2, c3, c4, fun _ => hbelow, c6, c7, c8⟩

end PrevLoss


/-! ## Positions that stayed outstanding are below the old SND.MAX -/

/-- **`hprior_occ_lt_max`**: a position `y` in `[SND.UNA, SND.MAX')` that stayed outstanding
to the end of the old log is below the old SND.MAX: the log's SND.UNA and SND.NXT are the
row's (`snd_sync`), and SND.MAX' is within 2^32 of SND.UNA. -/
theorem prior_occ_lt_max {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {M' : Nat}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hest : established inc.agreed inc.proto = true)
    (iss_una : row.send.iss.val ≤ row.send.una.val) (una_max : row.send.una.val ≤ row.send.max.val)
    (hM' : row.send.max.val ≤ M') (hspan : M' - row.send.una.val < 4294967296) :
    ∀ i s n, i < (entries inc.log).length →
      (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      ∀ y, row.send.una.val ≤ y → y < M' →
        occupies s.seg (UInt32.ofNat y) = true →
        (∀ k, i < k → k ≤ (entries inc.log).length →
          outstanding (sndState inc.agreed (proj ((entries inc.log).take k))) (UInt32.ofNat y) = true) →
        y < row.send.max.val := by
  intro i s n hi _ _ y hy1 hy2 _ hstay
  have hout := hstay (entries inc.log).length hi (Nat.le_refl _)
  rw [List.take_length] at hout
  have hgt := TcpLayerTopTimersBurstHost.established_row_una_gt_iss hrm0 hft hest iss_una una_max
  obtain ⟨_, huna, hnxt⟩ := TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hrm0 hft (by omega)
  obtain ⟨yN, h1, h2, h3⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ _ huna hnxt
    una_max (by omega) hout
  have := congrArg UInt32.toNat h3
  simp only [UInt32.toNat_ofNat'] at this
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32] at this
  omega

end TcpLayerTopTimersRowEmitResidual
