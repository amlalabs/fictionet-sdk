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
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tail
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Output.Sent.ArmFields
import TcpLayer.Effect.Seq.Max64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # TcpLayerTopTimersRowEmitResidualCongSent: what `Conn::sent` does to the loss-recovery bookkeeping

`Conn::sent_cold` (output.rs) is the only step of `Conn::sent` that writes the previous
loss window's end (`prev_loss_end`) and the fast-recovery round's count (`ep_seg_sent`,
`ep_last_seq`) and ends (`ep_min_until`, `ep_round_until`; `round_sent`); `Conn::resent`, the retry block and the steps after it keep
them, the window's start, the loss flight and the round's budget. `sent_cold` runs on a send
that occupies sequence space while `COLD_TX` is set (`sent_cong`). -/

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
    row'.incarnation.send_cold.ep_last_seq = plan.seq ∧
    ∃ (mrs : Option U64) (rr : U64),
      row'.incarnation.send_cold.ep_min_until =
        TcpEffect.greater row.incarnation.send_cold.ep_min_until
          (core.num.U64.saturating_add now (mrs.getD 0#u64)) ∧
      row'.incarnation.send_cold.ep_round_until =
        TcpEffect.greater row.incarnation.send_cold.ep_round_until
          (core.num.U64.saturating_add now (TcpEffect.greater rr 1#u64))) ∧
  (¬ (row.incarnation.congestion.recovery = .Fast ∧ plan.seq.val < endSeq.val) →
    row'.incarnation.send_cold.ep_seg_sent = row.incarnation.send_cold.ep_seg_sent ∧
    row'.incarnation.send_cold.ep_last_seq = row.incarnation.send_cold.ep_last_seq ∧
    (row'.incarnation.send_cold.ep_min_until, row'.incarnation.send_cold.ep_round_until) =
    (row.incarnation.send_cold.ep_min_until, row.incarnation.send_cold.ep_round_until))

/-- Nothing written: every field `CongCold` reads is kept. -/
def CongSame (row row' : conn.Conn B E) : Prop :=
  row'.incarnation.send_cold.prev_loss_start = row.incarnation.send_cold.prev_loss_start ∧
  row'.incarnation.send_cold.loss_flight = row.incarnation.send_cold.loss_flight ∧
  row'.incarnation.send_cold.ep_seg_budget = row.incarnation.send_cold.ep_seg_budget ∧
  row'.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
  row'.incarnation.send_cold.ep_seg_sent = row.incarnation.send_cold.ep_seg_sent ∧
  row'.incarnation.send_cold.ep_last_seq = row.incarnation.send_cold.ep_last_seq ∧
  (row'.incarnation.send_cold.ep_min_until, row'.incarnation.send_cold.ep_round_until) =
    (row.incarnation.send_cold.ep_min_until, row.incarnation.send_cold.ep_round_until)

theorem CongSame.refl (row : conn.Conn B E) : CongSame row row :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CongSame.of_cold {row row' : conn.Conn B E}
    (h : row'.incarnation.send_cold = row.incarnation.send_cold) : CongSame row row' := by
  unfold CongSame; rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem u64_lt_iff (a b : U64) : a < b ↔ a.val < b.val := by
  constructor <;> intro h <;> scalar_tac

/-- `COLD_TX` is one of the cold bits the retry block tests. -/
private theorem tx_in_cold (m : U8) (h : (m &&& conn.COLD_TX) ≠ 0#u8) :
    (m &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8 := by
  intro h0
  apply h
  have e1 : conn.COLD_TX = 1#u8 := by simp [conn.COLD_TX_eq]
  have e2 : conn.COLD_IW = 8#u8 := by simp [conn.COLD_IW_eq]
  have e3 : conn.COLD_LIMITED = 16#u8 := by simp [conn.COLD_LIMITED_eq]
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
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩

theorem CongCold.trans_same {r1 r2 r3 : conn.Conn B E} {plan : output.Plan} {e now : U64}
    (h1 : CongCold r1 r2 plan e now) (h2 : CongSame r2 r3) : CongCold r1 r3 plan e now := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, fun c => b4.trans (a4 c), fun c => b4.trans (a5 c),
    fun c => ?_, fun c => ?_⟩
  · obtain ⟨x1, x2, mrs, rr, y1, y2⟩ := a6 c
    obtain ⟨b7a, b7b⟩ := Prod.mk.inj b7
    exact ⟨b5.trans x1, b6.trans x2, mrs, rr, b7a.trans y1, b7b.trans y2⟩
  · obtain ⟨x1, x2, x3⟩ := a7 c; exact ⟨b5.trans x1, b6.trans x2, b7.trans x3⟩

/-- Outside fast recovery and with no previous loss window, `CongCold` writes nothing. -/
theorem CongCold.same_of {r r' : conn.Conn B E} {plan : output.Plan} {e now : U64}
    (h : CongCold r r' plan e now) (h0 : r.incarnation.send_cold.prev_loss_end = 0#u64)
    (hf : r.incarnation.congestion.recovery ≠ .Fast) : CongSame r r' := by
  obtain ⟨a1, a2, a3, -, a5, -, a7⟩ := h
  obtain ⟨b1, b2, b3⟩ := a7 (fun c => hf c.1)
  exact ⟨a1, a2, a3, a5 (fun c => c.1 h0), b1, b2, b3⟩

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

private theorem fast_iff (r : congestion.Recovery) :
    TcpEffect.sentColdIsFast r = true ↔ r = .Fast := by
  cases r <;> simp [TcpEffect.sentColdIsFast]

variable {iR iM eR eM} {self row sent : conn.Conn B E} {plan : output.Plan}
  {prevMax endSeq now : U64}

/-- The cold tail of `Conn::sent_cold` writes `CongCold`. -/
private theorem coldTail_cong
    (run : TcpEffect.SentColdTxRun iR iM eR eM row plan prevMax endSeq now sent) :
    CongCold row sent plan endSeq now := by
  obtain ⟨zwp, ecn, timeout, round⟩ := run
  rename_i self1 self2 sc sc1
  have kept1 : self1.incarnation.send_cold = row.incarnation.send_cold ∧
      self1.incarnation.send = row.incarnation.send ∧
      self1.incarnation.congestion = row.incarnation.congestion := by
    cases zwp with
    | probe _ ran =>
      rw [TcpEffect.sent_zwp_eq] at ran
      obtain rfl := ok_inj ran
      unfold TcpEffect.sentZwpRow
      split <;> exact ⟨rfl, rfl, rfl⟩
    | open_win _ => exact ⟨rfl, rfl, rfl⟩
  have kept2 : self2.incarnation.send_cold = self1.incarnation.send_cold ∧
      self2.incarnation.send = self1.incarnation.send ∧
      self2.incarnation.congestion = self1.incarnation.congestion := by
    cases ecn with
    | clear_cwr _ ran =>
      rw [(TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM _ _ ran).1]
      exact ⟨rfl, rfl, rfl⟩
    | keep _ => exact ⟨rfl, rfl, rfl⟩
  have send2 : self2.incarnation.send = row.incarnation.send := kept2.2.1.trans kept1.2.1
  have cong2 : self2.incarnation.congestion = row.incarnation.congestion := kept2.2.2.trans kept1.2.2
  have timed : sc = { row.incarnation.send_cold with timer_resent := sc.timer_resent } := by
    rw [← kept1.1, ← kept2.1]
    cases timeout <;> rfl
  have counted : ((row.incarnation.congestion.recovery = .Fast ∧ plan.seq.val < endSeq.val) →
        ∃ mrs rr, sc1 = TcpLayerTopTimersEmitSent.roundSentCold sc mrs rr plan.seq now) ∧
      (¬ (row.incarnation.congestion.recovery = .Fast ∧ plan.seq.val < endSeq.val) → sc1 = sc) := by
    rw [← cong2]
    cases round with
    | fast fast more ran =>
      obtain ⟨rr, spec⟩ := TcpLayerTopTimersEmitSent.round_sent_spec sc self2.incarnation.rtt
        self2.incarnation.min_rtt_sample plan.seq now
      rw [spec] at ran
      obtain rfl := ok_inj ran
      exact ⟨fun _ => ⟨_, rr, rfl⟩, fun out => absurd ⟨fast, (u64_lt_iff _ _).mp more⟩ out⟩
    | skip none =>
      refine ⟨fun live => ?_, fun _ => rfl⟩
      exact Bool.noConfusion (none.symm.trans (Bool.and_eq_true_iff.mpr
        ⟨(fast_iff _).mpr live.1, decide_eq_true ((u64_lt_iff _ _).mpr live.2)⟩))
  have window : sc1.prev_loss_start = row.incarnation.send_cold.prev_loss_start ∧
      sc1.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      sc1.loss_flight = row.incarnation.send_cold.loss_flight ∧
      sc1.ep_seg_budget = row.incarnation.send_cold.ep_seg_budget := by
    by_cases live : row.incarnation.congestion.recovery = .Fast ∧ plan.seq.val < endSeq.val
    · obtain ⟨mrs, rr, e⟩ := counted.1 live
      rw [e, timed]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [counted.2 live, timed]; exact ⟨rfl, rfl, rfl, rfl⟩
  have final : (TcpEffect.sentColdFinalCold self2 sc1 plan now) =
      { sc1 with
        prev_loss_end := TcpEffect.sentColdPrevLossEnd self2 sc1
        ts_bytes := (TcpEffect.sentColdFinalCold self2 sc1 plan now).ts_bytes
        ts_bytes_at := (TcpEffect.sentColdFinalCold self2 sc1 plan now).ts_bytes_at } := by
    unfold TcpEffect.sentColdFinalCold
    dsimp only
    split
    · split <;> rfl
    · rfl
  have lossEnd : TcpEffect.sentColdPrevLossEnd self2 sc1 =
      if row.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
        row.incarnation.congestion.recovery ≠ .Fast ∧
        row.incarnation.send.una = row.incarnation.send_cold.prev_loss_start ∧
        row.incarnation.send_cold.prev_loss_end.val < row.incarnation.send.max.val
      then row.incarnation.send.max else row.incarnation.send_cold.prev_loss_end := by
    unfold TcpEffect.sentColdPrevLossEnd
    rw [send2, cong2, window.1, window.2.1]
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, fast_iff, gt_iff_lt,
      u64_lt_iff, and_assoc]
  refine ⟨?_, ?_, ?_, fun live => ?_, fun out => ?_, fun live => ?_, fun out => ?_⟩ <;>
    dsimp only
  · rw [final]; exact window.1
  · rw [final]; exact window.2.2.1
  · rw [final]; exact window.2.2.2
  · rw [final]; exact lossEnd.trans (ite_eq_left live)
  · rw [final]; exact lossEnd.trans (ite_eq_right out)
  · obtain ⟨mrs, rr, e⟩ := counted.1 live
    rw [final, e, timed]; exact ⟨rfl, rfl, mrs, rr, rfl, rfl⟩
  · rw [final, counted.2 out, timed]; exact ⟨rfl, rfl, rfl⟩

/-- `Conn::sent_cold` writes `CongCold`, or nothing; with `COLD_TX` set it writes `CongCold`. -/
private theorem sentCold_cong
    (ran : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok sent) :
    ((row.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 → CongCold row sent plan endSeq now) ∧
    (CongCold row sent plan endSeq now ∨ CongSame row sent) := by
  cases (TcpEffect.sent_cold_effect iR iM eR eM row plan prevMax endSeq now sent).mp ran with
  | iw_only _ _ clear =>
    exact ⟨fun set => absurd clear set, .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | iw_and_tx _ _ _ tail =>
    have wrote := coldTail_cong tail
    exact ⟨fun _ => wrote, .inl wrote⟩
  | no_iw _ _ tail =>
    have wrote := coldTail_cong tail
    exact ⟨fun _ => wrote, .inl wrote⟩

/-- The text and timer step of `Conn::sent`: without text it keeps the send bookkeeping; with
text it runs `sent_cold` (when a cold bit is set) after raising `largest_flight_segment`. -/
theorem sent_retrans_cong {changed changed' : Bool}
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    (¬ 0 < plan.text.val → sent.incarnation.send_cold = row.incarnation.send_cold ∧
      sent.incarnation.send = row.incarnation.send ∧
      sent.incarnation.congestion = row.incarnation.congestion ∧
      sent.incarnation.cold_mask = row.incarnation.cold_mask) ∧
    (0 < plan.text.val →
      ((row.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 → CongCold row sent plan endSeq now) ∧
      (CongCold row sent plan endSeq now ∨ CongSame row sent)) := by
  cases run with
  | skip none =>
    exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun text => Bool.noConfusion (none.symm.trans
      ((TcpEffect.sentNeedsRetrans_iff _ _ _ _).mpr (.inl text)))⟩
  | empty _ noText _ => exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun text => absurd text noText⟩
  | text_hot text _ _ hot =>
    exact ⟨fun none => absurd text none, fun _ => ⟨fun set => absurd hot (tx_in_cold _ set),
      .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  | text_cold text _ _ _ ran =>
    have wrote := sentCold_cong ran
    exact ⟨fun none => absurd text none, fun _ => ⟨fun set => wrote.1 set, wrote.2⟩⟩

/-- The last steps of `Conn::sent`: they run `sent_cold` for a send of SYN or FIN without text
while `COLD_TX` is set, and keep the bookkeeping otherwise. -/
theorem sent_control_tail_cong {idle changed : Bool} {cold : conn.Conn B E}
    (controlRun : TcpEffect.SentSynFinColdRun iR iM eR eM row plan prevMax endSeq now cold)
    (tailRun : TcpEffect.SentTailRun iR iM eR eM cold plan now idle changed sent) :
    (¬ (TcpEffect.sentSynFin plan ≠ 0#u8 ∧ plan.text = 0#u64) → CongSame row sent) ∧
    (TcpEffect.sentSynFin plan ≠ 0#u8 → plan.text = 0#u64 →
      ((row.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 → CongCold row sent plan endSeq now) ∧
      ((row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 → CongSame row sent)) := by
  have tail : CongSame cold sent := .of_cold
    (congrArg (·.incarnation.send_cold) (TcpLayerTopTimersBurstSent.sent_tail_frame tailRun))
  cases controlRun with
  | cold control noText set ran =>
    exact ⟨fun out => absurd ⟨control, noText⟩ out, fun _ _ =>
      ⟨fun _ => ((sentCold_cong ran).1 set).trans_same tail, fun clear => absurd clear set⟩⟩
  | skip skipped =>
    refine ⟨fun _ => tail, fun control noText => ⟨fun set => ?_, fun _ => tail⟩⟩
    rcases skipped with none | text | clear
    · exact absurd none control
    · exact absurd noText text
    · exact absurd clear set

end Native

section PrevLoss

/-! ## The previous loss window across our send -/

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
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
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
