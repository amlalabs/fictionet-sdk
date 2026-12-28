import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Output.SentCold
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec

/-! # `sent_cold` on the cold send fields and the cold mask

`sent_cold_send_cold` names the cold send fields `Conn::sent_cold` writes, `sent_cold_limited`
says how it writes the two of Limited Transmit, `sent_cold_mask` says which bits of the cold mask
it keeps, and `sent_cold_noText` what a send without text keeps. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row sent : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64}

/-- The cold mask bits `refresh_cold_mask` keeps. -/
abbrev keptMask : U8 := (conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED

/-- `refresh_cold_mask` writes only the cold mask, and keeps its `keptMask` bits. -/
private theorem refresh_kept {x y : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM x = ok y) :
    y.incarnation.send_cold = x.incarnation.send_cold ∧
      y.incarnation.cold_mask &&& keptMask = x.incarnation.cold_mask &&& keptMask ∧
      y.incarnation.ecn = x.incarnation.ecn := by
  obtain ⟨mask, eval⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM x
  have kept := TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_kept iR iM eR eM x mask eval
  obtain rfl := Library.ok_inj (eval.symm.trans run)
  exact ⟨rfl, kept, rfl⟩

/-- The closed window step of `sent_cold` writes neither the cold send fields, the cold mask nor
the ECN state. -/
private theorem zwp_kept
    (run : TcpEffect.SentColdZwpRun iR iM eR eM row plan endSeq now sent) :
    sent.incarnation.send_cold = row.incarnation.send_cold ∧
      sent.incarnation.cold_mask = row.incarnation.cold_mask ∧
      sent.incarnation.ecn = row.incarnation.ecn := by
  cases run with
  | probe _ ran =>
    rw [TcpEffect.sent_zwp_eq] at ran
    obtain rfl := Library.ok_inj ran
    unfold TcpEffect.sentZwpRow
    split <;> exact ⟨rfl, rfl, rfl⟩
  | open_win _ => exact ⟨rfl, rfl, rfl⟩

/-- The ECN step of `sent_cold` keeps the cold send fields, the `keptMask` bits, the ECN-Echo owed
and the ECN timer hold. -/
private theorem ecn_kept
    (run : TcpEffect.SentColdEcnRun iR iM eR eM row plan prevMax sent) :
    sent.incarnation.send_cold = row.incarnation.send_cold ∧
      sent.incarnation.cold_mask &&& keptMask = row.incarnation.cold_mask &&& keptMask ∧
      sent.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed ∧
      sent.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold := by
  cases run with
  | clear_cwr _ ran =>
    have kept := refresh_kept ran
    dsimp only at kept
    exact ⟨kept.1, kept.2.1, by rw [kept.2.2], by rw [kept.2.2]⟩
  | keep _ => exact ⟨rfl, rfl, rfl, rfl⟩

/-- The cold send fields the `COLD_TX` part of `sent_cold` writes. -/
private abbrev TxWrites (before after : conn.SendCold) : Prop :=
  after = { before with
    timer_resent := after.timer_resent
    prev_loss_end := after.prev_loss_end
    ts_bytes := after.ts_bytes
    ts_bytes_at := after.ts_bytes_at
    ep_seg_sent := after.ep_seg_sent
    ep_last_seq := after.ep_last_seq
    ep_min_until := after.ep_min_until
    ep_round_until := after.ep_round_until }

private theorem TxWrites.trans {a b c : conn.SendCold} (ab : TxWrites a b) (bc : TxWrites b c) :
    TxWrites a c := by
  unfold TxWrites at *
  rw [bc, ab]

private theorem timeout_writes {cold : conn.SendCold}
    (run : TcpEffect.SentColdTimeoutRun row plan prevMax endSeq cold) :
    TxWrites row.incarnation.send_cold cold := by
  cases run <;> rfl

private theorem round_writes {before after : conn.SendCold}
    (run : TcpEffect.SentColdRoundRun row before plan endSeq now after) :
    TxWrites before after := by
  cases run with
  | fast _ _ ran =>
    obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok ran
    rfl
  | skip _ => rfl

private theorem final_writes (cold : conn.SendCold) :
    TxWrites cold (TcpEffect.sentColdFinalCold row cold plan now) := by
  unfold TxWrites TcpEffect.sentColdFinalCold
  dsimp only
  split
  · split <;> rfl
  · rfl

/-- What the `COLD_TX` part of `sent_cold` writes of the cold send fields, and the mask bits
it keeps. -/
private theorem sent_cold_tx
    (run : TcpEffect.SentColdTxRun iR iM eR eM row plan prevMax endSeq now sent) :
    TxWrites row.incarnation.send_cold sent.incarnation.send_cold ∧
    sent.incarnation.cold_mask &&& keptMask = row.incarnation.cold_mask &&& keptMask := by
  obtain ⟨zwp, ecn, timeout, round⟩ := run
  have zwpKept := zwp_kept zwp
  have ecnKept := ecn_kept ecn
  refine ⟨?_, ecnKept.2.1.trans (congrArg (· &&& keptMask) zwpKept.2.1)⟩
  rw [← zwpKept.1, ← ecnKept.1]
  exact ((timeout_writes timeout).trans (round_writes round)).trans (final_writes _)

/-- Without text and with no previous loss window, the `COLD_TX` part of `sent_cold` keeps the
ECN-Echo owed, the ECN timer hold, the timestamp octet count and its clock, and the empty previous
loss window. -/
private theorem sent_cold_tx_noText (noText : plan.text = 0#u64)
    (noLoss : row.incarnation.send_cold.prev_loss_end = 0#u64)
    (run : TcpEffect.SentColdTxRun iR iM eR eM row plan prevMax endSeq now sent) :
    sent.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed ∧
    sent.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold ∧
    sent.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
    sent.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
    sent.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end := by
  obtain ⟨zwp, ecn, timeout, round⟩ := run
  rename_i self1 self2 sc sc1
  have zwpKept := zwp_kept zwp
  have ecnKept := ecn_kept ecn
  have timed : sc.ts_bytes = self2.incarnation.send_cold.ts_bytes ∧
      sc.ts_bytes_at = self2.incarnation.send_cold.ts_bytes_at ∧
      sc.prev_loss_end = self2.incarnation.send_cold.prev_loss_end := by
    cases timeout <;> exact ⟨rfl, rfl, rfl⟩
  have counted : sc1.ts_bytes = sc.ts_bytes ∧ sc1.ts_bytes_at = sc.ts_bytes_at ∧
      sc1.prev_loss_end = sc.prev_loss_end := by
    cases round with
    | fast _ _ ran =>
      obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok ran
      exact ⟨rfl, rfl, rfl⟩
    | skip _ => exact ⟨rfl, rfl, rfl⟩
  rw [ecnKept.1, zwpKept.1] at timed
  have loss : sc1.prev_loss_end = row.incarnation.send_cold.prev_loss_end :=
    counted.2.2.trans timed.2.2
  have final : TcpEffect.sentColdFinalCold self2 sc1 plan now = sc1 := by
    have none : TcpEffect.sentColdPrevLossEnd self2 sc1 = sc1.prev_loss_end := by
      unfold TcpEffect.sentColdPrevLossEnd
      rw [loss, noLoss]
      rfl
    unfold TcpEffect.sentColdFinalCold
    rw [none, noText]
    simp
  refine ⟨ecnKept.2.2.1.trans (congrArg conn.EcnState.ece_owed zwpKept.2.2),
    ecnKept.2.2.2.trans (congrArg conn.EcnState.timer_hold zwpKept.2.2), ?_⟩
  change (TcpEffect.sentColdFinalCold self2 sc1 plan now).ts_bytes = _ ∧
    (TcpEffect.sentColdFinalCold self2 sc1 plan now).ts_bytes_at = _ ∧
    (TcpEffect.sentColdFinalCold self2 sc1 plan now).prev_loss_end = _
  rw [final]
  exact ⟨counted.1.trans timed.1, counted.2.1.trans timed.2.1, loss⟩

/-- Without text and with no previous loss window, `sent_cold` keeps the ECN-Echo owed, the ECN
timer hold, the timestamp octet count and its clock, and the empty previous loss window. -/
theorem sent_cold_noText (noText : plan.text = 0#u64)
    (noLoss : row.incarnation.send_cold.prev_loss_end = 0#u64)
    (run : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed ∧
    sent.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold ∧
    sent.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
    sent.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
    sent.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end := by
  cases (TcpEffect.sent_cold_effect iR iM eR eM row plan prevMax endSeq now sent).mp run with
  | iw_only _ _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | iw_and_tx _ _ _ tail =>
    have kept := sent_cold_tx_noText noText (by exact noLoss) tail
    exact kept
  | no_iw _ _ tail =>
    have kept := sent_cold_tx_noText noText (by exact noLoss) tail
    exact kept

/-- The cold send fields `sent_cold` writes; every other one is the row's. -/
theorem sent_cold_send_cold
    (run : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.send_cold = { row.incarnation.send_cold with
      limited_sent := sent.incarnation.send_cold.limited_sent
      limited_credit := sent.incarnation.send_cold.limited_credit
      iw_sent := sent.incarnation.send_cold.iw_sent
      timer_resent := sent.incarnation.send_cold.timer_resent
      prev_loss_end := sent.incarnation.send_cold.prev_loss_end
      ts_bytes := sent.incarnation.send_cold.ts_bytes
      ts_bytes_at := sent.incarnation.send_cold.ts_bytes_at
      ep_seg_sent := sent.incarnation.send_cold.ep_seg_sent
      ep_last_seq := sent.incarnation.send_cold.ep_last_seq
      ep_min_until := sent.incarnation.send_cold.ep_min_until
      ep_round_until := sent.incarnation.send_cold.ep_round_until } := by
  cases (TcpEffect.sent_cold_effect iR iM eR eM row plan prevMax endSeq now sent).mp run with
  | iw_only _ _ _ => rfl
  | iw_and_tx _ _ _ tail => rw [(sent_cold_tx tail).1]
  | no_iw _ _ tail => rw [(sent_cold_tx tail).1]

/-- `sent_cold` writes the two fields of Limited Transmit as its first step does. -/
theorem sent_cold_limited
    (run : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok sent) :
    TcpEffect.SentColdLimitedRun iR iM eR eM row plan prevMax
      (sent.incarnation.send_cold.limited_sent, sent.incarnation.send_cold.limited_credit) := by
  cases (TcpEffect.sent_cold_effect iR iM eR eM row plan prevMax endSeq now sent).mp run with
  | iw_only limited _ _ => exact limited
  | iw_and_tx limited _ _ tail => rw [(sent_cold_tx tail).1]; exact limited
  | no_iw limited _ tail => rw [(sent_cold_tx tail).1]; exact limited

/-- `sent_cold` keeps the mask bits `refresh_cold_mask` keeps. -/
theorem sent_cold_mask
    (run : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.cold_mask &&& keptMask = row.incarnation.cold_mask &&& keptMask := by
  cases (TcpEffect.sent_cold_effect iR iM eR eM row plan prevMax endSeq now sent).mp run with
  | iw_only _ _ _ => rfl
  | iw_and_tx _ _ _ tail => exact (sent_cold_tx tail).2
  | no_iw _ _ tail => exact (sent_cold_tx tail).2

/-- The Limited Transmit step never raises the credit and never lowers the count of text. -/
theorem limited_run_le {after : U64 × U8}
    (run : TcpEffect.SentColdLimitedRun iR iM eR eM row plan prevMax after) :
    row.incarnation.send_cold.limited_sent.val ≤ after.1.val ∧
      after.2.val ≤ row.incarnation.send_cold.limited_credit.val := by
  cases run with
  | kept _ _ _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | taken _ _ _ spent =>
    refine ⟨?_, ?_⟩
    · have added := core.num.U64.saturating_add_val_eq
        row.incarnation.send_cold.limited_sent plan.text
      have top : UScalar.max .U64 = U64.max := by scalar_tac
      change row.incarnation.send_cold.limited_sent.val ≤
        (core.num.U64.saturating_add row.incarnation.send_cold.limited_sent plan.text).val
      scalar_tac
    · have e := UScalar.sub_equiv row.incarnation.send_cold.limited_credit 1#u8
      rw [spent] at e
      obtain ⟨_, taken, _⟩ := e
      dsimp only
      omega

/-- New text at SND.MAX with credit left and the flight at or above the window spends the credit:
its octets are added, saturating. -/
theorem limited_run_spends {after : U64 × U8}
    (run : TcpEffect.SentColdLimitedRun iR iM eR eM row plan prevMax after)
    (credit : row.incarnation.send_cold.limited_credit ≠ 0#u8) (text : 0 < plan.text.val)
    (new : plan.seq = prevMax)
    (full : row.incarnation.congestion.cwnd.val ≤ prevMax.val - row.incarnation.send.una.val) :
    after.1.val =
      min (row.incarnation.send_cold.limited_sent.val + plan.text.val) U64.max := by
  cases run with
  | taken _ _ _ _ =>
    have added := core.num.U64.saturating_add_val_eq
      row.incarnation.send_cold.limited_sent plan.text
    have top : UScalar.max .U64 = U64.max := by scalar_tac
    rw [top, Nat.min_comm] at added
    exact added
  | kept _ room off =>
    refine absurd off (Bool.not_eq_false _ ▸ ?_)
    have left : 0 < row.incarnation.send_cold.limited_credit.val := by
      rcases Nat.eq_zero_or_pos row.incarnation.send_cold.limited_credit.val with zero | pos
      · exact absurd (UScalar.eq_of_val_eq zero) credit
      · exact pos
    rw [← TcpEffect.sub0_val room] at full
    unfold TcpEffect.sentColdLimitedGuard
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨left, text⟩, new⟩, .inl full⟩

end TcpLayerTopTimersBurstSent
