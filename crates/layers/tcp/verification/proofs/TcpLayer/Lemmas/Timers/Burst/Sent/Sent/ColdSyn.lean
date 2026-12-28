import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Output.SentCold
import TcpLayer.Effect.Output.SentZwp

/-! # `sent_cold` on a SYN -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row sent : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64}

/-- A SYN is no probe of a closed window (`sent_zwp`), so `sent_cold` keeps the retry limits. -/
theorem sent_cold_syn_retrans (syn : (plan.flags &&& arrive.SYN) ≠ 0#u8)
    (run : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans = row.incarnation.retrans := by
  have tail {before : conn.Conn B E}
      (ran : TcpEffect.SentColdTxRun iR iM eR eM before plan prevMax endSeq now sent) :
      sent.incarnation.retrans = before.incarnation.retrans := by
    obtain @⟨self1, self2, _, _, zwp, ecn, _, _⟩ := ran
    have probed : self1 = before := by
      cases zwp with
      | probe _ wrote =>
        exact (Library.ok_inj ((TcpEffect.sent_zwp_syn_eq iR iM eR eM _ _ _ _ syn).symm.trans
          wrote)).symm
      | open_win _ => rfl
    subst probed
    cases ecn with
    | keep _ => rfl
    | clear_cwr _ wrote =>
      obtain ⟨mask, eval⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
      obtain rfl := Library.ok_inj (eval.symm.trans wrote)
      rfl
  cases (TcpEffect.sent_cold_effect iR iM eR eM row plan prevMax endSeq now sent).mp run with
  | iw_only _ _ _ => rfl
  | iw_and_tx _ _ _ ran => have kept := tail ran; exact kept
  | no_iw _ _ ran => have kept := tail ran; exact kept

/-- A send without text spends no Limited Transmit credit. -/
theorem sent_cold_noText_credit (noText : plan.text = 0#u64)
    (limited : TcpEffect.SentColdLimitedRun iR iM eR eM row plan prevMax
      (sent.incarnation.send_cold.limited_sent, sent.incarnation.send_cold.limited_credit)) :
    sent.incarnation.send_cold.limited_credit = row.incarnation.send_cold.limited_credit := by
  generalize after : (sent.incarnation.send_cold.limited_sent,
    sent.incarnation.send_cold.limited_credit) = pair at limited
  cases limited with
  | kept _ _ _ => exact congrArg Prod.snd after
  | taken _ _ guard _ => simp [TcpEffect.sentColdLimitedGuard, noText] at guard

end TcpLayerTopTimersBurstSent
