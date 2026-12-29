import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.NextSent
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Retrans.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tail

/-! # A segment with no FIN keeps the send stream's FIN

Only `after_fin_sent` writes `send.fin`, and `sent` calls it for a segment that
carries the FIN. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem sent_fin_kept {c c1 : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (noFin : TcpEffect.sentHasFin built.plan = 0#u64) :
    c1.incarnation.send.fin = c.incarnation.send.fin := by
  cases (TcpEffect.sent_effect iR iM eR eM c built now c1).mp run with
  | mk _ resend idle ended karn _ skip ack retrans control tail =>
    obtain ⟨_, rfl, -⟩ := sent_skip_next skip
    rw [sent_tail_frame tail, sent_control_frame control, sent_retrans_frame retrans]
    have resent : ∀ {a b : conn.Conn B E}, TcpEffect.SentResendRun iR iM eR eM a built.plan b →
        b.incarnation.send.fin = a.incarnation.send.fin := by
      intro a b step
      cases step with
      | no_resend _ | waits _ _ _ => rfl
      | resent_text _ _ ran | resent_empty _ _ _ ran =>
        cases (TcpEffect.resent_effect iR iM eR eM a _ _ _ b).mp ran <;> rfl
    have idled : ∀ {a b : conn.Conn B E} {on : Bool},
        TcpEffect.SentIdleRun iR iM eR eM a built.plan now on b →
        b.incarnation.send.fin = a.incarnation.send.fin := by
      intro a b on step
      cases step with
      | off _ => rfl
      | on _ ran =>
        rw [TcpEffect.idle_sent_eq] at ran
        obtain rfl := ok_inj ran
        rfl
    have endKept : ∀ {a b : conn.Conn B E} {d e : U64} {repairs once : Bool},
        TcpEffect.SentEndRun iR iM eR eM a built.plan built.header repairs once b d e →
        b.incarnation.send.fin = a.incarnation.send.fin := by
      intro a b d e repairs once step
      cases step with
      | plain _ _ | syn_only _ _ _ _ _ => rfl
      | with_fin _ some _ _ _ _ _ _ => exact absurd noFin some
    have karned : ∀ {a b : conn.Conn B E} {e m : U64},
        TcpEffect.SentKarnRun iR iM eR eM a built.plan e m now b →
        b.incarnation.send.fin = a.incarnation.send.fin := by
      intro a b e m step
      cases step with
      | skip _ => rfl
      | karn _ ran => rw [sent_karn_fields iR iM eR eM a b _ _ _ _ ran]
    have acked : ∀ {a b : conn.Conn B E} {m : U64} {on changed : Bool},
        TcpEffect.SentAckRun iR iM eR eM a built.plan built.window m on b changed →
        b.incarnation.send.fin = a.incarnation.send.fin := by
      intro a b m on changed step
      cases step with
      | no_ack _ => rfl
      | ack_syn _ _ ran => cases TcpEffect.offered_syn_to_run iR iM eR eM ran; rfl
      | ack _ _ ran => cases TcpEffect.offered_to_run iR iM eR eM ran; rfl
    have first := resent resend
    exact (acked ack).trans ((karned karn).trans ((endKept ended).trans ((idled idle).trans first)))

end TcpLayerTopTimersBurstSent
