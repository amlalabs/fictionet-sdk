import TcpLayer.Effect.Output.SentProbeMs
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.WaitClock
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Retrans.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tail

/-! # The clocks of a send before its tail

`sent_step_clocks` reads `SentStepClocks` off the text and timer step and the cold state of a control segment. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {before acked texted row : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64}
  {changed changed' : Bool}

theorem sent_step_clocks
    (send : acked.incarnation.send = { before.incarnation.send with
      fin := acked.incarnation.send.fin, next := acked.incarnation.send.next, max := acked.incarnation.send.max })
    (highest : acked.incarnation.send.max.val = max endSeq.val before.incarnation.send.max.val)
    (timers : acked.incarnation.timers = { before.incarnation.timers with ack := acked.incarnation.timers.ack })
    (retrans : acked.incarnation.retrans = before.incarnation.retrans)
    (hold : acked.incarnation.ecn.timer_hold = before.incarnation.ecn.timer_hold)
    (rtt : acked.incarnation.rtt = before.incarnation.rtt)
    (text : TcpEffect.SentRetransRun iR iM eR eM before acked plan endSeq now changed texted changed')
    (control : TcpEffect.SentSynFinColdRun iR iM eR eM texted plan prevMax endSeq now row)
    (probing : endSeq = plan.seq → TcpEffect.probing row = TcpEffect.probing before) :
    SentStepClocks now before row plan endSeq := by
  have textFrame := sent_retrans_frame text
  have controlFrame := sent_control_frame control
  have controlRetrans := sent_control_retrans control
  have sendRow : row.incarnation.send = acked.incarnation.send := by rw [controlFrame, textFrame]
  have una : acked.incarnation.send.una = before.incarnation.send.una := by rw [send]
  have deadline : acked.incarnation.timers.retransmit = before.incarnation.timers.retransmit := by rw [timers]
  have textMs := (TcpEffect.sentRetrans_probe_ms text).trans (congrArg (·.probe_ms) retrans)
  have textSince := sent_retrans_since text
  have retry := sent_retrans_retry text
  have firstSent := sent_retrans_una_since text
  rw [una, deadline, retrans, hold] at retry
  unfold TcpEffect.SentArms at retry firstSent
  rw [una, deadline] at retry
  unfold TcpEffect.NoResendClock at textSince
  rw [retrans] at textSince firstSent
  exact
    { una := by rw [sendRow, una]
      iss := by rw [sendRow, send]
      window := by rw [sendRow, send]
      highest := by rw [sendRow]; exact highest
      wait := (TcpEffect.sentSynFinCold_probe_ms control).trans textMs
      since := by
        rcases sent_control_since control with same | ⟨takes, free, started⟩
        · rw [same]; exact textSince
        · rcases textSince with same | ⟨_, free, _⟩
          · unfold TcpEffect.NoResendClock at free
            rw [same, textMs] at free
            exact .inr ⟨takes, free, started⟩
          · exact .inr ⟨takes, free, started⟩
      handoff := by
        rw [controlRetrans]
        exact (sent_retrans_handoff text).imp_left (·.trans (congrArg (·.first_handoff) retrans))
      started := fun starts => by
        have wrote := retry.trans (ite_eq_left starts)
        rw [controlRetrans]
        exact ⟨congrArg (·.1) wrote, congrArg (·.2.1) wrote⟩
      kept := fun starts => by
        rw [controlRetrans]
        exact congrArg (·.1) (retry.trans (ite_eq_right starts))
      owed := by
        rw [controlRetrans]
        exact (sent_retrans_owed text).trans (congrArg (·.probe_owed) retrans)
      persist := (congrArg (·.incarnation.timers.persist) controlFrame).trans
        ((congrArg (·.incarnation.timers.persist) textFrame).trans (congrArg (·.persist) timers))
      rtt := by rw [controlFrame, textFrame, rtt]
      first := fun same => by
        rw [controlRetrans]
        exact firstSent.trans (ite_eq_right fun arms => arms.1.1 same)
      probing }

end TcpLayerTopTimersBurstSent
