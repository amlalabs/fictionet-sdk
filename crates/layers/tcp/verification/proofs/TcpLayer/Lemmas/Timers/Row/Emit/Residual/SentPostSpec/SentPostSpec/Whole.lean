import TcpLayer.Lemmas.Emit.Sent.SentClocks
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec.Tail

/-! # What one run of `Conn::sent` leaves of the RTT settings, the persist timer and the retry limits -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurstSent
open TcpLayerTopTimersWaits (Waits)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row sent : conn.Conn B E} {built : output.Built} {now : U64}

theorem sent_next_rtt_config (run : output.Conn.sent iR iM eR eM row built now = ok sent) :
    sent.next_rtt_config = row.next_rtt_config := by
  apply sent_walk_prefix iR iM eR eM now row sent built run
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ shape1 shape2 shape3 shape4 shape5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    retransRun controlRun tailRun _
  rw [sent_tail_frame tailRun, sent_control_frame controlRun, sent_retrans_frame retransRun, shape5, shape4, shape3,
    shape2, shape1]

/-- The persist timer stops, or runs on, or starts; after a probe of a closed window it waits for the next. -/
theorem sent_persist (run : output.Conn.sent iR iM eR eM row built now = ok sent) :
    (¬ Waits sent ∨ sent.incarnation.send.max ≠ sent.incarnation.send.una →
      sent.incarnation.timers.persist = seq.FAR) ∧
    (Waits sent ∧ sent.incarnation.send.max = sent.incarnation.send.una →
      (sent.incarnation.timers.persist = row.incarnation.timers.persist ∧
        row.incarnation.timers.persist ≠ seq.FAR) ∨
      sent.incarnation.timers.persist.val =
        min (now.val + TcpLayerTopTimersEmitRow.persistDelay sent) seq.FAR.val ∨
      sent.incarnation.timers.persist.val = min (now.val + (TcpEffect.sentProbeMs row).val) seq.FAR.val) := by
  apply sent_walk_prefix iR iM eR eM now row sent built run
  intro _ _ _ _ self5 self6 self7 _ _ _ _ _ _ shape1 shape2 shape3 shape4 shape5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    retransRun controlRun tailRun _
  have wait : self7.incarnation.retrans.probe_ms = row.incarnation.retrans.probe_ms :=
    (TcpEffect.sentSynFinCold_probe_ms controlRun).trans ((TcpEffect.sentRetrans_probe_ms retransRun).trans
      (by rw [shape5, shape4, shape3, shape2, shape1]))
  have frame : self7 = { self7 with
      incarnation.timers.persist := row.incarnation.timers.persist, incarnation.rtt := row.incarnation.rtt
      incarnation.rtt_config := row.incarnation.rtt_config } := by
    rw [sent_control_frame controlRun, sent_retrans_frame retransRun, shape5, shape4, shape3, shape2, shape1]
  have persist : self7.incarnation.timers.persist = row.incarnation.timers.persist := by rw [frame]
  have probe : TcpEffect.sentProbeMs self7 = TcpEffect.sentProbeMs row := by
    unfold TcpEffect.sentProbeMs TcpEffect.rtoMs
    rw [wait, frame]
  rw [← persist, ← probe]
  exact sent_tail_persist tailRun

/-- The retry limits and the probe mark after the send. -/
theorem sent_limits (run : output.Conn.sent iR iM eR eM row built now = ok sent) :
    (sent.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since ∨
      sent.incarnation.retrans.retry_since = now) ∧
    (sent.incarnation.retrans.first_handoff = .None ∨
      sent.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff) ∧
    (row.incarnation.retrans.una_since.val ≤ now.val → sent.incarnation.retrans.una_since.val ≤ now.val) ∧
    (row.incarnation.retrans.probe_since = seq.FAR ∨ row.incarnation.retrans.probe_since.val ≤ now.val →
      sent.incarnation.retrans.probe_since = seq.FAR ∨ sent.incarnation.retrans.probe_since.val ≤ now.val) ∧
    (sent.incarnation.probe_answered = .Yes → row.incarnation.probe_answered = .Yes) := by
  obtain ⟨_, mid, clocks⟩ := TcpLayerTopEmitSentClocks.sent_clocks run
  obtain ⟨retry, una⟩ := clocks.starts_kept
  rw [retry, una, clocks.una_since]
  refine ⟨?_, ?_, fun past => ?_, fun past => ?_, clocks.answered⟩
  · have started := clocks.retry
    split at started
    · exact .inr (Prod.mk.inj started).1
    · exact .inl (Prod.mk.inj started).1
  · cases mark : sent.incarnation.retrans.first_handoff with
    | None => exact .inl rfl
    | Deferred =>
      refine .inr (clocks.handoff ?_).symm
      rcases clocks.tail with same | ⟨_, _, _, same⟩ <;> rw [same] at mark
      · exact mark
      · unfold TcpEffect.sentProbeRow at mark
        dsimp only at mark
        split at mark
        · cases mark
        · exact mark
  · split
    · exact le_rfl
    · exact past
  · have before : mid.incarnation.retrans.probe_since = seq.FAR ∨
        mid.incarnation.retrans.probe_since.val ≤ now.val := by
      rcases clocks.probe_since with same | ⟨_, started⟩
      · rw [same]; exact past
      · rw [started]; exact .inr le_rfl
    rcases clocks.tail with same | ⟨_, _, _, same⟩ <;> rw [same]
    · exact before
    · unfold TcpEffect.sentProbeRow
      dsimp only
      split
      · exact .inr le_rfl
      · exact before

end TcpLayerTopTimersRowEmitResidual
