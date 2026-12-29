import Http1Engine.Effect.Http1.RetryQueueCommand
import Http1BridgeEncoderState

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem emit_refusal_returns (held : RetryQueues s) (why : Refusal) :
    ∃ next, rules.Http1.emit aR aM cB hH kK cC s (.Refused why) = ok next := by
  obtain ⟨events, valid⟩ := held.1
  obtain ⟨answer, queue, pushed, outcome⟩ := QueueProofs.push_spec s.user events valid (.Refused why)
  have addZero : s.user_octets + 0#usize = ok s.user_octets := by
    obtain ⟨sum, read, value⟩ := TableProofs.ok_of_spec
      (UScalar.add_spec (x := s.user_octets) (y := 0#usize) (by scalar_tac))
    have same : sum = s.user_octets := UScalar.eq_of_val_eq (by simpa using value)
    exact same ▸ read
  cases answer with
  | Ok done =>
    cases done
    exact ⟨_, (emit_iff aR aM cB hH kK cC s _ _).mpr
      (.unparked 0#usize rfl queue pushed s.user_octets addZero rfl rfl)⟩
  | Err rejected =>
    exact ⟨_, (emit_iff aR aM cB hH kK cC s _ _).mpr
      (.overrun 0#usize rfl rejected queue pushed rfl)⟩

/-- Once a live command's dispatch returns, queuing an application
refusal cannot prevent the public command from returning. -/
theorem command_returns_of_dispatch {command} (held : RetryQueues s)
    (dispatch : s.connection.live = true →
      ∃ after done, CommandStepRun aR aM cB hH kK cC s after command done) :
    ∃ next, rules.Http1.command aR aM cB hH kK cC s command = ok next := by
  cases live : s.connection.live with
  | false =>
    obtain ⟨next, emit⟩ := emit_refusal_returns aR aM cB hH kK cC held .Closed
    exact ⟨next, (command_iff aR aM cB hH kK cC s next command).mpr (.dead live emit)⟩
  | true =>
    obtain ⟨after, done, ran⟩ := dispatch live
    cases done with
    | true =>
      exact ⟨after, (command_iff aR aM cB hH kK cC s after command).mpr (.accepted live ran)⟩
    | false =>
      have queued := command_step_retryQueues aR aM cB hH kK cC held ran
      have cancelled : ∃ encoder,
          fictionet_proto_http1.http1.encoder.Encoder.cancel_pending kK after.encoder = ok encoder :=
        ⟨_, Http1Bridge.Encoder.cancel_pending_spec kK after.encoder⟩
      obtain ⟨encoder, cancel⟩ := cancelled
      obtain ⟨next, emit⟩ := emit_refusal_returns aR aM cB hH kK cC
        (s := { after with encoder := encoder }) queued .Invalid
      exact ⟨next, (command_iff aR aM cB hH kK cC s next command).mpr
        (.refused live after _ ran cancel emit)⟩

end Http1EnginePorts
