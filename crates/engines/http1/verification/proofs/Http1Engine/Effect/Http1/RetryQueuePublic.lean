import Http1Engine.Effect.Http1.RetryQueueCommand
import Http1Engine.Effect.Http1.RetryQueueAdvance

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- A public call that runs the engine, including an intake refusal. -/
inductive RetryQueueInput (s next : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | above {now command answer}
      (run : Http1.take_above aR aM cB hH kK cC s now command = ok (answer, next))
  | below {now event answer}
      (run : Http1.take_below aR aM cB hH kK cC s now event = ok (answer, next))
  | step {now did}
      (run : Http1.step aR aM cB hH kK cC s now = ok (did, next))

/-- Running the engine leaves both queues valid. -/
theorem RetryQueueInput.keeps (call : RetryQueueInput aR aM cB hH kK cC s next)
    (held : RetryQueues s) : RetryQueues next := by
  cases call with
  | above run =>
    exact take_above_retryQueues_of_command aR aM cB hH kK cC held
      (command_retryQueues aR aM cB hH kK cC) run
  | below run =>
    exact take_below_retryQueues_of_advance aR aM cB hH kK cC
      (advance_retryQueues aR aM cB hH kK cC) held run
  | step run =>
    exact step_retryQueues_of_advance aR aM cB hH kK cC
      (advance_retryQueues aR aM cB hH kK cC) held run

theorem take_above_retryQueues {now command answer} (held : RetryQueues s)
    (run : Http1.take_above aR aM cB hH kK cC s now command = ok (answer, next)) :
    RetryQueues next :=
  RetryQueueInput.keeps aR aM cB hH kK cC (.above run) held

theorem take_below_retryQueues {now event answer} (held : RetryQueues s)
    (run : Http1.take_below aR aM cB hH kK cC s now event = ok (answer, next)) :
    RetryQueues next :=
  RetryQueueInput.keeps aR aM cB hH kK cC (.below run) held

theorem step_retryQueues {now did} (held : RetryQueues s)
    (run : Http1.step aR aM cB hH kK cC s now = ok (did, next)) :
    RetryQueues next :=
  RetryQueueInput.keeps aR aM cB hH kK cC (.step run) held

end Http1EnginePorts
