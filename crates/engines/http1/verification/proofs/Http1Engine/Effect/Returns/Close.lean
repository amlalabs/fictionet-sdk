import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.TimeoutStop
import Http1Engine.Effect.Http1.ApplicationClose
import Http1Engine.Effect.Http1.SendCloseDelimitedEnd

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EnginePorts Http1EngineRuns

variable (held : RetryQueues s)

include held

theorem close_delimited_returns :
    Returns (rules.Http1.send_close_delimited_end aR aM cB hH kK cC s) := by
  obtain ⟨_, half⟩ := half_close_returns aR aM cB hH kK cC held
  have queued := half_close_retryQueues aR aM cB hH kK cC held half
  obtain ⟨_, finish⟩ := finish_closure_returns aR aM cB hH kK cC queued
  simp only [rules.Http1.send_close_delimited_end, half, bind_ok, finish]
  split <;> exact ⟨_, rfl⟩

theorem stop_returns : Returns (rules.Http1.stop aR aM cB hH kK cC s) := by
  obtain ⟨_, abandon⟩ := Http1Timeout.abandon_returns aR aM cB hH kK cC held
  have queued := abandon_response_retryQueues aR aM cB hH kK cC held abandon
  obtain ⟨_, half⟩ := half_close_returns aR aM cB hH kK cC queued
  rw [stop_eq, abandon, bind_ok, half, bind_ok]
  exact finish_closure_returns aR aM cB hH kK cC (half_close_retryQueues aR aM cB hH kK cC queued half)
    (writeEnded s.write)

theorem application_close_returns :
    Returns (rules.Http1.application_close aR aM cB hH kK cC s) := by
  obtain ⟨_, stop⟩ := stop_returns aR aM cB hH kK cC s held
  simp only [rules.Http1.application_close, rules.Http1.may_close_locally,
    connection.Rules.may_close, stop, bind_ok]
  split <;> simp only [bind_ok] <;> repeat' first | exact ⟨_, rfl⟩ | split

end Http1EngineReturns
