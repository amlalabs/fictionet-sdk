import Http1Engine.Effect.Http1.RetryQueueBody
import Http1Engine.Effect.Http1.ClientRequest
import Http1Engine.Effect.Http1.Insert
import Http1Engine.Effect.Http1.Process
import Http1Engine.Effect.Http1.Processed

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem encode_request_retryQueues {head line room kind wait ctx out} (held : RetryQueues s)
    (run : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (out, next)) : RetryQueues next := by
  cases (encode_request_iff aR aM cB hH kK cC s head line room kind wait ctx (out, next)).mp run
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
    exact held

theorem insert_retryQueues {number head out} (held : RetryQueues s)
    (run : rules.Http1.insert aR aM cB hH kK cC s number head = ok (out, next)) :
    RetryQueues next := by
  cases (http1_insert_iff aR aM cB hH kK cC s next number head out).mp run <;>
    subst next <;> exact held

private theorem start_request_body_retryQueues {number kind wait expects} (held : RetryQueues s)
    (run : rules.Http1.start_request_body aR aM cB hH kK cC s number kind wait expects = ok next) :
    RetryQueues next := by
  cases (start_request_body_iff aR aM cB hH kK cC s next number kind wait expects).mp run <;>
    subst next <;> exact held

theorem client_request_retryQueues {head line room kind wait ctx done} (held : RetryQueues s)
    (run : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (done, next)) : RetryQueues next := by
  cases (client_request_iff aR aM cB hH kK cC s head line room kind wait ctx (done, next)).mp run
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
  case encodeNone =>
    rename_i encode
    exact encode_request_retryQueues aR aM cB hH kK cC held encode
  case overrun =>
    rename_i encode _ _ _
    have before := encode_request_retryQueues aR aM cB hH kK cC held encode
    exact before
  case insertNone =>
    rename_i encode _ _ _ insert
    have before := encode_request_retryQueues aR aM cB hH kK cC held encode
    refine insert_retryQueues aR aM cB hH kK cC ?_ insert
    exact before
  case sent =>
    rename_i encode _ _ _ insert active start send
    have before := encode_request_retryQueues aR aM cB hH kK cC held encode
    have inserted := insert_retryQueues aR aM cB hH kK cC (by exact before) insert
    have timed := active_retryQueues aR aM cB hH kK cC (by exact inserted) active
    refine send_retryQueues aR aM cB hH kK cC ?_ send
    split at start
    · rw [← ok_eq_ok.mp start]
      exact timed
    · exact start_request_body_retryQueues aR aM cB hH kK cC timed start
  all_goals exact held

theorem process_retryQueues {number done} (held : RetryQueues s)
    (run : rules.Http1.process aR aM cB hH kK cC s number = ok (done, next)) :
    RetryQueues next := by
  cases (process_iff aR aM cB hH kK cC s number (done, next)).mp run <;>
    rename_i eq <;> have same := (Prod.mk.inj eq).2 <;> subst next <;> exact held

theorem processed_retryQueues {number done} (held : RetryQueues s)
    (run : rules.Http1.processed aR aM cB hH kK cC s number = ok (done, next)) :
    RetryQueues next := by
  cases (processed_iff aR aM cB hH kK cC s number (done, next)).mp run <;>
    rename_i eq <;> have same := (Prod.mk.inj eq).2 <;> subst next <;> exact held

end Http1EnginePorts
