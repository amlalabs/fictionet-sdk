import Http1Engine.Effect.Http1.RetryQueueRequest
import Http1Engine.Effect.Http1.ServerHead
import Http1Engine.Effect.Http1.ServerRejected
import Http1Engine.Effect.Http1.ExposeRequestFields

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

private theorem expose_request_fields_retryQueues {absolute} (held : RetryQueues s)
    (run : rules.Http1.expose_request_fields aR aM cB hH kK cC s absolute = ok next) :
    RetryQueues next := by
  cases (expose_request_fields_iff aR aM cB hH kK cC s next absolute).mp run <;>
    subst next <;> exact held

theorem server_head_retryQueues (held : RetryQueues s)
    (run : rules.Http1.server_head aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  cases (server_head_iff aR aM cB hH kK cC s next).mp run
  case overrun => subst next; exact held
  case insertNone =>
    rename_i insert
    refine insert_retryQueues aR aM cB hH kK cC ?_ insert
    exact held
  case accepted =>
    rename_i insert _ _ expose _ active head tail
    have inserted := insert_retryQueues aR aM cB hH kK cC (by exact held) insert
    have exposed := expose_request_fields_retryQueues aR aM cB hH kK cC (by exact inserted) expose
    have timed := active_retryQueues aR aM cB hH kK cC (by exact exposed) active
    have queued := emit_retryQueues aR aM cB hH kK cC timed head
    split at tail
    · exact emit_retryQueues aR aM cB hH kK cC queued tail
    · rw [← ok_eq_ok.mp tail]
      exact queued

theorem server_rejected_retryQueues {err} (held : RetryQueues s)
    (run : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok next) :
    RetryQueues next := by
  cases (server_rejected_iff aR aM cB hH kK cC s next err).mp run
  case overrun => subst next; exact held
  case insertNone =>
    rename_i insert emit eq
    have queued := emit_retryQueues aR aM cB hH kK cC
      (insert_retryQueues aR aM cB hH kK cC (by exact held) insert) emit
    subst next
    exact queued
  case inserted =>
    rename_i insert _ emit eq
    have before := insert_retryQueues aR aM cB hH kK cC (by exact held) insert
    have queued := emit_retryQueues aR aM cB hH kK cC (by exact before) emit
    subst next
    exact queued

end Http1EnginePorts
