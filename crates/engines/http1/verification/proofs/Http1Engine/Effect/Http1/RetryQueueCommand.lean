import Http1Engine.Effect.Http1.RetryQueueRequest
import Http1Engine.Effect.Http1.RetryQueueResponse

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem command_retryQueues {command} (held : RetryQueues s)
    (run : rules.Http1.command aR aM cB hH kK cC s command = ok next) :
    RetryQueues next := by
  refine command_retryQueues_of_dispatch aR aM cB hH kK cC held ?_ run
  intro after done dispatched
  cases dispatched with
  | request _ _ _ _ _ _ _ _ _ _ _ call =>
    exact client_request_retryQueues aR aM cB hH kK cC held call
  | response _ _ _ _ _ _ _ _ _ _ _ call =>
    exact respond_retryQueues aR aM cB hH kK cC held call
  | content _ _ call => exact send_data_retryQueues aR aM cB hH kK cC held call
  | finishCloseDelim _ _ _ _ call =>
    exact send_close_delimited_end_retryQueues aR aM cB hH kK cC held call
  | finishBody _ _ call | finishWith _ _ _ call =>
    exact send_end_retryQueues aR aM cB hH kK cC held call
  | process _ _ call => exact process_retryQueues aR aM cB hH kK cC held call
  | processed _ _ call => exact processed_retryQueues aR aM cB hH kK cC held call
  | close _ call => exact application_close_retryQueues aR aM cB hH kK cC held call

theorem take_above_retryQueues {now command answer} (held : RetryQueues s)
    (run : Http1.take_above aR aM cB hH kK cC s now command = ok (answer, next)) :
    RetryQueues next :=
  take_above_retryQueues_of_command aR aM cB hH kK cC held
    (command_retryQueues aR aM cB hH kK cC) run

end Http1EnginePorts
