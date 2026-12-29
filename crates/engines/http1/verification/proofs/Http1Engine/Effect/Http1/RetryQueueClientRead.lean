import Http1Engine.Effect.Http1.RetryQueueReceiveBody
import Http1Engine.Effect.Http1.RetryQueueResponse
import Http1Engine.Effect.Http1.ClientRejected
import Http1Engine.Effect.Http1.ResponseHead
import Http1Engine.Effect.Http1.ClientFinal
import Http1Engine.Effect.Http1.ClientInterim
import Http1Engine.Effect.Http1.ClientTunnel
import Http1Engine.Effect.Http1.ClientUpgrade
import Http1Engine.Effect.Http1.ClientInvalidUpgrade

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

theorem client_rejected_retryQueues {framing} (held : RetryQueues s)
    (run : rules.Http1.client_rejected aR aM cB hH kK cC s framing = ok next) :
    RetryQueues next := by
  cases (client_rejected_iff aR aM cB hH kK cC s next framing).mp run
  case pendingEmpty => rename_i close; exact close_retryQueues aR aM cB hH kK cC held close
  case pendingSome =>
    rename_i emit close
    exact close_retryQueues aR aM cB hH kK cC
      (emit_retryQueues aR aM cB hH kK cC held emit) close

private theorem client_tunnel_retryQueues {status} (held : RetryQueues s)
    (run : rules.Http1.client_tunnel aR aM cB hH kK cC s status = ok next) :
    RetryQueues next := by
  obtain ⟨turn⟩ := (client_tunnel_iff aR aM cB hH kK cC s next status).mp run
  refine hand_over_retryQueues aR aM cB hH kK cC ?_ turn.hho
  refine emit_retryQueues aR aM cB hH kK cC ?_ turn.hemit
  have dropped := drop_oldest_retryQueues aR aM cB hH kK cC (by exact held) turn.hdrop
  exact dropped

private theorem client_upgrade_retryQueues (held : RetryQueues s)
    (run : rules.Http1.client_upgrade aR aM cB hH kK cC s = ok next) :
    RetryQueues next := by
  cases (client_upgrade_iff aR aM cB hH kK cC s next).mp run
  case handOver =>
    rename_i drop emit _ _ _ _ hand
    have before := emit_retryQueues aR aM cB hH kK cC
      (drop_oldest_retryQueues aR aM cB hH kK cC (by exact held) drop) emit
    refine hand_over_retryQueues aR aM cB hH kK cC ?_ hand
    exact before
  case pending =>
    rename_i drop emit _ _ _ _ eq
    have before := emit_retryQueues aR aM cB hH kK cC
      (drop_oldest_retryQueues aR aM cB hH kK cC (by exact held) drop) emit
    subst next
    exact before

private theorem client_invalid_upgrade_retryQueues (held : RetryQueues s)
    (run : rules.Http1.client_invalid_upgrade aR aM cB hH kK cC s = ok next) :
    RetryQueues next := by
  obtain ⟨turn⟩ := (client_invalid_upgrade_iff aR aM cB hH kK cC s next).mp run
  exact close_retryQueues aR aM cB hH kK cC
    (emit_retryQueues aR aM cB hH kK cC held turn.he1) turn.hcl

private theorem interim_proceed_retryQueues {status num} (held : RetryQueues s)
    (run : clientInterimProceed aR aM cB hH kK cC s status num = ok next) :
    RetryQueues next := by
  unfold clientInterimProceed at run
  split at run
  · split at run
    case h_2 =>
      split at run
      · refine emit_retryQueues aR aM cB hH kK cC ?_ run
        exact held
      · rw [← ok_eq_ok.mp run]; exact held
    all_goals rw [← ok_eq_ok.mp run]; exact held
  · rw [← ok_eq_ok.mp run]; exact held

private theorem client_interim_retryQueues {status modern close faulty after} (held : RetryQueues s)
    (run : rules.Http1.client_interim aR aM cB hH kK cC s status modern close faulty after =
      ok next) : RetryQueues next := by
  cases (client_interim_iff aR aM cB hH kK cC s next status modern close faulty after).mp run
  case closing =>
    rename_i proceed active _ _ interim _ incomplete closed
    have timed := active_retryQueues aR aM cB hH kK cC
      (interim_proceed_retryQueues aR aM cB hH kK cC held proceed) active
    have recorded := emit_retryQueues aR aM cB hH kK cC (by exact timed) interim
    refine close_retryQueues aR aM cB hH kK cC ?_ closed
    refine emit_retryQueues aR aM cB hH kK cC ?_ incomplete
    exact recorded
  case stay =>
    rename_i proceed active _ _ interim _
    have timed := active_retryQueues aR aM cB hH kK cC
      (interim_proceed_retryQueues aR aM cB hH kK cC held proceed) active
    refine emit_retryQueues aR aM cB hH kK cC ?_ interim
    exact timed

private theorem client_final_prefix_retryQueues {exchange status kind modern closes}
    (held : RetryQueues s)
    (turn : ClientFinalPrefix aR aM cB hH kK cC s next exchange status kind modern closes) :
    RetryQueues next := by
  have dropped := drop_oldest_retryQueues aR aM cB hH kK cC (by exact held) turn.hdrop
  have timed := active_retryQueues aR aM cB hH kK cC (by exact dropped) turn.hact
  have ready : RetryQueues turn.s3 := by
    have stop := turn.hstop
    split at stop
    · exact stop_body_retryQueues aR aM cB hH kK cC timed stop
    · rw [← ok_eq_ok.mp stop]; exact timed
  have final := emit_retryQueues aR aM cB hH kK cC ready turn.he1
  have repeatEvent := turn.he2
  split at repeatEvent
  · exact emit_retryQueues aR aM cB hH kK cC final repeatEvent
  · rw [← ok_eq_ok.mp repeatEvent]; exact final

private theorem client_final_retryQueues {exchange status kind modern closes explicit}
    (held : RetryQueues s)
    (run : rules.Http1.client_final aR aM cB hH kK cC s exchange status kind modern closes explicit =
      ok next) : RetryQueues next := by
  cases (client_final_iff aR aM cB hH kK cC s next exchange status kind modern closes explicit).mp run with
  | empty _ turn _ _ _ finish =>
    exact finish_receive_retryQueues aR aM cB hH kK cC
      (client_final_prefix_retryQueues aR aM cB hH kK cC held turn) finish
  | body _ turn _ _ _ eq =>
    have queued := client_final_prefix_retryQueues aR aM cB hH kK cC held turn
    subst next
    exact queued

theorem response_head_retryQueues (held : RetryQueues s)
    (run : rules.Http1.response_head aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  cases (response_head_iff aR aM cB hH kK cC s next).mp run
  case idle => subst next; exact held
  case upgrade => rename_i call; exact client_upgrade_retryQueues aR aM cB hH kK cC held call
  case invalidUpgrade => rename_i call; exact client_invalid_upgrade_retryQueues aR aM cB hH kK cC held call
  case interim => rename_i call; exact client_interim_retryQueues aR aM cB hH kK cC held call
  case tunnel => rename_i call; exact client_tunnel_retryQueues aR aM cB hH kK cC held call
  case final => rename_i call; exact client_final_retryQueues aR aM cB hH kK cC held call

end Http1EnginePorts
