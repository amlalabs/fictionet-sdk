import Http1Engine.Effect.Http1.RetryQueues
import Http1Engine.Effect.Http1.ApplicationClose
import Http1Engine.Effect.Http1.FinishServer
import Http1Engine.Effect.Http1.StopBody
import Http1Engine.Effect.Http1.TransportFailed

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem cancel_loop_retryQueues :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (left : Usize),
      Ok (rules.Http1.cancel_requests_loop aR aM cB hH kK cC s left)
        (fun next => RetryQueues s → RetryQueues next) := by
  apply rules.Http1.cancel_requests_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s left, Ok (f s left) (fun next => RetryQueues s → RetryQueues next))
  · exact Ok.admissible2 (fun s _ next => RetryQueues s → RetryQueues next)
  · intro f ih s left next run held
    dsimp only at run
    split at run
    · ok_simp run
      obtain ⟨item, q, popped, following⟩ := run
      obtain ⟨mid, moved, following⟩ := following
      obtain ⟨remaining, _, later⟩ := following
      have middle : RetryQueues { s with wire := q } := ⟨held.1, pop_queue_holds held.2 popped⟩
      apply ih mid remaining next later
      cases item with
      | none =>
        obtain rfl := ok_eq_ok.mp moved
        exact middle
      | some item =>
        cases item with
        | Octets _ _ =>
          obtain rfl := ok_eq_ok.mp moved
          exact middle
        | Finish | Close => exact send_retryQueues aR aM cB hH kK cC middle moved
    · obtain rfl := ok_eq_ok.mp run
      exact held

theorem cancel_requests_retryQueues (held : RetryQueues s)
    (run : rules.Http1.cancel_requests aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  cases (cancel_requests_iff aR aM cB hH kK cC s next).mp run with
  | popped mid loop _ _ _ popped eq =>
    have queued := cancel_loop_retryQueues aR aM cB hH kK cC _ _ mid loop held
    subst next
    exact ⟨queued.1, pop_queue_holds queued.2 popped⟩
  | kept mid loop _ eq =>
    obtain rfl := eq
    exact cancel_loop_retryQueues aR aM cB hH kK cC _ _ mid loop held

theorem close_retryQueues (held : RetryQueues s)
    (run : rules.Http1.close aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  have finish {mid} (tail : CloseTail aR aM cB hH kK cC mid next)
      (queued : RetryQueues mid) : RetryQueues next := by
    have clear := clear_pending_core aR aM cB hH kK cC _ tail.s2 tail.hclear
    have afterClear : RetryQueues tail.s2 := ⟨clear.user.symm ▸ queued.1, clear.wire.symm ▸ queued.2⟩
    refine emit_retryQueues aR aM cB hH kK cC ?_ tail.hemit
    refine send_retryQueues aR aM cB hH kK cC ?_ tail.hsend
    exact afterClear
  cases (close_iff aR aM cB hH kK cC s next).mp run with
  | server _ tail => exact finish tail held
  | client _ _ cancel _ _ _ recovery tail =>
    exact finish tail (emit_retryQueues aR aM cB hH kK cC
      (cancel_requests_retryQueues aR aM cB hH kK cC held cancel) recovery)

theorem half_close_retryQueues (held : RetryQueues s)
    (run : rules.Http1.half_close aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  cases (half_close_iff aR aM cB hH kK cC s next).mp run with
  | alreadyEnded _ _ _ eq => subst next; exact held
  | sendFinish _ _ _ send =>
    refine send_retryQueues aR aM cB hH kK cC ?_ send
    exact held

theorem finish_closure_retryQueues {waited} (held : RetryQueues s)
    (run : rules.Http1.finish_closure aR aM cB hH kK cC s waited = ok next) :
    RetryQueues next := by
  cases (finish_closure_iff aR aM cB hH kK cC s next).mp run with
  | close _ _ close => exact close_retryQueues aR aM cB hH kK cC held close
  | keep _ eq => subst next; exact held

theorem abandon_response_retryQueues (held : RetryQueues s)
    (run : rules.Http1.abandon_response aR aM cB hH kK cC s = ok next) :
    RetryQueues next := by
  cases (abandon_response_iff aR aM cB hH kK cC s next).mp run with
  | notBody _ eq | serverDiscard _ _ _ _ eq => subst next; exact held
  | serverEmit _ _ _ _ emit | clientEmit _ _ _ emit =>
    refine emit_retryQueues aR aM cB hH kK cC ?_ emit
    exact held

theorem stop_retryQueues (held : RetryQueues s)
    (run : rules.Http1.stop aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  obtain ⟨turn⟩ := stop_effect aR aM cB hH kK cC s next run
  exact finish_closure_retryQueues aR aM cB hH kK cC
    (half_close_retryQueues aR aM cB hH kK cC
      (abandon_response_retryQueues aR aM cB hH kK cC held turn.abandon) turn.half_close)
    turn.finish_closure

theorem application_close_retryQueues {done} (held : RetryQueues s)
    (run : rules.Http1.application_close aR aM cB hH kK cC s = ok (done, next)) :
    RetryQueues next := by
  rcases application_close_effect aR aM cB hH kK cC s next done run with ⟨_, rfl⟩ | ⟨_, stop⟩
  · exact held
  · exact stop_retryQueues aR aM cB hH kK cC held stop

theorem finish_server_retryQueues (held : RetryQueues s)
    (run : rules.Http1.finish_server aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  obtain ⟨_, half, finish⟩ := finish_server_effect aR aM cB hH kK cC s next run
  exact finish_closure_retryQueues aR aM cB hH kK cC
    (half_close_retryQueues aR aM cB hH kK cC held half) finish

theorem stop_body_retryQueues (held : RetryQueues s)
    (run : rules.Http1.stop_body aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  cases (stop_body_iff aR aM cB hH kK cC s next).mp run with
  | ready _ cancel _ eq | ended _ cancel _ eq =>
    subst next
    exact cancel_requests_retryQueues aR aM cB hH kK cC held cancel
  | body _ cancel _ _ _ send emit =>
    have queued := cancel_requests_retryQueues aR aM cB hH kK cC held cancel
    refine emit_retryQueues aR aM cB hH kK cC ?_ emit
    refine send_retryQueues aR aM cB hH kK cC ?_ send
    exact queued

private theorem transport_failed_loop_holds :
    ∀ (q : fictionet_core.queue.Queue (Wire B) WIRE) (left : Usize),
      Ok (rules.Http1.transport_failed_loop q left) (fun next =>
        (∃ xs, QueueProofs.Holds q xs) → ∃ xs, QueueProofs.Holds next xs) := by
  apply rules.Http1.transport_failed_loop.fixpoint_induct
    (motive := fun f => ∀ q left, Ok (f q left) (fun next =>
      (∃ xs, QueueProofs.Holds q xs) → ∃ xs, QueueProofs.Holds next xs))
  · exact Ok.admissible2 (fun q _ next =>
      (∃ xs, QueueProofs.Holds q xs) → ∃ xs, QueueProofs.Holds next xs)
  · intro f ih q left next run held
    dsimp only at run
    split at run
    · ok_simp run
      obtain ⟨_, mid, popped, following⟩ := run
      obtain ⟨remaining, _, later⟩ := following
      exact ih mid remaining next later (pop_queue_holds held popped)
    · obtain rfl := ok_eq_ok.mp run
      exact held

theorem transport_failed_retryQueues (held : RetryQueues s)
    (run : rules.Http1.transport_failed aR aM cB hH kK cC s = ok next) :
    RetryQueues next := by
  obtain ⟨turn⟩ := (transport_failed_iff aR aM cB hH kK cC s next).mp run
  have before := abandon_response_retryQueues aR aM cB hH kK cC held turn.hab
  refine close_retryQueues aR aM cB hH kK cC ?_ turn.hcl
  exact ⟨before.1, transport_failed_loop_holds _ _ _ turn.hloop before.2⟩

end Http1EnginePorts
