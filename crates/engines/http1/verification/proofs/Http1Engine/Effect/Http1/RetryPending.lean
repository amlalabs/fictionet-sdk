import Http1Engine.Effect.Http1.RetryFinishSending
import Http1Engine.Effect.Rules.SendRequest
import Http1Engine.Effect.Rules.ReceiveRequest
import Http1Engine.Effect.Rules.FinalReceived
import Http1Engine.Effect.Rules.FinalSent
import Http1Engine.Effect.Rules.Switched
import Http1Engine.Effect.Rules.Process
import Http1Engine.Effect.Rules.Processed
import Http1Engine.Effect.Rules.Content
import Http1Engine.Effect.Rules.ContentEnd
import Http1Engine.Effect.Rules.ContentFailed
import Http1Engine.Effect.Rules.InterimSent
import Http1Engine.Effect.Rules.InterimReceived
import Http1Engine.Effect.Rules.EndRequests

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRules
open Http1EngineLengthBody (uadd_ok)

set_option autoImplicit false

namespace Http1EnginePorts.PendingFits

variable {P : Usize} {r next : connection.Rules P}

private theorem insert {info number} (fit : PendingFits r)
    (run : connection.Rules.insert r info = ok (number, next)) : PendingFits next := by
  cases (insert_iff _ _ _ _).mp run with
  | full _ _ eq | badSlot _ _ _ _ _ eq => subst next; exact fit
  | withError _ _ slot _ _ _ _ inc _ _ _ _ _ _ eq
  | noError _ _ slot _ _ _ _ inc _ _ _ _ eq =>
    subst next
    have step := uadd_ok inc
    cases (slot_iff _ _ _).mp slot with
    | inRange x add _ _ | wrap x add _ _ =>
      have sum := uadd_ok add
      simp only [PendingFits, step]
      refine ⟨fit.1, ?_⟩
      scalar_tac

theorem remove (fit : PendingFits r)
    (run : connection.Rules.remove_oldest r = ok next) : PendingFits next := by
  rcases remove_oldest_ok _ _ run with ⟨rfl, _⟩ | ⟨info, removed⟩
  · exact fit
  unfold PendingFits at *
  rw [removed.start, removed.pending]
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  have := removed.pend
  have := Nat.mod_le (r.start.val + 1) P.val
  omega

theorem receive {info number} (fit : PendingFits r)
    (run : connection.Rules.receive_request r info = ok (number, next)) : PendingFits next := by
  cases (receive_request_iff _ _ _ _).mp run with
  | stopped _ _ eq => subst next; exact fit
  | insertNone _ _ added _ eq | closeNoErr _ _ _ added _ _ _ eq
  | closeErr _ _ _ added _ _ _ eq | open_ _ _ _ added _ _ eq =>
    subst next
    simpa only [PendingFits] using fit.insert added

theorem send {info number} (fit : PendingFits r)
    (run : connection.Rules.send_request r info = ok (number, next)) : PendingFits next := by
  cases (send_request_iff _ _ _ _).mp run with
  | none _ added _ eq | some _ _ added _ eq =>
    subst next
    simpa only [PendingFits] using fit.insert added

theorem finalSent {closes} (fit : PendingFits r)
    (run : connection.Rules.final_sent r closes = ok next) : PendingFits next := by
  obtain ⟨_, removed, rfl⟩ := (final_sent_iff _ _ _).mp run
  simpa only [PendingFits] using fit.remove removed

theorem finalReceived {closes} (fit : PendingFits r)
    (run : connection.Rules.final_received r closes = ok next) : PendingFits next := by
  obtain ⟨_, removed, rfl⟩ := rules_final_received_iff.mp run
  simpa only [PendingFits] using fit.remove removed

theorem switched (fit : PendingFits r)
    (run : connection.Rules.switched r = ok next) : PendingFits next := by
  obtain ⟨_, removed, rfl⟩ := rules_switched_iff.mp run
  simpa only [PendingFits] using fit.remove removed

theorem process {n answer} (fit : PendingFits r)
    (run : connection.Rules.process r n = ok (answer, next)) : PendingFits next := by
  cases (process_iff _ _ _ _).mp run <;> subst next <;> exact fit

theorem processed {n answer} (fit : PendingFits r)
    (run : connection.Rules.processed r n = ok (answer, next)) : PendingFits next := by
  cases (processed_iff _ _ _ _).mp run <;> subst next <;> exact fit

theorem requestSent {n} (fit : PendingFits r)
    (run : connection.Rules.request_sent r n = ok next) : PendingFits next := by
  cases (request_sent_iff _ _ _).mp run <;> subst next <;> exact fit

theorem interimSent {status closes} (fit : PendingFits r)
    (run : connection.Rules.interim_sent r status closes = ok next) : PendingFits next := by
  cases (interim_sent_iff _ _ _ _).mp run <;> subst next <;> exact fit

theorem content {n} (fit : PendingFits r)
    (run : connection.Rules.content r n = ok next) : PendingFits next := by
  cases (content_iff _ _ _).mp run <;> subst next <;> exact fit

theorem contentEnd {n} (fit : PendingFits r)
    (run : connection.Rules.content_end r n = ok next) : PendingFits next := by
  cases (content_end_iff _ _ _).mp run <;> subst next <;> exact fit

theorem contentFailed {n reason status} (fit : PendingFits r)
    (run : connection.Rules.content_failed r n reason status = ok next) : PendingFits next := by
  cases (content_failed_iff _ _ _ _ _).mp run <;> subst next <;> exact fit

end Http1EnginePorts.PendingFits
