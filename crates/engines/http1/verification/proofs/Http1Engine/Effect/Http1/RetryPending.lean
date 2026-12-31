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
open Http1EngineRuns (errorStatusVal)
open Http1EngineLengthBody (uadd_ok)

set_option autoImplicit false

namespace Http1EnginePorts.PendingFits

variable {P : Usize} {r next : connection.Rules P}

private theorem set {a : Usize} {info} (fit : PendingFits r) (right : Replied info) :
    PendingFits { r with rows := r.rows.set a info } := by
  refine ⟨fit.1, fit.2.1, fun row mem => ?_⟩
  obtain old | rfl := List.mem_or_eq_of_mem_set (by simpa using mem)
  · exact fit.2.2 row old
  · exact right

/-- A row that keeps its refusal can change in every other way. -/
private theorem keep {a : Usize} {old info} (fit : PendingFits r)
    (was : r.rows.val[a.val]? = some old) (same : info.error = old.error) :
    PendingFits { r with rows := r.rows.set a info } :=
  fit.set fun reason status refused =>
    fit.2.2 old (List.mem_of_getElem? was) reason status (same.symm.trans refused)

private theorem insert {info number} (fit : PendingFits r) (right : Replied info)
    (run : connection.Rules.insert r info = ok (number, next)) : PendingFits next := by
  cases (insert_iff _ _ _ _).mp run with
  | full _ _ eq | badSlot _ _ _ _ _ eq => subst next; exact fit
  | withError room _ _ _ _ _ _ inc _ _ _ _ _ _ eq
  | noError room _ _ _ _ _ _ inc _ _ _ _ eq =>
    subst next
    refine ⟨fit.1, ?_, (fit.set right).2.2⟩
    simp only [uadd_ok inc]
    scalar_tac

theorem remove (fit : PendingFits r)
    (run : connection.Rules.remove_oldest r = ok next) : PendingFits next := by
  rcases remove_oldest_ok _ _ run with ⟨rfl, _⟩ | ⟨info, removed⟩
  · exact fit
  unfold PendingFits at *
  rw [removed.start, removed.pending, removed.rows]
  exact ⟨Nat.mod_lt _ (by omega), by omega, fit.2.2⟩

theorem receive {info number} (fit : PendingFits r) (right : Replied info)
    (run : connection.Rules.receive_request r info = ok (number, next)) : PendingFits next := by
  cases (receive_request_iff _ _ _ _).mp run with
  | stopped _ _ eq => subst next; exact fit
  | insertNone _ _ added _ eq | closeNoErr _ _ _ added _ _ _ eq
  | closeErr _ _ _ added _ _ _ eq | open_ _ _ _ added _ _ eq =>
    subst next
    simpa only [PendingFits] using fit.insert right added

theorem send {info number} (fit : PendingFits r) (right : Replied info)
    (run : connection.Rules.send_request r info = ok (number, next)) : PendingFits next := by
  cases (send_request_iff _ _ _ _).mp run with
  | none _ added _ eq | some _ _ added _ eq =>
    subst next
    simpa only [PendingFits] using fit.insert right added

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
  cases (process_iff _ _ _ _).mp run <;> subst next <;>
    first | exact fit | exact fit.keep ‹r.rows.val[_]? = some _› (by rfl)

theorem processed {n answer} (fit : PendingFits r)
    (run : connection.Rules.processed r n = ok (answer, next)) : PendingFits next := by
  cases (processed_iff _ _ _ _).mp run <;> subst next <;>
    first | exact fit | exact fit.keep ‹r.rows.val[_]? = some _› (by rfl)

theorem requestSent {n} (fit : PendingFits r)
    (run : connection.Rules.request_sent r n = ok next) : PendingFits next := by
  cases (request_sent_iff _ _ _).mp run <;> subst next <;>
    first | exact fit | exact fit.keep ‹r.rows.val[_]? = some _› (by rfl)

theorem interimSent {status closes} (fit : PendingFits r)
    (run : connection.Rules.interim_sent r status closes = ok next) : PendingFits next := by
  cases (interim_sent_iff _ _ _ _).mp run <;> subst next <;>
    first | exact fit | exact fit.keep ‹r.rows.val[_]? = some _› (by rfl)

theorem content {n} (fit : PendingFits r)
    (run : connection.Rules.content r n = ok next) : PendingFits next := by
  cases (content_iff _ _ _).mp run <;> subst next <;>
    first | exact fit | exact fit.keep ‹r.rows.val[_]? = some _› (by rfl)

theorem contentEnd {n} (fit : PendingFits r)
    (run : connection.Rules.content_end r n = ok next) : PendingFits next := by
  cases (content_end_iff _ _ _).mp run <;> subst next <;>
    first | exact fit | exact fit.keep ‹r.rows.val[_]? = some _› (by rfl)

theorem contentFailed {n reason status} (fit : PendingFits r) (right : status = errorStatusVal reason)
    (run : connection.Rules.content_failed r n reason status = ok next) : PendingFits next := by
  cases (content_failed_iff _ _ _ _ _).mp run <;> subst next
  case missed => exact fit
  case setError _ _ clean _ _ =>
    refine fit.set fun reason status refused => ?_
    simp only [failedInfo, clean, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at refused
    rw [← refused.1, ← refused.2, right]
  case hadError failed => exact fit.keep ‹r.rows.val[_]? = some _› (by simp [failedInfo, failed])

end Http1EnginePorts.PendingFits
