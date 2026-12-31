import Http1Engine.Effect.Rules.Content
import Http1Engine.Effect.Rules.ContentEnd
import Http1Engine.Effect.Rules.ContentFailed
import Http1Engine.Effect.Rules.FinalReceived
import Http1Engine.Effect.Rules.FinalSent
import Http1Engine.Effect.Rules.InterimReceived
import Http1Engine.Effect.Rules.InterimSent
import Http1Engine.Effect.Rules.Process
import Http1Engine.Effect.Rules.Processed
import Http1Engine.Effect.Rules.ReceiveRequest
import Http1Engine.Effect.Rules.RequestSent
import Http1Engine.Effect.Rules.SendRequest
import Http1Engine.Effect.Rules.Switched

/-! # The requests in the ring

Only a newly read or sent request comes into the ring. Every other change
keeps what the ring says of a request's method, and lets none begin to wait
for its 100 Continue. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineRules

variable {P : Usize} {r next : connection.Rules P}

/-- The ring holds request `n` and says `info` of it. -/
def Held (r : connection.Rules P) (n : U64) (info : connection.Info) : Prop :=
  ∃ k < r.pending.val, n.val = (r.first.val + k) % 2 ^ 64 ∧ rowAt r k = some info

/-- No request is added, none changes its method, and none begins to wait. -/
def Fewer (r next : connection.Rules P) : Prop :=
  ∀ n new, Held next n new → ∃ old, Held r n old ∧ new.asked = old.asked ∧
    (new.expect.continue_due = true → old.expect.continue_due = true)

theorem Fewer.refl : Fewer r r := fun _ info held => ⟨info, held, rfl, id⟩

/-- One row was rewritten: its request has the same method and does not begin
to wait. -/
private theorem Fewer.row {a : Usize} {old new : connection.Info}
    (was : r.rows.val[a.val]? = some old)
    (less : new.asked = old.asked ∧
      (new.expect.continue_due = true → old.expect.continue_due = true))
    (rows : next.rows = r.rows.set a new) (start : next.start = r.start)
    (pending : next.pending = r.pending) (first : next.first = r.first) : Fewer r next := by
  rintro n info ⟨k, inside, number, found⟩
  rw [pending] at inside
  rw [first] at number
  rw [rowAt, rows, start, Array.set_val_eq, List.getElem?_set] at found
  split at found
  case isTrue same =>
    split at found <;> cases found
    exact ⟨old, ⟨k, inside, number, by rw [rowAt, ← same, was]⟩, less⟩
  case isFalse => exact ⟨info, ⟨k, inside, number, found⟩, rfl, id⟩

theorem content_fewer {n} (run : connection.Rules.content r n = ok next) : Fewer r next := by
  cases (content_iff _ _ _).mp run <;>
    subst next <;> first | exact .refl | exact .row ‹_› (by simp) rfl rfl rfl rfl

theorem content_end_fewer {n} (run : connection.Rules.content_end r n = ok next) :
    Fewer r next := by
  cases (content_end_iff _ _ _).mp run <;>
    subst next <;> first | exact .refl | exact .row ‹_› (by simp) rfl rfl rfl rfl

theorem content_failed_fewer {n reason status}
    (run : connection.Rules.content_failed r n reason status = ok next) : Fewer r next := by
  cases (content_failed_iff _ _ _ _ _).mp run <;>
    subst next <;> first | exact .refl | exact .row ‹_› (by simp [failedInfo]) rfl rfl rfl rfl

theorem interim_sent_fewer {status closes}
    (run : connection.Rules.interim_sent r status closes = ok next) : Fewer r next := by
  cases (interim_sent_iff _ _ _ _).mp run <;>
    subst next <;> first | exact .refl | exact .row ‹_› (by simp) rfl rfl rfl rfl

theorem process_fewer {n answer} (run : connection.Rules.process r n = ok (answer, next)) :
    Fewer r next := by
  cases (process_iff _ _ _ _).mp run <;>
    subst next <;> first | exact .refl | exact .row ‹_› (by simp) rfl rfl rfl rfl

theorem processed_fewer {n answer} (run : connection.Rules.processed r n = ok (answer, next)) :
    Fewer r next := by
  cases (processed_iff _ _ _ _).mp run <;>
    subst next <;> first | exact .refl | exact .row ‹_› (by simp) rfl rfl rfl rfl

theorem request_sent_fewer {n} (run : connection.Rules.request_sent r n = ok next) :
    Fewer r next := by
  cases (request_sent_iff _ _ _).mp run <;>
    subst next <;> first | exact .refl | exact .row ‹_› (by simp) rfl rfl rfl rfl

private theorem remove_fewer (run : connection.Rules.remove_oldest r = ok next) :
    Fewer r next := by
  rcases remove_oldest_ok _ _ run with ⟨rfl, _⟩ | ⟨info, removed⟩
  · exact .refl
  rintro n info ⟨k, inside, number, found⟩
  have start := removed.start
  have first := removed.first
  have pending := removed.pending
  refine ⟨info, ⟨k + 1, by omega, by omega, ?_⟩, rfl, id⟩
  unfold rowAt at found ⊢
  rwa [removed.rows, start, Nat.mod_add_mod, Nat.add_right_comm, Nat.add_assoc] at found

theorem final_sent_fewer {closes} (run : connection.Rules.final_sent r closes = ok next) :
    Fewer r next := by
  obtain ⟨_, removed, rfl⟩ := (final_sent_iff _ _ _).mp run
  exact fun n info held => remove_fewer removed n info held

theorem final_received_fewer {closes}
    (run : connection.Rules.final_received r closes = ok next) : Fewer r next := by
  obtain ⟨_, removed, rfl⟩ := rules_final_received_iff.mp run
  exact fun n info held => remove_fewer removed n info held

theorem switched_fewer (run : connection.Rules.switched r = ok next) : Fewer r next := by
  obtain ⟨_, removed, rfl⟩ := rules_switched_iff.mp run
  exact fun n info held => remove_fewer removed n info held

theorem interim_received_fewer {closes}
    (run : connection.Rules.interim_received r closes = ok next) : Fewer r next := by
  rw [rules_interim_received_eq] at run
  cases Result.ok_injective run
  exact .refl

/-- The ring took one more request and says `info` of it. -/
structure Took (r next : connection.Rules P) (info : connection.Info) : Prop where
  room : r.pending.val < P.val
  first : next.first = r.first
  pending : next.pending.val = r.pending.val + 1
  count : r.next_number.val = (r.first.val + r.pending.val) % 2 ^ 64
  held : ∀ n new, Held next n new → Held r n new ∨ n = r.next_number ∧ new = info

private theorem insert_took {info number} (start : r.start.val < P.val) (room : r.pending.val < P.val)
    (count : r.next_number.val = (r.first.val + r.pending.val) % 2 ^ 64)
    (run : connection.Rules.insert r info = ok (number, next)) :
    number = some r.next_number ∧ Took r next info := by
  obtain ⟨took, made⟩ := insert_of_lt _ _ _ start room run
  have more : next.pending.val = r.pending.val + 1 := made.pending
  refine ⟨took, { room, first := made.first, pending := more, count, held := ?_ }⟩
  rintro n new ⟨k, inside, number, found⟩
  rw [made.first] at number
  rw [made.rows k (by omega)] at found
  split at found
  case isTrue last =>
    cases found
    exact .inr ⟨UScalar.eq_of_val_eq (by rw [number, last, count]), rfl⟩
  case isFalse => exact .inl ⟨k, by omega, number, found⟩

/-- While the server reads requests and has a place for one, the ring takes it. -/
theorem receive_took {info number} (start : r.start.val < P.val) (room : r.pending.val < P.val)
    (count : r.next_number.val = (r.first.val + r.pending.val) % 2 ^ 64)
    (more : r.stop_requests = false)
    (run : connection.Rules.receive_request r info = ok (number, next)) :
    number = some r.next_number ∧ Took r next info := by
  cases (receive_request_iff _ _ _ _).mp run with
  | stopped stop => cases more.symm.trans stop
  | insertNone _ _ added none eq | closeNoErr _ _ _ added _ _ none eq
  | closeErr _ _ _ added _ _ none eq | open_ _ _ _ added _ none eq =>
    subst eq none
    obtain ⟨took, h⟩ := insert_took start room count added
    exact ⟨took, { room, first := h.first, pending := h.pending, count, held := h.held }⟩

theorem send_took {info number} (start : r.start.val < P.val) (room : r.pending.val < P.val)
    (count : r.next_number.val = (r.first.val + r.pending.val) % 2 ^ 64)
    (run : connection.Rules.send_request r info = ok (number, next)) :
    number = some r.next_number ∧ Took r next info := by
  cases (send_request_iff _ _ _ _).mp run with
  | none _ added none eq | some _ _ added none eq =>
    subst eq none
    obtain ⟨took, h⟩ := insert_took start room count added
    exact ⟨took, { room, first := h.first, pending := h.pending, count, held := h.held }⟩

end Http1EngineRules
