import FictionetEngineDns

/-! # `Queued::uses`, the one place proofs read it

`uses` says whether a queued output uses the TCP connection with key `key`:
a query, when its route is that connection (`Route::is_tcp`); nothing else.
`queued_uses_effect` states a run as `QueuedUsesRun`, one constructor per
kind of output; the `queued_uses_*` equations give each kind. This is the
only file that unfolds `Queued.uses`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

theorem queued_uses_query (handle : U64) (route : Route) (id : U16) (question : Question)
    (opt : Option U16) (key : U64) :
    Queued.uses (Queued.Query handle route id question opt) key = Route.is_tcp route key := rfl

theorem queued_uses_connect (loc rem : Endpoint) (key : U64) :
    Queued.uses (Queued.Connect loc rem) key = ok false := rfl

theorem queued_uses_close (k key : U64) : Queued.uses (Queued.Close k) key = ok false := rfl

theorem queued_uses_failed (handle : U64) (why : Failure) (key : U64) :
    Queued.uses (Queued.Failed handle why) key = ok false := rfl

/-- What `uses` answered for a queued output. -/
inductive QueuedUsesRun (key : U64) : Queued → Bool → Prop
  | query {handle : U64} {route : Route} {id : U16} {question : Question} {opt : Option U16}
      {b : Bool} (tcp : Route.is_tcp route key = ok b) :
      QueuedUsesRun key (Queued.Query handle route id question opt) b
  | connect (loc rem : Endpoint) : QueuedUsesRun key (Queued.Connect loc rem) false
  | close (k : U64) : QueuedUsesRun key (Queued.Close k) false
  | failed (handle : U64) (why : Failure) : QueuedUsesRun key (Queued.Failed handle why) false

/-- The effect lemma of `Queued::uses`. -/
theorem queued_uses_effect (q : Queued) (key : U64) (b : Bool) :
    Queued.uses q key = ok b ↔ QueuedUsesRun key q b := by
  constructor
  · intro h
    cases q with
    | Query handle route id question opt =>
      rw [queued_uses_query] at h
      exact .query h
    | Connect loc rem =>
      rw [queued_uses_connect] at h
      cases Result.ok_injective h
      exact .connect loc rem
    | Close k =>
      rw [queued_uses_close] at h
      cases Result.ok_injective h
      exact .close k
    | Failed handle why =>
      rw [queued_uses_failed] at h
      cases Result.ok_injective h
      exact .failed handle why
  · intro run
    cases run with
    | query tcp => rw [queued_uses_query]; exact tcp
    | connect => rfl
    | close => rfl
    | failed => rfl

end DnsEffect.Lib
