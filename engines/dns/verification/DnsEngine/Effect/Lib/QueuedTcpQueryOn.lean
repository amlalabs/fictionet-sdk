import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Queued::tcp_query_on`, the one place proofs read it

`tcp_query_on` gives the handle of a queued query on the TCP connection with
key `key` (its route is that connection, `Route::is_tcp`), and nothing for
any other output. `queued_tcp_query_on_effect` states a run as
`QueuedTcpQueryOnRun`; it is the only proof that unfolds
`Queued.tcp_query_on`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

/-- What `tcp_query_on` answered for a queued output. -/
inductive QueuedTcpQueryOnRun (key : U64) : Queued → Option U64 → Prop
  | onKey {handle : U64} {route : Route} {id : U16} {question : Question} {opt : Option U16}
      (tcp : Route.is_tcp route key = ok true) :
      QueuedTcpQueryOnRun key (Queued.Query handle route id question opt) (some handle)
  | offKey {handle : U64} {route : Route} {id : U16} {question : Question} {opt : Option U16}
      (tcp : Route.is_tcp route key = ok false) :
      QueuedTcpQueryOnRun key (Queued.Query handle route id question opt) none
  | connect (loc rem : Endpoint) : QueuedTcpQueryOnRun key (Queued.Connect loc rem) none
  | close (k : U64) : QueuedTcpQueryOnRun key (Queued.Close k) none
  | failed (handle : U64) (why : Failure) :
      QueuedTcpQueryOnRun key (Queued.Failed handle why) none

private theorem queued_tcp_query_on_of_run {key : U64} {q : Queued} {o : Option U64}
    (run : QueuedTcpQueryOnRun key q o) : Queued.tcp_query_on q key = ok o := by
  cases run with
  | onKey tcp =>
    unfold Queued.tcp_query_on
    simp only [tcp, bind_ok, bind_tc_ok, ↓reduceIte]
  | offKey tcp =>
    unfold Queued.tcp_query_on
    simp only [tcp, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  | connect => rfl
  | close => rfl
  | failed => rfl

private theorem run_of_queued_tcp_query_on {key : U64} {q : Queued} {o : Option U64}
    (h : Queued.tcp_query_on q key = ok o) : QueuedTcpQueryOnRun key q o := by
  cases q with
  | Query handle route id question opt =>
    unfold Queued.tcp_query_on at h
    obtain ⟨b, tcp, h⟩ := bind_ok_inv h
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      rw [← ok_inj h]
      exact .onKey tcp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .offKey tcp
  | Connect loc rem =>
    have h' : (ok none : Result (Option U64)) = ok o := h
    rw [← ok_inj h']
    exact .connect loc rem
  | Close k =>
    have h' : (ok none : Result (Option U64)) = ok o := h
    rw [← ok_inj h']
    exact .close k
  | Failed handle why =>
    have h' : (ok none : Result (Option U64)) = ok o := h
    rw [← ok_inj h']
    exact .failed handle why

/-- The effect lemma of `Queued::tcp_query_on`. -/
theorem queued_tcp_query_on_effect (q : Queued) (key : U64) (o : Option U64) :
    Queued.tcp_query_on q key = ok o ↔ QueuedTcpQueryOnRun key q o :=
  ⟨run_of_queued_tcp_query_on, queued_tcp_query_on_of_run⟩

end DnsEffect.Lib
