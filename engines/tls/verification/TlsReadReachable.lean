import TlsAbortOrder
import TlsReadAfterClose

/-! # R8: own actions reach an endpoint that reads

RFC 8446 sections 4.4.4, 4.2.10 and 6.1. `ReadsRecords` closes the read side
while the endpoint owes a flight (`OwesFlight`) or holds a sealed record.
Both are left by the endpoint's own actions: drains and flushes release what
is held, its own handshake sends end the flight, and an endpoint that has
canceled, and so can send no handshake message, closes its write side, which
ends the wait (decision 19).

`read_reachable_client`: from every reachable client that has not failed,
such own actions reach a client that has not failed and reads. No hypothesis
on the window. The server half follows the server's flight
(`server_messages_enabled`, fork A).
-/

namespace TlsEngine

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- The actions R8 allows an endpoint: drains, flushes and its own handshake
sends (`Own`), and a close by an endpoint that has canceled. -/
inductive ReadOwn (canceled : Bool) : Action → Prop
  | own {a : Action} : Own a → ReadOwn canceled a
  | close : canceled = true → ReadOwn canceled (.input .close)

/-- A client that has sent its Finished owes no flight. -/
theorem not_owesFlight_client {c : State} (client : cfg.side = .client)
    (finished : c.clientFinished = true) : ¬ OwesFlight cfg c := by
  rintro ⟨_, ⟨_, _, notFinished⟩ | ⟨server, _⟩⟩
  · rw [finished] at notFinished; cases notFinished
  · rw [client] at server; cases server

/-- R8, the client half: from every reachable client that has not failed,
drains, flushes, its own handshake sends and, once it has canceled, its
close reach a client that has not failed and reads. -/
theorem read_reachable_client {e : Endpoint} (supported : Supported w k cfg)
    (reach : Reachable w k cfg e) (client : cfg.side = .client)
    (running : e.connection.failed = false) :
    ∃ actions observations e', Path w k cfg e actions observations e' ∧
      (∀ a ∈ actions, ReadOwn e.connection.writeCanceled a) ∧
      e'.connection.failed = false ∧ ReadsRecords cfg e'.connection := by
  by_cases owes : OwesFlight cfg e.connection
  · obtain ⟨open_, ⟨_, sf, cf⟩ | ⟨server, _⟩⟩ := owes
    · cases canceled : e.connection.writeCanceled
      · obtain ⟨actions, observations, e', _, path, own, _, _, failed, finished, outgoing, _⟩ :=
          client_flight_enabled supported reach ⟨client, sf, cf, running, open_, canceled⟩
        exact ⟨actions, observations, e', path, fun a mem => .own (own a mem), failed,
          not_owesFlight_client client finished, outgoing⟩
      · obtain ⟨actions, observations, e', path, kinds, closed, failed, _, outgoing, _⟩ :=
          close_enabled supported reach running open_
        refine ⟨actions, observations, e', path, fun a mem => ?_, failed,
          read_after_local_close closed outgoing⟩
        rcases kinds a mem with rfl | rfl | rfl
        · exact .own .drain
        · exact .own .flush
        · exact .close rfl
    · rw [client] at server; cases server
  · obtain ⟨actions, observations, path, kinds, reads, _⟩ := read_enabled supported reach running owes
    refine ⟨actions, observations, _, path, fun a mem => ?_, running, reads⟩
    rcases kinds a mem with rfl | rfl
    · exact .own .drain
    · exact .own .flush

#print axioms read_reachable_client

end TlsEngine
