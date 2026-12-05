import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::abort_connection`, the one place proofs read it

`abort_connection` closes the connection with key `key` when it is open and
the output queue has room: it loses the connection (`lose_connection`) and
queues its close (`enqueue` of `Queued::Close`); otherwise it changes
nothing. `dns_abort_connection_effect` states a run as
`DnsAbortConnectionRun`; it is the only proof that unfolds
`Dns.abort_connection`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What a run of `abort_connection` on key `key` did. -/
inductive DnsAbortConnectionRun (s : Dns L S A C Q P X) (key : U64) : Dns L S A C Q P X → Prop
  /-- The connection is open and the queue has room: lost and closed. -/
  | closed {s1 s' : Dns L S A C Q P X}
      (has : Dns.has_connection s key = ok true)
      (room : Dns.room s = ok true)
      (lose : Dns.lose_connection s key = ok s1)
      (close : Dns.enqueue s1 (Queued.Close key) = ok s') :
      DnsAbortConnectionRun s key s'
  /-- The connection is not open, or the queue is full: nothing changes. -/
  | kept {b b1 : Bool}
      (has : Dns.has_connection s key = ok b)
      (room : Dns.room s = ok b1)
      (no : (b && b1) = false) :
      DnsAbortConnectionRun s key s

private theorem dns_abort_connection_of_run {s s' : Dns L S A C Q P X} {key : U64}
    (run : DnsAbortConnectionRun s key s') : Dns.abort_connection s key = ok s' := by
  cases run with
  | closed has room lose close =>
    unfold Dns.abort_connection
    simp only [has, room, bind_ok, bind_tc_ok, Bool.and_self, ↓reduceIte, lose, close]
  | kept has room no =>
    unfold Dns.abort_connection
    simp only [has, room, bind_ok, bind_tc_ok, no, Bool.false_eq_true, ↓reduceIte]

private theorem dns_abort_connection_run_of {s s' : Dns L S A C Q P X} {key : U64}
    (h : Dns.abort_connection s key = ok s') : DnsAbortConnectionRun s key s' := by
  unfold Dns.abort_connection at h
  obtain ⟨b, has, h1⟩ := bind_ok_inv h
  obtain ⟨b1, room, h2⟩ := bind_ok_inv h1
  cases hb : (b && b1) with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2
    rw [← ok_inj h2]
    exact .kept has room hb
  | true =>
    simp only [hb, ↓reduceIte] at h2
    obtain ⟨s1, lose, close⟩ := bind_ok_inv h2
    rw [Bool.and_eq_true] at hb
    obtain ⟨hb0, hb1⟩ := hb
    rw [hb0] at has
    rw [hb1] at room
    exact .closed has room lose close

/-- The effect lemma of `Dns::abort_connection`. -/
theorem dns_abort_connection_effect (s s' : Dns L S A C Q P X) (key : U64) :
    Dns.abort_connection s key = ok s' ↔ DnsAbortConnectionRun s key s' :=
  ⟨dns_abort_connection_run_of, dns_abort_connection_of_run⟩

end DnsEffect.Lib
