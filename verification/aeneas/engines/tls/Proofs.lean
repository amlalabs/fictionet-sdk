import FictionetEngines
import Spec

open Aeneas Aeneas.Std Result
open fictionet_engines.tls.state

namespace TlsProofs

/-- Accepting closure changes the write direction immediately and owes its alert. -/
theorem close_applies_immediately (crypto : Rfc8446.Crypto) (c : Rfc8446.Connection)
    (i : Rfc8446.Input) (next : Rfc8446.State)
    (close : i.event = .Close) (openWrite : c.writeClosed = false) :
    (Rfc8446.accepted crypto c i next).1.writeClosed = true ∧
      (Rfc8446.accepted crypto c i next).2 = [.SendClose] := by
  simp [Rfc8446.accepted, close, openWrite, Rfc8446.closeDirection]
  split <;> rfl

def abstractState : fictionet_engines.tls.state.State → Rfc8446.State
  | .Start => .Start
  | .Negotiated => .Negotiated
  | .ServerHello => .ServerHello
  | .EncryptedExtensions => .EncryptedExtensions
  | .Certificate => .Certificate
  | .CertificateVerify => .CertificateVerify
  | .WaitFinished => .WaitFinished
  | .Connected => .Connected
  | .Closed => .Closed
  | .Failed => .Failed

def abstractMessage (_ : fictionet_engines.tls.state.State) : Event → Rfc8446.Event
  | .ClientHello => .ClientHello
  | .ServerHello => .ServerHello
  | .EncryptedExtensions => .EncryptedExtensions
  | .Certificate => .Certificate
  | .CertificateVerify => .CertificateVerify
  | .Finished => .Finished
  | .KeyUpdate => .KeyUpdate
  | .ChangeCipherSpec => .ChangeCipherSpec
  | .Close => .Close
  | .Invalid => .Invalid

/-- Every translated transition terminates and follows the RFC phase diagram,
or returns a terminal rejection or closure. -/
theorem transition_refines (s : fictionet_engines.tls.state.State) (e : Event) (v b : Bool) :
    ∃ t, transition s e v b = ok t ∧
      (abstractState t = .Failed ∨
        (e = .Close ∧ abstractState t = .Closed) ∨
        Rfc8446.nextState (abstractState s) (abstractMessage s e) = some (abstractState t)) := by
  cases s <;> cases e <;> cases v <;> cases b <;>
    refine ⟨_, rfl, ?_⟩ <;>
    simp [abstractState, abstractMessage, Rfc8446.nextState]

/-- The translated application gate is total and opens exactly in Connected. -/
theorem application_gate (s : fictionet_engines.tls.state.State) :
    application_allowed s = ok true ↔ s = .Connected := by
  cases s <;> simp [application_allowed]

/-- Entering Connected from any other state requires the received Finished,
successful verification and the end of its record. -/
theorem entering_connected (s : fictionet_engines.tls.state.State) (e : Event) (v b : Bool)
    (different : s ≠ .Connected) (step : transition s e v b = ok .Connected) :
    s = .WaitFinished ∧ e = .Finished ∧ v = true ∧ b = true := by
  cases s <;> cases e <;> cases v <;> cases b <;> simp_all [transition]

/-- None of the four key-changing handshake edges accepts a partial record. -/
theorem key_changes_require_boundary (v : Bool) :
    transition .Negotiated .ServerHello v false = ok .Failed ∧
    transition .CertificateVerify .Finished v false = ok .Failed ∧
    transition .WaitFinished .Finished v false = ok .Failed ∧
    transition .Connected .KeyUpdate v false = ok .Failed := by
  cases v <;> simp [transition]

def checkedFinished (s : fictionet_engines.tls.state.State) (e : Event) (v b : Bool) : Bool :=
  match s, e with
  | .WaitFinished, .Finished => v && b
  | _, _ => false

/-- An arbitrary finite history of actual translated transitions, recording
whether the peer's Finished has been checked at its record boundary. -/
inductive Run : fictionet_engines.tls.state.State → Bool → fictionet_engines.tls.state.State → Bool → Prop where
  | initial : Run s seen s seen
  | next : Run s seen t checked → transition t e v b = ok u →
      Run s seen u (checked || checkedFinished t e v b)

private theorem authentication_preserved (s t : fictionet_engines.tls.state.State) (e : Event)
    (v b seen : Bool) (safe : s = .Connected → seen = true)
    (step : transition s e v b = ok t) :
    t = .Connected → (seen || checkedFinished s e v b) = true := by
  intro connected
  subst t
  by_cases already : s = .Connected
  · simp [safe already]
  · obtain ⟨hs, he, hv, hb⟩ := entering_connected s e v b already step
    simp [hs, he, hv, hb, checkedFinished]

theorem run_authentication (run : Run s seen t checked)
    (safeStart : s = .Connected → seen = true) :
    t = .Connected → checked = true := by
  induction run with
  | initial => exact safeStart
  | next _ edge ih => exact authentication_preserved _ _ _ _ _ _ ih edge

/-- Starting from a fresh server, every history which opens the application
gate has already checked the peer's Finished at a record boundary. -/
theorem no_application_before_finished (run : Run .Start false t checked)
    (deliver : application_allowed t = ok true) : checked = true := by
  apply run_authentication run (by intro h; cases h)
  exact (application_gate t).mp deliver

/-- Complete translated histories follow the phase diagram with terminal outcomes. -/
theorem run_refines (run : Run s seen t checked)
    (reachableStart : Relation.ReflTransGen (fun a b : Rfc8446.State =>
      b = .Failed ∨ b = .Closed ∨ ∃ event, Rfc8446.nextState a event = some b) .Start (abstractState s)) :
    Relation.ReflTransGen (fun a b : Rfc8446.State =>
      b = .Failed ∨ b = .Closed ∨ ∃ event, Rfc8446.nextState a event = some b) .Start (abstractState t) := by
  induction run with
  | initial => exact reachableStart
  | next _ edge ih =>
    obtain ⟨u, h, allowed⟩ := transition_refines _ _ _ _
    rw [edge] at h
    simp only [ok.injEq] at h
    rw [← h] at allowed
    apply Relation.ReflTransGen.tail ih
    rcases allowed with rejected | closed | ordered
    · exact Or.inl rejected
    · exact Or.inr (Or.inl closed.2)
    · exact Or.inr (Or.inr ⟨_, ordered⟩)

/-- The deliberately permissive early-release control has a counterexample
before peer authentication, so the safety property distinguishes it. -/
def releaseEarlyData (s : fictionet_engines.tls.state.State) : Bool :=
  match s with
  | .WaitFinished | .Connected => true
  | _ => false

theorem early_release_counterexample :
    releaseEarlyData .WaitFinished = true ∧
    application_allowed .WaitFinished = ok false := by
  constructor <;> rfl

/-- The actual scheduling predicates refine the direct server's two sides. -/
theorem flight_gate (s : fictionet_engines.tls.state.State) :
    flight_pending s = ok true ↔
      abstractState s = .Negotiated ∨ abstractState s = .ServerHello ∨
      abstractState s = .EncryptedExtensions ∨ abstractState s = .Certificate ∨
      abstractState s = .CertificateVerify := by
  cases s <;> simp [flight_pending, abstractState]

theorem receive_gate (s : fictionet_engines.tls.state.State) :
    receiving_allowed s = ok true ↔
      abstractState s = .Start ∨ abstractState s = .WaitFinished ∨
      abstractState s = .Connected := by
  cases s <;> simp [receiving_allowed, abstractState]

/-- Unpulled handshake output prevents further record processing. -/
theorem flight_blocks_receive (s : fictionet_engines.tls.state.State)
    (pending : flight_pending s = ok true) :
    receiving_allowed s = ok false := by
  cases s <;> simp_all [flight_pending, receiving_allowed]

/-- Application pulling needs both retained data and an authenticated session. -/
theorem delivery_gate (s : fictionet_engines.tls.state.State) (ready : Bool) :
    delivery_allowed s ready = ok true ↔ s = .Connected ∧ ready = true := by
  cases s <;> cases ready <;> simp [delivery_allowed, application_allowed]

theorem pulled_application_after_finished (run : Run .Start false t checked)
    (deliver : delivery_allowed t ready = ok true) : checked = true := by
  obtain ⟨connected, _⟩ := (delivery_gate t ready).mp deliver
  exact run_authentication run (by intro h; cases h) connected

#print axioms transition_refines
#print axioms run_refines
#print axioms no_application_before_finished
#print axioms pulled_application_after_finished

end TlsProofs
