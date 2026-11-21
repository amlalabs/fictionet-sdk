import SshSatisfiableServer

/-! # Never stuck

The SSH spec describes a party by the traces it can produce and the points
where it waits (`Party`). `PartyLive` requires `Party.Wf`: at every open trace
the party waits for input that it can take, sends, or closes the transport
(RFC 4253 §11.1). So a conforming party is never stuck, and where it waits it
owes nothing (`Obliged`). The witness parties of `SshSatisfiable` and
`SshSatisfiableServer` meet it, so the premise holds. -/

namespace Ssh
namespace Progress

/-- A conforming party at an open trace can take a step: it waits for a
message it can receive, sends a message, or closes the transport. -/
theorem never_stuck (side : Side) (P : Prims) (A : AuthPolicy) (T : Party) (h : PartyLive side P A T)
    (t : Trace) (ht : T.traces t) (hopen : NoDisconnect t) :
    (T.blocks t ∧ ∃ s m hh, T.traces (t ++ [.recv s m hh])) ∨ (∃ m, T.traces (t ++ [.send m])) ∨
      T.traces (t ++ [.closed]) := by
  rcases h.1.2 t ht hopen with hb | hs | hc
  · exact Or.inl ⟨hb, (h.1.1 t hb).2⟩
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr hc)

/-- Where a conforming party waits, every reply it owes has been sent. -/
theorem waits_owing_nothing (side : Side) (P : Prims) (A : AuthPolicy) (T : Party) (h : PartyLive side P A T)
    (t : Trace) (hw : Idle T t) (i : Nat) :
    (initialKexinitObligation.owed t i → initialKexinitObligation.met t i) ∧
    (kexinitObligation.owed t i → kexinitObligation.met t i) ∧
    ((serviceObligation side).owed t i → (serviceObligation side).met t i) ∧
    ((authObligation side P A).owed t i → (authObligation side P A).met t i) ∧
    (openObligation.owed t i → openObligation.met t i) ∧
    (closeObligation.owed t i → closeObligation.met t i) := by
  obtain ⟨-, -, h0, -, h2, -, -, -, -, -, -, -, -, -, h12, h13, -, h15, -, h17, -⟩ := h
  exact ⟨h0.1 t hw i, h2.1 t hw i, h12.1 t hw i, h13.1 t hw i, h15.1 t hw i, h17.1 t hw i⟩

/-- The premise is met: both ends of the witness session are conforming
parties, and every trace of the session is a trace of them. -/
theorem premise_holds :
    PartyLive .client Witness.witnessPrims Witness.policy (Witness.clientParty Witness.witnessPrims Witness.witnessSign) ∧
    PartyLive .server Witness.witnessPrims Witness.policy
      (WitnessServer.serverParty Witness.witnessPrims Witness.witnessSign) :=
  ⟨Witness.clientParty_live _ _ _, WitnessServer.serverParty_live _ _⟩

end Progress
end Ssh
