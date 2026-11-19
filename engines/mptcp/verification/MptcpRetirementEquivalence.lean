import MptcpEngineSpec

/-!
# MPTCP path retirement before it used the shared erasure

`retire` now erases the ended paths, and the held octets, queued signals and
signal counts recorded for them, with core's `Admission.eraseWhere`
(`admission-spec`, `Admission/Erase.lean`). The definition it had before is
kept here, unchanged, as `MptcpEngine.Before.retire`, with a proof that it
equals its replacement on every state. Nothing else imports this file.

What stays MPTCP's own: which paths are retired (`Path.ended`), the nonces
and observed endpoints kept only while a live path owns them (RFC 8684
section 5), and what outlives a path: `noRetry` (section 3.6), the failed
JOIN endpoints, and the never-reused path identity (`nextPath`).
-/

namespace MptcpEngine.Before

open MptcpEngine

/-- `retire` as it was. -/
def retire (s : State) : State :=
  let gone := s.paths.filter (·.ended)
  if gone.isEmpty then s else
  let kept := s.paths.filter (fun p => !p.ended)
  let left := fun (id : Nat) => gone.any (·.id == id)
  { s with
    paths := kept
    noRetry := retiredNoRetry s.noRetry gone
    usedNonces := s.usedNonces.filter (fun n => kept.any (·.nonce == n))
    remoteAddresses := s.remoteAddresses.map (fun a =>
      { a with observed := a.observed.filter (fun e =>
          kept.any (fun p => p.remoteId == a.id && p.tuple.remoteEnd == e)) })
    subHeld := s.subHeld.filter (fun o => !left o.path)
    fallbackHeld := s.fallbackHeld.filter (fun o => !left o.path)
    pendingSignals := s.pendingSignals.filter (fun r => !left r.path)
    signalCounts := s.signalCounts.filter (fun c => !left c.1) }

end MptcpEngine.Before

namespace MptcpEngine.RetirementEquivalence

open MptcpEngine

theorem retire_eq : Before.retire = retire := rfl

#print axioms retire_eq

end MptcpEngine.RetirementEquivalence
