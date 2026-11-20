import MptcpEngineSpec

/-!
# MPTCP path ids before they used the shared mark

The path-id mark `nextPath` is now read and advanced with core's
`Admission.Unused` and `Admission.advance` (`admission-spec`,
`Admission/Ids.lean`): a JOIN may name only a path id at or above the mark
(`JoinPermitted`), using a path id advances the mark past it (`putPath`,
`startJoin`), and a new path for an unknown tuple takes the mark advanced past
every live id (`Interface.pathFor`). The definitions they had before are kept here,
unchanged, under `MptcpEngine.Before`, with proofs that each equals its
replacement. Nothing else imports this file.

What stays MPTCP's own: which tuples, endpoints and addresses a JOIN may use
(RFC 8684 sections 3.2 and 3.6), that a retired path's id is never reused
(retirement leaves the mark, `retire_nextPath`), and that a deferred local JOIN
already holds its id.
-/

namespace MptcpEngine.Before

open Classical
open MptcpEngine
open MptcpSpec

/-- `putPath` as it was. -/
def putPath (s : State) (p : Path) : State :=
  { s with paths := if s.paths.any (·.id == p.id)
      then s.paths.map (fun old => if old.id == p.id then p else old)
      else s.paths ++ [p], nextPath := max s.nextPath (p.id + 1) }

/-- `JoinPermitted` as it was. -/
def JoinPermitted (_random : RandomSource) (s : State) (j : Join) : Prop :=
  (s.phase = .established ∨ s.phase = .closing) ∧ s.dssSeen = true ∧
  getPath s j.path = none ∧ s.nextPath ≤ j.path ∧ s.pendingLocalJoin = none ∧
  j.tuple.remoteEnd ∉ s.failedEndpoints ∧
  j.tuple ∉ s.noRetry ∧
  (s.peerNoJoin = true → ∀ t, s.original = some t → j.tuple.remoteEnd ≠ t.remoteEnd) ∧
  (∀ a ∈ s.remoteAddresses, a.id = j.remoteId → a.permitted = true) ∧
  (∀ a ∈ s.localAddresses, a.id = j.localId → a.address = j.tuple.localEnd.address)

/-- `startJoin` as it was, with the path's `handshakeSentAt` that the JOIN
retransmission rule (RFC 8684 section 3.2, RFC 9293 section 3.8.3 R2) later
added to both. -/
def startJoin (random : RandomSource) (s : State) (j : Join) : State :=
  if s.config.maxSubflows ≤ liveCount s then { s with pendingLocalJoin := some j } else
  let nonce := random.nonces s.nonceDraw
  if s.usedNonces.contains nonce then
    { s with
      nonceDraw := s.nonceDraw + 1
      pendingLocalJoin := some j
      nextPath := max s.nextPath (j.path + 1) }
  else
  let p : Path := { id := j.path, tuple := j.tuple, phase := .joinSent, nonce := nonce, localId := j.localId, remoteId := j.remoteId, ownBackup := j.backup, due := some (s.now + 1000), handshakeSentAt := s.now, opened := true }
  let s := putPath { s with nonceDraw := s.nonceDraw + 1, usedNonces := s.usedNonces ++ [nonce], pendingLocalJoin := none, joinRequired := s.joinRequired.filter (·.1 != j.tuple.remoteEnd) } p
  emit s { path := j.path, tuple := j.tuple, syn := true, ack := false, seq := 0, options := [.joinSyn j.backup j.localId (token s.peerKey) nonce] }

/-- `pathFor` as it was. -/
def pathFor (s : State) (t : Tuple) : Nat :=
  match s.paths.find? (fun p => decide (p.tuple = t)) with
  | some p => p.id
  | none => max s.nextPath ((s.paths.map (·.id)).foldr max 0 + 1)

end MptcpEngine.Before

namespace MptcpEngine.IdsEquivalence

open Classical
open MptcpEngine
open MptcpSpec

theorem putPath_eq (s : State) (p : Path) : Before.putPath s p = putPath s p := rfl

theorem joinPermitted_eq : Before.JoinPermitted = JoinPermitted := rfl

theorem startJoin_eq (random : RandomSource) (s : State) (j : Join) :
    Before.startJoin random s j = startJoin random s j := rfl

theorem pathFor_eq (s : State) (t : Tuple) : Before.pathFor s t = Interface.pathFor s t := by
  unfold Before.pathFor Interface.pathFor Admission.advance
  rfl

#print axioms putPath_eq
#print axioms joinPermitted_eq
#print axioms startJoin_eq
#print axioms pathFor_eq

end MptcpEngine.IdsEquivalence
