import SshEngineSpec

/-!
# SSH channel retirement before it used the shared erasure

The successor of `EngineStep.retire` now erases through core's shared
operations (`admission-spec`, `Admission/Erase.lean`): the channel list with
`Admission.eraseKey Channel.localId`, the two pending-request maps with
`Admission.clearAt []`. The successor it had before is kept here, unchanged,
as `SshSpec.Before.retired`, with a proof that it equals the one the step
now names, on every state and channel. Since the guards are unchanged, the
step relation is the same relation (`retire_iff`). Nothing else imports this
file.

What stays SSH's own: the guard (CLOSE sent and received, buffered data
drained, EOF delivered first, room for the notice) and the `closed` notice
the step appends (RFC 4254 section 5.3). That notice is why SSH's
retirement is not output-free, unlike HTTP/2's (`EngineStep.retire_summary`).
-/

namespace SshSpec.Before

open SshSpec

/-- The successor of `EngineStep.retire` as it was. -/
def retired (s : State) (ch : Channel) : State :=
  { s with
    channels := s.channels.filter (fun old => old.localId != ch.localId), requestsIn := fun id => if id = ch.localId then [] else s.requestsIn id, requestsOut := fun id => if id = ch.localId then [] else s.requestsOut id, notices := s.notices ++ [.closed ch.localId] }

end SshSpec.Before

namespace SshSpec.RetirementEquivalence

open SshSpec

/-- The former successor is the one the step names now. -/
theorem retired_eq (s : State) (ch : Channel) :
    Before.retired s ch =
      { s with
        channels := Admission.eraseKey Channel.localId ch.localId s.channels,
        requestsIn := Admission.clearAt [] s.requestsIn ch.localId,
        requestsOut := Admission.clearAt [] s.requestsOut ch.localId,
        notices := s.notices ++ [.closed ch.localId] } := rfl

/-- A retirement step reaches exactly the former successor: the step
relation for `.retire` is unchanged. -/
theorem retire_iff (c : Config) (s t : State) (id : UInt32) :
    EngineStep c s (.retire id) t ↔
      ∃ ch, noticeRoom c s ∧ channel s ch.localId = some ch ∧
        (ch.sentClose = true ∧ ch.receivedClose = true) ∧ ch.buffered = [] ∧
        (ch.receivedEof = true → ch.eofDelivered = true) ∧
        id = ch.localId ∧ t = Before.retired s ch := by
  constructor
  · intro step
    cases step with
    | retire ch room known closed drained eofFirst =>
      exact ⟨ch, room, known, closed, drained, eofFirst, rfl, rfl⟩
  · rintro ⟨ch, room, known, closed, drained, eofFirst, rfl, rfl⟩
    exact EngineStep.retire s ch room known closed drained eofFirst

#print axioms retired_eq
#print axioms retire_iff

end SshSpec.RetirementEquivalence
