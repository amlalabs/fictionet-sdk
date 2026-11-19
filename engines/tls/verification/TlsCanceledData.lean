import TlsEngineFacts

/-! # Data after the peer's user_canceled (decision 10)

RFC 8446 section 6.1: "Any data received after a closure alert has been
received MUST be ignored." Sections 5.1 and 5.4 are rules of the record
layer, and nothing in section 6.1 waives them, so after the peer's
user_canceled a record is still deprotected and its content still checked
for shape (`shapeChecks`: a defined content type, no empty Handshake or
Alert, no other content inside a partly received handshake message). Only
then is it ignored (`Deliver.canceledData`); content that breaks a shape
rule ends the connection like any other (`Deliver.canceledRejected`).

- `canceled_data_ignored`: at a state that has read user_canceled, a
  non-alert content that passes `shapeChecks` has exactly one step, which
  keeps the state and has no effect.
- `canceled_shape_rejected`: there, a non-alert content that fails
  `shapeChecks` with alert `a` has exactly the steps of `Abort a`.
- `canceled_empty_rejected`: so an empty Handshake content there has exactly
  the abort with unexpected_message (10). -/

namespace TlsEngine

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- Section 6.1 after sections 5.1 and 5.4: at a state that has read the
peer's user_canceled, a non-alert content that passes the shape rules has
exactly one step: the state stays and nothing is reported. -/
theorem canceled_data_ignored {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (canceled : c.readCanceled = true) (notAlert : kind ≠ 21)
    (good : Good (shapeChecks c kind bytes)) :
    Deliver w k cfg c kind bytes d effects ↔ d = c ∧ effects = [] := by
  have notFalse : ¬ c.readCanceled = false := by rw [canceled]; decide
  constructor
  · intro delivered
    cases delivered
    case canceledData => exact ⟨rfl, rfl⟩
    case canceledRejected =>
      rename_i faulted _
      rw [(fault_eq_none _).mpr good] at faulted; cases faulted
    case handshake => exact absurd ‹c.readCanceled = false› notFalse
    case application => exact absurd ‹c.readCanceled = false› notFalse
    case rejected =>
      rcases ‹c.readCanceled = false ∨ kind = 21› with h | h
      · exact absurd h notFalse
      · exact absurd h notAlert
    all_goals exact absurd rfl notAlert
  · rintro ⟨rfl, rfl⟩
    exact .canceledData _ kind bytes canceled notAlert good

/-- Sections 5.1, 5.4 and 6.1: at a state that has read the peer's
user_canceled, a non-alert content that breaks a shape rule with alert `a`
has exactly the steps of the abort with `a`. -/
theorem canceled_shape_rejected {c d : State} {kind : UInt8} {bytes : Bytes} {a : UInt8}
    {effects : List Effect} (canceled : c.readCanceled = true) (notAlert : kind ≠ 21)
    (faulted : fault (shapeChecks c kind bytes) = some a) :
    Deliver w k cfg c kind bytes d effects ↔ Abort w k cfg c a d effects := by
  have notFalse : ¬ c.readCanceled = false := by rw [canceled]; decide
  constructor
  · intro delivered
    cases delivered
    case canceledRejected =>
      rename_i f abort
      rw [faulted] at f; cases f; exact abort
    case canceledData =>
      rename_i good
      rw [(fault_eq_none _).mpr good] at faulted; cases faulted
    case handshake => exact absurd ‹c.readCanceled = false› notFalse
    case application => exact absurd ‹c.readCanceled = false› notFalse
    case rejected =>
      rcases ‹c.readCanceled = false ∨ kind = 21› with h | h
      · exact absurd h notFalse
      · exact absurd h notAlert
    all_goals exact absurd rfl notAlert
  · intro abort
    exact .canceledRejected c d kind bytes a effects canceled notAlert faulted abort

/-- Sections 5.1 and 6.2: at a state that has read the peer's
user_canceled, an empty Handshake content has exactly the abort with
unexpected_message (10). -/
theorem canceled_empty_rejected {c d : State} {effects : List Effect}
    (canceled : c.readCanceled = true) :
    Deliver w k cfg c 22 [] d effects ↔ Abort w k cfg c 10 d effects :=
  canceled_shape_rejected canceled (by decide) (by simp [shapeChecks, fault])

#print axioms canceled_data_ignored
#print axioms canceled_shape_rejected
#print axioms canceled_empty_rejected

end TlsEngine
