import FictionetEngines
import Spec

/- Obligations for the whole source translation. These are specification
   predicates, not theorems about an alternative implementation. The actual
   relations must be obtained from successful Aeneas extraction. -/
namespace Http3Spec

def TransitionRefinement (actual : State → Message → State → Prop) : Prop :=
  ∀ before message after, actual before message after → transition before message = .ok after

def ConnectionRefinement (limits : Limits)
    (actual : Connection → Event → Connection → List Output → Prop) : Prop :=
  ∀ before event after outputs, actual before event after outputs →
    Step limits before event after outputs

def RefusalIsolation (limits : Limits) (actual : Connection → Nat → Connection → Prop) : Prop :=
  ∀ before id after, actual before id after →
    ¬ Admission before limits ∧
    (∀ other, other ≠ id → after.streams other = before.streams other) ∧
    after.pending = before.pending

def ResetRetainsAdmission (actual : Connection → Nat → Connection → Prop) : Prop :=
  ∀ before id after, actual before id after →
    ∃ stream error, before.streams id = some stream ∧ after = (cancel before id stream error).1

def CreditConservation (actual : Nat → Nat → Nat → Prop) : Prop :=
  ∀ before after bytes, actual before after bytes → after + bytes = before

end Http3Spec

open Aeneas Aeneas.Std Result fictionet_engines

namespace Http3Proofs

theorem capacity_zero_requires_connection_error :
    Http3Spec.encoderInstruction (.setCapacity 0) = .error .qpackEncoder :=
  Http3Spec.no_encoder_instruction _

private def phase : http3.State → Http3Spec.State
  | .Headers => .headers
  | .Body => .body
  | .Trailers => .trailers
  | .Finished => .finished
  | .Resetting => .resetting

private def signal : http3.Signal → Http3Spec.Message
  | .Headers => .headers
  | .Data => .data
  | .Extension => .extension
  | .Finish => .finish
  | .Reset => .reset

theorem transition_total (before : http3.State) (message : http3.Signal) :
    ∃ result, http3.transition before message = ok result := by
  cases before <;> cases message <;> exact ⟨_, rfl⟩

theorem transition_refines (before after : http3.State) (message : http3.Signal) :
    http3.transition before message = ok (.Ok after) ↔
      Http3Spec.transition (phase before) (signal message) = .ok (phase after) := by
  cases before <;> cases message <;> cases after <;>
    simp [http3.transition, phase, signal, Http3Spec.transition]

#print axioms transition_total
#print axioms transition_refines

end Http3Proofs
