import FictionetEngines
import Spec

/- Obligations for the whole source translation. These are specification
   predicates, not theorems about an alternative implementation. The actual
   relations must be obtained from successful Aeneas extraction. -/
namespace Http3Spec

def TransitionRefinement (actual : State → Message → State → Prop) : Prop :=
  ∀ before message after, actual before message after → Step before message after

def ConnectionRefinement (actual : Connection → Connection → Prop) : Prop :=
  ∀ before after, actual before after → ConnectionStep before after

def RefusalIsolation (actual : Connection → Nat → Connection → Prop) : Prop :=
  ∀ before id after, actual before id after → Refusal before after id

def ResetRetainsAdmission (actual : Connection → Nat → Connection → Prop) : Prop :=
  ∀ before id after, actual before id after → Reset before after id

def CreditConservation (actual : Nat → Nat → Nat → Prop) : Prop :=
  ∀ before after bytes, actual before after bytes → after + bytes = before

end Http3Spec

open Aeneas Aeneas.Std Result fictionet_engines

namespace Http3Proofs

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
      Http3Spec.Step (phase before) (signal message) (phase after) := by
  cases before <;> cases message <;> cases after <;>
    simp only [phase, signal] <;> constructor
  all_goals
    intro h
    first
    | solve | simp [http3.transition] at h
    | solve | cases h <;> simp_all
    | rfl
    | exact .initialHeaders
    | exact .trailers
    | exact .data
    | exact .extension _ (by simp)
    | exact .endBody
    | exact .endTrailers
    | exact .reset _

#print axioms transition_total
#print axioms transition_refines

end Http3Proofs
