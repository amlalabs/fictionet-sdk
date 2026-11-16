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
