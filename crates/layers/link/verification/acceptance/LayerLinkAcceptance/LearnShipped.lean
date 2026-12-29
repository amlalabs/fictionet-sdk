import LayerLinkAcceptance.Called
import LayerLinkAcceptance.Learn
import LinkLayer.Top.Learn

/-! # `LearnRule` holds of the link that ships -/

open LinkCalls

set_option autoImplicit false

namespace LinkLearn

/-- **`LearnRule` holds of the code that ships.** -/
theorem learnRule_shipped (m : Link.Calls.LinkMemory) : LearnRule (shipped m) := fun _ t address mac reached =>
  reached.called.choose_spec.learned t address mac

end LinkLearn
