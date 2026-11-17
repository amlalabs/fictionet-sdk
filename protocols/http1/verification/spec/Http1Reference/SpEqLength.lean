import Http1Reference.SpEq

/-!
# Content-Length reads alike up to runs of SP
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

/-- A Content-Length value reads the same whatever the length of its runs
of SP (SP stands only in the OWS of a list). -/
theorem contentLengthOf_spEq (ch : Choices) {v v' : Bytes} (h : SpEq v v') :
    contentLengthOf ch v = contentLengthOf ch v' := by
  sorry

end ClientFacts

end Http1Spec.Ref
