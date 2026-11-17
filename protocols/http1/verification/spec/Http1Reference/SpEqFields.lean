import Http1Reference.SpEq

/-!
# All decodings of a field section agree up to runs of SP
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

/-- Two decodings of the same lines agree up to the SP that replace each
obs-fold. -/
theorem recvFieldSection_agree (ch : Choices) (h : StrictLines ch) (fls : List Bytes)
    (fs fs' : List Field) (h1 : RecvFieldSection ch true true fls fs)
    (h2 : RecvFieldSection ch true true fls fs') : FoldAgree fs fs' := by
  sorry

end ClientFacts

end Http1Spec.Ref
