import Http1Reference.SpEq

/-!
# Transfer-Encoding reads alike up to runs of SP
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

/-- A Transfer-Encoding value parses or not whatever the length of its
runs of SP (SP stands only in OWS, BWS and quoted strings), and so does whether
chunked is the final coding. -/
theorem parseTransferEncoding_spEq {v v' : Bytes} (h : SpEq v v') :
    (parseTransferEncoding v = none ↔ parseTransferEncoding v' = none) ∧
      ∀ tcs tcs', parseTransferEncoding v = some tcs → parseTransferEncoding v' = some tcs' →
        chunkedFinal tcs' = chunkedFinal tcs := by
  sorry

end ClientFacts

end Http1Spec.Ref
