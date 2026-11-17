import Http1Reference.Encoder

/-!
# The reference encoder's requests meet the sender rules

The three encoder fields of `CodecObligations` about requests: a head is the whole
message exactly for the kinds that frame no octets; what is written is a message
the spec lets a sender generate; and no such message is refused.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

theorem ref_requestHeadOnly : ∀ ctx r kind h st, refEnc.request ctx r kind = some (h, st) →
    (st = none ↔ headOnly kind = true) := by
  sorry

theorem ref_requestSound :
    ∀ ctx r kind pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) →
      refEnc.message kind (refEnc.request ctx r kind) pieces trailers = some bytes →
      RequestSendOk ctx { r with content := concat pieces, trailers } bytes := by
  sorry

theorem ref_requestComplete :
    ∀ ctx r kind pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) → (headOnly kind = true → pieces = [] ∧ trailers = []) →
      Framing strictChoices ⟨true, [], 0, r.headers⟩ (.ok kind) →
      RequestSendOk ctx { r with content := concat pieces, trailers } bytes →
      refEnc.message kind (refEnc.request ctx r kind) pieces trailers ≠ none := by
  sorry

end Http1Spec.Ref
