import Http1Reference.Encoder

/-!
# The reference encoder's responses meet the sender rules

The three encoder fields of `CodecObligations` about responses: a head is the whole
message exactly for the kinds that frame no octets; what is written is a message
the spec lets a sender generate; and no such message is refused.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

theorem ref_responseHeadOnly :
    ∀ ctx r kind closes h st, refEnc.response ctx r kind closes = some (h, st) →
      (st = none ↔ headOnly kind = true) := by
  sorry

theorem ref_responseSound :
    ∀ ctx r kind closes pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) →
      refEnc.message kind (refEnc.response ctx r kind closes) pieces trailers = some bytes →
      ResponseSendRecommended ctx { r with content := concat pieces, trailers } bytes closes := by
  sorry

theorem ref_responseComplete :
    ∀ ctx r kind closes pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) → (headOnly kind = true → pieces = [] ∧ trailers = []) →
      Framing strictChoices ⟨false, ctx.method, r.status, r.headers⟩ (.ok kind) →
      ResponseSendRecommended ctx { r with content := concat pieces, trailers } bytes closes →
      refEnc.message kind (refEnc.response ctx r kind closes) pieces trailers ≠ none := by
  sorry

end Http1Spec.Ref
