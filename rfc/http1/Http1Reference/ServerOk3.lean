import Http1Reference.ServerOk2

/-!
# Request errors: required status and mandatory

An error with an exact status has a required status, and one with a required
status is not optional.
-/

namespace Http1Spec.Ref

open HeadFacts

set_option autoImplicit false

namespace ServerOkFacts

/-! ## Statuses -/

theorem exact_required {e : RequestError} (h : ErrorExactStatus e ≠ none) :
    ErrorHasRequiredStatus e = true := by
  cases e with
  | framing fe => cases fe <;> first | rfl | exact absurd rfl h
  | _ => first | rfl | exact absurd rfl h

theorem required_mandatory {e : RequestError} (h : ErrorHasRequiredStatus e = true) :
    ErrorOptional e = false := by
  cases e <;> first | rfl | cases h

/-- An error that is not optional and has no required status allows every error
status. -/
theorem status_of_plain {e : RequestError} (ho : ErrorOptional e = false)
    (hr : ErrorHasRequiredStatus e = false) (hx : e ≠ .chunkExtTooLarge) {s : Nat}
    (hs : isErrorStatus s = true) : ErrorStatusOk e s := by
  cases e with
  | framing fe => cases fe <;> first | exact hs | exact absurd hr (by decide)
  | badRequestLine => exact Or.inl hs
  | chunkExtTooLarge => exact absurd rfl hx
  | _ => first | exact hs | exact absurd hr (by decide) | exact absurd ho (by decide)

/-! ## The error answer -/

section Reject

variable (input : Bytes) (conn : ConnEnd)

end Reject

/-! ## `judgeHead` by cases -/

end ServerOkFacts

end Http1Spec.Ref
