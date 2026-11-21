import Http1Reference.ServerOk4

/-!
# Reading a request body by its kind (RFC 9112 6.3)

What `ReadBody` gives for a Content-Length and a chunked body, and line
unfolding that only removes.
-/

namespace Http1Spec.Ref

open HeadFacts

set_option autoImplicit false

namespace ServerOkFacts

/-! ## Reading a body, inverted -/

theorem readBody_length_inv {ch : Choices} {f : Bool} {conn : ConnEnd} {n : Nat}
    {s c : Bytes} {t : List Field} {r : Option Bytes} {tl : Nat}
    (h : ReadBody ch f conn (.length n) s c t r tl) :
    ∃ rest, s = c ++ rest ∧ c.length = n ∧ r = some rest := by
  generalize hk : BodyKind.length n = k at h
  cases h with
  | length hl => cases hk; exact ⟨_, rfl, hl, rfl⟩
  | _ => cases hk

theorem readBody_chunked_inv {ch : Choices} {f : Bool} {conn : ConnEnd}
    {o : List TransferCoding} {s c : Bytes} {t : List Field} {r : Option Bytes} {tl : Nat}
    (h : ReadBody ch f conn (.chunked o) s c t r tl) :
    ∃ cb rest, RecvChunked ch f s cb rest tl ∧ c = cb.content ∧ t = cb.trailers ∧ r = some rest := by
  generalize hk : BodyKind.chunked o = k at h
  cases h with
  | chunked hrc => cases hk; exact ⟨_, _, hrc, rfl, rfl, rfl⟩
  | _ => cases hk

theorem unfold_mono {kept logical : List Bytes} (h : Unfold false kept logical) :
    Unfold true kept logical := by
  induction h with
  | nil => exact .nil
  | line h1 h2 h3 _ h5 h6 _ ih => exact .line h1 h2 h3 (Or.inl rfl) h5 h6 ih

/-- A chunked body read with no obs-fold allowed is one with obs-fold allowed. -/
theorem recvChunked_fold {ch : Choices} {s rest : Bytes} {cb : ChunkedBody} {tl : Nat}
    (h : RecvChunked ch false s cb rest tl) : RecvChunked ch true s cb rest tl := by
  obtain ⟨parts, lastRaw, lastLine, tsect, tlines, endT, e, h1, h2, h3, h4, h5, h6,
    ⟨norms, kept, logical, a, b, c, d⟩, h8⟩ := h
  exact ⟨parts, lastRaw, lastLine, tsect, tlines, endT, e, h1, h2, h3, h4, h5, h6,
    ⟨norms, kept, logical, a, b, unfold_mono c, d⟩, h8⟩

/-! ## The body of a head that passed -/

section Passed

variable {p start : Bytes} {fls : List Bytes} {ah : Bytes}
  {rl : RequestLine} {fs : List Field} {kind : BodyKind}

end Passed

end ServerOkFacts

end Http1Spec.Ref
