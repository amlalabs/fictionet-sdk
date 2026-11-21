import Http1Reference.ServerOk3

/-!
# A head that decodes

Facts about the empty body and about a request head that `decodeHead` reads:
it decodes in the spec's sense (`decodes_intro`), its request-line is three
words (`words_of_decode`).
-/

namespace Http1Spec.Ref

open HeadFacts

set_option autoImplicit false

namespace ServerOkFacts

/-! ## A body with no octets yet has no body error -/

theorem trailerLines_nil (ch : Choices) (tl : List Bytes) : ¬ ChunkedTrailerLines ch [] tl := by
  rintro ⟨parts, chunks, lastRaw, lastLine, exts, tsect, endT, rest, he, _⟩
  have := congrArg List.length he
  simp only [List.length_append, List.length_nil, CRLF, List.length_cons] at this
  omega

theorem trailerFold_nil (ch : Choices) : ¬ TrailerFold ch [] := by
  rintro ⟨tl, norms, h, _⟩
  exact trailerLines_nil ch tl h

theorem trailerTooLarge_nil (b : BodyLimits) (ch : Choices) : ¬ TrailerTooLarge b ch [] := by
  rintro (⟨part, ⟨parts, chunks, lastRaw, lastLine, exts, trailer, he, _⟩, _⟩ | ⟨tl, h, _⟩)
  · have := congrArg List.length he
    simp only [List.length_append, List.length_nil, CRLF, List.length_cons] at this
    omega
  · exact trailerLines_nil ch tl h

/-- The empty octets can still become a chunked body. -/
theorem notBroken_nil {ch : Choices} (hcr : ch.bareCR = .reject) : ¬ ChunkedBroken ch false [] := by
  intro h
  apply h
  refine ⟨[bZero, bCR, bLF, bCR, bLF], ⟨[], [], []⟩, [], 0, [], [bZero], [bZero], [], [], CRLF, rfl,
    Each2.nil, by decide, (HeadFacts.normCR_reject hcr _ _).mpr ⟨by decide, rfl⟩,
    ⟨[bZero], [], rfl, by simp, rfl, [], rfl, Each2.nil⟩, Lines.nil, Or.inl rfl,
    ⟨[], [], [], Each2.nil, rfl, Unfold.nil, Each2.nil⟩, rfl⟩

/-! ## Which errors can apply at each stage of `judgeHead` -/

section Complete

variable {ch : Choices} {input start : Bytes} {fls : List Bytes} {ah : Bytes}

/-! ## The errors of a head that decodes -/

theorem decodes_intro (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) {rl : RequestLine}
    {fs : List Field} (hd : decodeHead start fls = some (rl, fs)) :
    headDecodes ch input rl fs ah :=
  (headDecodes_complete hS hc rl fs ah).mpr ⟨rfl, hd⟩

/-- The three words of a request-line that parses. -/
theorem words_of_decode (hS : StrictServer ch) {rl : RequestLine} {fs : List Field}
    (hd : decodeHead start fls = some (rl, fs)) :
    RecvRequestWords ch start rl.method rl.target.render rl.version :=
  recvRequestLine_words ch start rl
    ((recvRequestLine_iff ch hS.cr hS.lenient _ _).mpr (decodeHead_some hd).1) hS.lenient

theorem start_ne_nil (hS : StrictServer ch) {m t : Bytes} {v : Version}
    (hw : RecvRequestWords ch start m t v) : start ≠ [] := by
  have h := (parseRequestWords_iff _ _ _ _).mp
    ((recvRequestWords_iff ch hS.cr hS.lenient _ _ _ _).mp hw)
  intro h0
  rw [h0] at h
  simp at h

theorem readBody_length_content {ch : Choices} {f : Bool} {conn : ConnEnd} {n : Nat}
    {s c : Bytes} {t : List Field} {r : Option Bytes} {tl : Nat}
    (h : ReadBody ch f conn (.length n) s c t r tl) : c.length = n := by
  generalize hk : BodyKind.length n = k at h
  cases h with
  | length hl => cases hk; exact hl
  | _ => cases hk

theorem userinfo_of {t : Target} (h : targetUserinfoB t = true) :
    ∃ u a ui, t = .absolute u ∧ u.isHttpOrHttps = true ∧ u.authority = some a ∧
      a.userinfo = some ui := by
  cases t with
  | absolute u =>
    simp only [targetUserinfoB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases ha : u.authority with
    | none => rw [ha] at h2; cases h2
    | some a =>
      rw [ha] at h2
      cases hu : a.userinfo with
      | none => simp [hu] at h2
      | some ui => exact ⟨u, a, ui, rfl, h1, ha, hu⟩
  | origin _ _ => simp [targetUserinfoB] at h
  | authority _ _ => simp [targetUserinfoB] at h
  | asterisk => simp [targetUserinfoB] at h

end Complete

/-! ## The rejected head, complete -/

/-! ## The rejected head, unfinished -/

end ServerOkFacts

end Http1Spec.Ref
