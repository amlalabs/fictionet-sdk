import Http1Reference.Client

/-!
# The response head a strict client decodes

Helpers for `respHeadDecodes_of` and `respHeadDecodes_iff` of `ClientOk.lean`:
the spec's `respHeadDecodes` in terms of `headOf`, `parseStatusLine` and
`parseFieldsFold`. The hypotheses are the parts of `StrictClient` they need.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

theorem parseStatusLine_nil : parseStatusLine [] = none := rfl

/-- A decoding of the head, in the scanner's terms: the head is complete, its
start-line is the status-line, and its lines are a field section. -/
theorem respHeadDecodes_scan (ch : Choices) (h : StrictLines ch)
    (hl : ch.lenientStartLine = false) (input : Bytes) (sl : StatusLine) (fs : List Field)
    (ah : Bytes) :
    respHeadDecodes ch input sl fs ah ↔
      ∃ start fls, headOf ch false input = .complete start fls ah ∧
        parseStatusLine start = some sl ∧ RecvFieldSection ch true true fls fs := by
  constructor
  · rintro ⟨start, fls, ⟨hsplit, -⟩, hs, hf⟩
    exact ⟨start, fls, (headOf_complete_iff ch h.lf false input start fls ah).mpr hsplit,
      (recvStatusLine_iff ch h.cr hl start sl).mp hs, hf⟩
  · rintro ⟨start, fls, hh, hs, hf⟩
    refine ⟨start, fls, ⟨(headOf_complete_iff ch h.lf false input start fls ah).mp hh, ?_⟩,
      (recvStatusLine_iff ch h.cr hl start sl).mpr hs, hf⟩
    rintro rfl
    rw [parseStatusLine_nil] at hs
    cases hs

theorem respHeadDecodes_of' (ch : Choices) (h : StrictLines ch)
    (hl : ch.lenientStartLine = false) (input start : Bytes)
    (fls : List Bytes) (ah : Bytes) (sl : StatusLine) (fs : List Field)
    (hh : headOf ch false input = .complete start fls ah) (hs : parseStatusLine start = some sl)
    (hf : parseFieldsFold fls = some fs) : respHeadDecodes ch input sl fs ah :=
  (respHeadDecodes_scan ch h hl input sl fs ah).mpr
    ⟨start, fls, hh, hs, parseFieldsFold_sound ch h true fls fs hf⟩

theorem respHeadDecodes_iff' (ch : Choices) (h : StrictLines ch)
    (hl : ch.lenientStartLine = false) (input : Bytes) :
    (∃ sl fs ah, respHeadDecodes ch input sl fs ah) ↔
      ∃ start fls ah sl fs, headOf ch false input = .complete start fls ah ∧
        parseStatusLine start = some sl ∧ parseFieldsFold fls = some fs := by
  constructor
  · rintro ⟨sl, fs, ah, hd⟩
    obtain ⟨start, fls, hh, hs, hf⟩ := (respHeadDecodes_scan ch h hl input sl fs ah).mp hd
    obtain ⟨fs0, hf0, -⟩ := parseFieldsFold_complete ch h true fls fs hf
    exact ⟨start, fls, ah, sl, fs0, hh, hs, hf0⟩
  · rintro ⟨start, fls, ah, sl, fs, hh, hs, hf⟩
    exact ⟨sl, fs, ah, respHeadDecodes_of' ch h hl input start fls ah sl fs hh hs hf⟩

/-- Two decodings of one head share the head's lines, the status-line and the
octets after the head. -/
theorem respHeadDecodes_same (ch : Choices) (h : StrictLines ch)
    (hl : ch.lenientStartLine = false) (input : Bytes) (sl sl' : StatusLine)
    (fs fs' : List Field) (ah ah' : Bytes)
    (h1 : respHeadDecodes ch input sl fs ah) (h2 : respHeadDecodes ch input sl' fs' ah') :
    sl' = sl ∧ ah' = ah ∧ ∃ start fls, headOf ch false input = .complete start fls ah ∧
      parseStatusLine start = some sl ∧
      RecvFieldSection ch true true fls fs ∧ RecvFieldSection ch true true fls fs' := by
  obtain ⟨start, fls, hh, hs, hf⟩ := (respHeadDecodes_scan ch h hl input sl fs ah).mp h1
  obtain ⟨start', fls', hh', hs', hf'⟩ := (respHeadDecodes_scan ch h hl input sl' fs' ah').mp h2
  rw [hh] at hh'
  cases hh'
  rw [hs] at hs'
  cases hs'
  exact ⟨rfl, rfl, start, fls, hh, hs, hf, hf'⟩

/-- A head that is complete and has no decoding: the function's own decoding
fails. -/
theorem not_decodes_iff (ch : Choices) (h : StrictLines ch)
    (hl : ch.lenientStartLine = false) (input start : Bytes) (fls : List Bytes) (ah : Bytes)
    (hh : headOf ch false input = .complete start fls ah) :
    (¬ ∃ sl fs ah, respHeadDecodes ch input sl fs ah) ↔
      (parseStatusLine start = none ∨ parseFieldsFold fls = none) := by
  rw [respHeadDecodes_iff' ch h hl input]
  constructor
  · intro hn
    cases hs : parseStatusLine start with
    | none => exact Or.inl rfl
    | some sl =>
      cases hf : parseFieldsFold fls with
      | none => exact Or.inr rfl
      | some fs => exact absurd ⟨start, fls, ah, sl, fs, hh, hs, hf⟩ hn
  · rintro hn ⟨start', fls', ah', sl, fs, hh', hs, hf⟩
    rw [hh] at hh'
    cases hh'
    rcases hn with hn | hn
    · rw [hn] at hs; cases hs
    · rw [hn] at hf; cases hf

/-- No head is complete: nothing decodes. -/
theorem not_decodes_of_unfinished (ch : Choices) (h : StrictLines ch)
    (hl : ch.lenientStartLine = false) (input : Bytes)
    (hh : ∀ start fls ah, headOf ch false input ≠ .complete start fls ah) :
    ¬ ∃ sl fs ah, respHeadDecodes ch input sl fs ah := by
  rw [respHeadDecodes_iff' ch h hl input]
  rintro ⟨start, fls, ah, -, -, hc, -, -⟩
  exact hh start fls ah hc

/-- The spec's "the head is complete" is the scanner's. -/
theorem headCompleteResp_iff (ch : Choices) (h : StrictLines ch) (input : Bytes) :
    ClientAllowedUnder.headCompleteResp ch input ↔
      ∃ start fls ah, headOf ch false input = .complete start fls ah := by
  unfold ClientAllowedUnder.headCompleteResp
  constructor
  · rintro ⟨start, fls, rest, hs⟩
    exact ⟨start, fls, rest, (headOf_complete_iff ch h.lf false input start fls rest).mpr hs⟩
  · rintro ⟨start, fls, rest, hs⟩
    exact ⟨start, fls, rest, (headOf_complete_iff ch h.lf false input start fls rest).mp hs⟩

end ClientFacts

end Http1Spec.Ref
