import Http1Reference.Client
import Http1Reference.ClientOk5
import Http1Reference.Config

/-!
# Strict client choices, and one response head, one framing

`StrictClient` is the client's choices taken the strict way RFC 9112 2.2, 3, 5.2
and RFC 9110 8.6 allow, except that a user agent replaces obs-fold with SP, as
RFC 9112 5.2 requires. Under them `respHeadDecodes` is decided by `headOf`,
`parseStatusLine` and `parseFieldsFold` (`respHeadDecodes_iff`), and every
decoding of one response head frames the body the same way
(`respFraming_agree`).
-/

namespace Http1Spec.Ref


set_option autoImplicit false

/-- The choices of a strict client. -/
structure StrictClient (ch : Choices) : Prop extends StrictLines ch where
  lenient : ch.lenientStartLine = false
  fold : ch.obsFold = .replaceWithSP
  clte : ch.bothClTe = .reject
  repeated : ch.repeatedCl = .reject
  invalidTe : ch.invalidTeUntilClose = false
  noRequestLines : ch.emptyLinesBeforeRequest = 0

/-- The parts of the strict choices `ClientOk4.lean` uses. -/
theorem StrictClient.profile {ch : Choices} (h : StrictClient ch) : ClientFacts.Profile ch :=
  ⟨h.toStrictLines, h.lenient, h.fold, h.repeated, h.noRequestLines⟩

/-- The spec lets each obs-fold become any number of SP, so a response head can
decode in several ways. All of them have the status-line and the head end the
function finds, and the function's fields are one of them. -/
theorem respHeadDecodes_iff (ch : Choices) (h : StrictClient ch) (input : Bytes) :
    (∃ sl fs ah, respHeadDecodes ch input sl fs ah) ↔
      ∃ start fls ah sl fs, headOf ch false input = .complete start fls ah ∧
        parseStatusLine start = some sl ∧ parseFieldsFold fls = some fs := by
  exact ClientFacts.respHeadDecodes_iff' ch h.toStrictLines h.lenient input

theorem respHeadDecodes_of (ch : Choices) (h : StrictClient ch) (input start : Bytes)
    (fls : List Bytes) (ah : Bytes) (sl : StatusLine) (fs : List Field)
    (hh : headOf ch false input = .complete start fls ah) (hs : parseStatusLine start = some sl)
    (hf : parseFieldsFold fls = some fs) : respHeadDecodes ch input sl fs ah := by
  exact ClientFacts.respHeadDecodes_of' ch h.toStrictLines h.lenient input start fls ah sl fs hh hs hf

/-- Every way the head decodes frames the body the same way: the same error, or
the same kind up to the SP inside quoted coding parameters (the names of the
codings, their number, the length and whether the body is chunked agree). -/
theorem respFraming_agree (ch : Choices) (h : StrictClient ch) (method input : Bytes)
    (sl sl' : StatusLine) (fs fs' : List Field) (ah ah' : Bytes)
    (h1 : respHeadDecodes ch input sl fs ah) (h2 : respHeadDecodes ch input sl' fs' ah') :
    sl' = sl ∧ ah' = ah ∧
      (∀ e, framingF ch ⟨false, method, sl.code, fs⟩ = .error e ↔
        framingF ch ⟨false, method, sl.code, fs'⟩ = .error e) ∧
      (∀ k k', framingF ch ⟨false, method, sl.code, fs⟩ = .ok k →
        framingF ch ⟨false, method, sl.code, fs'⟩ = .ok k' →
        headOnly k' = headOnly k ∧ toClose k' = toClose k ∧
          (∀ n, k = .length n ↔ k' = .length n) ∧
          ((∃ o, k = .chunked o) ↔ ∃ o, k' = .chunked o) ∧
          (k = .tunnel ↔ k' = .tunnel) ∧ (k = .switched ↔ k' = .switched)) := by
  obtain ⟨e1, e2, start, fls, -, -, f1, f2⟩ :=
    ClientFacts.respHeadDecodes_same ch h.toStrictLines h.lenient input sl sl' fs fs' ah ah' h1 h2
  have ha := ClientFacts.recvFieldSection_agree ch h.toStrictLines fls fs fs' f1 f2
  exact ⟨e1, e2, ClientFacts.framingF_agree ch method sl.code ha⟩

/-- The strict choices of a client are strict. -/
theorem clientChoices_strict : StrictClient clientChoices :=
  { lf := rfl, cr := rfl, ws := rfl, nul := rfl, ctl := rfl, lenient := rfl, fold := rfl
    clte := rfl, repeated := rfl, invalidTe := rfl, noRequestLines := rfl }

end Http1Spec.Ref
