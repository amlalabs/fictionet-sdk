import Http1Reference.Client

/-!
# The client decoder's reports are the ones the spec allows

The statements the decoder fields of `CodecObligations` rest on, for the verdict
functions of `Client.lean`.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-! ## The reports are the ones the spec allows -/

/-- The profile of choices of the strict client (decision 4 of the plan). -/
structure StrictClient (ch : Choices) : Prop extends StrictLines ch where
  lenient : ch.lenientStartLine = false
  fold : ch.obsFold = .replaceWithSP
  clte : ch.bothClTe = .reject
  repeated : ch.repeatedCl = .reject
  invalidTe : ch.invalidTeUntilClose = false
  noRequestLines : ch.emptyLinesBeforeRequest = 0

/-- The spec lets each obs-fold become any number of SP, so a response head can
decode in several ways. All of them have the status-line and the head end the
function finds, and the function's fields are one of them. -/
theorem respHeadDecodes_iff (ch : Choices) (h : StrictClient ch) (input : Bytes) :
    (∃ sl fs ah, respHeadDecodes ch input sl fs ah) ↔
      ∃ start fls ah sl fs, headOf ch false input = .complete start fls ah ∧
        parseStatusLine start = some sl ∧ parseFieldsFold fls = some fs := by
  sorry

theorem respHeadDecodes_of (ch : Choices) (h : StrictClient ch) (input start : Bytes)
    (fls : List Bytes) (ah : Bytes) (sl : StatusLine) (fs : List Field)
    (hh : headOf ch false input = .complete start fls ah) (hs : parseStatusLine start = some sl)
    (hf : parseFieldsFold fls = some fs) : respHeadDecodes ch input sl fs ah := by
  sorry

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
  sorry

/-- Each report is right. One that waits: for its octets, while the connection is
open. One that ends the response: for its octets, however the stream then ends.
One that stops and closes: for the octets read when it stopped (`seen`),
however the stream then ends; and it is the report on those octets. -/
theorem responseOpen_ok (cfg : DecoderConfig) (h : StrictClient cfg.choices) (method : Bytes)
    (requestFields : List Field) (p : Bytes) :
    match (responseOpen cfg method p).stop with
    | none => ResponseReportOk cfg method requestFields p .open (responseOpen cfg method p)
    | some .close => ∃ seen, seen <+: p ∧ responseOpen cfg method seen = responseOpen cfg method p ∧
        ∀ conn, ResponseReportOk cfg method requestFields seen conn (responseOpen cfg method p)
    | some _ => ∀ conn, ResponseReportOk cfg method requestFields p conn
        (responseOpen cfg method p) := by
  sorry

/-- The report at the end of the stream is right. -/
theorem responseEnd_ok (cfg : DecoderConfig) (h : StrictClient cfg.choices) (method : Bytes)
    (requestFields : List Field) (p : Bytes) (conn : ConnEnd) (hc : conn ≠ .open)
    (hw : (responseOpen cfg method p).stop = none) :
    ResponseReportOk cfg method requestFields p conn (responseEnd cfg method p) := by
  sorry

/-- A response that ended stays the same response when more octets follow: they
are what comes after it. -/
theorem responseOpen_stop_append (cfg : DecoderConfig) (method : Bytes) (p more : Bytes)
    (a : After) (h : (responseOpen cfg method p).stop = some a) (ha : a ≠ .close) :
    responseOpen cfg method (p ++ more) =
      ⟨(responseOpen cfg method p).events, some (afterAppend more a)⟩ := by
  sorry

/-- Reading more octets of an unfinished response only adds events; content may
be cut differently. -/
theorem responseOpen_grows (cfg : DecoderConfig) (method : Bytes) (p more : Bytes)
    (h : (responseOpen cfg method p).stop = none) :
    EventsGrow (responseOpen cfg method p).events (responseOpen cfg method (p ++ more)).events := by
  sorry

end Http1Spec.Ref
