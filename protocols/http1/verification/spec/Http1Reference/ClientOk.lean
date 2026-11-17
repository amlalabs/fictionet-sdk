import Http1Reference.Client
import Http1Reference.ClientOk5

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

/-- The parts of the profile the report proofs use (`ClientOk4.lean`). -/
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

/-- Each report is right, in the form `ReadTo` asks for. One that waits: for its
octets, while the connection is open. One that ends the response: for its
octets, however the stream then ends. A report that
stops and closes is right for its octets however the stream then ends; or, when
the client gave up on an unfinished head, for the octets before the last one
read, with the connection open. -/
theorem responseOpen_ok_readTo (cfg : DecoderConfig) (h : StrictClient cfg.choices)
    (method : Bytes) (requestFields : List Field) (p : Bytes) :
    match (responseOpen cfg method p).stop with
    | none => ResponseReportOk cfg method requestFields p .open (responseOpen cfg method p)
    | some .close =>
      (∀ conn, ResponseReportOk cfg method requestFields p conn (responseOpen cfg method p)) ∨
      (∃ seen more, more ≠ [] ∧ p = seen ++ more ∧
        ResponseReportOk cfg method requestFields seen .open (responseOpen cfg method p))
    | some _ => ∀ conn, ResponseReportOk cfg method requestFields p conn
        (responseOpen cfg method p) :=
  ClientFacts.responseOpen_ok_readTo cfg h.profile method requestFields p

/-- The report at the end of the stream is right. -/
theorem responseEnd_ok (cfg : DecoderConfig) (h : StrictClient cfg.choices) (method : Bytes)
    (requestFields : List Field) (p : Bytes) (conn : ConnEnd) (hc : conn ≠ .open)
    (hw : (responseOpen cfg method p).stop = none) :
    ResponseReportOk cfg method requestFields p conn (responseEnd cfg method p) := by
  exact ClientFacts.responseEnd_ok' cfg h.profile method requestFields p conn hc hw

/-- A response that ended stays the same response when more octets follow: they
are what comes after it. -/
theorem responseOpen_stop_append (cfg : DecoderConfig) (method : Bytes) (p more : Bytes)
    (a : After) (h : (responseOpen cfg method p).stop = some a) (ha : a ≠ .close) :
    responseOpen cfg method (p ++ more) =
      ⟨(responseOpen cfg method p).events, some (afterAppend more a)⟩ := by
  exact ClientFacts.responseOpen_stop_append' cfg method p more a h ha

/-- Reading more octets of an unfinished response only adds events; content may
be cut differently. -/
theorem responseOpen_grows (cfg : DecoderConfig) (method : Bytes) (p more : Bytes)
    (h : (responseOpen cfg method p).stop = none) :
    EventsGrow (responseOpen cfg method p).events (responseOpen cfg method (p ++ more)).events := by
  exact ClientFacts.responseOpen_grows' cfg method p more h

end Http1Spec.Ref
