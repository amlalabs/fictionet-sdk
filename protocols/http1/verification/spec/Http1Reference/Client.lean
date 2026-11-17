import Http1Reference.Server
import Http1Reference.StatusLine

/-!
# The reference client decoder: one response (RFC 9112 4-9; RFC 9110 15)

`responseOpen cfg method p` is the report on the octets `p`, read from the first
octet of the response to a request with this method, with the connection still
open. `responseEnd` is the report when the stream then ends.

A user agent replaces each obs-fold with one SP (RFC 9112 5.2). While the head
is unfinished it waits, up to `cfg.limits.maxHeader` octets of head (start-line
included); past that it gives up and closes (RFC 9112 9.5), which bounds what
a peer can make it hold. Open item: the trailer section of a chunked response
has no such bound yet (see the lane notes).
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-- The response head as delivered (`DeliversResponse` in the spec; the simplest
delivery it allows): the fields as received, none trimmed, none merged. -/
def deliverResponse (sl : StatusLine) (fs : List Field) (kind : BodyKind) : Response :=
  ⟨sl.version, sl.code, sl.reason, fs, [], respCodingsOf kind, []⟩

/-- An HTTP/1.0 response with Transfer-Encoding has faulty framing: the
connection is closed after it (RFC 9112 6.1). -/
def faultyFramingB (sl : StatusLine) (fs : List Field) : Bool :=
  sl.version == http10 && decide (countOf fs (str "Transfer-Encoding") > 0)

/-- What follows a response that ended with `rest` after it (RFC 9112 9.3):
the next response when the connection persists, else the client closes. -/
def afterMessage (ch : Choices) (sl : StatusLine) (fs : List Field) (rest : Bytes) : After :=
  if faultyFramingB sl fs then .close
  else if persistsB ch sl.version fs then .next rest
  else .close

/-- The body of a response after its head event, by kind (RFC 9112 6.3). -/
def responseBody (ch : Choices) (sl : StatusLine) (fs : List Field) (head : Event)
    (kind : BodyKind) (ah : Bytes) : Report :=
  match kind with
  | .none => ⟨[head], some (afterMessage ch sl fs ah)⟩
  | .tunnel => ⟨[head], some (if faultyFramingB sl fs then .close else .tunnel ah)⟩
  | .switched => ⟨[head], some (if faultyFramingB sl fs then .close else .switched ah)⟩
  | .length n =>
    if n == 0 then ⟨[head], some (afterMessage ch sl fs ah)⟩
    else if n ≤ ah.length then
      ⟨[head, .content (ah.take n), .endBody []], some (afterMessage ch sl fs (ah.drop n))⟩
    else ⟨head :: contentEvents ah, none⟩
  | .chunked _ =>
    match chunkedRun none ah with
    | .done c ts rest =>
      ⟨head :: contentEvents c ++ [.endBody ts], some (afterMessage ch sl fs rest)⟩
    | .more c => ⟨head :: contentEvents c, none⟩
    | .broken c _ => ⟨head :: contentEvents c ++ [.brokenBody .badChunked], some .close⟩
  | .untilClose _ | .untilCloseOpaque => ⟨head :: contentEvents ah, none⟩

/-- The report on `p`, read from the first octet of a response, connection open. -/
def responseOpen (cfg : DecoderConfig) (method : Bytes) (p : Bytes) : Report :=
  let ch := cfg.choices
  match headOf ch false p with
  | .complete start fls ah =>
    match parseStatusLine start, parseFieldsFold fls with
    | some sl, some fs =>
      match framingF ch ⟨false, method, sl.code, fs⟩ with
      | .error e => ⟨[.rejectedResponse (some e)], some .close⟩
      | .ok kind =>
        responseBody ch sl fs (.responseHead (deliverResponse sl fs kind) kind) kind ah
    | _, _ => ⟨[.rejectedResponse none], some .close⟩
  | _ =>
    -- RFC 9112 9.5: an unfinished head larger than the client holds; give up
    if p.length > cfg.limits.maxHeader then ⟨[.rejectedResponse none], some .close⟩
    else ⟨[], none⟩

/-- The report when the stream ends after `p` and `responseOpen` was still
waiting. A body that runs to the close is complete with it (RFC 9112 6.3 items
4 and 8); whether the close was clean is the connection's to say (`ConnEnd`),
and the report is the same either way: the events so far, and close. -/
def responseEnd (cfg : DecoderConfig) (method : Bytes) (p : Bytes) : Report :=
  ⟨(responseOpen cfg method p).events, some .close⟩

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
