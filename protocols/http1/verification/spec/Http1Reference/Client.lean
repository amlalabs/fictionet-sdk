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
a peer can make it hold. It also gives up at once on an LF with no CR before
it, which no further octets make a head, and on a Content-Length over
`countLimit`, and on a chunked body whose content is over `countLimit` or whose
trailer section is over `cfg.limits.maxTrailer` or holds a line over
`cfg.limits.maxFieldLine` (`clientBodyLimits`).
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

/-- The largest length a client counts (RFC 9110 8.6: a recipient must not let a length
overflow). A response longer than this is given up on. -/
def countLimit : Nat := 2 ^ 64 - 1

/-- A client's limits on a response body. -/
def clientBodyLimits (cfg : DecoderConfig) : BodyLimits :=
  ⟨countLimit, cfg.limits.maxTrailer, cfg.limits.maxFieldLine⟩

/-- The body has a Content-Length the client cannot count. -/
def overCountB : BodyKind → Bool
  | .length n => decide (n > countLimit)
  | _ => false

/-- The report of a client that gives up on a response and closes (RFC 9112 9.5). -/
def gaveUp : Report := ⟨[.rejectedResponse none], some .close⟩

/-- The body of a response after its head event, by kind (RFC 9112 6.3). -/
def responseBody (cfg : DecoderConfig) (sl : StatusLine) (fs : List Field) (head : Event)
    (kind : BodyKind) (ah : Bytes) : Report :=
  let ch := cfg.choices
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
    match chunkedRun false (clientBodyLimits cfg) ah with
    | .done c ts rest =>
      ⟨head :: contentEvents c ++ [.endBody ts], some (afterMessage ch sl fs rest)⟩
    | .more c => ⟨head :: contentEvents c, none⟩
    | .broken c e =>
      -- RFC 9112 8: a malformed body; the response is incomplete
      if e = .badChunked then ⟨head :: contentEvents c ++ [.brokenBody .badChunked], some .close⟩
      -- RFC 9112 9.5: a body the client will not hold; give up, after its content so far
      else ⟨head :: contentEvents c, some .close⟩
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
        -- RFC 9110 8.6, RFC 9112 9.5: a length the client cannot count; give up
        if overCountB kind then gaveUp
        else responseBody cfg sl fs (.responseHead (deliverResponse sl fs kind) kind) kind ah
    | _, _ => ⟨[.rejectedResponse none], some .close⟩
  -- RFC 9112 2.2, 9.5: an LF with no CR before it; no further octets make this a head
  | .bareLF => gaveUp
  | _ =>
    -- RFC 9112 9.5: an unfinished head larger than the client holds; give up
    if p.length > cfg.limits.maxHeader then gaveUp
    else ⟨[], none⟩

/-- The report when the stream ends after `p` and `responseOpen` was still
waiting. A body that runs to the close is complete with it (RFC 9112 6.3 items
4 and 8); whether the close was clean is the connection's to say (`ConnEnd`),
and the report is the same either way: the events so far, and close. -/
def responseEnd (cfg : DecoderConfig) (method : Bytes) (p : Bytes) : Report :=
  ⟨(responseOpen cfg method p).events, some .close⟩

end Http1Spec.Ref
