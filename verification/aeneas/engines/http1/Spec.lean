import FictionetEngines

namespace HttpSpec

/-- RFC 9112 sections 2 through 7. Octet syntax belongs to the parser;
these are the semantic messages allowed after its syntax checks. -/
inductive Method where
  | head | connect | other
  deriving DecidableEq

inductive Kind where
  | request
  | response (method : Method) (status : Nat)
  deriving DecidableEq

structure Headers where
  kind : Kind
  length : Option Nat := none
  transfer : Bool := false
  chunked : Bool := false
  supported : Bool := true
  hosts : Nat := 0
  http10 : Bool := false
  deriving DecidableEq

inductive Framing where
  | empty | fixed (length : Nat) | chunked | close
  deriving DecidableEq

/-- Strict framing policy permitted by RFC 9112 section 6.1: the presence
of both framing fields rejects the message, before considering bodylessness.
Sections 6.3 and 7.1 determine the remaining body boundaries. -/
def framing (h : Headers) : Option Framing :=
  if h.transfer && (h.length.isSome || h.http10) then none
  else match h.kind with
    | .request =>
      if !h.http10 && h.hosts != 1 then none
      else if h.transfer then
        if h.chunked && h.supported then some .chunked else none
      else some (h.length.elim .empty .fixed)
    | .response method status =>
      if status < 200 || status = 204 || status = 304 || method = .head ||
          (method = .connect && 200 ≤ status && status < 300) then some .empty
      else if h.transfer then some (if h.chunked then .chunked else .close)
      else some (h.length.elim .close .fixed)

inductive State where
  | startLine
  | fields (head : Headers)
  | fixedBody (remaining : Nat)
  | chunkSize
  | chunkData (remaining : Nat)
  | chunkCR
  | chunkLF
  | trailers
  | closeBody
  | messageDone
  | tunnel
  | closed
  | failed
  deriving DecidableEq

inductive Message where
  | requestLine (http10 : Bool)
  | statusLine (method : Method) (status : Nat) (http10 : Bool)
  | host
  | contentLength (value : Nat)
  | transferEncoding (chunked supported : Bool)
  | field
  | headEnd
  | body (count : Nat)
  | chunk (size : Nat)
  | cr
  | lf
  | trailer
  | trailersEnd
  | endMessage
  | connectAccepted
  | tunnelBytes
  | eof
  | invalid
  deriving DecidableEq

def bodyState : Framing → State
  | .empty => .fixedBody 0
  | .fixed n => .fixedBody n
  | .chunked => .chunkSize
  | .close => .closeBody

/-- Semantic transitions from RFC 9112 sections 2, 5, 6, 7, 8 and 9,
and the CONNECT handoff from RFC 9110 section 9.3.6. CR and LF are separate
states because transport segmentation is allowed between any two octets. -/
inductive Allows : State → Message → State → Prop where
  | request (v) : Allows .startLine (.requestLine v) (.fields {kind := .request, http10 := v})
  | response (m s v) (valid : 100 ≤ s ∧ s ≤ 599) :
      Allows .startLine (.statusLine m s v) (.fields {kind := .response m s, http10 := v})
  | host (h) : Allows (.fields h) .host (.fields {h with hosts := h.hosts + 1})
  | length (h n) (agree : h.length = none ∨ h.length = some n) :
      Allows (.fields h) (.contentLength n) (.fields {h with length := some n})
  | transfer (h c s) (first : h.transfer = false) :
      Allows (.fields h) (.transferEncoding c s)
        (.fields {h with transfer := true, chunked := c, supported := s})
  | field (h) : Allows (.fields h) .field (.fields h)
  | head (h f) (valid : framing h = some f) : Allows (.fields h) .headEnd (bodyState f)
  | fixed (n k) (positive : 0 < k) (fits : k ≤ n) :
      Allows (.fixedBody n) (.body k) (.fixedBody (n - k))
  | fixedEnd : Allows (.fixedBody 0) .endMessage .messageDone
  | size (n) (positive : 0 < n) : Allows .chunkSize (.chunk n) (.chunkData n)
  | lastChunk : Allows .chunkSize (.chunk 0) .trailers
  | chunkBody (n k) (positive : 0 < k) (fits : k ≤ n) :
      Allows (.chunkData n) (.body k) (if k = n then .chunkCR else .chunkData (n - k))
  | cr : Allows .chunkCR .cr .chunkLF
  | lf : Allows .chunkLF .lf .chunkSize
  | trailer : Allows .trailers .trailer .trailers
  | trailersEnd : Allows .trailers .trailersEnd .messageDone
  | closeBody (n) (positive : 0 < n) : Allows .closeBody (.body n) .closeBody
  | closeEnd : Allows .closeBody .eof .messageDone
  | idleEnd : Allows .startLine .eof .closed
  | doneEnd : Allows .messageDone .eof .closed
  | connect : Allows .messageDone .connectAccepted .tunnel
  | tunnel : Allows .tunnel .tunnelBytes .tunnel
  | tunnelEnd : Allows .tunnel .eof .closed
  | invalid (s) : Allows s .invalid .failed

/-- Connection-level states abstract away the parser's body counters. -/
inductive Phase where
  | head | body | done | tunnel | closed
  deriving DecidableEq

inductive Signal where
  | head | endMessage | connect | close
  deriving DecidableEq

inductive ConnectionAllows : Phase → Signal → Phase → Prop where
  | head : ConnectionAllows .head .head .body
  | endMessage : ConnectionAllows .body .endMessage .done
  | connect : ConnectionAllows .done .connect .tunnel
  | close (p) : ConnectionAllows p .close .closed

/-- RFC 9112 section 9.2: informational responses do not release the
outstanding request. The engine serializes exchanges rather than pipelining. -/
inductive Exchange where
  | idle | pending (method : Method) | tunnel | closed
  deriving DecidableEq

inductive ExchangeAllows : Exchange → Kind → Exchange → Prop where
  | request (m) : ExchangeAllows .idle .request (.pending m)
  | informational (m s) (range : 100 ≤ s ∧ s < 200) (upgrade : s ≠ 101) :
      ExchangeAllows (.pending m) (.response m s) (.pending m)
  | final (m s) (range : 200 ≤ s ∧ s ≤ 599)
      (ordinary : m ≠ .connect ∨ 300 ≤ s) :
      ExchangeAllows (.pending m) (.response m s) .idle
  | connect (s) (success : 200 ≤ s ∧ s < 300) :
      ExchangeAllows (.pending .connect) (.response .connect s) .tunnel

end HttpSpec
