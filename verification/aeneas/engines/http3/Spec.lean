import Std

/- RFC 9114 and RFC 9204, server with no pushes and zero dynamic capacity.
   Events are at decoded frame and instruction boundaries. QUIC supplies
   ordered bytes and unique stream identities; codec wire correctness is a
   separate obligation. This specification does not import the Rust translation.
   RFC requirements govern acceptance even where the implementation differs. -/
namespace Http3Spec

noncomputable section
attribute [local instance] Classical.propDecidable

/- RFC 9114 section 7.1; RFC 9204 section 4.1. -/
abbrev Bytes := List UInt8

/- RFC 9114 section 4.2: names and values are octets, not Unicode strings. -/
def ascii (s : String) : Bytes := s.toUTF8.toList

/- RFC 9114 sections 6.1 and 7.1: QUIC variable integers have 62 bits. -/
def VarInt (n : Nat) : Prop := n < 2 ^ 62

/- RFC 9114 section 6.1: client bidirectional stream identities. -/
def RequestId (id : Nat) : Prop := VarInt id ∧ id % 4 = 0

/- RFC 9114 section 8.1; RFC 9204 section 6. -/
inductive Error where
  | noError | generalProtocol | internal | streamCreation | closedCriticalStream
  | frameUnexpected | frameError | excessiveLoad | idError | settingsError
  | missingSettings | requestRejected | requestCancelled | requestIncomplete
  | messageError | connectError | qpackDecompression | qpackEncoder | qpackDecoder
  | versionFallback | unknown (code : Nat)
  deriving DecidableEq, Repr

/- RFC 9114 sections 8 and 8.1: unknown peer errors have no extra meaning;
   the stream is still closed or reset independently of its reason code. -/
def peerError : Error → Error
  | .unknown _ => .noError
  | e => e

/- RFC 9114 sections 4.1, 4.1.1: receive state names match the engine.
   Response framing uses the same phases independently. -/
inductive State where
  | headers | body | trailers | finished | resetting
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.1 and 9: unknown frames do not affect message order. -/
inductive Message where
  | headers | data | extension | finish | reset
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.1, 4.1.1, 7.1: invalid frame order is a connection
   error; a missing initial field section at FIN is an incomplete request. -/
def transition : State → Message → Except Error State
  | _, .reset => .ok .resetting
  | .headers, .headers => .ok .body
  | .body, .headers => .ok .trailers
  | .body, .data => .ok .body
  | .body, .finish | .trailers, .finish => .ok .finished
  | .headers, .extension => .ok .headers
  | .body, .extension => .ok .body
  | .trailers, .extension => .ok .trailers
  | _, .finish => .error .requestIncomplete
  | _, _ => .error .frameUnexpected

/- RFC 9114 section 4.2. -/
structure Field where
  name : Bytes
  value : Bytes
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.2.2 and 10.5.1: decompressed size includes overhead. -/
def fieldSize (fs : List Field) : Nat :=
  (fs.map fun f => f.name.length + f.value.length + 32).sum

/- RFC 9114 section 4.1.2, referencing HTTP token syntax. -/
def TokenChar (b : UInt8) (lowercase : Bool) : Prop :=
  (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨
  (lowercase = false ∧ 65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨
  (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ b ∈ ascii "!#$%&'*+-.^_`|~"

/- RFC 9114 sections 4.1.2 and 4.2: nonempty field-name token. -/
def Token (bs : Bytes) (lowercase : Bool) : Prop :=
  bs ≠ [] ∧ ∀ b ∈ bs, TokenChar b lowercase

/- RFC 9114 section 4.1.2, referencing HTTP field-value syntax. -/
def Value (bs : Bytes) : Prop :=
  (∀ b ∈ bs, b.toNat = 9 ∨ (32 ≤ b.toNat ∧ b.toNat ≠ 127)) ∧
  (∀ b, bs.head? = some b → b.toNat ≠ 32 ∧ b.toNat ≠ 9) ∧
  (∀ b, bs.getLast? = some b → b.toNat ≠ 32 ∧ b.toNat ≠ 9)

/- RFC 9114 section 4.1.2: Content-Length is a nonnegative decimal number. -/
def decimal (bs : Bytes) : Option Nat :=
  if bs.isEmpty then none else
    bs.foldlM (fun n b =>
      if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (10 * n + (b.toNat - 48))
      else none) 0

/- RFC 9114 section 4.3: pseudo-headers are distinguished by a leading colon. -/
def pseudo (f : Field) : Bool := f.name.head? == some 58

/- RFC 9114 sections 4.3.1, 4.3.2: at most one value for each pseudo-header. -/
def values (fs : List Field) (name : String) : List Bytes :=
  (fs.filter fun f => f.name == ascii name).map Field.value

/- RFC 9114 sections 4.2 and 4.3: field syntax, forbidden connection fields,
   pseudo-header ordering and uniqueness; TE is request-only. -/
def Fields (fs : List Field) (response trailers : Bool) : Prop :=
  (∀ f ∈ fs, Value f.value ∧
    (if pseudo f then
      trailers = false ∧ Token (f.name.drop 1) true ∧
      f.name ∈ (if response then [ascii ":status"] else
        [ascii ":method", ascii ":scheme", ascii ":path", ascii ":authority"]) ∧
      f.value ≠ [] ∧ (fs.filter fun g => g.name == f.name).length = 1
    else Token f.name true ∧
      f.name ∉ [ascii "connection", ascii "proxy-connection", ascii "keep-alive",
        ascii "transfer-encoding", ascii "upgrade"] ∧
      (f.name = ascii "te" → response = false ∧
        (f.value.map UInt8.toNat).map (fun n => if 65 ≤ n ∧ n ≤ 90 then n + 32 else n)
          = (ascii "trailers").map UInt8.toNat))) ∧
  (∀ pre f post, fs = pre ++ f :: post → pseudo f = true →
    ∀ earlier ∈ pre, pseudo earlier = true) ∧
  (∀ f ∈ fs, f.name = ascii "content-length" →
    trailers = false ∧ ∃ n, decimal f.value = some n) ∧
  (values fs "content-length").length ≤ 1

/- RFC 9114 sections 4.3.1 and 4.4: ordinary and CONNECT request control
   data. Other schemes' authority requirements are supplied by URI semantics. -/
def RequestFields (fs : List Field) (requiresAuthority : Bytes → Prop) : Prop :=
  Fields fs false false ∧
  (∃ method, values fs ":method" = [method] ∧ Token method false ∧
    if method = ascii "CONNECT" then
      values fs ":scheme" = [] ∧ values fs ":path" = [] ∧
      ∃ authority, values fs ":authority" = [authority] ∧ authority ≠ []
    else ∃ scheme path, values fs ":scheme" = [scheme] ∧
      values fs ":path" = [path] ∧ scheme ≠ [] ∧ path ≠ [] ∧
      (requiresAuthority scheme →
        (values fs ":authority" ≠ [] ∨ values fs "host" ≠ [])) ∧
      (∀ authority ∈ values fs ":authority", authority ≠ [] ∧
        ((scheme = ascii "http" ∨ scheme = ascii "https") → 64 ∉ authority)) ∧
      (∀ host ∈ values fs "host", host ≠ []) ∧
      (∀ authority ∈ values fs ":authority", ∀ host ∈ values fs "host", authority = host))

/- RFC 9114 section 4.3.2: this engine sends final responses only. -/
def ResponseFields (fs : List Field) (status : Nat) : Prop :=
  Fields fs true false ∧ 200 ≤ status ∧ status ≤ 599 ∧
  ∃ value, values fs ":status" = [value] ∧ value.length = 3 ∧
    decimal value = some status ∧
    (status = 204 → values fs "content-length" = [])

/- RFC 9114 section 4.1.2: absent length permits streaming content. -/
def contentLength (fs : List Field) : Option Nat :=
  (values fs "content-length").head?.bind decimal

/- RFC 9204 section 3.1 and Appendix A: the static dictionary is fixed. -/
def staticTable : List (String × String) :=
  [(":authority", ""), (":path", "/"), ("age", "0"), ("content-disposition", ""),
   ("content-length", "0"), ("cookie", ""), ("date", ""), ("etag", ""),
   ("if-modified-since", ""), ("if-none-match", ""), ("last-modified", ""),
   ("link", ""), ("location", ""), ("referer", ""), ("set-cookie", ""),
   (":method", "CONNECT"), (":method", "DELETE"), (":method", "GET"),
   (":method", "HEAD"), (":method", "OPTIONS"), (":method", "POST"), (":method", "PUT"),
   (":scheme", "http"), (":scheme", "https"), (":status", "103"), (":status", "200"),
   (":status", "304"), (":status", "404"), (":status", "503"), ("accept", "*/*"),
   ("accept", "application/dns-message"), ("accept-encoding", "gzip, deflate, br"),
   ("accept-ranges", "bytes"), ("access-control-allow-headers", "cache-control"),
   ("access-control-allow-headers", "content-type"), ("access-control-allow-origin", "*"),
   ("cache-control", "max-age=0"), ("cache-control", "max-age=2592000"),
   ("cache-control", "max-age=604800"), ("cache-control", "no-cache"),
   ("cache-control", "no-store"), ("cache-control", "public, max-age=31536000"),
   ("content-encoding", "br"), ("content-encoding", "gzip"),
   ("content-type", "application/dns-message"), ("content-type", "application/javascript"),
   ("content-type", "application/json"), ("content-type", "application/x-www-form-urlencoded"),
   ("content-type", "image/gif"), ("content-type", "image/jpeg"), ("content-type", "image/png"),
   ("content-type", "text/css"), ("content-type", "text/html; charset=utf-8"),
   ("content-type", "text/plain"), ("content-type", "text/plain;charset=utf-8"),
   ("range", "bytes=0-"), ("strict-transport-security", "max-age=31536000"),
   ("strict-transport-security", "max-age=31536000; includesubdomains"),
   ("strict-transport-security", "max-age=31536000; includesubdomains; preload"),
   ("vary", "accept-encoding"), ("vary", "origin"), ("x-content-type-options", "nosniff"),
   ("x-xss-protection", "1; mode=block"), (":status", "100"), (":status", "204"),
   (":status", "206"), (":status", "302"), (":status", "400"), (":status", "403"),
   (":status", "421"), (":status", "425"), (":status", "500"), ("accept-language", ""),
   ("access-control-allow-credentials", "FALSE"), ("access-control-allow-credentials", "TRUE"),
   ("access-control-allow-headers", "*"), ("access-control-allow-methods", "get"),
   ("access-control-allow-methods", "get, post, options"),
   ("access-control-allow-methods", "options"), ("access-control-expose-headers", "content-length"),
   ("access-control-request-headers", "content-type"), ("access-control-request-method", "get"),
   ("access-control-request-method", "post"), ("alt-svc", "clear"), ("authorization", ""),
   ("content-security-policy", "script-src 'none'; object-src 'none'; base-uri 'none'"),
   ("early-data", "1"), ("expect-ct", ""), ("forwarded", ""), ("if-range", ""),
   ("origin", ""), ("purpose", "prefetch"), ("server", ""),
   ("timing-allow-origin", "*"), ("upgrade-insecure-requests", "1"), ("user-agent", ""),
   ("x-forwarded-for", ""), ("x-frame-options", "deny"), ("x-frame-options", "sameorigin")]

/- RFC 9204 sections 4.5.2 through 4.5.6: literals have already been
   decoded by the string/Huffman codec. Dynamic representations remain explicit. -/
inductive FieldLine where
  | indexed (isStatic : Bool) (index : Nat)
  | nameRef (isStatic : Bool) (index : Nat) (value : Bytes) (neverIndexed : Bool)
  | literal (name value : Bytes) (neverIndexed : Bool)
  | postBase (index : Nat)
  | postBaseName (index : Nat) (value : Bytes) (neverIndexed : Bool)
  deriving DecidableEq, Repr

/- RFC 9204 sections 2.2.3, 3.1 and 4.5: zero capacity leaves only static
   references and literal names; an invalid reference is a connection error. -/
def decodeLine : FieldLine → Except Error Field
  | .indexed true i => match staticTable[i]? with
    | some (name, value) => .ok ⟨ascii name, ascii value⟩
    | none => .error .qpackDecompression
  | .nameRef true i value _ => match staticTable[i]? with
    | some (name, _) => .ok ⟨ascii name, value⟩
    | none => .error .qpackDecompression
  | .literal name value _ => .ok ⟨name, value⟩
  | _ => .error .qpackDecompression

/- RFC 9204 section 4.5.1: wire Required Insert Count, sign and Delta Base. -/
structure Section where
  insertCount : Nat
  sign : Bool
  deltaBase : Nat
  lines : List FieldLine
  deriving DecidableEq, Repr

/- RFC 9204 sections 3.2.3 and 4.5.1: a zero Required Insert Count with
   negative Base is invalid; unused nonnegative Base need not be zero. -/
def decode (s : Section) : Except Error (List Field) :=
  if s.insertCount = 0 ∧ s.sign = false ∧ VarInt s.deltaBase then
    s.lines.mapM decodeLine
  else .error .qpackDecompression

/- RFC 9204 sections 4.5.1 and 4.5.6: the engine emits literal field lines. -/
def encode (fs : List Field) : Section :=
  ⟨0, false, 0, fs.map fun f => .literal f.name f.value true⟩

/- RFC 9204 sections 4.3 and 4.4: every instruction form is represented. -/
inductive Instruction where
  | setCapacity (capacity : Nat)
  | insertNameRef (isStatic : Bool) (index : Nat) (value : Bytes)
  | insertLiteral (name value : Bytes)
  | duplicate (index : Nat)
  | sectionAck (stream : Nat)
  | streamCancel (stream : Nat)
  | insertCountIncrement (amount : Nat)
  deriving DecidableEq, Repr

/- RFC 9204 sections 3.2.3 and 4.3.1: at maximum capacity zero the peer
   MUST send no encoder instructions, including Set Capacity zero. -/
def encoderInstruction (_ : Instruction) : Except Error Unit := .error .qpackEncoder

/- RFC 9204 sections 4.4.1 through 4.4.3: no dynamic references or inserts
   were sent, so only cancellation can be accepted. -/
def decoderInstruction : Instruction → Except Error Unit
  | .streamCancel id => if VarInt id then .ok () else .error .qpackDecoder
  | _ => .error .qpackDecoder

/- RFC 9114 section 7.2.4: settings are unique identifier/value pairs. -/
structure Setting where
  id : Nat
  value : Nat
  deriving DecidableEq, Repr

/- RFC 9114 section 7.2.4.1; RFC 9204 section 5: unspecified settings are
   ignored, prohibited HTTP/2 settings are errors, QPACK defaults are zero. -/
def SettingsValid (ss : List Setting) : Prop :=
  (ss.map Setting.id).Nodup ∧
  ∀ s ∈ ss, VarInt s.id ∧ VarInt s.value ∧ s.id ∉ [2, 3, 4, 5]

/- RFC 9114 section 7.2.4.1: absent field-size limit means unbounded. -/
def fieldLimit (ss : List Setting) : Option Nat :=
  (ss.find? fun s => s.id == 6).map Setting.value

/- RFC 9114 sections 7.2.8 and 9: reserved HTTP/2 frame types are errors,
   while unknown and grease frame types must be ignored. -/
def Extension (kind : Nat) : Prop :=
  VarInt kind ∧ kind ∉ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13]

/- RFC 9114 section 7.2: decoded frame forms; malformed wire is a separate
   input, including truncation and inconsistent payload lengths. -/
inductive Frame where
  | data (bytes : Bytes)
  | headers (block : Section)
  | settings (entries : List Setting)
  | goaway (id : Nat)
  | maxPushId (id : Nat)
  | cancelPush (id : Nat)
  | pushPromise (id : Nat) (block : Section)
  | extension (kind : Nat) (bytes : Bytes)
  deriving DecidableEq, Repr

/- RFC 9114 sections 6.1, 6.2 and 6.2.1; RFC 9204 section 4.2. -/
inductive StreamKind where
  | prefix | request | control | encoder | decoder | ignore | localControl
  deriving DecidableEq, Repr

/- RFC 9114 sections 6.2.1 and 8; RFC 9204 section 4.2. -/
def Critical (k : StreamKind) : Prop :=
  k ∈ [.control, .encoder, .decoder, .localControl]

/- RFC 9114 sections 4.1 and 4.1.1: input and output halves are independent.
   Pending/deadline and credits are local policy, not HTTP/3 wire settings.
   Sent/acknowledged are transport observations, not HTTP acknowledgments. -/
structure Request where
  state : State := .headers
  response : State := .headers
  pending : Bool := true
  delivered : Bool := false
  answered : Bool := false
  deadline : Nat := 0
  contentLength : Option Nat := none
  received : Nat := 0
  responseLength : Option Nat := none
  written : Nat := 0
  headRequest : Bool := false
  connectRequest : Bool := false
  tunnel : Bool := false
  bodyAllowed : Bool := true
  readCredit : Nat := 0
  writeCredit : Nat := 0
  sent : Nat := 0
  acknowledged : Nat := 0
  error : Option Error := none

/- RFC 9114 section 4.1.2: a body-bearing message ends at its declared size. -/
def BodyComplete (length : Option Nat) (bytes : Nat) : Prop :=
  length = none ∨ length = some bytes

/- RFC 9114 sections 4.1.1 and 5.2: rejected requests must be unprocessed. -/
def Cancellation (r : Request) : Error :=
  if r.delivered then .requestCancelled else .requestRejected

/- RFC 9114 sections 6 and 8: wire commands and application deliveries. -/
inductive Output where
  | openControl
  | streamType (stream kind : Nat)
  | send (stream : Nat) (frame : Frame)
  | finish (stream : Nat)
  | reset (stream : Nat) (error : Error)
  | stop (stream : Nat) (error : Error)
  | resetEvent (stream : Nat) (error : Error)
  | request (stream : Nat) (fields : List Field)
  | trailers (stream : Nat) (fields : List Field)
  | data (stream : Nat) (bytes : Bytes)
  | «end» (stream : Nat)
  | writable (stream amount : Nat)
  | closed (stream : Nat)
  | error (error : Error)
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.1.1 and 8: reset stops both halves, clears permission
   to send, and retains the row until QUIC confirms transport closure. -/
def resetRequest (r : Request) (e : Error) : Request :=
  { r with
    state := .resetting
    response := .resetting
    pending := false
    writeCredit := 0
    error := some e }

/- RFC 9114 sections 4.1.1 and 8: request stream cancellation effects. -/
def resetOutputs (id : Nat) (e : Error) : List Output :=
  [.reset id e, .stop id e, .resetEvent id e]

/- RFC 9114 sections 6.2 and 7.2.4: each critical stream remembers SETTINGS. -/
structure Stream where
  kind : StreamKind
  request : Request := {}
  settings : Bool := false

/- RFC 9114 sections 5.3 and 5.4. -/
inductive ConnectionState where
  | open | closed
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.2.2, 6.1 and 10.5: bounded local admission policy. -/
structure Limits where
  requests : Nat
  pending : Nat
  fields : Nat
  buffer : Nat
  timeout : Nat

/- RFC 9114 sections 5, 6 and 7.2.4: flags persist after stream closure to
   prohibit replacement critical streams. Transport identities are never reused. -/
structure Connection where
  state : ConnectionState := .open
  streams : Nat → Option Stream := fun _ => none
  used : Nat → Bool := fun _ => false
  active : Nat := 0
  pending : Nat := 0
  control : Bool := false
  encoder : Bool := false
  decoder : Bool := false
  localControl : Bool := false
  openControl : Bool := true
  openingControl : Bool := false
  goaway : Option Nat := none
  maxPush : Option Nat := none
  peerFields : Option Nat := none
  now : Nat := 0

/- RFC 9114 sections 6.1 and 10.5: exhausting local admission permits refusal. -/
def Admission (c : Connection) (limits : Limits) : Prop :=
  c.active < limits.requests ∧ c.pending < limits.pending

/- RFC 9114 section 6: replacing one row preserves every other stream. -/
def put (c : Connection) (id : Nat) (slot : Option Stream) : Connection :=
  { c with streams := fun other => if other = id then slot else c.streams other }

/- RFC 9114 sections 4.1.1 and 8: connection failure implicitly closes all
   streams; the outer QUIC owner consumes Error and closes the connection. -/
def fail (c : Connection) (e : Error) : Connection × List Output :=
  ({ c with state := .closed, pending := 0 }, [.error e])

/- RFC 9114 sections 4.1.1 and 8: releasing pending work does not release
   admission; a reset row survives until transport closure. -/
def cancel (c : Connection) (id : Nat) (s : Stream) (e : Error) :
    Connection × List Output :=
  let c' := put c id (some { s with request := resetRequest s.request e })
  ({ c' with pending := c.pending - (if s.request.pending then 1 else 0) },
    resetOutputs id e)

/- RFC 9114 sections 4.1, 6 and 8; RFC 9204 sections 4.2 through 4.5.
   Expire is one due timer removal in the engine's timer sweep. Acknowledge
   observes the ordered transport prefix; it is not an HTTP/3 input command. -/
inductive Event where
  | start
  | opened (stream : Nat) (isLocal : Bool)
  | prefix (stream kind : Nat)
  | frame (stream payloadLength : Nat) (frame : Frame)
  | instruction (stream : Nat) (instruction : Instruction)
  | malformedFrame (stream : Nat)
  | malformedQpack (stream : Nat)
  | finish (stream : Nat)
  | reset (stream : Nat) (error : Error)
  | transportClosed (stream : Nat)
  | connectionClosed
  | answer (stream : Nat) (status : Nat) (fields : List Field)
  | read (stream amount : Nat)
  | writable (stream amount : Nat)
  | write (stream : Nat) (bytes : Bytes)
  | finishResponse (stream : Nat)
  | reject (stream : Nat)
  | tick (now : Nat)
  | expire (stream : Nat)
  | sent (stream amount : Nat)
  | acknowledged (stream through : Nat)
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.3.1 and 6: http/https require authority; additional
   scheme requirements are explicit URI semantics, never arbitrary validity flags. -/
def RequiresAuthority (scheme : Bytes) : Prop :=
  scheme = ascii "http" ∨ scheme = ascii "https"

/- RFC 9114 sections 6.2.1 and 7.2: SETTINGS first and exactly once;
   GOAWAY decreases, MAX_PUSH_ID increases, and no push was ever promised. -/
def controlFrame (c : Connection) (id : Nat) (s : Stream) (f : Frame) :
    Connection × List Output := by
  classical
  exact if s.settings = false ∧ (match f with | .settings _ => false | _ => true) then
    fail c .missingSettings
  else match f with
    | .settings ss =>
      if s.settings then fail c .frameUnexpected
      else if SettingsValid ss then
        ({ put c id (some { s with settings := true }) with peerFields := fieldLimit ss }, [])
      else fail c .settingsError
    | .goaway n =>
      if VarInt n ∧ (∀ old, c.goaway = some old → n ≤ old) then
        ({ c with goaway := some n }, [])
      else fail c .idError
    | .maxPushId n =>
      if VarInt n ∧ (∀ old, c.maxPush = some old → old ≤ n) then
        ({ c with maxPush := some n }, [])
      else fail c .idError
    | .cancelPush _ => fail c .idError
    | .extension kind _ => if Extension kind then (c, []) else fail c .frameUnexpected
    | _ => fail c .frameUnexpected

/- RFC 9114 sections 4.1, 4.1.2, 4.2, 4.3 and 7.2: every accepted
   field section and DATA frame carries its application delivery. Read credit
   is local backpressure; a DATA delivery waits for sufficient credit.
   A successfully established CONNECT permits only DATA and extensions. -/
def requestFrame (limits : Limits) (c : Connection) (id : Nat) (s : Stream)
    (f : Frame) : Connection × List Output := by
  classical
  let r := s.request
  exact if r.state = .resetting then (c, []) else
    match f with
    | .headers block =>
      if r.tunnel then fail c .frameUnexpected else
      match transition r.state .headers with
      | .error e => fail c e
      | .ok next => match decode block with
        | .error e => fail c e
        | .ok fs =>
          if fieldSize fs > limits.fields then fail c .excessiveLoad
          else if (if next = .trailers then Fields fs false true
              else RequestFields fs RequiresAuthority) then
            let r' := if next = .trailers then { r with state := next } else
              { r with
                state := next
                delivered := true
                contentLength := contentLength fs
                headRequest := decide (values fs ":method" = [ascii "HEAD"])
                connectRequest := decide (values fs ":method" = [ascii "CONNECT"]) }
            (put c id (some { s with request := r' }),
              [if next = .trailers then .trailers id fs else .request id fs])
          else cancel c id s .messageError
    | .data bytes => match transition r.state .data with
      | .error e => fail c e
      | .ok next =>
        if bytes.length ≤ r.readCredit then
          (put c id (some { s with request :=
            { r with
              state := next
              received := r.received + bytes.length
              readCredit := r.readCredit - bytes.length } }), [.data id bytes])
        else (c, [])
    | .extension kind _ =>
      if Extension kind then match transition r.state .extension with
        | .ok _ => (c, [])
        | .error e => fail c e
      else fail c .frameUnexpected
    | _ => fail c .frameUnexpected

/- RFC 9114 sections 4.1.2, 4.2.2, 4.3.2 and 4.4: one final response;
   HEAD, 204 and 304 cannot carry content. A successful CONNECT becomes a tunnel. -/
def answer (limits : Limits) (c : Connection) (id : Nat) (s : Stream)
    (status : Nat) (fs : List Field) : Connection × List Output := by
  classical
  let r := s.request
  exact if r.pending = true ∧ r.delivered = true ∧ r.state ≠ .resetting then
    if ResponseFields fs status ∧ (∀ maximum, c.peerFields = some maximum →
        fieldSize fs ≤ maximum) ∧ fieldSize fs ≤ limits.fields then
      let tunnel := r.connectRequest && decide (status < 300)
      let r' := { r with
        pending := false
        answered := true
        response := .body
        responseLength := if tunnel then none else contentLength fs
        tunnel := tunnel
        bodyAllowed := tunnel || (!r.headRequest && status != 204 && status != 304) }
      ({ put c id (some { s with request := r' }) with pending := c.pending - 1 },
        [.send id (.headers (encode fs))])
    else cancel c id s .messageError
  else (c, [])

/- RFC 9114 sections 4.1, 4.1.2 and 4.4: outgoing DATA requires headers,
   local credit, an open send half and the declared content length. -/
def write (c : Connection) (id : Nat) (s : Stream) (bytes : Bytes) :
    Connection × List Output := by
  classical
  let r := s.request
  exact if r.state = .resetting then (c, [])
  else if r.answered = true ∧ r.response = .body ∧ bytes.length ≤ r.writeCredit then
    if (bytes = [] ∨ r.bodyAllowed = true) ∧
        (∀ length, r.responseLength = some length → r.written + bytes.length ≤ length) then
      (put c id (some { s with request := { r with
        written := r.written + bytes.length
        writeCredit := r.writeCredit - bytes.length } }),
        if bytes = [] then [] else [.send id (.data bytes)])
    else cancel c id s .messageError
  else cancel c id s .generalProtocol

/- RFC 9114 sections 4.1 and 7.1: clean EOF differs from reset; truncated
   frames arrive as malformedFrame, never as a successful finish. -/
def finishRequest (c : Connection) (id : Nat) (s : Stream) :
    Connection × List Output := by
  classical
  let r := s.request
  exact if Critical s.kind then fail c .closedCriticalStream
  else if s.kind ≠ .request ∨ r.state = .resetting ∨ r.state = .finished then (c, [])
  else match transition r.state .finish with
    | .error e => cancel c id s e
    | .ok next =>
      if r.tunnel = true ∨ BodyComplete r.contentLength r.received then
        (put c id (some { s with request := { r with state := next } }), [.end id])
      else cancel c id s .messageError

/- RFC 9114 section 4.1: FIN follows the complete response; a declared
   length on a response that cannot carry content is descriptive only. -/
def finishResponse (c : Connection) (id : Nat) (s : Stream) :
    Connection × List Output := by
  classical
  let r := s.request
  exact if r.state = .resetting ∨ r.answered = false ∨ r.response ≠ .body then (c, [])
  else if r.bodyAllowed = false ∨ BodyComplete r.responseLength r.written then
    (put c id (some { s with request := { r with
      response := .finished
      writeCredit := 0 } }), [.finish id])
  else cancel c id s .messageError

/- RFC 9114 section 6.2; RFC 9204 section 4.2: classify a peer stream once,
   allow both unused QPACK streams, and discard unknown stream contents. -/
def classifyPrefix (c : Connection) (id : Nat) (s : Stream) (kind : Nat) :
    Connection × List Output :=
  if s.kind != .prefix then fail c .streamCreation
  else if ¬ VarInt kind then fail c .streamCreation
  else match kind with
    | 0 => if c.control then fail c .streamCreation else
      ({ put c id (some { s with kind := .control }) with control := true }, [])
    | 1 => fail c .streamCreation
    | 2 => if c.encoder then fail c .streamCreation else
      ({ put c id (some { s with kind := .encoder }) with encoder := true }, [])
    | 3 => if c.decoder then fail c .streamCreation else
      ({ put c id (some { s with kind := .decoder }) with decoder := true }, [])
    | _ => (put c id (some { s with kind := .ignore }), [])

/- RFC 9114 sections 6.1, 6.2 and 10.5: fresh transport identities only;
   the sole local stream is control, with initial empty SETTINGS. -/
def opened (limits : Limits) (c : Connection) (id : Nat) (isLocal : Bool) :
    Connection × List Output := by
  classical
  exact if c.used id then fail c .streamCreation
  else if ¬ VarInt id then fail c .streamCreation
  else
    let c := { c with used := fun other => if other = id then true else c.used other }
    if isLocal then
      if id % 4 = 3 ∧ c.localControl = false ∧ c.openingControl = true then
        ({ put c id (some ⟨.localControl, {}, true⟩) with
          localControl := true
          openingControl := false },
          [.streamType id 0, .send id (.settings [])])
      else fail c .streamCreation
    else if id % 4 = 2 then (put c id (some ⟨.prefix, {}, false⟩), [])
    else if RequestId id then
      let r : Request := { deadline := c.now + limits.timeout }
      let s : Stream := ⟨.request, r, false⟩
      if Admission c limits then
        ({ put c id (some s) with
          active := c.active + 1
          pending := c.pending + 1 }, [])
      else
        ({ put c id (some { s with request := resetRequest r .requestRejected }) with
          active := c.active + 1 }, resetOutputs id .requestRejected)
    else fail c .streamCreation

/- RFC 9114 sections 4.1.1, 6 and 8; RFC 9204 sections 4.2 through 4.4:
   per-stream dispatch. No unknown-stream bytes are interpreted as frames.
   Transport acknowledgment is bounded by the cumulative bytes actually sent. -/
def streamEvent (limits : Limits) (c : Connection) (id : Nat) (s : Stream)
    (event : Event) : Connection × List Output := by
  classical
  let r := s.request
  exact match event with
    | .prefix _ kind => classifyPrefix c id s kind
    | .frame _ payloadLength f =>
      if s.kind = .ignore ∨ (s.kind = .request ∧ r.state = .resetting) then (c, [])
      else if ¬ VarInt payloadLength then fail c .frameError
      else if limits.buffer < payloadLength then fail c .excessiveLoad
      else if (match f with | .data bytes => bytes.length ≠ payloadLength | _ => False) then
        fail c .frameError
      else match s.kind with
        | .control => controlFrame c id s f
        | .request => requestFrame limits c id s f
        | _ => fail c .frameUnexpected
    | .instruction _ i =>
      let result := match s.kind with
        | .encoder => encoderInstruction i
        | .decoder => decoderInstruction i
        | .ignore => .ok ()
        | _ => .error .frameUnexpected
      match result with | .ok _ => (c, []) | .error e => fail c e
    | .malformedFrame _ =>
      if s.kind = .ignore ∨ r.state = .resetting then (c, []) else fail c .frameError
    | .malformedQpack _ => match s.kind with
      | .encoder => fail c .qpackEncoder
      | .decoder => fail c .qpackDecoder
      | .request => fail c .qpackDecompression
      | .ignore => (c, [])
      | _ => fail c .frameUnexpected
    | .finish _ => finishRequest c id s
    | .reset _ e =>
      if Critical s.kind then fail c .closedCriticalStream
      else if s.kind = .request then cancel c id s (peerError e)
      else (put c id none, [])
    | .transportClosed _ =>
      if Critical s.kind then fail c .closedCriticalStream
      else if s.kind = .request then
        ({ put c id none with
          active := c.active - 1
          pending := c.pending - (if r.pending then 1 else 0) },
          if r.state = .resetting then [] else [.closed id])
      else (put c id none, [])
    | .answer _ status fs => if s.kind = .request then answer limits c id s status fs else (c, [])
    | .write _ bs => if s.kind = .request then write c id s bs else (c, [])
    | .finishResponse _ => if s.kind = .request then finishResponse c id s else (c, [])
    | .reject _ => if s.kind = .request then cancel c id s (Cancellation r) else (c, [])
    | .read _ more =>
      if s.kind = .request ∧ r.state ≠ .resetting then
        (put c id (some { s with request := { r with readCredit := r.readCredit + more } }), [])
      else (c, [])
    | .writable _ more =>
      if s.kind = .request ∧ r.state ≠ .resetting ∧ r.response = .body ∧
          r.bodyAllowed = true then
        (put c id (some { s with request := { r with writeCredit := r.writeCredit + more } }),
          [.writable id more])
      else (c, [])
    | .expire _ =>
      if s.kind = .request ∧ r.pending = true ∧ r.deadline ≤ c.now then
        cancel c id s .requestCancelled
      else (c, [])
    | .sent _ amount =>
      (put c id (some { s with request := { r with sent := r.sent + amount } }), [])
    | .acknowledged _ through =>
      if r.acknowledged ≤ through ∧ through ≤ r.sent then
        (put c id (some { s with request := { r with acknowledged := through } }), [])
      else fail c .generalProtocol
    | _ => (c, [])

/- RFC 9114 sections 4 through 8: exhaustive connection transition function.
   Closed connections have no transitions. Start represents the initial
   request to QUIC to create control; the environment supplies Opened. -/
def step (limits : Limits) (c : Connection) (event : Event) :
    Option (Connection × List Output) :=
  if c.state = .closed then none else some (
    match event with
    | .start => if c.openControl then
        ({ c with openControl := false, openingControl := true }, [.openControl])
      else (c, [])
    | .opened id isLocal => opened limits c id isLocal
    | .connectionClosed => fail c .noError
    | .tick now => ({ c with now := max c.now now }, [])
    | event =>
      let id := match event with
        | .prefix id _ | .frame id _ _ | .instruction id _ | .malformedFrame id
        | .malformedQpack id | .finish id | .reset id _ | .transportClosed id
        | .answer id _ _ | .read id _ | .writable id _ | .write id _
        | .finishResponse id | .reject id | .expire id | .sent id _
        | .acknowledged id _ => id
        | _ => 0
      match c.streams id with
      | none => (c, [])
      | some s => streamEvent limits c id s event)

/- RFC 9114 sections 4 through 8: observable relation includes every effect,
   rather than unconstrained after-state fields or an arbitrary stutter rule. -/
def Step (limits : Limits) (before : Connection) (event : Event)
    (after : Connection) (outputs : List Output) : Prop :=
  step limits before event = some (after, outputs)

/- RFC 9114 sections 5.3 and 5.4: runs are infinite observations, padded
   by constant states after termination, without adding closed-state steps. -/
structure Run (limits : Limits) where
  state : Nat → Connection
  event : Nat → Event
  outputs : Nat → List Output
  initial : state 0 = {}
  live : ∀ n, (state n).state = .open →
    Step limits (state n) (event n) (state (n + 1)) (outputs n)
  closed : ∀ n, (state n).state = .closed →
    state (n + 1) = state n ∧ outputs n = []

/- RFC 9114 sections 4.1 and 5: eventuality includes the current observation. -/
def Eventually (start : Nat) (p : Nat → Prop) : Prop := ∃ n, start ≤ n ∧ p n

/- RFC 9114 sections 4.1.1 and 6: scheduler fairness means that an action
   continuously enabled from any point is eventually taken. It does not
   assert that network delivery, application response or time passage occurs. -/
def WeakFair (enabled taken : Nat → Prop) : Prop :=
  ∀ start, (∀ n, start ≤ n → enabled n) → Eventually start taken

/- RFC 9114 sections 4.1.1 and 5.3: a request obligation ends with a final
   response, stream error/closure, or connection termination. -/
def Settled (c : Connection) (id : Nat) : Prop :=
  c.state = .closed ∨ c.streams id = none ∨
  ∃ s, c.streams id = some s ∧
    (s.request.answered = true ∨ s.request.state = .resetting)

/- RFC 9114 section 4.1.1: timer cancellation is local policy. Fair time
   diverges; fair service eventually processes every continuously due timer.
   Application response fairness is unnecessary when a finite timeout is used. -/
def TimerFair {limits : Limits} (run : Run limits) : Prop :=
  (∀ bound, Eventually 0 fun n => bound ≤ (run.state n).now) ∧
  ∀ id, WeakFair
    (fun n => (run.state n).state = .open ∧ ∃ s,
      (run.state n).streams id = some s ∧ s.kind = .request ∧
      s.request.pending = true ∧ s.request.deadline ≤ (run.state n).now)
    (fun n => run.event n = .expire id)

/- RFC 9114 sections 4.1 and 4.1.1: admitted, delivered requests eventually
   receive final response headers or an error, assuming the finite-timeout policy
   and TimerFair. This is a progress obligation, not an assumption of safety. -/
def RequestProgress (limits : Limits) : Prop :=
  ∀ run : Run limits, TimerFair run → ∀ start id s,
    (run.state start).streams id = some s → s.kind = .request →
    s.request.delivered = true →
    Eventually start (fun n => Settled (run.state n) id)

/- RFC 9114 sections 4.1 and 4.1.1: response completion additionally needs
   application service fairness after final headers. Finishing with a wrong
   declared length produces a stream error rather than a malformed response. -/
def ResponseFair {limits : Limits} (run : Run limits) : Prop :=
  ∀ id, WeakFair
    (fun n => (run.state n).state = .open ∧ ∃ s,
      (run.state n).streams id = some s ∧ s.kind = .request ∧
      s.request.answered = true ∧ s.request.response = .body ∧ s.request.state ≠ .resetting)
    (fun n => run.event n = .finishResponse id ∨ run.event n = .reject id)

/- RFC 9114 sections 4.1, 4.1.1 and 5.3: a request eventually gets an
   entire response or an error, conditional on both timer and application
   fairness. HTTP does not guarantee application termination by itself. -/
def ResponseProgress (limits : Limits) : Prop :=
  ∀ run : Run limits, TimerFair run → ResponseFair run → ∀ start id s,
    (run.state start).streams id = some s → s.kind = .request →
    s.request.delivered = true → Eventually start (fun n =>
      (run.state n).state = .closed ∨ (run.state n).streams id = none ∨
      ∃ next, (run.state n).streams id = some next ∧
        (next.request.response = .finished ∨ next.request.state = .resetting))

/- RFC 9114 sections 6 and 5.3: a byte is outstanding until the transport
   acknowledges its prefix or the stream/connection is aborted or gone. -/
def Outstanding (c : Connection) (id through : Nat) : Prop :=
  c.state = .open ∧ ∃ s, c.streams id = some s ∧
    s.request.state ≠ .resetting ∧ s.request.acknowledged < through ∧ through ≤ s.request.sent

/- RFC 9114 section 6 delegates reliable ordered delivery to QUIC. The
   transport fairness assumption is weak fairness of cumulative acknowledgment
   for every continuously outstanding prefix, or termination of its transport.
   No fairness of the peer application is inferred from QUIC delivery. -/
def TransportFair {limits : Limits} (run : Run limits) : Prop :=
  ∀ id through, WeakFair
    (fun n => Outstanding (run.state n) id through)
    (fun n => (∃ acknowledged, run.event n = .acknowledged id acknowledged ∧
        through ≤ acknowledged) ∨ (∃ e, run.event n = .reset id e) ∨
      run.event n = .transportClosed id ∨ run.event n = .connectionClosed)

/- RFC 9114 sections 5.3 and 6: a sent byte eventually ceases to be
   outstanding, conditional on the transport's explicit fairness contract. -/
def DeliveryProgress (limits : Limits) : Prop :=
  ∀ run : Run limits, TransportFair run → ∀ start id through,
    Outstanding (run.state start) id through →
    Eventually start (fun n => ¬ Outstanding (run.state n) id through)

/- RFC 9114 sections 4.1 and 8: every phase/event pair succeeds or returns
   an explicit error, including events in completed and resetting phases. -/
theorem transition_total (s : State) (m : Message) :
    (∃ next, transition s m = .ok next) ∨ (∃ e, transition s m = .error e) := by
  cases s <;> cases m <;> simp [transition]

/- RFC 9114 section 4.1: content cannot precede initial headers or follow trailers. -/
theorem data_only_in_body (s next : State) (h : transition s .data = .ok next) :
    s = .body ∧ next = .body := by
  cases s <;> simp [transition] at h ⊢
  exact h.symm

/- RFC 9114 section 4.1: a second trailing section cannot be accepted. -/
theorem no_headers_after_trailers (next : State) :
    transition .trailers .headers ≠ .ok next := by simp [transition]

/- RFC 9114 sections 4.1 and 4.1.1: once the receive half is terminal,
   it accepts no further message event except cancellation. -/
theorem terminal_accepts_only_reset (s next : State) (m : Message)
    (terminal : s = .finished ∨ s = .resetting)
    (h : transition s m = .ok next) : m = .reset ∧ next = .resetting := by
  rcases terminal with rfl | rfl <;> cases m <;> simp [transition] at h ⊢ <;> exact h.symm

/- RFC 9114 section 6: updating a stream cannot change another stream. -/
theorem put_other (c : Connection) (id other : Nat) (s : Option Stream)
    (different : other ≠ id) : (put c id s).streams other = c.streams other := by
  simp [put, different]

/- RFC 9114 sections 4.1.1 and 6: the changed row is precisely the supplied row. -/
theorem put_same (c : Connection) (id : Nat) (s : Option Stream) :
    (put c id s).streams id = s := by simp [put]

/- RFC 9114 sections 4.1.1 and 5.2: resetting does not release admission. -/
theorem cancellation_retains_admission (c : Connection) (id : Nat) (s : Stream) (e : Error) :
    (cancel c id s e).1.active = c.active ∧
    ∃ kept, (cancel c id s e).1.streams id = some kept ∧
      kept.request.state = .resetting ∧ kept.request.writeCredit = 0 := by
  simp [cancel, put, resetRequest]

/- RFC 9114 section 4.1.1: a processed request is never rejected as unprocessed. -/
theorem processed_cancellation (r : Request) (processed : r.delivered = true) :
    Cancellation r ≠ .requestRejected := by simp [Cancellation, processed]

/- RFC 9114 sections 6.1 and 10.5: an admitted request fits both local limits. -/
theorem admission_bounds (c : Connection) (limits : Limits) (h : Admission c limits) :
    c.active + 1 ≤ limits.requests ∧ c.pending + 1 ≤ limits.pending := by
  unfold Admission at h
  omega

/- RFC 9114 section 4.1.2: declared lengths must equal all delivered DATA bytes. -/
theorem declared_body_complete (length bytes : Nat)
    (h : BodyComplete (some length) bytes) : length = bytes := by
  simpa [BodyComplete] using h

/- RFC 9114 section 7.2.4: duplicate settings cannot be accepted. -/
theorem settings_unique (ss : List Setting) (h : SettingsValid ss) :
    (ss.map Setting.id).Nodup := h.1

/- RFC 9114 section 7.2.4: SETTINGS cannot be repeated on control. -/
theorem settings_not_repeated (c : Connection) (id : Nat) (s : Stream)
    (ss : List Setting) (h : s.settings = true) :
    (controlFrame c id s (.settings ss)).1.state = .closed := by
  simp [controlFrame, h, fail]

/- RFC 9114 section 6.2.1: even ordinary DATA cannot replace initial SETTINGS. -/
theorem missing_settings_error (c : Connection) (id : Nat) (s : Stream) (bs : Bytes)
    (h : s.settings = false) :
    Output.error .missingSettings ∈ (controlFrame c id s (.data bs)).2 := by
  simp [controlFrame, h, fail]

/- RFC 9114 sections 7.1 and 10.5: a live request frame accepted without
   connection failure cannot exceed the configured buffering limit. -/
theorem accepted_frame_bounded (limits : Limits) (c : Connection) (id size : Nat)
    (s : Stream) (f : Frame) (kind : s.kind = .request)
    (live : s.request.state ≠ .resetting)
    (accepted : (streamEvent limits c id s (.frame id size f)).1.state = .open) :
    size ≤ limits.buffer := by
  by_cases within : size ≤ limits.buffer
  · exact within
  · have oversized : limits.buffer < size := by omega
    by_cases integer : VarInt size
    · simp [streamEvent, kind, live, integer, oversized, fail] at accepted
    · simp [streamEvent, kind, live, integer, fail] at accepted

/- RFC 9114 section 6.2.1; RFC 9204 section 4.2: clean FIN on any critical
   stream is a connection error, independently of the request receive phase. -/
theorem critical_stream_fin_error (c : Connection) (id : Nat) (s : Stream)
    (critical : Critical s.kind) :
    (finishRequest c id s).1.state = .closed := by
  simp [finishRequest, critical, fail]

/- RFC 9114 sections 8 and 9: unknown reset reasons behave as H3_NO_ERROR. -/
theorem unknown_reset_equivalent (limits : Limits) (c : Connection) (id code : Nat)
    (s : Stream) :
    streamEvent limits c id s (.reset id (.unknown code)) =
      streamEvent limits c id s (.reset id .noError) := by
  simp [streamEvent, peerError]

/- RFC 9114 section 5.2: accepting GOAWAY can only reduce the push cutoff. -/
theorem goaway_nonincreasing (c : Connection) (id old next : Nat) (s : Stream)
    (settings : s.settings = true) (previous : c.goaway = some old)
    (accepted : (controlFrame c id s (.goaway next)).1.state = .open) : next ≤ old := by
  simp only [controlFrame, settings, Bool.true_eq_false, false_and, ↓reduceIte] at accepted
  split at accepted
  next h => exact h.2 old previous
  next => simp [fail] at accepted

/- RFC 9114 section 7.2.7: the client's push limit cannot decrease. -/
theorem max_push_nondecreasing (c : Connection) (id old next : Nat) (s : Stream)
    (settings : s.settings = true) (previous : c.maxPush = some old)
    (accepted : (controlFrame c id s (.maxPushId next)).1.state = .open) : old ≤ next := by
  simp only [controlFrame, settings, Bool.true_eq_false, false_and, ↓reduceIte] at accepted
  split at accepted
  next h => exact h.2 old previous
  next => simp [fail] at accepted

/- RFC 9114 section 6.2.1: a duplicate control stream closes the connection. -/
theorem control_unique (c : Connection) (id : Nat) (s : Stream)
    (kind : s.kind = .prefix) (already : c.control = true) :
    (classifyPrefix c id s 0).1.state = .closed := by
  simp [classifyPrefix, kind, already, VarInt, fail]

/- RFC 9204 section 4.2: a duplicate encoder stream closes the connection. -/
theorem encoder_unique (c : Connection) (id : Nat) (s : Stream)
    (kind : s.kind = .prefix) (already : c.encoder = true) :
    (classifyPrefix c id s 2).1.state = .closed := by
  simp [classifyPrefix, kind, already, VarInt, fail]

/- RFC 9204 section 4.2: a duplicate decoder stream closes the connection. -/
theorem decoder_unique (c : Connection) (id : Nat) (s : Stream)
    (kind : s.kind = .prefix) (already : c.decoder = true) :
    (classifyPrefix c id s 3).1.state = .closed := by
  simp [classifyPrefix, kind, already, VarInt, fail]

/- RFC 9204 section 3.2.3: no encoder instruction is legal at zero maximum. -/
theorem no_encoder_instruction (i : Instruction) :
    encoderInstruction i = .error .qpackEncoder := rfl

theorem zero_capacity_is_an_encoder_instruction :
    encoderInstruction (.setCapacity 0) = .error .qpackEncoder :=
  no_encoder_instruction _

/- RFC 9204 sections 4.4.1 through 4.4.3: accepted decoder feedback has
   to be cancellation, never acknowledgment of nonexistent dynamic entries. -/
theorem decoder_only_cancellation (i : Instruction) (h : decoderInstruction i = .ok ()) :
    ∃ id, i = .streamCancel id ∧ VarInt id := by
  cases i <;> simp [decoderInstruction] at h ⊢
  exact h

/- RFC 9204 section 4.5.1: every accepted field section has zero inserts
   and a nonnegative Base, so none can block waiting for a dynamic entry. -/
theorem decoded_prefix_zero (block : Section) (fs : List Field)
    (h : decode block = .ok fs) : block.insertCount = 0 ∧ block.sign = false := by
  unfold decode at h
  split at h
  next allowed => exact ⟨allowed.1, allowed.2.1⟩
  next => contradiction

/- RFC 9204 sections 2.2.3 and 4.5: dynamic references cannot be decoded. -/
theorem dynamic_index_rejected (index : Nat) :
    decodeLine (.indexed false index) = .error .qpackDecompression := rfl

/- RFC 9204 section 4.5.6: literal emission preserves both field octet strings. -/
theorem literal_roundtrip (fs : List Field) : decode (encode fs) = .ok fs := by
  unfold decode encode
  rw [ite_eq_left (by simp [VarInt])]
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons, List.mapM_cons]
    change Except.map (List.cons f) (List.mapM decodeLine
      (List.map (fun f => FieldLine.literal f.name f.value true) fs)) = .ok (f :: fs)
    rw [ih]
    rfl

/- RFC 9114 section 6: no emitted DATA can spend more than available credit. -/
theorem write_respects_credit (c : Connection) (id : Nat) (s : Stream) (bs : Bytes)
    (sent : Output.send id (.data bs) ∈ (write c id s bs).2) :
    bs.length ≤ s.request.writeCredit := by
  by_cases h : bs.length ≤ s.request.writeCredit
  · exact h
  apply False.elim
  have invalid : ¬ (s.request.answered = true ∧ s.request.response = .body ∧
      bs.length ≤ s.request.writeCredit) := fun allowed => h allowed.2.2
  by_cases resetting : s.request.state = .resetting
  · simp [write, resetting] at sent
  · simp [write, resetting, invalid, cancel, resetOutputs] at sent

/- RFC 9114 sections 4.1 and 6: a successful write conserves body credit. -/
theorem write_credit_conserved (c : Connection) (id : Nat) (s : Stream) (bs : Bytes)
    (live : s.request.state ≠ .resetting) (answered : s.request.answered = true)
    (phase : s.request.response = .body) (credit : bs.length ≤ s.request.writeCredit)
    (body : bs = [] ∨ s.request.bodyAllowed = true)
    (length : ∀ n, s.request.responseLength = some n → s.request.written + bs.length ≤ n) :
    ∃ next, (write c id s bs).1.streams id = some next ∧
      next.request.writeCredit + bs.length = s.request.writeCredit ∧
      next.request.written = s.request.written + bs.length := by
  have permitted : s.request.answered = true ∧ s.request.response = .body ∧
      bs.length ≤ s.request.writeCredit := ⟨answered, phase, credit⟩
  dsimp only [write]
  rw [ite_eq_right live, ite_eq_left permitted, ite_eq_left ⟨body, length⟩]
  simp [put, Nat.sub_add_cancel credit]

/- RFC 9114 sections 4.1 and 6: a credited delivery conserves read credit. -/
theorem read_credit_conserved (limits : Limits) (c : Connection) (id : Nat)
    (s : Stream) (bs : Bytes) (phase : s.request.state = .body)
    (credit : bs.length ≤ s.request.readCredit) :
    ∃ next, (requestFrame limits c id s (.data bs)).1.streams id = some next ∧
      next.request.readCredit + bs.length = s.request.readCredit ∧
      next.request.received = s.request.received + bs.length := by
  simp [requestFrame, phase, transition, credit, put]

/- RFC 9114 sections 5.3 and 5.4: the only stuck states are closed connections. -/
theorem stopped_exactly_closed (limits : Limits) (c : Connection) (e : Event) :
    step limits c e = none ↔ c.state = .closed := by
  unfold step
  split <;> simp_all

/- RFC 9114 sections 4 through 8: every open connection handles every event
   with a fully specified next state and list of sends/deliveries or errors. -/
theorem open_total (limits : Limits) (c : Connection) (e : Event)
    (opened : c.state = .open) : ∃ after outputs, Step limits c e after outputs := by
  have notClosed : c.state ≠ .closed := by simp [opened]
  simp only [Step, step, notClosed, ↓reduceIte]
  exact ⟨_, _, rfl⟩

/- RFC 9114 sections 4 through 8: the same state and event cannot produce
   conflicting next states or observable effects. -/
theorem deterministic (limits : Limits) (c a b : Connection) (e : Event)
    (xs ys : List Output) (ha : Step limits c e a xs) (hb : Step limits c e b ys) :
    a = b ∧ xs = ys := by
  have h : some (a, xs) = some (b, ys) := ha.symm.trans hb
  simpa using h

/- RFC 9114 section 4.1.1: servicing a due timer settles the request
   without depending on application response or peer read/write credit. -/
theorem due_timer_settles (limits : Limits) (c : Connection) (id : Nat) (s : Stream)
    (opened : c.state = .open) (found : c.streams id = some s)
    (kind : s.kind = .request) (pending : s.request.pending = true)
    (due : s.request.deadline ≤ c.now) :
    ∃ after outputs, Step limits c (.expire id) after outputs ∧ Settled after id := by
  refine ⟨(cancel c id s .requestCancelled).1, (cancel c id s .requestCancelled).2, ?_, ?_⟩
  · simp [Step, step, opened, found, streamEvent, kind, pending, due]
  · exact Or.inr (Or.inr ⟨{ s with request := resetRequest s.request .requestCancelled },
      by simp [cancel, put], Or.inr rfl⟩)

/- RFC 9114 sections 5.3 and 6: servicing a transport acknowledgment or
   abort removes the particular outstanding prefix on the very next step. -/
theorem transport_service (limits : Limits) (c after : Connection) (id through : Nat)
    (event : Event) (outputs : List Output) (outstanding : Outstanding c id through)
    (taken : (∃ acknowledged, event = .acknowledged id acknowledged ∧ through ≤ acknowledged) ∨
      (∃ e, event = .reset id e) ∨ event = .transportClosed id ∨ event = .connectionClosed)
    (h : Step limits c event after outputs) : ¬ Outstanding after id through := by
  rcases outstanding with ⟨opened, s, found, live, unacknowledged, sent⟩
  rcases taken with ⟨acknowledged, rfl, covers⟩ | ⟨e, rfl⟩ | rfl | rfl
  · by_cases valid : s.request.acknowledged ≤ acknowledged ∧ acknowledged ≤ s.request.sent
    · have eq := h
      simp [Step, step, opened, found, streamEvent, valid] at eq
      rcases eq with ⟨rfl, rfl⟩
      simp only [Outstanding, put, ite_true] at *
      rintro ⟨_, next, lookup, _, below, _⟩
      have same := Option.some.inj lookup
      subst next
      simp only at below
      omega
    · have eq := h
      simp [Step, step, opened, found, streamEvent, valid] at eq
      rcases eq with ⟨rfl, rfl⟩
      simp [Outstanding]
  · by_cases critical : Critical s.kind
    · have eq := h
      simp [Step, step, opened, found, streamEvent, critical] at eq
      rcases eq with ⟨rfl, rfl⟩
      simp [Outstanding]
    · by_cases request : s.kind = .request
      · have eq := h
        simp [Step, step, opened, found, streamEvent, request, Critical] at eq
        rcases eq with ⟨rfl, rfl⟩
        simp [Outstanding, put, resetRequest]
      · have eq := h
        simp [Step, step, opened, found, streamEvent, critical, request] at eq
        rcases eq with ⟨rfl, rfl⟩
        simp [Outstanding, put]
  · by_cases critical : Critical s.kind
    · have eq := h
      simp [Step, step, opened, found, streamEvent, critical] at eq
      rcases eq with ⟨rfl, rfl⟩
      simp [Outstanding]
    · by_cases request : s.kind = .request
      · have eq := h
        simp [Step, step, opened, found, streamEvent, request, Critical] at eq
        rcases eq with ⟨rfl, rfl⟩
        simp [Outstanding, put]
      · have eq := h
        simp [Step, step, opened, found, streamEvent, critical, request] at eq
        rcases eq with ⟨rfl, rfl⟩
        simp [Outstanding, put]
  · have eq := h
    simp [Step, step, opened] at eq
    rcases eq with ⟨rfl, rfl⟩
    simp [Outstanding]

/- RFC 9114 section 6: under the explicitly stated QUIC service fairness,
   every transmitted prefix eventually is acknowledged or aborted. -/
theorem delivery_progress (limits : Limits) : DeliveryProgress limits := by
  intro run fair start id through _initial
  by_cases eventual : Eventually start (fun n => ¬ Outstanding (run.state n) id through)
  · exact eventual
  · have remains : ∀ n, start ≤ n → Outstanding (run.state n) id through := by
      intro n after
      by_cases outstanding : Outstanding (run.state n) id through
      · exact outstanding
      · exact False.elim (eventual ⟨n, after, outstanding⟩)
    obtain ⟨n, after, taken⟩ := fair id through start remains
    exact ⟨n + 1, Nat.le_trans after (Nat.le_succ n),
      transport_service limits _ _ id through _ _ (remains n after) taken
        (run.live n (remains n after).1)⟩

#print axioms transition_total
#print axioms data_only_in_body
#print axioms no_headers_after_trailers
#print axioms terminal_accepts_only_reset
#print axioms put_other
#print axioms put_same
#print axioms cancellation_retains_admission
#print axioms processed_cancellation
#print axioms admission_bounds
#print axioms declared_body_complete
#print axioms settings_unique
#print axioms settings_not_repeated
#print axioms missing_settings_error
#print axioms accepted_frame_bounded
#print axioms critical_stream_fin_error
#print axioms unknown_reset_equivalent
#print axioms goaway_nonincreasing
#print axioms max_push_nondecreasing
#print axioms control_unique
#print axioms encoder_unique
#print axioms decoder_unique
#print axioms no_encoder_instruction
#print axioms decoder_only_cancellation
#print axioms decoded_prefix_zero
#print axioms dynamic_index_rejected
#print axioms literal_roundtrip
#print axioms write_respects_credit
#print axioms write_credit_conserved
#print axioms read_credit_conserved
#print axioms stopped_exactly_closed
#print axioms open_total
#print axioms deterministic
#print axioms due_timer_settles
#print axioms transport_service
#print axioms delivery_progress

end
end Http3Spec
