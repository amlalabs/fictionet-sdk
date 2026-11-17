import Http1Reference.Framing
import Http1Reference.Chunked

/-!
# The reference server decoder: one request (RFC 9112 2-7, 9.3; RFC 9110 5.4)

`requestOpen cfg p` is the report on the octets `p`, read from the first octet of
a request, with the connection still open. It is a function of `p` alone, and
it is right for exactly these octets: `Decoder.lean` makes the decoder stop at
the first octet at which this report stops.

Order of work (decisions 2 and 3 of the plan):

1. Skip the empty lines a server ignores, find the end of the head.
2. Head unfinished: wait, unless the header section is already over its limits.
   Then answer the limit, or an error with an exact status that the octets read
   already make certain (a request-target over its limit: 414; whitespace before
   a colon in a finished field line: 400).
3. Head complete: judge it as one slice (`judgeHead`), in the order the spec's
   precedence asks: errors with an exact status, the size limits, the other
   mandatory errors, then the errors a server may answer.
4. Read the body by its kind.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-! ## The request-line, also unfinished -/

/-- The method a rejected request reports: the request-line's method once that
line is in and reads as three words, else empty (`MethodRead` in the spec). -/
def methodRead (ch : Choices) (input : Bytes) : Bytes :=
  match readLine (dropEmptyLines ch (ch.emptyLinesBefore true) input) with
  | .line start _ =>
    match parseRequestWords start with
    | some (m, _, _) => m
    | none => []
  | _ => []

theorem methodRead_ok (ch : Choices) (hlf : ch.lfAlone = false) (hcr : ch.bareCR = .reject)
    (hl : ch.lenientStartLine = false) (input : Bytes) :
    MethodRead ch input (methodRead ch input) := by
  sorry

/-- The request-target of a finished request-line is over the limit (RFC 9112 3). -/
def targetLongB (max : Nat) (start : Bytes) : Bool :=
  match parseRequestWords start with
  | some (_, t, _) => decide (t.length > max)
  | none => false

/-- The method of a finished request-line is over the limit (RFC 9112 3). -/
def methodLongB (max : Nat) (start : Bytes) : Bool :=
  match parseRequestWords start with
  | some (m, _, _) => decide (m.length > max)
  | none => false

/-- The octets are the start of an HTTP-version: `HTTP/` DIGIT `.` DIGIT, cut
anywhere. -/
def versionPrefixB (p : Bytes) : Bool :=
  decide (p.length ≤ 8) &&
    (List.zipWith (fun (x : Byte) (i : Nat) =>
      match i with
      | 0 => x == 0x48
      | 1 => x == 0x54
      | 2 => x == 0x54
      | 3 => x == 0x50
      | 4 => x == 0x2F
      | 6 => x == 0x2E
      | _ => isDigit x) p (List.range 8)).all id

/-- An unfinished request-line already has a request-target over the limit, and
it can still become a request-line: a token, SP, more than `max` octets with no
SP, and then nothing, or SP and the start of an HTTP-version. A CR at the end
is the start of the line's CRLF, so the line is then judged as finished. -/
def targetLongPartialB (max : Nat) (tail : Bytes) : Bool :=
  if tail.getLast? == some bCR then targetLongB max tail.dropLast
  else
    match tail.dropWhile (· != bSP) with
    | [] => false
    | _ :: r1 =>
      tokenB (tail.takeWhile (· != bSP)) && !tail.contains bCR &&
        decide ((r1.takeWhile (· != bSP)).length > max) &&
        match r1.dropWhile (· != bSP) with
        | [] => true
        | _ :: vp => versionPrefixB vp

/-- RFC 9112 3: the request-target is over the server's limit, on a head that is
complete or not: every request-line the octets can still become has a longer
target. -/
def targetTooLongB (lim : Limits) (ch : Choices) (input : Bytes) : Bool :=
  match headOf ch true input with
  | .complete start _ _ => targetLongB lim.maxTarget start
  | .inFields start _ _ => targetLongB lim.maxTarget start
  | .inStart tail => targetLongPartialB lim.maxTarget tail
  | .bareLF => false

/-- An unfinished request-line whose first word is already over the method limit
(RFC 9112 3). Whatever follows, a request-line it becomes has a longer method.
With the limits on the target and on the version below, this bounds the octets
a server holds before the request-line ends: the header limits do not count
the request-line (RFC 9112 2.1). -/
def methodLongPartialB (max : Nat) (tail : Bytes) : Bool :=
  decide ((tail.takeWhile (· != bSP)).length > max)

/-- An unfinished request-line with more than an HTTP-version (and the CR of the
line end) after its second SP: no request-line starts this way (RFC 9112 3). -/
def startLineOverB (tail : Bytes) : Bool :=
  match tail.dropWhile (· != bSP) with
  | [] => false
  | _ :: r1 =>
    match r1.dropWhile (· != bSP) with
    | [] => false
    | _ :: vp => decide (vp.length > 9)

/-- The profile of choices of a strict server (decision 4 of the plan). -/
structure StrictServer (ch : Choices) : Prop extends StrictLines ch where
  lenient : ch.lenientStartLine = false
  fold : ch.obsFold = .reject
  clte : ch.bothClTe = .reject
  repeated : ch.repeatedCl = .reject
  empties : ch.emptyLinesBeforeRequest = 1

theorem targetTooLongB_iff (lim : Limits) (ch : Choices) (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd) :
    targetTooLongB lim ch input = true ↔ RequestErrorAt lim ch u input conn .targetTooLong := by
  sorry

/-- A first word over the method limit, on an unfinished request-line with no
longer target: the method is too long in every request-line the octets can
still become, and when no mandatory error applies there is such a request-line. -/
theorem methodLongPartialB_ok (lim : Limits) (ch : Choices) (h : StrictServer ch)
    (u : TransferCoding → Bool) (input tail : Bytes) (conn : ConnEnd)
    (hs : headOf ch true input = .inStart tail)
    (hm : methodLongPartialB lim.maxMethod tail = true)
    (hno : ¬ ∃ e, RequestErrorAt lim ch u input conn e ∧ ErrorOptional e = false) :
    RequestErrorAt lim ch u input conn .methodTooLong := by
  sorry

/-- More than a version after the second SP: every head the octets can still
become has an invalid request-line. -/
theorem startLineOverB_ok (ch : Choices) (h : StrictServer ch) (input tail : Bytes)
    (hs : headOf ch true input = .inStart tail) (ho : startLineOverB tail = true) :
    Inevitably ch input (badRequestLineIn ch) := by
  sorry

/-- RFC 9112 5.1: whitespace before a colon, certain on the octets read: the
start-line is in and not empty, and a finished field line has it. An unfinished
line settles nothing: a bare CR can still make it no field line at all. -/
def wsBeforeColonB (ch : Choices) (input : Bytes) : Bool :=
  match headOf ch true input with
  | .complete start lines _ => !start.isEmpty && lines.any wsColonLine
  | .inFields start lines _ => !start.isEmpty && lines.any wsColonLine
  | _ => false

theorem wsBeforeColonB_iff (lim : Limits) (ch : Choices) (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd) :
    wsBeforeColonB ch input = true ↔ RequestErrorAt lim ch u input conn .wsBeforeColon := by
  sorry

/-- RFC 9112 5.2: an obs-fold in the header section, certain on the octets read.
That takes the whole section: until its end a bare CR can still come, and then
the lines are not field lines with an obs-fold but octets that match no grammar. -/
def headObsFoldB (ch : Choices) (input : Bytes) : Bool :=
  match headOf ch true input with
  | .complete start lines _ => !start.isEmpty && hasFoldB lines
  | _ => false

theorem headObsFoldB_iff (ch : Choices) (h : StrictServer ch) (input : Bytes) :
    headObsFoldB ch input = true ↔ Inevitably ch input (hasObsFold ch) := by
  sorry

/-! ## The complete head, judged as one slice -/

/-- A head that decodes: the request-line and the fields. -/
def decodeHead (start : Bytes) (fls : List Bytes) : Option (RequestLine × List Field) :=
  match parseRequestLine start with
  | some rl => (parseFieldsStrict fls).map (fun fs => (rl, fs))
  | none => none

/-- For a strict server, the spec's `headDecodes` is: the head is complete and
`decodeHead` reads it. -/
theorem headDecodes_iff (ch : Choices) (h : StrictServer ch) (input : Bytes) (rl : RequestLine)
    (fs : List Field) (ah : Bytes) :
    headDecodes ch input rl fs ah ↔
      ∃ start fls, headOf ch true input = .complete start fls ah ∧
        decodeHead start fls = some (rl, fs) := by
  sorry

/-- A head that decodes also frames, with the same request-line and fields, and
frames no other way (`headFrames` in the spec). -/
theorem headFrames_iff_of_decodes (ch : Choices) (h : StrictServer ch) (input : Bytes)
    (rl : RequestLine) (fs : List Field) (ah : Bytes) (hd : headDecodes ch input rl fs ah)
    (rl' : RequestLine) (fs' : List Field) (ah' : Bytes) :
    headFrames ch input rl' fs' ah' ↔ rl' = rl ∧ fs' = fs ∧ ah' = ah := by
  sorry

/-- The framing errors with an exact status: 400 (RFC 9112 6.3 items 4 and 5). -/
def framingExact : FramingError → Bool
  | .teNotChunkedFinal | .invalidContentLength | .invalidTransferEncoding => true
  | _ => false

/-- http or https absolute-form with userinfo (RFC 9110 4.2.4). -/
def targetUserinfoB : Target → Bool
  | .absolute u =>
    u.isHttpOrHttps &&
      match u.authority with
      | some a => a.userinfo.isSome
      | none => false
  | _ => false

/-- The first error of a complete head, in the order of the table of choices,
or the decoded request-line, fields and body kind. `tooLarge`: the header
section is over the server's limits. -/
def judgeHead (cfg : DecoderConfig) (tooLarge : Bool) (start : Bytes) (fls : List Bytes) :
    Except RequestError (RequestLine × List Field × BodyKind) :=
  let ch := cfg.choices
  let lim := cfg.limits
  -- errors with an exact status
  if targetLongB lim.maxTarget start then .error .targetTooLong
  else if !start.isEmpty && fls.any wsColonLine then .error .wsBeforeColon
  else if !start.isEmpty && hasFoldB fls then .error .obsFold
  else
    match decodeHead start fls with
    | none =>
      if tooLarge then .error .headerTooLarge
      else if (parseRequestLine start).isNone then .error .badRequestLine
      else .error .malformed
    | some (rl, fs) =>
      let fr := framingF ch ⟨true, [], 0, fs⟩
      if !hostOkB rl.version fs then .error .host
      else if (match fr with | .error e => framingExact e | .ok _ => false) then
        (match fr with | .error e => .error (.framing e) | .ok _ => .error .malformed)
      -- the size limits
      else if tooLarge then .error .headerTooLarge
      else
        match fr with
        -- the other mandatory errors
        | .error e => .error (.framing e)
        | .ok kind =>
          if (match rl.target with | .authority _ p => !connectPortValidB p | _ => false) then
            .error .connectPort
          else if (match rl.target with | .absolute u => !httpHostOkB u | _ => false) then
            .error .httpEmptyHost
          -- errors a server may answer, and this one does (RFC 9110 15.6.6, 4.2.4,
          -- 15.5.14; RFC 9112 3, 6.1, 7.1, 7.2)
          else if rl.version.major != 1 then .error .versionNotSupported
          else if decide (rl.method.length > lim.maxMethod) then .error .methodTooLong
          else if targetUserinfoB rl.target then .error .userinfo
          else if chunkedHasParamsB fs then .error .chunkedParams
          else if compressionHasParamsB fs then .error .compressionParams
          else if (codingsOf kind).any (fun tc => !cfg.understood tc) then .error .unknownCoding
          else if (match kind with | .length n => decide (n > ch.maxContent) | _ => false) then
            .error .contentTooLarge
          else .ok (rl, fs, kind)

/-! ## Delivery -/

/-- The request head as delivered (`Delivers` in the spec; the simplest delivery
it allows): the fields as received, each line kept, in order. For an
absolute-form target the received Host lines are dropped: the host information
is the target's (RFC 9112 3.2.2), carried in `hostInfo`. -/
def deliverRequest (rl : RequestLine) (fs : List Field) (kind : BodyKind) : Request :=
  let headers :=
    match rl.target with
    | .absolute _ => fs.filter (fun f => !ciEq f.name (str "Host"))
    | _ => fs
  ⟨rl.method, rl.target, rl.version, headers, [], codingsOf kind, [], hostInfoOf rl.target fs⟩

/-- At most one content event: all the content in, if any. -/
def contentEvents (c : Bytes) : List Event := if c.isEmpty then [] else [.content c]

/-- The server's limits on a body. -/
def bodyLimits (cfg : DecoderConfig) : BodyLimits :=
  ⟨cfg.choices.maxContent, cfg.limits.maxTrailer, cfg.limits.maxFieldLine⟩

/-- The body of a request after its head event, by kind (RFC 9112 6.3). -/
def requestBody (cfg : DecoderConfig) (head : Event) (kind : BodyKind) (ah : Bytes) : Report :=
  match kind with
  | .length n =>
    if n == 0 then ⟨[head], some (.next ah)⟩
    else if n ≤ ah.length then
      ⟨[head, .content (ah.take n), .endBody []], some (.next (ah.drop n))⟩
    else ⟨head :: contentEvents ah, none⟩
  | .chunked _ =>
    match chunkedRun (some (bodyLimits cfg)) ah with
    | .done c ts rest => ⟨head :: contentEvents c ++ [.endBody ts], some (.next rest)⟩
    | .more c => ⟨head :: contentEvents c, none⟩
    | .broken c e => ⟨head :: contentEvents c ++ [.brokenBody e], some .close⟩
  | _ => ⟨[head], some (.next ah)⟩

/-! ## The report on octets read with the connection open -/

/-- The report on `p`, read from the first octet of a request, connection open. -/
def requestOpen (cfg : DecoderConfig) (p : Bytes) : Report :=
  let ch := cfg.choices
  let tooLarge := headerTooLargeB cfg.limits ch p
  let rejected (e : RequestError) : Report := ⟨[.rejectedHead e (methodRead ch p)], some .close⟩
  match headOf ch true p with
  | .complete start fls ah =>
    match judgeHead cfg tooLarge start fls with
    | .error e => rejected e
    | .ok (rl, fs, kind) =>
      requestBody cfg (.requestHead (deliverRequest rl fs kind) kind) kind ah
  | unfinished =>
    if targetTooLongB cfg.limits ch p then rejected .targetTooLong
    else if tooLarge then
      if wsBeforeColonB ch p then rejected .wsBeforeColon else rejected .headerTooLarge
    else
      match unfinished with
      | .inStart tail =>
        if methodLongPartialB cfg.limits.maxMethod tail then rejected .methodTooLong
        else if startLineOverB tail then rejected .badRequestLine
        else ⟨[], none⟩
      | _ => ⟨[], none⟩

/-- The report when the stream ends after `p` and `requestOpen` was still
waiting (RFC 9112 8): the request is incomplete. An error with an exact status
that the octets already make certain is still answered with it. -/
def requestEnd (cfg : DecoderConfig) (p : Bytes) : Report :=
  let ch := cfg.choices
  let open_ := requestOpen cfg p
  match open_.events with
  | [] =>
    if targetTooLongB cfg.limits ch p then ⟨[.rejectedHead .targetTooLong (methodRead ch p)], some .close⟩
    else if wsBeforeColonB ch p then ⟨[.rejectedHead .wsBeforeColon (methodRead ch p)], some .close⟩
    else ⟨[], some .close⟩
  | evs => ⟨evs, some .close⟩

/-- What follows a message that ended before `more`: the octets after it. -/
def afterAppend (more : Bytes) : After → After
  | .next r => .next (r ++ more)
  | .tunnel r => .tunnel (r ++ more)
  | .switched r => .switched (r ++ more)
  | .close => .close

/-! ## The reports are the ones the spec allows -/

/-- What the server decoder needs of its configuration: the strict profile, and
that chunked is understood. Limits and `maxContent` are free. -/
structure ServerConfig (cfg : DecoderConfig) : Prop where
  strict : StrictServer cfg.choices
  chunked : ∀ tc, isChunked tc = true → tc.params = [] → cfg.understood tc = true

/-- Each report is right. One that waits: for its octets, while the connection is
open. One that ends the request: for its octets, however the stream then ends.
One that stops and closes: for the octets read when it stopped (`seen`, which
are all of `p` except when a body error was known before the last of them),
however the stream then ends; and it is the report on those octets. -/
theorem requestOpen_ok (cfg : DecoderConfig) (h : ServerConfig cfg) (p : Bytes) :
    match (requestOpen cfg p).stop with
    | none => RequestReportOk cfg p .open (requestOpen cfg p)
    | some .close => ∃ seen, seen <+: p ∧ requestOpen cfg seen = requestOpen cfg p ∧
        ∀ conn, RequestReportOk cfg seen conn (requestOpen cfg p)
    | some _ => ∀ conn, RequestReportOk cfg p conn (requestOpen cfg p) := by
  sorry

/-- The report at the end of the stream is right. -/
theorem requestEnd_ok (cfg : DecoderConfig) (h : ServerConfig cfg) (p : Bytes) (conn : ConnEnd)
    (hc : conn ≠ .open) (hw : (requestOpen cfg p).stop = none) :
    RequestReportOk cfg p conn (requestEnd cfg p) := by
  sorry

/-- A request that ended stays the same request when more octets follow: they
are what comes after it. -/
theorem requestOpen_next_append (cfg : DecoderConfig) (p more rest : Bytes)
    (h : (requestOpen cfg p).stop = some (.next rest)) :
    requestOpen cfg (p ++ more) = ⟨(requestOpen cfg p).events, some (.next (rest ++ more))⟩ := by
  sorry

/-- Reading more octets of an unfinished request only adds events; content may
be cut differently. -/
theorem requestOpen_grows (cfg : DecoderConfig) (p more : Bytes)
    (h : (requestOpen cfg p).stop = none) :
    EventsGrow (requestOpen cfg p).events (requestOpen cfg (p ++ more)).events := by
  sorry

theorem requestEnd_grows (cfg : DecoderConfig) (p : Bytes) (h : (requestOpen cfg p).stop = none) :
    EventsGrow (requestOpen cfg p).events (requestEnd cfg p).events := by
  sorry

end Http1Spec.Ref
