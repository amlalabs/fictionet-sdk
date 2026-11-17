import Http1Reference.SendCheck
import Http1Reference.ChunkLine

/-!
# The reference encoder (RFC 9112 2-7; RFC 9110 5-10)

`refEnc` writes a message as its head, its content piece by piece, and its end.
It decides the sender rules: `request` and `response` check every rule that the
head settles and refuse a head that breaks one; the rules that depend on the
content or on the trailer fields are checked where those arrive (`content`,
`finish`), from what the head left in the state. A refused call writes nothing.

What it writes: the start-line, each field as `name: value`, the empty line;
content under Content-Length as it is; content under a final chunked coding as
one chunk per piece, size in hex with no extension, then `0`, the trailer
fields and the empty line (RFC 9112 7.1).
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-- What the encoder keeps between a head and the end of its message. -/
structure EncState where
  /-- Content octets still owed under Content-Length; `none` when the body is
  chunked or runs to the close. -/
  remaining : Option Nat
  /-- The final coding is chunked: each piece is written as a chunk, and the
  message ends with a last-chunk and trailer section. -/
  chunked : Bool
  /-- The message may carry content (not TRACE, not 205, not OPTIONS without a
  valid Content-Type). -/
  allowContent : Bool
  /-- The message must carry content (it holds a 100-continue expectation). -/
  needContent : Bool
  /-- Some content was written. -/
  sawContent : Bool
  /-- The trailer fields the message may end with, by every rule that looks at
  them. -/
  trailersOk : List Field → Bool

/-- One piece of content. -/
def encContent (st : EncState) (p : Bytes) : Option (Bytes × EncState) :=
  if p.isEmpty || !st.allowContent then none
  else
    match st.remaining with
    | some n =>
      if p.length ≤ n then some (p, { st with remaining := some (n - p.length), sawContent := true })
      else none
    | none =>
      some (if st.chunked then renderChunkSize p.length ++ CRLF ++ p ++ CRLF else p,
        { st with sawContent := true })

/-- The end of the body. -/
def encFinish (st : EncState) (trailers : List Field) : Option Bytes :=
  match st.remaining with
  | some n => if n == 0 && trailers.isEmpty then some [] else none
  | none =>
    if st.chunked && (!st.needContent || st.sawContent) && st.trailersOk trailers then
      some (renderChunkSize 0 ++ CRLF ++ joinLines (fieldLinesOf trailers) ++ CRLF)
    else none

/-- The state after a head of this kind, `none` when the head is the whole
message. -/
def encStateFor (kind : BodyKind) (allowContent needContent : Bool)
    (trailersOk : List Field → Bool) : Option EncState :=
  if headOnly kind then none
  else
    some {
      remaining := match kind with | .length n => some n | _ => none
      chunked := match kind with | .chunked _ => true | _ => false
      allowContent, needContent, sawContent := false, trailersOk }

/-! ## Requests -/

/-- RFC 9112 3.2.1 - 3.2.4: the request-target is the one derived from the
target URI. -/
def requestTargetB (ctx : ClientSendCtx) (r : Request) : Bool :=
  match r.target with
  | .authority h p =>
    r.method == str "CONNECT" && connectPortValidB p &&
      (match ctx.targetUri.authority with
       | some a =>
         h == a.host &&
           (match a.port with
            | some ap =>
              if ap.isEmpty then
                defaultPortOf ctx.otherDefaultPort ctx.targetUri.scheme == some p
              else p == ap
            | none => defaultPortOf ctx.otherDefaultPort ctx.targetUri.scheme == some p)
       | none => false)
  | .asterisk => r.method == str "OPTIONS" && ctx.serverWide
  | .absolute u =>
    ctx.toProxy && r.method != str "CONNECT" && u == ctx.targetUri &&
      (!ctx.serverWide || (u.path.isEmpty && u.query.isNone)) &&
      (!u.isHttpOrHttps ||
        (match u.authority with
         | some a => a.userinfo.isNone && !a.host.isEmpty
         | none => false))
  | .origin p q =>
    !ctx.toProxy && r.method != str "CONNECT" && !ctx.serverWide &&
      p == (if ctx.targetUri.path.isEmpty then [bSlash] else ctx.targetUri.path) &&
      q == ctx.targetUri.query

/-- RFC 9110 9.3.8: nothing sensitive in a TRACE request. -/
def traceFieldB (ctx : ClientSendCtx) (f : Field) : Bool :=
  !ctx.sensitiveField f && !ciEq f.name (str "Authorization") &&
    !ciEq f.name (str "Proxy-Authorization") && !ciEq f.name (str "Cookie")

/-- The rules on a request that look at its trailer fields (RFC 9110 5.3, 6.5.1,
7.6.1, 9.3.8; RFC 9112 5). -/
def requestTrailersB (ctx : ClientSendCtx) (r : Request) (trailers : List Field) : Bool :=
  trailers.all sendFieldB && trailers.all knownFieldB &&
    noForbiddenRepeatsB (listBasedKnown ctx.listBased) (r.headers ++ trailers) &&
    trailers.all (fun f => !headerOnlyField f.name && ctx.trailerAllowed f.name) &&
    connectionOptionsOkB ctx.connectionSpecific ctx.endToEnd r.headers trailers &&
    (r.method != str "TRACE" || trailers.all (traceFieldB ctx))

/-- The OPTIONS request has a valid Content-Type (RFC 9110 9.3.7). -/
def contentTypeOkB (fs : List Field) : Bool :=
  match valuesOf fs (str "Content-Type") with
  | [v] => mediaTypeB v
  | _ => false

/-- A request may carry content: not TRACE (RFC 9110 9.3.8), and OPTIONS only
with a valid Content-Type (9.3.7). -/
def requestAllowsContentB (r : Request) : Bool :=
  r.method != str "TRACE" && (r.method != str "OPTIONS" || contentTypeOkB r.headers)

/-- Every rule of `RequestSendOk` that the head settles, for a request framed as
`kind`. -/
def requestHeadB (ctx : ClientSendCtx) (r : Request) (kind : BodyKind) : Bool :=
  let fs := r.headers
  let content := match kind with | .chunked _ => true | .length n => decide (n > 0) | _ => false
  -- RFC 9112 6.3: the kind is the one the fields frame
  (match framingF strictChoices ⟨true, [], 0, fs⟩ with
   | .ok k => k == kind
   | .error _ => false) &&
  -- RFC 9112 3; RFC 9110 2.5, 6.2
  requestLineValidB ⟨r.method, r.target, r.version⟩ &&
  (r.version == http11 || (r.version == http10 && ctx.serverRejectedHigherVersion)) &&
  absUriValidB ctx.targetUri && httpHostOkB ctx.targetUri &&
  -- RFC 9112 5; RFC 9110 2.2, 5.3
  fs.all sendFieldB && fs.all knownFieldB &&
  noForbiddenRepeatsB (listBasedKnown ctx.listBased) fs &&
  -- RFC 9112 3.2
  valuesOf fs (str "Host") == [ctx.targetUri.hostInfo] &&
  (!ctx.serverWide || r.method == str "OPTIONS") &&
  requestTargetB ctx r &&
  -- RFC 9112 6.1: Transfer-Encoding only to an HTTP/1.1 server, chunked once,
  -- no Content-Length with it; the codings left on the content
  (match kind with
   | .chunked _ =>
     ctx.peerIs11 && r.version.atLeast11 &&
       decide (countOf fs (str "Content-Length") = 0) &&
       (match combinedValue fs (str "Transfer-Encoding") with
        | some tv =>
          (match parseSenderTransferEncoding tv with
           | some tcs =>
             decide ((tcs.filter isChunked).length ≤ 1) && r.codings == tcs.dropLast
           | none => false)
        | none => false)
   | _ => r.codings == []) &&
  -- RFC 9110 9.3.6, 9.3.8, 9.3.7: CONNECT and TRACE carry no content
  (r.method != str "CONNECT" || (headOnly kind &&
    (combinedValue fs (str "Transfer-Encoding")).isNone)) &&
  (r.method != str "TRACE" || fs.all (traceFieldB ctx)) &&
  -- a Content-Length above 0 says content follows: it must be allowed
  (!(match kind with | .length n => decide (n > 0) | _ => false) || requestAllowsContentB r) &&
  -- RFC 9112 7.4; RFC 9110 7.8, 7.6.1; RFC 9112 9.3
  teFieldOkB fs &&
  (decide (countOf fs (str "Upgrade") = 0) || hasConnOptB fs (str "Upgrade")) &&
  connectionOptionsOkB ctx.connectionSpecific ctx.endToEnd fs [] &&
  (ctx.persistent || hasConnOptB fs (str "close")) &&
  -- RFC 9110 10.1.1
  (!hasExpect100B fs || content) &&
  (!ctx.waitsFor100 || hasExpect100B fs)

/-- The octets of a request head. -/
def requestHeadBytes (r : Request) : Bytes :=
  (RequestLine.mk r.method r.target r.version).render ++ CRLF ++
    joinLines (fieldLinesOf r.headers) ++ CRLF

def encRequest (ctx : ClientSendCtx) (r : Request) (kind : BodyKind) :
    Option (Bytes × Option EncState) :=
  if requestHeadB ctx r kind then
    some (requestHeadBytes r,
      encStateFor kind (requestAllowsContentB r) (hasExpect100B r.headers)
        (requestTrailersB ctx r))
  else none

/-! ## Responses -/

/-- The protocols of an Upgrade field that a 101 may name (RFC 9110 7.8). -/
def upgrade101B (ctx : ServerSendCtx) (fs : List Field) : Bool :=
  ctx.requestVersion.atLeast11 &&
    match upgradeListOf fs, upgradeListOf ctx.requestFields with
    | some ps, some cps =>
      !ps.isEmpty && pairwiseB ctx.layerBelow ps &&
        (ctx.method == str "OPTIONS" || ctx.honorsRequest ps) &&
        ps.all (fun p => cps.any (fun q => protocolMatchesB p q))
    | _, _ => false

/-- The protocols of an Upgrade field that a 426 names (RFC 9110 7.8, 15.5.22). -/
def upgrade426B (ctx : ServerSendCtx) (fs : List Field) : Bool :=
  match upgradeListOf fs with
  | some ps =>
    !ps.isEmpty && ps.all (fun p => ctx.upgradeAcceptable.any (fun a => protocolMatchesB p a)) &&
      ctx.upgradeAcceptable.all (fun a => ps.any (fun p => protocolMatchesB p a)) &&
      pairwiseB (fun p q => !ctx.prefers q p) ps
  | none => false

/-- Upgrade in any other response lists protocols in descending preference. -/
def upgradeOtherB (ctx : ServerSendCtx) (fs : List Field) : Bool :=
  match upgradeListOf fs with
  | some ps => pairwiseB (fun p q => !ctx.prefers q p) ps
  | none => true

/-- The rules on a response that look at its trailer fields. -/
def responseTrailersB (ctx : ServerSendCtx) (r : Response) (trailers : List Field) : Bool :=
  trailers.all sendFieldB && trailers.all knownFieldB &&
    noForbiddenRepeatsB (listBasedKnown ctx.listBased) (r.headers ++ trailers) &&
    trailers.all (fun f => !headerOnlyField f.name && ctx.trailerAllowed f.name) &&
    connectionOptionsOkB ctx.connectionSpecific ctx.endToEnd r.headers trailers &&
    (ctx.hasClock || decide (countOf trailers (str "Date") = 0))

/-- Every rule of `ResponseSendRecommended` that the head settles, for a
response framed as `kind`, after which the server closes when `closes`. -/
def responseHeadB (ctx : ServerSendCtx) (r : Response) (kind : BodyKind) (closes : Bool) : Bool :=
  let fs := r.headers
  let info := isInformational r.status
  let noBody := ctx.method == str "HEAD" || info || r.status == 204 || r.status == 304
  let connect2xx := ctx.method == str "CONNECT" && isSuccessful r.status
  let te := combinedValue fs (str "Transfer-Encoding")
  let hasCl := decide (countOf fs (str "Content-Length") > 0)
  let senderTcs := te.bind parseSenderTransferEncoding
  -- RFC 9112 6.3: the kind is the one the fields frame
  (match framingF strictChoices ⟨false, ctx.method, r.status, fs⟩ with
   | .ok k => k == kind
   | .error _ => false) &&
  -- RFC 9112 4; RFC 9110 15; RFC 9112 2.3
  decide (r.version.major ≤ 9) && decide (r.version.minor ≤ 9) && decide (r.status < 1000) &&
  reasonB r.reason && statusValid r.status &&
  (r.version == http11 ||
    (r.version == http10 && (ctx.requestVersion == http10 || ctx.clientNeedsDowngrade))) &&
  -- RFC 9112 5; RFC 9110 2.2, 5.3
  fs.all sendFieldB && fs.all knownFieldB &&
  noForbiddenRepeatsB (listBasedKnown ctx.listBased) fs &&
  -- RFC 9110 15.2
  (!info || ctx.requestVersion.atLeast11) &&
  -- RFC 9112 6.1, 7.4
  (te.isNone || (!info && r.status != 204 && !connect2xx && ctx.requestVersion.atLeast11 &&
    r.version.atLeast11 && !hasCl)) &&
  (match senderTcs with
   | some tcs =>
     decide ((tcs.filter isChunked).length ≤ 1) && tcs.all (acceptableCodingB ctx.requestFields)
   | none => true) &&
  -- RFC 9110 8.6
  (!hasCl || (!info && r.status != 204 && !connect2xx)) &&
  (match combinedValue fs (str "Content-Length") with
   | some v =>
     contentLengthValueB v &&
       (if ctx.method == str "HEAD" || r.status == 304 then ctx.getLength == some (decValue v)
        else match kind with
          | .length n => decValue v == n
          | _ => false)
   | none => true) &&
  -- RFC 9112 6.3 items 1 and 2; RFC 9110 15.3.6; the codings left on the content
  (if noBody || connect2xx then r.codings == some []
   else
     (match kind with
      | .chunked _ =>
        (match senderTcs with
         | some tcs => r.codings == some tcs.dropLast
         | none => false)
      | .untilClose _ =>
        closes &&
          (match te with
           | some _ =>
             (match senderTcs with
              | some tcs => r.codings == some tcs
              | none => false)
           | none => r.codings == some [])
      | .length n => r.codings == some [] && (r.status != 205 || n == 0)
      | _ => false)) &&
  -- RFC 9110 7.8
  (if r.status == 101 then upgrade101B ctx fs
   else if r.status == 426 then upgrade426B ctx fs
   else upgradeOtherB ctx fs) &&
  (decide (countOf fs (str "Upgrade") = 0) || hasConnOptB fs (str "Upgrade")) &&
  -- RFC 9110 7.6.1; RFC 9112 9.3, 9.6
  connectionOptionsOkB ctx.connectionSpecific ctx.endToEnd fs [] &&
  (ctx.persistent || info || hasConnOptB fs (str "close")) &&
  (!hasConnOptB fs (str "close") || closes) &&
  -- RFC 9110 6.6.1
  (!ctx.hasClock || !(decide (200 ≤ r.status) && decide (r.status ≤ 499)) ||
    decide (countOf fs (str "Date") ≥ 1)) &&
  (ctx.hasClock || decide (countOf fs (str "Date") = 0)) &&
  (match ctx.clockNow with
   | some now => (valuesOf fs (str "Date")).all (fun v => v == now.renderImf)
   | none => true) &&
  -- RFC 9110 10.1.1
  (!ctx.beforeContentRead || info || !closes || hasConnOptB fs (str "close"))

/-- The octets of a response head. -/
def responseHeadBytes (r : Response) : Bytes :=
  (StatusLine.mk r.version r.status r.reason).render ++ CRLF ++
    joinLines (fieldLinesOf r.headers) ++ CRLF

def encResponse (ctx : ServerSendCtx) (r : Response) (kind : BodyKind) (closes : Bool) :
    Option (Bytes × Option EncState) :=
  if responseHeadB ctx r kind closes then
    some (responseHeadBytes r,
      encStateFor kind (r.status != 205) false (responseTrailersB ctx r))
  else none

/-- The reference encoder. -/
def refEnc : Encoder EncState where
  request := encRequest
  response := encResponse
  content := encContent
  finish := encFinish

end Http1Spec.Ref
