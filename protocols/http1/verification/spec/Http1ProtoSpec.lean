/-!
# HTTP/1.1 messaging: the RFC 9112 rules, in Lean

## MUST and MUST NOT coverage

The table indexes the endpoint messaging scope described below. Each row
paraphrases the mandatory requirement and names its existing definition in
`Http1Spec`. Alternatives permitted by the RFC remain alternatives. Connection
requirements are indexed in the engine's `Http1EngineSpec.Connection` module.

| RFC section | Mandatory requirement | Definition |
| --- | --- | --- |
| 9112 2.2 | Parse messages as octets in an ASCII-compatible encoding. | `Bytes`, `RecvRequest`, `RecvResponse` |
| 9112 2.2 | Do not generate bare CR outside content; reject it or replace it with SP on receipt. | `RequestSendOk`, `ResponseSendOk`, `NormCR` |
| 9112 2.2 | Do not add CRLF before or after a request; any content CRLF counts toward its length. | `RequestSendOk`, `SendBody` |
| 9112 2.2 | Do not send whitespace between start-line and first field; reject or remove whitespace-prefixed lines there. | `SendFields`, `DropLeadingWs`, `RecvFieldSection` |
| 9112 3 | Answer an overlong request-target with 414. | `RequestErrorAt`, `ErrorStatusOk`, `ServerAllowed` |
| 9112 3.2 | Send Host in every HTTP/1.1 request, including absolute-form; use target authority without userinfo, or the empty value when absent. | `RequestSendOk` |
| 9112 3.2 | Answer missing HTTP/1.1 Host, multiple Host lines, or invalid Host with 400. | `HostOk`, `RequestErrorAt`, `ErrorStatusOk`, `ServerAllowed` |
| 9112 3.2.1 | Direct requests use path and query only; send slash for an empty path. | `RequestSendOk` |
| 9112 3.2.2 | A client addressing a proxy uses absolute-form. | `RequestSendOk` |
| 9112 3.2.2 | An origin server accepts absolute-form and uses its host information instead of Host. | `Target.Valid`, `hostInfoOf`, `RecvRequest` |
| 9112 3.2.3 | CONNECT sends only destination host and port, supplying the default port if omitted from the URI. | `Target.fitsMethod`, `RequestSendOk` |
| 9112 3.2.4 | Server-wide OPTIONS uses asterisk-form. | `Target.fitsMethod`, `RequestSendOk` |
| 9112 4 | Send the space after status-code even without a reason phrase. | `StatusLine.render`, `ResponseSendOk` |
| 9112 5.1 | Reject request field-name/colon whitespace with 400. | `RequestErrorAt`, `ErrorStatusOk`, `ServerAllowed` |
| 9112 5.2 | Do not generate obs-fold in endpoint messages. | `FieldLine`, `SendFields` |
| 9112 5.2 | A server rejects request obs-fold with 400 or replaces it with SP; a user agent replaces response obs-fold with SP. | `Unfold`, `RecvFieldSection`, `ServerAllowed`, `ClientAllowedUnder` |
| 9112 6.1 | Parse chunked; never apply it twice; use it last for transfer-coded requests. | `RecvChunked`, `ReadBody`, `RequestSendOk` |
| 9112 6.1 | Transfer-coded responses end in chunked or connection closure. | `ResponseSendOk` |
| 9112 6.1 | No Transfer-Encoding in 1xx, 204, or successful CONNECT responses. | `ResponseSendOk` |
| 9112 6.1 | Send Transfer-Encoding only with knowledge of HTTP/1.1 peer support; responses require an HTTP/1.1 request. | `RequestSendOk`, `ResponseSendOk` |
| 9112 6.1 | Close after responding to a request containing both Transfer-Encoding and Content-Length. | `closeRequired`, `AnswersError`, `RecvRequest` |
| 9112 6.1 | Treat HTTP/1.0 Transfer-Encoding as faulty framing and close after processing. | `closeRequired`, `RecvResponse` |
| 9112 6.2 | Do not send Content-Length with Transfer-Encoding. | `RequestSendOk`, `ResponseSendOk` |
| 9112 6.3 item 2 | Successful CONNECT switches to a tunnel; ignore its length and coding fields. | `Framing`, `ReadBody.tunnel`, `RecvResponse` |
| 9112 6.3 item 4 | Request Transfer-Encoding without final chunked requires 400 and closure. | `Framing`, `ErrorStatusOk`, `ErrorMustClose`, `AnswersError` |
| 9112 6.3 item 5 | Invalid Content-Length without Transfer-Encoding is unrecoverable, except a list of identical valid values. | `ContentLength`, `Framing`, `NormalizeContentLength` |
| 9112 6.3 item 5 | Such a request requires 400 and closure; a user agent closes and discards such a response. | `ErrorStatusOk`, `ErrorMustClose`, `AnswersError`, `ClientAllowedUnder` |
| 9112 6.3 item 5; 9110 8.6 | A recipient that rejects a list of identical Content-Length values treats it as that unrecoverable error: 400 and closure for a request, closure and discard for a response. | `RepeatedClChoice`, `Framing`, `ErrorStatusOk`, `ErrorMustClose`, `ErrorExactStatus`, `ClientAllowedUnder` |
| 9112 6.3 item 6 | Short fixed-length messages are incomplete and require closure. | `ReadBody.length`, `ClientAllowedUnder` |
| 9112 6.3 | Requests with content use valid Content-Length or chunked; chunked requires known HTTP/1.1 support. | `RequestSendOk` |
| 9112 6, 6.2, 6.3 | A request with Transfer-Encoding ends in chunked; no empty Transfer-Encoding. | `RequestSendOk` |
| 9112 7.1 | Parse and decode chunked; hexadecimal chunk sizes cannot overflow or lose precision. | `ChunkSizeLine`, `hexValue`, `RecvChunked`, `ReadBody.chunked` |
| 9112 7.1.1 | Ignore unrecognized chunk extensions. | `ReadBody.chunked`, `ChunkedBody.content` |
| 9112 7.1.1 | (ought to) Limit the total length of chunk extensions received in a request; answer more with a 4xx. | `Limits.maxChunkExt`, `ChunkExtReceived`, `RequestError.chunkExtTooLarge`, `ErrorStatusOk`, `ServerAllowed` |
| 9112 7.1.2 | Retained trailers stay separate or are merged only as their field definitions explicitly permit. | `FieldsDelivered`, `TrailerPartition` |
| 9112 7.4 | Do not name chunked in TE; accompany TE with a TE connection option. | `RequestSendOk` |
| 9112 8 | A client records premature closure or failed chunked decoding as incomplete. | `ClientAllowedUnder` |
| 9112 6.3, 7.1, 8 | Content reported before completion or failure comes from the received body prefix, with chunk metadata removed. | `ChunkContentPrefix`, `BodyContentPrefix`, `RequestContentPrefix`, `ResponseContentPrefix`, `Interface.RequestBodyOk`, `Interface.ResponseReportOk` |
| 9110 2.2 | Do not generate elements that violate their grammar or syntax reserved for another role. | `RequestSendOk`, `ResponseSendOk`, `KnownFieldsGrammar` |
| 9110 2.3 | Parse and process element lengths at least as long as those generated for the same elements in other messages. | `SectionWithin`, `ChunkedSend`, `ClientSendCtx.ownLimits`, `ServerSendCtx.ownLimits`, `RequestSendOk`, `ResponseSendOk`: a field line, header section or trailer section is generated only within the endpoint's own `Limits`. A server holds everything within them (`RequestErrorAt`). GAP: a client may give up on a response head within them (`ClientOutcome.abort`). |
| 9110 4.2.1, 4.2.2 | Do not generate or accept http or https targets with empty hosts. | `AbsUri.httpHostOk`, `RequestSendOk`, `ReconstructedTarget` |
| 9110 4.2.2 | A client secures its requests for an https resource before they are communicated, and accepts only secured responses to them. | `ClientSendCtx.secured`, `RequestSendOk` |
| 9110 4.2.4 | Do not generate userinfo in http or https request targets. | `RequestSendOk` |
| 9110 5.3 | Do not repeat field lines unless the field permits list recombination, with the Set-Cookie exception. | `NoForbiddenRepeats` |
| 9110 5.3 | Do not apply a request before its complete header section. | `HeadSplit`, `RecvRequestHead`, `ServerAllowed` |
| 9110 5.4 | Oversized request fields require an appropriate 4xx response. | `RequestErrorAt`, `ErrorStatusOk`, `ServerAllowed` |
| 9110 5.5 | Exclude leading and trailing whitespace from parsed values; reject or replace CR, LF and NUL with SP. | `RecvFieldLine`, `RecvFieldValue`, `NormCR` |
| 9110 5.6.1.1 | Send no empty list elements. | `SenderList`, `KnownFieldsGrammar` |
| 9110 5.6.1.2 | Parse and ignore empty list elements without counting them. | `RecipientList`, `RecipientListTail` |
| 9110 5.6.3 | Do not generate BWS; parse and remove received BWS. | `TransferCodingParseB`, `ChunkExtItem`, `SenderTransferEncoding`, `ChunkedStrict` |
| 9110 5.6.4 | Interpret quoted-pair as the octet after the backslash. | `QuotedBody.pair`, `QuotedString` |
| 9110 5.6.7 | Receive all three HTTP-date formats; send only IMF-fixdate without additional whitespace. | `HttpDateRecv`, `ImfFixdate`, `KnownFieldsGrammar` |
| 9110 5.6.7 | Interpret an RFC 850 date more than fifty years ahead as the most recent matching year in the past. | `HttpDateRecv` |
| 9110 6.2 | A client or server sends only a version to which it conforms. | `RequestSendOk`, `ResponseSendOk` |
| 9110 6.5.1 | Do not merge trailers unless the field definition permits and defines merging. | `FieldsDelivered` |
| 9110 6.5.1 | Generate trailers only when their field definitions permit trailers. | `headerOnlyField`, `RequestSendOk`, `ResponseSendOk` |
| 9110 6.6.1 | Origins with clocks send Date in 2xx, 3xx and 4xx; origins without clocks do not send Date. | `ResponseSendOk` |
| 9110 7.1 | Authority-form is restricted to CONNECT and asterisk-form to OPTIONS. | `Target.fitsMethod` |
| 9110 7.2 | A user agent generates Host. | `RequestSendOk` |
| 9110 7.4 | Unless the connection is from a trusted gateway, reject requests failing the target URI's scheme requirements, including https requests without a connection secured by a certificate valid for that origin. | `TargetContext`, `MisdirectedAt`, `RequestError.misdirected`, `RequestErrorAt`, `ServerAllowed` |
| 9110 7.6.1 | Name connection-specific fields in Connection; never name end-to-end fields as connection options. | `ConnectionOptionsOk` |
| 9110 7.8 | A 101 names offered protocols in Upgrade and orders switched layers from lower to higher. | `ResponseSendOk`, `ProtocolMatches` |
| 9110 7.8 | A 426 names acceptable protocols in descending preference. | `ResponseSendOk` |
| 9110 7.8 | Switch only if the new protocol honors the request semantics. | `ResponseSendOk` |
| 9110 7.8 | Upgrade requires its Connection option; ignore Upgrade in HTTP/1.0 requests. | `RequestSendOk`, `ResponseSendOk` |
| 9110 8.6 | HEAD and 304 Content-Length must equal the corresponding GET representation length. | `ResponseSendOk` |
| 9110 8.6 | No Content-Length in 1xx, 204 or successful CONNECT responses. | `ResponseSendOk` |
| 9110 8.6 | Decimal lengths cannot overflow or lose precision. | `decValue`, `ContentLength` |
| 9110 9.3.2 | Never send content in a response to HEAD. | `ResponseSendOk`; recipient framing: `Framing`, `ReadBody.none` |
| 9110 9.3.6 | Always send a nonempty valid CONNECT port; successful CONNECT ignores framing fields. | `connectPortValid`, `RequestSendOk`, `Framing` |
| 9110 9.3.6 | Reject a CONNECT target with an empty or invalid port, typically with 400. | `RequestError.connectPort`, `RequestErrorAt`, `ErrorStatusOk`, `ServerAllowed`; the recommended 400 is `RecommendedAnswer` |
| 9110 9.3.7 | OPTIONS with content includes valid Content-Type. | `RequestSendOk` |
| 9110 9.3.8 | TRACE carries neither sensitive fields nor content. | `RequestSendOk` |
| 9110 10.1.1 | No 100-continue without content; a client waiting for 100 sends that expectation. | `RequestSendOk` |
| 9110 10.1.1 | Ignore HTTP/1.0 expectations. | `ServerAllowed` |
| 9110 10.1.1 | After 100, ultimately send a final response once content is processed unless the connection closes. | engine `HttpSpec.FinalLive`; message prefixes use `Progress`, `ServerAllowed` |
| 9110 10.1.1 | An origin sends an immediate final response or 100; it does not wait for content before 100. | `ServerAllowed`, `Progress` |
| 9110 10.1.4, 12.4.2 | No chunked in TE; include its Connection option; generate at most three fractional quality digits. | `RequestSendOk`, `QValue` |
| 9110 15 | Understand status classes and treat an unknown valid status as its class's x00. | `StatusTreatment` |
| 9110 15.2.2, 15.5.22 | 101 and 426 include Upgrade. | `ResponseSendOk` |
| 9110 15.3.6 | Do not generate content in a 205 response. | `ResponseSendOk` |
| 9110 9.3.4 | No validator field in a successful response to PUT unless the representation was saved unchanged. | `ServerSendCtx.putSavedUnchanged`, `ResponseSendOk` |
| 9110 15.3.7, 15.4.5 | A 206 and a 304 carry Date, Cache-Control, ETag, Expires, Content-Location and Vary when the 200 would; a 206 without If-Range carries the 200's representation header fields. | `sameAsIn200`, `representationHeaderKnown`, `ServerSendCtx.fieldsIn200`, `ResponseSendOk` |
| 9110 15.3.7.1 | A single-part 206 carries Content-Range describing the enclosed range. | `ContentRangeValue`, `ResponseSendOk` |
| 9110 15.3.7.2 | A multipart 206 has Content-Type multipart/byteranges with its boundary and no Content-Range in the header section; never for a single-range request. | `isMultipartByteranges`, `ServerSendCtx.boundaryParam`, `ResponseSendOk` |
| 9110 15.5.2 | A 401 carries WWW-Authenticate with a challenge applicable to the target resource. | `ServerSendCtx.challengeApplies`, `ResponseSendOk` |
| 9110 15.5.6 | A 405 carries Allow listing the target resource's supported methods. | `ServerSendCtx.allowedMethods`, `ResponseSendOk` |
| 9110 10.2.1, 14.4 | Allow and Content-Range match their grammars; no invalid Content-Range. | `KnownFieldsGrammar`, `ContentRangeValue`, `ContentRange.Valid` |
| 5322 3.3 via 9110 5.6.7 | Calendar dates, weekday and time-of-day are semantically valid. | `HttpDate.Valid` |

RFC 3986 and RFC 5234 supply the grammar, rather than additional uppercase
MUST requirements in this scope. Registration, forwarding,
caching, resource execution and TLS authentication duties remain with the
owners identified in the scope below; this table does not claim their proofs.

This file states RFC 9112 (HTTP/1.1) and the parts of RFC 9110 (HTTP
Semantics) that RFC 9112's wire format uses, together with the RFC 3986 URI
grammar and the RFC 5234 core rules those grammars are built from. It is
written from the RFC text alone and refers to no implementation.

What it states:

* Every grammar rule RFC 9112 uses, as a set of byte strings (`Lang`), with
  the decoded value of every field (`render` plus `Valid`, or a relation
  between bytes and value): HTTP-version, request-line with all four
  request-target forms, status-line, field lines, field values, the list
  syntax for senders and for recipients, tokens, quoted strings,
  transfer-coding and its parameters, TE with weights, Connection, Upgrade,
  Host, Content-Length, Transfer-Encoding, Trailer, Content-Type, Expect, Date (HTTP-date in all
  three formats, RFC 9110 5.6.7), and the chunked coding with chunk extensions
  and trailer section.
* What a recipient does with received bytes (`ServerAllowed`,
  `ClientAllowed`): the meaning it must deliver for a valid message, the
  choices the RFC lets it make (`Choices`), and the exact required error
  (status code, close, discard, incomplete) for every input the RFC gives an
  error rule for. The message body length follows RFC 9112 Section 6.3 rule
  by rule.
* What a sender must produce (`RequestSendOk`, `ResponseSendOk`): the MUST
  and MUST NOT messaging obligations in this endpoint scope, including the Expect
  rules for clients (RFC 9110 10.1.1) and the Date rules for an origin server
  (RFC 9110 6.6.1). `RequestSendRecommended` and `ResponseSendRecommended` add
  the SHOULDs: sparing whitespace and quoting (RFC 9110 5.6.3, 5.6.4), Host
  first (7.2), "close" when the sender intends to close (RFC 9112 9.6),
  Content-Length where the RFC prefers it (RFC 9112 6.3; RFC 9110 8.6), no
  content in GET, HEAD and DELETE (9.3.1, 9.3.2, 9.3.5), delimited responses
  (RFC 9112 6.3), the GET fields in a response to HEAD (9.3.2), Date from the
  clock (6.6.1), and closure announced before the content was read (10.1.1).
  The encoder is held to them (`Interface.CodecObligations`).
* Expect: 100-continue on the server (RFC 9110 10.1.1): the interim 100
  (Continue) response (`ServerOutcome.continue100`), a final response sent
  before the content (`ServerOutcome.respondEarly`), the rule that an origin
  server does not wait for the content before answering an HTTP/1.1 request
  that expects 100-continue, and that an HTTP/1.0 request's expectation is
  ignored. Which of these the server has already done for the current request
  is `Progress`.
* The engine's connection rules (`ClientTraceOk`, `ServerTraceOk`): association of
  responses to requests, persistence, "close", pipelining order, parallel
  processing of pipelined requests only for safe methods, the switch
  to another protocol after 101 and to a tunnel after a 2xx to CONNECT,
  interim responses only before the final one, and 100 (Continue) before 101
  when Expect: 100-continue came with Upgrade.
* Target URI reconstruction, including configured schemes and default
  authorities (`ReconstructedTarget`, RFC 9112 3.3).
* Transport closure (RFC 9112 9.5), without losing the mandatory response,
  discard or incomplete-recording action once the corresponding received
  condition is known. HTTP over TLS actions are stated in `TlsTraceOk`.

Requirement levels. `ServerAllowed`/`ClientAllowed` and the `...SendOk`
predicates hold the MUST-level rules plus the RFC's explicit choices.
Where the RFC names an error status only with SHOULD (400 for a malformed
request, 501 for an unknown transfer coding, 501 for a too-long method, 400
for an invalid request-line, an error for userinfo in an http(s) target, close after a
request that does not match the grammar), `ServerRecommended` adds it on top.

Scope: a Fictionet HTTP/1.1 user agent (client) and origin server, as a
stock client or server uses them.

Left out, with reasons:

* Rules addressed only to intermediaries (proxies, gateways, tunnels,
  caches): forwarding, Via, rewriting Host and request-targets, 502
  responses, removing hop-by-hop fields, absolute-form to asterisk-form
  rewriting (RFC 9112 3.2.2, 3.2.4, 5.1 last sentence, 5.2 proxy paragraph,
  6.3 item 3 last sentence, 9.3.2 last paragraph; RFC 9110 7.6). Reason: a
  Fictionet stack here acts as user agent or origin server, never as an
  intermediary.
* The message/http and application/http media types (RFC 9112 10). These
  are encapsulated content formats, not this endpoint connection's wire
  format. The message/http exception allowing obs-fold is identified in 5.2.
* The compression algorithms behind the gzip, deflate and compress transfer
  codings (RFC 9112 7.2, defined in RFC 1950, 1951, 1952 and RFC 9110
  8.4.1). Their names are recognized as codings; decoding them is a separate
  algorithm spec. A recipient here exposes the remaining codings with the
  still-coded content.
* TLS record cryptography and handshake algorithms. These are defined by TLS,
  not RFC 9112. HTTP application-data and closure-alert obligations are stated
  in `TlsTraceOk`; `ConnEnd` supplies the resulting clean or erroneous close.
* Additional implementation-specific recovery policies (RFC 9110 2.4). That
  section permits recovery without specifying a correction relation. These
  predicates state strict handling and the explicit recoveries defined here;
  they do not claim to enumerate every such implementation-specific policy.
  Mandatory error rules constrain the received bytes, independently of recovery.
* Field semantics that do not govern framing, connection control, message
  flow or framing and control field generation (content negotiation, caching, User-Agent, the content of Set-Cookie, ...). Reason:
  RFC 9110 semantics of the content, not of the HTTP/1.1 exchange. Which
  fields a recipient may combine (RFC 9110 5.3, Set-Cookie never) and which
  fields are connection-specific or end-to-end (RFC 9110 7.6.1) are stated,
  with the definitions this spec does not know supplied by the caller.
* Date rules for caches and intermediaries (RFC 9110 6.6.1: a recipient that
  caches or forwards a response appends a Date). Reason: as for intermediaries
  above. Interpreting a received Date is the application's: the HTTP/1.1
  recipient delivers the field value as received; `HttpDateRecv` states how
  a recipient that parses it must read all three formats.
* The client's timing and retry SHOULDs for Expect (RFC 9110 10.1.1: not
  waiting "for an indefinite period" for 100; repeating a request without the
  expectation after 417). These concern application scheduling and issuing
  new requests, beyond the message relation. The MUST-level client rules are
  stated. Connection traces describe finite prefixes, not liveness guarantees.
-/

namespace Http1Spec

/-! ## Bytes -/

abbrev Byte := UInt8
abbrev Bytes := List UInt8

def chr (c : Char) : Byte := c.toNat.toUInt8
def str (s : String) : Bytes := s.toList.map chr

def bSP : Byte := 0x20
def bHTAB : Byte := 0x09
def bCR : Byte := 0x0D
def bLF : Byte := 0x0A
def bVT : Byte := 0x0B
def bFF : Byte := 0x0C
def bNUL : Byte := 0x00
def bDQUOTE : Byte := 0x22
def bBackslash : Byte := 0x5C
def bColon : Byte := 0x3A
def bComma : Byte := 0x2C
def bSemi : Byte := 0x3B
def bEq : Byte := 0x3D
def bSlash : Byte := 0x2F
def bQuestion : Byte := 0x3F
def bAt : Byte := 0x40
def bPercent : Byte := 0x25
def bDot : Byte := 0x2E
def bStar : Byte := 0x2A
def bZero : Byte := 0x30
def bLBracket : Byte := 0x5B
def bRBracket : Byte := 0x5D

def CRLF : Bytes := [bCR, bLF]

/-- Concatenation of a list of byte strings. -/
def concat (xs : List Bytes) : Bytes := xs.foldr (· ++ ·) []

/-- Each line followed by CRLF. -/
def joinLines (ls : List Bytes) : Bytes := ls.foldr (fun l acc => l ++ CRLF ++ acc) []

/-- Two lists related elementwise. -/
inductive Each2 {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | nil : Each2 r [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      r a b → Each2 r as bs → Each2 r (a :: as) (b :: bs)

/-! ## RFC 5234 Appendix B.1: core rules, as byte classes -/

/-- ALPHA = %x41-5A / %x61-7A -/
def isAlpha (x : Byte) : Bool := (0x41 ≤ x && x ≤ 0x5A) || (0x61 ≤ x && x ≤ 0x7A)
/-- DIGIT = %x30-39 -/
def isDigit (x : Byte) : Bool := 0x30 ≤ x && x ≤ 0x39
/-- HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F". ABNF quoted strings are
case-insensitive (RFC 5234 2.3), so a-f are included. -/
def isHexdig (x : Byte) : Bool :=
  isDigit x || (0x41 ≤ x && x ≤ 0x46) || (0x61 ≤ x && x ≤ 0x66)
/-- VCHAR = %x21-7E -/
def isVchar (x : Byte) : Bool := 0x21 ≤ x && x ≤ 0x7E
/-- obs-text = %x80-FF (RFC 9110 5.5). -/
def isObsText (x : Byte) : Bool := 0x80 ≤ x
/-- CTL = %x00-1F / %x7F -/
def isCtl (x : Byte) : Bool := x ≤ 0x1F || x == 0x7F
/-- SP / HTAB -/
def isWsp (x : Byte) : Bool := x == bSP || x == bHTAB

/-- ASCII lower-casing, for the case-insensitive comparisons the RFCs require. -/
def lowerByte (x : Byte) : Byte := if 0x41 ≤ x && x ≤ 0x5A then x + 0x20 else x
def lowerBytes (s : Bytes) : Bytes := s.map lowerByte
/-- Case-insensitive equality of ASCII strings. -/
def ciEq (a c : Bytes) : Bool := lowerBytes a == lowerBytes c

def digitVal (x : Byte) : Nat := x.toNat - 0x30
def hexDigitVal (x : Byte) : Nat :=
  if isDigit x then x.toNat - 0x30
  else if 0x41 ≤ x && x ≤ 0x46 then x.toNat - 0x41 + 10
  else x.toNat - 0x61 + 10
/-- Value of a decimal numeral, unbounded (RFC 9110 8.6: no overflow allowed). -/
def decValue (s : Bytes) : Nat := s.foldl (fun acc x => acc * 10 + digitVal x) 0
/-- Value of a hex numeral, unbounded (RFC 9112 7.1: no overflow allowed). -/
def hexValue (s : Bytes) : Nat := s.foldl (fun acc x => acc * 16 + hexDigitVal x) 0

/-! ## ABNF operators (RFC 5234 Section 3) over byte strings -/

/-- A grammar rule: the set of byte strings it matches. -/
abbrev Lang := Bytes → Prop

/-- One byte from a class. -/
def oneOf (p : Byte → Bool) : Lang := fun s => ∃ x, s = [x] ∧ p x = true
/-- Case-sensitive literal (`%s"..."` or `%x..`). -/
def lit (t : Bytes) : Lang := fun s => s = t
/-- Case-insensitive literal (`"..."`, RFC 5234 2.3). -/
def litCI (t : Bytes) : Lang := fun s => ciEq s t = true
/-- Concatenation. -/
def cat (p q : Lang) : Lang := fun s => ∃ x y, s = x ++ y ∧ p x ∧ q y
def cats : List Lang → Lang
  | [] => lit []
  | p :: ps => cat p (cats ps)
/-- Alternation. -/
def alt (p q : Lang) : Lang := fun s => p s ∨ q s
def alts : List Lang → Lang
  | [] => fun _ => False
  | p :: ps => alt p (alts ps)
/-- Exactly `n` repetitions. -/
def rep : Nat → Lang → Lang
  | 0, _ => lit []
  | n + 1, p => cat p (rep n p)
/-- `*rule` -/
def star (p : Lang) : Lang := fun s => ∃ n, rep n p s
/-- `m*rule` -/
def repMin (m : Nat) (p : Lang) : Lang := fun s => ∃ n, m ≤ n ∧ rep n p s
/-- `lo*hi rule` -/
def repRange (lo hi : Nat) (p : Lang) : Lang := fun s => ∃ n, lo ≤ n ∧ n ≤ hi ∧ rep n p s
/-- `[ rule ]` -/
def opt (p : Lang) : Lang := alt (lit []) p

def DIGIT : Lang := oneOf isDigit
def HEXDIG : Lang := oneOf isHexdig
def ALPHA : Lang := oneOf isAlpha

/-! ## RFC 9110 Section 5.6: common rules -/

/-- tchar = "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." / "^" /
"_" / "`" / "|" / "~" / DIGIT / ALPHA (RFC 9110 5.6.2). -/
def isTchar (x : Byte) : Bool := isDigit x || isAlpha x || (str "!#$%&'*+-.^_`|~").contains x
/-- token = 1*tchar (RFC 9110 5.6.2). -/
def token : Lang := repMin 1 (oneOf isTchar)

/-- OWS = *( SP / HTAB ) (RFC 9110 5.6.3). -/
def OWS : Lang := star (oneOf isWsp)
/-- RWS = 1*( SP / HTAB ) (RFC 9110 5.6.3). -/
def RWS : Lang := repMin 1 (oneOf isWsp)
/-- BWS = OWS (RFC 9110 5.6.3). A sender MUST NOT generate BWS; a recipient MUST
parse it and remove it. Sender rules use `lit []` where the grammar has BWS. -/
def BWS : Lang := OWS

/-- qdtext = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text (RFC 9110 5.6.4). -/
def isQdtext (x : Byte) : Bool :=
  x == bHTAB || x == bSP || x == 0x21 || (0x23 ≤ x && x ≤ 0x5B) || (0x5D ≤ x && x ≤ 0x7E) ||
    isObsText x
/-- The octet after "\" in quoted-pair: HTAB / SP / VCHAR / obs-text (RFC 9110 5.6.4). -/
def isQuotedPairChar (x : Byte) : Bool := x == bHTAB || x == bSP || isVchar x || isObsText x

/-- The inside of a quoted-string, `*( qdtext / quoted-pair )`, and its value:
a recipient MUST handle a quoted-pair as if it were replaced by the octet
following the backslash (RFC 9110 5.6.4). -/
inductive QuotedBody : Bytes → Bytes → Prop
  | nil : QuotedBody [] []
  | qdtext {x : Byte} {r v : Bytes} : isQdtext x = true → QuotedBody r v → QuotedBody (x :: r) (x :: v)
  | pair {x : Byte} {r v : Bytes} :
      isQuotedPairChar x = true → QuotedBody r v → QuotedBody (bBackslash :: x :: r) (x :: v)

/-- quoted-string = DQUOTE *( qdtext / quoted-pair ) DQUOTE, with its value
(RFC 9110 5.6.4). -/
def QuotedString (raw value : Bytes) : Prop :=
  ∃ body, raw = [bDQUOTE] ++ body ++ [bDQUOTE] ∧ QuotedBody body value

def quotedString : Lang := fun s => ∃ v, QuotedString s v

/-- `token / quoted-string`, with the value (a token stands for itself). -/
def TokenOrQuoted (raw value : Bytes) : Prop := (token raw ∧ value = raw) ∨ QuotedString raw value

/-! ### RFC 9110 5.6.1: lists -/

/-- `[ element ]`, with the element if present. -/
def OptElem (p : Lang) (s : Bytes) (e : Option Bytes) : Prop :=
  (s = [] ∧ e = none) ∨ (s ≠ [] ∧ p s ∧ e = some s)

inductive RecipientListTail (p : Lang) : Bytes → List Bytes → Prop
  | nil : RecipientListTail p [] []
  | cons {w1 w2 x rest : Bytes} {e : Option Bytes} {es : List Bytes} :
      OWS w1 → OWS w2 → OptElem p x e → RecipientListTail p rest es →
      RecipientListTail p (w1 ++ [bComma] ++ w2 ++ x ++ rest) (e.toList ++ es)

/-- What a recipient MUST accept for `#element` (RFC 9110 5.6.1.2):
`[ element ] *( OWS "," OWS [ element ] )`. `es` are the non-empty elements
in order; empty elements do not count. -/
def RecipientList (p : Lang) (s : Bytes) (es : List Bytes) : Prop :=
  ∃ x rest e es', s = x ++ rest ∧ OptElem p x e ∧ RecipientListTail p rest es' ∧
    es = e.toList ++ es'

inductive SenderListTail (p : Lang) : Bytes → List Bytes → Prop
  | nil : SenderListTail p [] []
  | cons {w1 w2 x rest : Bytes} {es : List Bytes} :
      OWS w1 → OWS w2 → p x → SenderListTail p rest es →
      SenderListTail p (w1 ++ [bComma] ++ w2 ++ x ++ rest) (x :: es)

/-- What a sender may generate for `1#element`: `element *( OWS "," OWS element )`
(RFC 9110 5.6.1.1: no empty elements). -/
def SenderList1 (p : Lang) (s : Bytes) (es : List Bytes) : Prop :=
  ∃ x rest es', s = x ++ rest ∧ p x ∧ SenderListTail p rest es' ∧ es = x :: es'

/-- What a sender may generate for `#element`: `[ 1#element ]` (RFC 9110 5.6.1.1). -/
def SenderList (p : Lang) (s : Bytes) (es : List Bytes) : Prop :=
  (s = [] ∧ es = []) ∨ SenderList1 p s es

/-! ### RFC 9110 5.5: field values -/

/-- field-vchar = VCHAR / obs-text -/
def isFieldVchar (x : Byte) : Bool := isVchar x || isObsText x
/-- field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ] -/
def fieldContent : Lang :=
  cat (oneOf isFieldVchar)
    (opt (cat (repMin 1 (oneOf (fun x => isWsp x || isFieldVchar x))) (oneOf isFieldVchar)))
/-- field-value = *field-content (RFC 9110 5.5). -/
def fieldValue : Lang := star fieldContent

/-- field-name = token (RFC 9110 5.1); names are case-insensitive. -/
def fieldName : Lang := token

/-- A field line: name and field line value. -/
structure Field where
  name : Bytes
  value : Bytes
deriving DecidableEq, Repr

/-- Field line values of the lines named `n` (case-insensitive), in order. -/
def valuesOf (fs : List Field) (n : Bytes) : List Bytes :=
  (fs.filter (fun f => ciEq f.name n)).map (·.value)

/-- Number of field lines named `n`. -/
def countOf (fs : List Field) (n : Bytes) : Nat := (valuesOf fs n).length

/-- The combined field value of a repeated field: the line values in order,
separated by a comma (RFC 9110 5.2). `none` when the field is absent. -/
def combinedValue (fs : List Field) (n : Bytes) : Option Bytes :=
  match valuesOf fs n with
  | [] => none
  | v :: vs => some (vs.foldl (fun acc w => acc ++ [bComma] ++ w) v)

/-- RFC 9110 5.3: a recipient MAY combine lines of the same name by appending each
later value to the first, separated by a comma and OWS. `JoinRel vs c`: `c` is
one such combination of `vs`. -/
inductive JoinRel : List Bytes → Bytes → Prop
  | one (v : Bytes) : JoinRel [v] v
  | more {v w c : Bytes} {rest : List Bytes} :
      OWS w → JoinRel rest c → JoinRel (v :: rest) (v ++ [bComma] ++ w ++ c)

/-- Fields whose definition allows several lines to be recombined as a
comma-separated list (RFC 9110 5.3: "at least one alternative of the field's
definition allows a comma-separated list"). Known to this spec:
Transfer-Encoding, Connection, TE, Upgrade and Expect are list-based; Host and
Content-Length are singletons, and so is Date (Date = HTTP-date, RFC 9110
6.6.1); Set-Cookie "cannot be combined into a single field value" (RFC 9110
5.3 note). Other fields: the caller says. -/
def listBasedKnown (other : Bytes → Bool) (n : Bytes) : Bool :=
  if ciEq n (str "Host") || ciEq n (str "Content-Length") || ciEq n (str "Set-Cookie") ||
      ciEq n (str "Date") || ciEq n (str "Content-Type") then false
  else if ciEq n (str "Transfer-Encoding") || ciEq n (str "Connection") || ciEq n (str "TE") ||
      ciEq n (str "Upgrade") || ciEq n (str "Expect") || ciEq n (str "Trailer") then true
  else other n

/-- Two field sections carry the same fields (RFC 9110 5.1, 5.3): names compare
case-insensitively and order between different names does not matter. Lines of
one name may be combined per 5.3 only "without changing the semantics of the
message", that is, only for a list-based field (`listBased`); the lines of any
other field are kept as received, in order. Names with `skip` are not compared. -/
def FieldsEquiv (listBased : Bytes → Bool) (skip : Bytes → Bool) (a d : List Field) : Prop :=
  ∀ n, skip n = false →
    (valuesOf a n = [] ↔ valuesOf d n = []) ∧
    (valuesOf a n ≠ [] →
      (listBased n = true → ∃ c, JoinRel (valuesOf a n) c ∧ JoinRel (valuesOf d n) c) ∧
      (listBased n = false → valuesOf d n = valuesOf a n))

/-! ### RFC 9110 10.1.4 and RFC 9112 6.1: transfer codings -/

structure TransferCoding where
  name : Bytes
  /-- Parameter names and values (values unquoted). -/
  params : List (Bytes × Bytes)
deriving DecidableEq, Repr

/-- transfer-parameter = token BWS "=" BWS ( token / quoted-string ). `bws` is what
may stand where the grammar has BWS: `BWS` for a recipient, `lit []` for a sender
(RFC 9110 5.6.3: a sender MUST NOT generate BWS). -/
def TransferParameter (bws : Lang) (s : Bytes) (nv : Bytes × Bytes) : Prop :=
  ∃ n w1 w2 raw v, s = n ++ w1 ++ [bEq] ++ w2 ++ raw ∧ token n ∧ bws w1 ∧ bws w2 ∧
    TokenOrQuoted raw v ∧ nv = (n, v)

inductive TransferParams (bws : Lang) : Bytes → List (Bytes × Bytes) → Prop
  | nil : TransferParams bws [] []
  | cons {w1 w2 x rest : Bytes} {nv : Bytes × Bytes} {ps : List (Bytes × Bytes)} :
      OWS w1 → OWS w2 → TransferParameter bws x nv → TransferParams bws rest ps →
      TransferParams bws (w1 ++ [bSemi] ++ w2 ++ x ++ rest) (nv :: ps)

/-- transfer-coding = token *( OWS ";" OWS transfer-parameter ) (RFC 9110 10.1.4). -/
def TransferCodingParseB (bws : Lang) (s : Bytes) (tc : TransferCoding) : Prop :=
  ∃ rest, s = tc.name ++ rest ∧ token tc.name ∧ TransferParams bws rest tc.params

/-- transfer-coding as a recipient parses it. -/
def TransferCodingParse (s : Bytes) (tc : TransferCoding) : Prop := TransferCodingParseB BWS s tc

def transferCoding : Lang := fun s => ∃ tc, TransferCodingParse s tc

def isChunked (tc : TransferCoding) : Bool := ciEq tc.name (str "chunked")

/-- Transfer-Encoding = #transfer-coding (RFC 9112 6.1), as a recipient parses the
combined field value: the codings in the order applied. -/
def TransferEncodingValue (s : Bytes) (tcs : List TransferCoding) : Prop :=
  ∃ raws, RecipientList transferCoding s raws ∧ Each2 TransferCodingParse raws tcs

/-- Chunked is the final coding (RFC 9112 6.3 item 4). -/
def chunkedFinal (tcs : List TransferCoding) : Bool :=
  match tcs.getLast? with
  | some tc => isChunked tc
  | none => false

/-- qvalue = ( "0" [ "." 0*3DIGIT ] ) / ( "1" [ "." 0*3("0") ] ), with its value in
thousandths (RFC 9110 12.4.2). -/
def QValue (s : Bytes) (q : Nat) : Prop :=
  (∃ f, (s = [chr '0'] ∧ f = [] ∨ s = [chr '0', bDot] ++ f) ∧ f.length ≤ 3 ∧
      f.all isDigit = true ∧ q = decValue (f ++ List.replicate (3 - f.length) bZero)) ∨
  (∃ f, (s = [chr '1'] ∧ f = [] ∨ s = [chr '1', bDot] ++ f) ∧ f.length ≤ 3 ∧
      f.all (· == bZero) = true ∧ q = 1000)

/-- weight = OWS ";" OWS "q=" qvalue (RFC 9110 12.4.2; "q=" is case-insensitive). -/
def Weight (s : Bytes) (q : Nat) : Prop :=
  ∃ w1 w2 qn qs, s = w1 ++ [bSemi] ++ w2 ++ qn ++ qs ∧ OWS w1 ∧ OWS w2 ∧
    litCI (str "q=") qn ∧ QValue qs q

inductive TEMember where
  | trailers
  | coding (tc : TransferCoding) (weight : Option Nat)
deriving DecidableEq, Repr

/-- t-codings = "trailers" / ( transfer-coding [ weight ] ) (RFC 9110 10.1.4). The
"q" parameter is the rank, not a coding parameter (RFC 9112 7.3, 7.4). -/
def TEMemberParseB (bws : Lang) (s : Bytes) (m : TEMember) : Prop :=
  (litCI (str "trailers") s ∧ m = .trailers) ∨
  (¬ litCI (str "trailers") s ∧
    ∃ c w tc q, s = c ++ w ∧ TransferCodingParseB bws c tc ∧
      (∀ p ∈ tc.params, ciEq p.1 (str "q") = false) ∧
      ((w = [] ∧ q = none) ∨ (∃ qv, Weight w qv ∧ q = some qv)) ∧ m = .coding tc q)

def TEMemberParse (s : Bytes) (m : TEMember) : Prop := TEMemberParseB BWS s m

/-- TE = #t-codings (RFC 9110 10.1.4), as a recipient parses it. -/
def TEValue (s : Bytes) (ms : List TEMember) : Prop :=
  ∃ raws, RecipientList (fun r => ∃ m, TEMemberParse r m) s raws ∧ Each2 TEMemberParse raws ms

/-- RFC 9110 6.5.1; RFC 9112 7.4: the request promises to preserve trailers. -/
def hasTeTrailers (fs : List Field) : Prop :=
  ∃ tv ms, combinedValue fs (str "TE") = some tv ∧ TEValue tv ms ∧ TEMember.trailers ∈ ms

/-- Connection = #connection-option; connection-option = token (RFC 9110 7.6.1). -/
def ConnectionValue (s : Bytes) (opts : List Bytes) : Prop := RecipientList token s opts

/-- protocol = protocol-name ["/" protocol-version] (RFC 9110 7.8). -/
def protocol : Lang := cat token (opt (cat (lit [bSlash]) token))

/-- Upgrade = #protocol (RFC 9110 7.8). -/
def UpgradeValue (s : Bytes) (ps : List Bytes) : Prop := RecipientList protocol s ps

/-- parameter = parameter-name "=" parameter-value; parameter-name = token;
parameter-value = ( token / quoted-string ) (RFC 9110 5.6.6). -/
def parameter : Lang := cats [token, lit [bEq], alt token quotedString]
/-- parameters = *( OWS ";" OWS [ parameter ] ) (RFC 9110 5.6.6). -/
def parameters : Lang := star (cats [OWS, lit [bSemi], OWS, opt parameter])

/-- Content-Type = media-type = type "/" subtype parameters (RFC 9110 8.3,
8.3.1). Both type and subtype are tokens. -/
def mediaType : Lang := cats [token, lit [bSlash], token, parameters]

/-- expectation = token [ "=" ( token / quoted-string ) parameters ]
(RFC 9110 10.1.1). -/
def expectation : Lang := cat token (opt (cats [lit [bEq], alt token quotedString, parameters]))

/-- The request carries the "100-continue" expectation: Expect = #expectation,
and the Expect field value is case-insensitive (RFC 9110 10.1.1). -/
def hasExpect100 (fields : List Field) : Prop :=
  ∃ v es, combinedValue fields (str "Expect") = some v ∧ RecipientList expectation v es ∧
    ∃ e ∈ es, ciEq e (str "100-continue") = true

/-- A member of the Expect field other than "100-continue" (RFC 9110 10.1.1: "A
server that receives an Expect field value containing a member other than
100-continue MAY respond with a 417 (Expectation Failed) status code"). -/
def hasOtherExpectation (fields : List Field) : Prop :=
  ∃ v es, combinedValue fields (str "Expect") = some v ∧ RecipientList expectation v es ∧
    ∃ e ∈ es, ciEq e (str "100-continue") = false

/-! ## RFC 9110 5.6.7: HTTP-date -/

/-- A point in time as an HTTP-date names it. `weekday`: 0 = Monday ... 6 =
Sunday; `month`: 1 = January ... 12 = December. -/
structure HttpDate where
  weekday : Nat
  day : Nat
  month : Nat
  year : Nat
  hour : Nat
  minute : Nat
  second : Nat
deriving DecidableEq, Repr

/-- day-name = %s"Mon" / %s"Tue" / %s"Wed" / %s"Thu" / %s"Fri" / %s"Sat" /
%s"Sun" (case-sensitive). -/
def dayNames : List Bytes :=
  [str "Mon", str "Tue", str "Wed", str "Thu", str "Fri", str "Sat", str "Sun"]
/-- day-name-l = %s"Monday" / %s"Tuesday" / %s"Wednesday" / %s"Thursday" /
%s"Friday" / %s"Saturday" / %s"Sunday" -/
def dayNamesLong : List Bytes :=
  [str "Monday", str "Tuesday", str "Wednesday", str "Thursday", str "Friday", str "Saturday",
   str "Sunday"]
/-- month = %s"Jan" / %s"Feb" / ... / %s"Dec" (case-sensitive). -/
def monthNames : List Bytes :=
  [str "Jan", str "Feb", str "Mar", str "Apr", str "May", str "Jun", str "Jul", str "Aug",
   str "Sep", str "Oct", str "Nov", str "Dec"]

/-- Gregorian leap year. -/
def isLeapYear (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- Days in month `m` of year `y`. -/
def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 2 => if isLeapYear y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- The day of the week of a Gregorian date, 0 = Monday (Zeller's congruence; the
calendar repeats every 400 years, so 400 is added to keep the arithmetic in
`Nat`). -/
def weekdayOf (y m d : Nat) : Nat :=
  let mm := if m ≤ 2 then m + 12 else m
  let yy := if m ≤ 2 then y + 399 else y + 400
  let k := yy % 100
  let j := yy / 100
  -- h: 0 = Saturday, 1 = Sunday, 2 = Monday, ...
  let h := (d + (13 * (mm + 1)) / 5 + k + k / 4 + j / 4 + 5 * j) % 7
  (h + 5) % 7

theorem weekdayOf_example : weekdayOf 1994 11 6 = 6 := by decide

/-- A date-time a sender may generate: "The semantics of day-name, day, month,
year, and time-of-day are the same as those defined for the Internet Message
Format constructs with the corresponding name" (RFC 9110 5.6.7), and RFC 5322 3.3:
"The year is any numeric year 1900 or later", and "A date-time specification
MUST be semantically valid. That is, the day-of-week (if included) MUST be the
day implied by the date, the numeric day-of-month MUST be between 1 and the
number of days allowed for the specified month (in the specified year), the
time-of-day MUST be in the range 00:00:00 through 23:59:60". The year has four
digits (year = 4DIGIT). -/
def HttpDate.Valid (d : HttpDate) : Prop :=
  1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysInMonth d.year d.month ∧
  1900 ≤ d.year ∧ d.year ≤ 9999 ∧ d.hour ≤ 23 ∧ d.minute ≤ 59 ∧ d.second ≤ 60 ∧
  d.weekday = weekdayOf d.year d.month d.day

/-- 2DIGIT -/
def d2 (n : Nat) : Bytes := [(0x30 + n / 10 % 10).toUInt8, (0x30 + n % 10).toUInt8]
/-- 4DIGIT -/
def d4 (n : Nat) : Bytes :=
  [(0x30 + n / 1000 % 10).toUInt8, (0x30 + n / 100 % 10).toUInt8, (0x30 + n / 10 % 10).toUInt8,
   (0x30 + n % 10).toUInt8]

/-- time-of-day = hour ":" minute ":" second, each 2DIGIT. -/
def HttpDate.renderTime (d : HttpDate) : Bytes :=
  d2 d.hour ++ [bColon] ++ d2 d.minute ++ [bColon] ++ d2 d.second

def HttpDate.monthName (d : HttpDate) : Bytes := monthNames.getD (d.month - 1) []

/-- IMF-fixdate = day-name "," SP date1 SP time-of-day SP GMT;
date1 = day SP month SP year; GMT = %s"GMT" (RFC 9110 5.6.7). No other
whitespace: "A sender MUST NOT generate additional whitespace in an HTTP-date
beyond that specifically included as SP in the grammar." -/
def HttpDate.renderImf (d : HttpDate) : Bytes :=
  dayNames.getD d.weekday [] ++ [bComma, bSP] ++ d2 d.day ++ [bSP] ++ d.monthName ++ [bSP] ++
    d4 d.year ++ [bSP] ++ d.renderTime ++ str " GMT"

/-- rfc850-date = day-name-l "," SP date2 SP time-of-day SP GMT;
date2 = day "-" month "-" 2DIGIT, with the two-digit year `yy`. -/
def HttpDate.renderRfc850 (d : HttpDate) (yy : Nat) : Bytes :=
  dayNamesLong.getD d.weekday [] ++ [bComma, bSP] ++ d2 d.day ++ [chr '-'] ++ d.monthName ++
    [chr '-'] ++ d2 yy ++ [bSP] ++ d.renderTime ++ str " GMT"

/-- asctime-date = day-name SP date3 SP time-of-day SP year;
date3 = month SP ( 2DIGIT / ( SP 1DIGIT )). `dayRaw` is the day as written. -/
def HttpDate.renderAsctime (d : HttpDate) (dayRaw : Bytes) : Bytes :=
  dayNames.getD d.weekday [] ++ [bSP] ++ d.monthName ++ [bSP] ++ dayRaw ++ [bSP] ++
    d.renderTime ++ [bSP] ++ d4 d.year

/-- The fields fit the grammar's digit counts and name lists (2DIGIT, 4DIGIT,
seven day names, twelve months). -/
def HttpDate.InGrammar (d : HttpDate) : Prop :=
  d.weekday ≤ 6 ∧ 1 ≤ d.month ∧ d.month ≤ 12 ∧ d.day ≤ 99 ∧ d.year ≤ 9999 ∧
  d.hour ≤ 99 ∧ d.minute ≤ 99 ∧ d.second ≤ 99

/-- An HTTP-date a sender generates: "When a sender generates a field that
contains one or more timestamps defined as HTTP-date, the sender MUST generate
those timestamps in the IMF-fixdate format" (RFC 9110 5.6.7), semantically valid
(`HttpDate.Valid`). -/
def ImfFixdate (raw : Bytes) (d : HttpDate) : Prop := d.Valid ∧ raw = d.renderImf

/-- An order-preserving key for HTTP date components, in UTC (RFC 9110 5.6.7).
The weekday does not affect the instant. -/
def HttpDate.instantKey (d : HttpDate) : Nat :=
  (((((d.year * 13 + d.month) * 32 + d.day) * 24 + d.hour) * 60 + d.minute) * 61 + d.second)

/-- How a recipient that parses a timestamp reads an HTTP-date (RFC 9110 5.6.7):
"A recipient that parses a timestamp value in an HTTP field MUST accept all three
HTTP-date formats"; HTTP-date = IMF-fixdate / obs-date, obs-date = rfc850-date /
asctime-date; "HTTP-date is case sensitive". For the rfc850-date two-digit year,
"Recipients ... MUST interpret a timestamp that appears to be more than 50 years
in the future as representing the most recent year in the past that had the same
last two digits": the date has the two digits, lies no more than 50 years in the future, and
adding a century would exceed that boundary. The full current instant is needed
at the fifty-year boundary. -/
def HttpDateRecv (now : HttpDate) (raw : Bytes) (d : HttpDate) : Prop :=
  d.Valid ∧
  (raw = d.renderImf ∨
   (∃ yy, yy ≤ 99 ∧ raw = d.renderRfc850 yy ∧ d.year % 100 = yy ∧
      d.instantKey ≤ { now with year := now.year + 50 }.instantKey ∧
      { now with year := now.year + 50 }.instantKey < { d with year := d.year + 100 }.instantKey) ∨
   (∃ dayRaw, (dayRaw = d2 d.day ∨ (d.day ≤ 9 ∧ dayRaw = [bSP, (0x30 + d.day).toUInt8])) ∧
      raw = d.renderAsctime dayRaw))

/-- RFC 9110 6.6.1: a recipient with a clock may replace an invalid received
Date value with its receipt time. Valid values and other fields are unchanged. -/
def RefreshResponseDate (clockNow : Option HttpDate) (received delivered : List Field) : Prop :=
  delivered = received ∨
  ∃ now, clockNow = some now ∧ now.Valid ∧
    Each2 (fun f g => g = f ∨
      (ciEq f.name (str "Date") = true ∧ (¬ ∃ d, HttpDateRecv now f.value d) ∧
        g = { f with value := now.renderImf })) received delivered

/-! ## RFC 3986: the URI grammar the request-target uses -/

def isUnreserved (x : Byte) : Bool := isAlpha x || isDigit x || (str "-._~").contains x
def isSubDelim (x : Byte) : Bool := (str "!$&'()*+,;=").contains x

/-- pct-encoded = "%" HEXDIG HEXDIG -/
def pctEncoded : Lang := cats [lit [bPercent], HEXDIG, HEXDIG]
/-- pchar = unreserved / pct-encoded / sub-delims / ":" / "@" -/
def pchar : Lang :=
  alt (oneOf (fun x => isUnreserved x || isSubDelim x || x == bColon || x == bAt)) pctEncoded
/-- segment = *pchar -/
def segment : Lang := star pchar
/-- segment-nz = 1*pchar -/
def segmentNz : Lang := repMin 1 pchar
/-- query = *( pchar / "/" / "?" ) -/
def query : Lang := star (alt pchar (oneOf (fun x => x == bSlash || x == bQuestion)))
/-- scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) -/
def scheme : Lang :=
  cat ALPHA (star (oneOf (fun x => isAlpha x || isDigit x || (str "+-.").contains x)))
/-- userinfo = *( unreserved / pct-encoded / sub-delims / ":" ) -/
def userinfo : Lang :=
  star (alt (oneOf (fun x => isUnreserved x || isSubDelim x || x == bColon)) pctEncoded)

/-- dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT / "25" %x30-35 -/
def decOctet : Lang :=
  alts [DIGIT,
        cat (oneOf (fun x => 0x31 ≤ x && x ≤ 0x39)) DIGIT,
        cat (lit [chr '1']) (rep 2 DIGIT),
        cats [lit [chr '2'], oneOf (fun x => 0x30 ≤ x && x ≤ 0x34), DIGIT],
        cat (lit (str "25")) (oneOf (fun x => 0x30 ≤ x && x ≤ 0x35))]

/-- IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet -/
def ipv4address : Lang :=
  cats [decOctet, lit [bDot], decOctet, lit [bDot], decOctet, lit [bDot], decOctet]

/-- h16 = 1*4HEXDIG -/
def h16 : Lang := repRange 1 4 HEXDIG
/-- ls32 = ( h16 ":" h16 ) / IPv4address -/
def ls32 : Lang := alt (cats [h16, lit [bColon], h16]) ipv4address
def h16c : Lang := cat h16 (lit [bColon])
def dcolon : Lang := lit (str "::")
/-- `[ *k( h16 ":" ) h16 ]` -/
def h16pre (k : Nat) : Lang := opt (cat (repRange 0 k h16c) h16)

/-- IPv6address, the nine alternatives of RFC 3986 3.2.2. -/
def ipv6address : Lang :=
  alts [cat (rep 6 h16c) ls32,
        cats [dcolon, rep 5 h16c, ls32],
        cats [opt h16, dcolon, rep 4 h16c, ls32],
        cats [h16pre 1, dcolon, rep 3 h16c, ls32],
        cats [h16pre 2, dcolon, rep 2 h16c, ls32],
        cats [h16pre 3, dcolon, h16c, ls32],
        cats [h16pre 4, dcolon, ls32],
        cats [h16pre 5, dcolon, h16],
        cats [h16pre 6, dcolon]]

/-- IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) -/
def ipvFuture : Lang :=
  cats [litCI (str "v"), repMin 1 HEXDIG, lit [bDot],
        repMin 1 (oneOf (fun x => isUnreserved x || isSubDelim x || x == bColon))]

/-- IP-literal = "[" ( IPv6address / IPvFuture ) "]" -/
def ipLiteral : Lang := cats [lit [bLBracket], alt ipv6address ipvFuture, lit [bRBracket]]
/-- reg-name = *( unreserved / pct-encoded / sub-delims ) -/
def regName : Lang := star (alt (oneOf (fun x => isUnreserved x || isSubDelim x)) pctEncoded)
/-- host = IP-literal / IPv4address / reg-name (uri-host in RFC 9110 4.1). -/
def host : Lang := alts [ipLiteral, ipv4address, regName]
/-- port = *DIGIT -/
def port : Lang := star DIGIT

/-- path-abempty = *( "/" segment ) -/
def pathAbempty : Lang := star (cat (lit [bSlash]) segment)
/-- path-absolute = "/" [ segment-nz *( "/" segment ) ] -/
def pathAbsolute : Lang := cat (lit [bSlash]) (opt (cat segmentNz pathAbempty))
/-- path-rootless = segment-nz *( "/" segment ) -/
def pathRootless : Lang := cat segmentNz pathAbempty
/-- absolute-path = 1*( "/" segment ) (RFC 9110 4.1). -/
def absolutePath : Lang := repMin 1 (cat (lit [bSlash]) segment)

/-- authority = [ userinfo "@" ] host [ ":" port ] -/
structure Authority where
  userinfo : Option Bytes
  host : Bytes
  port : Option Bytes
deriving DecidableEq, Repr

def Authority.render (a : Authority) : Bytes :=
  (match a.userinfo with | some u => u ++ [bAt] | none => []) ++ a.host ++
    (match a.port with | some p => bColon :: p | none => [])

def Authority.Valid (a : Authority) : Prop :=
  (∀ u, a.userinfo = some u → Http1Spec.userinfo u) ∧ Http1Spec.host a.host ∧ (∀ p, a.port = some p → Http1Spec.port p)

/-- absolute-URI = scheme ":" hier-part [ "?" query ], with
hier-part = "//" authority path-abempty / path-absolute / path-rootless / path-empty. -/
structure AbsUri where
  scheme : Bytes
  authority : Option Authority
  path : Bytes
  query : Option Bytes
deriving DecidableEq, Repr

def AbsUri.render (u : AbsUri) : Bytes :=
  u.scheme ++ [bColon] ++
    (match u.authority with | some a => str "//" ++ a.render | none => []) ++ u.path ++
    (match u.query with | some q => bQuestion :: q | none => [])

def AbsUri.Valid (u : AbsUri) : Prop :=
  Http1Spec.scheme u.scheme ∧
  (match u.authority with
   | some a => a.Valid ∧ pathAbempty u.path
   | none => pathAbsolute u.path ∨ pathRootless u.path ∨ u.path = []) ∧
  (∀ q, u.query = some q → Http1Spec.query q)

/-- The scheme is "http" or "https" (schemes are case-insensitive, RFC 3986 3.1). -/
def AbsUri.isHttpOrHttps (u : AbsUri) : Bool :=
  ciEq u.scheme (str "http") || ciEq u.scheme (str "https")

/-- RFC 9110 4.2.1, 4.2.2: a recipient that processes an "http" or "https" URI
with an empty host MUST reject it as invalid. The http-URI and https-URI rules
also require the "//" authority form. -/
def AbsUri.httpHostOk (u : AbsUri) : Prop :=
  u.isHttpOrHttps = true → ∃ a, u.authority = some a ∧ a.host ≠ []

/-! ## RFC 9112: start lines -/

/-- HTTP-version = HTTP-name "/" DIGIT "." DIGIT; HTTP-name = %s"HTTP"
(case-sensitive, RFC 9112 2.3). -/
structure Version where
  major : Nat
  minor : Nat
deriving DecidableEq, Repr

def Version.render (v : Version) : Bytes :=
  str "HTTP/" ++ [(0x30 + v.major).toUInt8, bDot, (0x30 + v.minor).toUInt8]

def Version.Valid (v : Version) : Prop := v.major ≤ 9 ∧ v.minor ≤ 9

def http11 : Version := ⟨1, 1⟩
def http10 : Version := ⟨1, 0⟩

/-- An HTTP/1.1 (or later minor) message: major 1, minor at least 1. RFC 9110 2.5:
the minor version is the highest one the sender conforms to, and later minor
versions are backwards compatible. -/
def Version.atLeast11 (v : Version) : Bool := v.major == 1 && v.minor ≥ 1

/-- request-target = origin-form / absolute-form / authority-form / asterisk-form
(RFC 9112 3.2). -/
inductive Target where
  /-- origin-form = absolute-path [ "?" query ] (3.2.1) -/
  | origin (path : Bytes) (query : Option Bytes)
  /-- absolute-form = absolute-URI (3.2.2) -/
  | absolute (uri : AbsUri)
  /-- authority-form = uri-host ":" port (3.2.3) -/
  | authority (host : Bytes) (port : Bytes)
  /-- asterisk-form = "*" (3.2.4) -/
  | asterisk
deriving DecidableEq, Repr

def Target.render : Target → Bytes
  | .origin p q => p ++ (match q with | some q => bQuestion :: q | none => [])
  | .absolute u => u.render
  | .authority h p => h ++ [bColon] ++ p
  | .asterisk => [bStar]

def Target.Valid : Target → Prop
  | .origin p q => absolutePath p ∧ (∀ x, q = some x → query x)
  | .absolute u => u.Valid
  | .authority h p => host h ∧ port p
  | .asterisk => True

/-- Which form goes with which method. authority-form is only used for CONNECT
(RFC 9112 3.2.3) and CONNECT uses only that form (RFC 9110 9.3.6); asterisk-form
is only used for OPTIONS (RFC 9112 3.2.4). The method is case-sensitive (3.1). -/
def Target.fitsMethod (m : Bytes) : Target → Prop
  | .authority _ _ => m = str "CONNECT"
  | .asterisk => m = str "OPTIONS"
  | _ => m ≠ str "CONNECT"

/-- A CONNECT target port is valid: not empty (RFC 9110 9.3.6) and a TCP port
number, at most 65535. -/
def connectPortValid (p : Bytes) : Prop := p ≠ [] ∧ decValue p ≤ 65535

/-- request-line = method SP request-target SP HTTP-version (RFC 9112 3);
method = token (3.1). -/
structure RequestLine where
  method : Bytes
  target : Target
  version : Version
deriving DecidableEq, Repr

def RequestLine.render (r : RequestLine) : Bytes :=
  r.method ++ [bSP] ++ r.target.render ++ [bSP] ++ r.version.render

def RequestLine.Valid (r : RequestLine) : Prop :=
  token r.method ∧ r.target.Valid ∧ r.version.Valid ∧ r.target.fitsMethod r.method

/-- reason-phrase = 1*( HTAB / SP / VCHAR / obs-text ) (RFC 9112 4). -/
def reasonPhrase : Lang := repMin 1 (oneOf (fun x => isWsp x || isVchar x || isObsText x))

/-- status-line = HTTP-version SP status-code SP [ reason-phrase ];
status-code = 3DIGIT (RFC 9112 4). An absent reason-phrase is `[]`; the second
SP is present either way. -/
structure StatusLine where
  version : Version
  code : Nat
  reason : Bytes
deriving DecidableEq, Repr

def code3 (c : Nat) : Bytes :=
  [(0x30 + c / 100 % 10).toUInt8, (0x30 + c / 10 % 10).toUInt8, (0x30 + c % 10).toUInt8]

def StatusLine.render (s : StatusLine) : Bytes :=
  s.version.render ++ [bSP] ++ code3 s.code ++ [bSP] ++ s.reason

def StatusLine.Valid (s : StatusLine) : Prop :=
  s.version.Valid ∧ s.code < 1000 ∧ (s.reason = [] ∨ reasonPhrase s.reason)

/-! ### RFC 9110 Section 15: status code classes -/

/-- All valid status codes are 100 to 599 (RFC 9110 15). -/
def statusValid (c : Nat) : Bool := 100 ≤ c && c ≤ 599
def isInformational (c : Nat) : Bool := 100 ≤ c && c ≤ 199
def isSuccessful (c : Nat) : Bool := 200 ≤ c && c ≤ 299
def isClientError (c : Nat) : Bool := 400 ≤ c && c ≤ 499
def isErrorStatus (c : Nat) : Bool := 400 ≤ c && c ≤ 599

/-- How a client treats a received status code `c`, as the code `t` it
processes the response as. A client "MUST understand the class of any status
code ... and treat an unrecognized status code as being equivalent to the x00
status code of that class" (RFC 9110 15). `known` is the set of codes the client
recognizes. An invalid code (outside 100..599) has no MUST-level treatment; the
SHOULD is `StatusTreatmentRecommended`. -/
def StatusTreatment (known : Nat → Bool) (c t : Nat) : Prop :=
  statusValid c = true → t = (if known c then c else c / 100 * 100)

/-- "A client that receives a response with an invalid status code SHOULD
process the response as if it had a 5xx (Server Error) status code" (RFC 9110
15). -/
def StatusTreatmentRecommended (known : Nat → Bool) (c t : Nat) : Prop :=
  StatusTreatment known c t ∧ (statusValid c = false → 500 ≤ t ∧ t ≤ 599)

/-! ## RFC 9112 Section 5: field lines -/

/-- field-line = field-name ":" OWS field-value OWS (RFC 9112 5). The value
excludes the leading and trailing OWS (5.1). -/
def FieldLine (s : Bytes) (f : Field) : Prop :=
  ∃ w1 w2, s = f.name ++ [bColon] ++ w1 ++ f.value ++ w2 ∧ fieldName f.name ∧ OWS w1 ∧
    fieldValue f.value ∧ OWS w2

/-! ## RFC 9112 Section 7.1: chunked transfer coding -/

structure ChunkExt where
  name : Bytes
  /-- The value, unquoted, if present. -/
  value : Option Bytes
deriving DecidableEq, Repr

/-- One `BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ]` with
chunk-ext-name = token and chunk-ext-val = token / quoted-string (7.1.1).
`bws` is the language allowed where the grammar has BWS: `BWS` for a recipient,
`lit []` for a sender (RFC 9110 5.6.3: a sender MUST NOT generate BWS). -/
def ChunkExtItem (bws : Lang) (s : Bytes) (e : ChunkExt) : Prop :=
  ∃ w1 w2 vpart, s = w1 ++ [bSemi] ++ w2 ++ e.name ++ vpart ∧ bws w1 ∧ bws w2 ∧ token e.name ∧
    ((vpart = [] ∧ e.value = none) ∨
     (∃ w3 w4 raw v, vpart = w3 ++ [bEq] ++ w4 ++ raw ∧ bws w3 ∧ bws w4 ∧ TokenOrQuoted raw v ∧
        e.value = some v))

/-- chunk-ext = *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ] ) -/
def ChunkExts (bws : Lang) (s : Bytes) (es : List ChunkExt) : Prop :=
  ∃ parts, s = concat parts ∧ Each2 (ChunkExtItem bws) parts es

structure Chunk where
  exts : List ChunkExt
  data : Bytes
deriving DecidableEq, Repr

/-- chunk-size [ chunk-ext ], the line before CRLF of a chunk: chunk-size = 1*HEXDIG
gives the size of chunk-data in octets (7.1). -/
def ChunkSizeLine (bws : Lang) (line : Bytes) (size : Nat) (exts : List ChunkExt) : Prop :=
  ∃ sz ext, line = sz ++ ext ∧ repMin 1 HEXDIG sz ∧ hexValue sz = size ∧ ChunkExts bws ext exts

/-- last-chunk = 1*("0") [ chunk-ext ] CRLF, without the CRLF. -/
def LastChunkLine (bws : Lang) (line : Bytes) (exts : List ChunkExt) : Prop :=
  ∃ zs ext, line = zs ++ ext ∧ zs ≠ [] ∧ zs.all (· == bZero) = true ∧ ChunkExts bws ext exts

/-- The decoded chunked body: chunks (each with at least one octet: chunk-data =
1*OCTET), the last-chunk's extensions, and the trailer fields (7.1, 7.1.2). -/
structure ChunkedBody where
  chunks : List Chunk
  lastExts : List ChunkExt
  trailers : List Field
deriving DecidableEq, Repr

/-- The content carried: chunk-data concatenated (7.1.3). -/
def ChunkedBody.content (cb : ChunkedBody) : Bytes := concat (cb.chunks.map (·.data))

/-- chunk = chunk-size [ chunk-ext ] CRLF chunk-data CRLF, with a size line `line`
that has been through the recipient's bare-CR handling. -/
def ChunkStrict (bws : Lang) (s : Bytes) (c : Chunk) : Prop :=
  ∃ line, s = line ++ CRLF ++ c.data ++ CRLF ∧ ChunkSizeLine bws line c.data.length c.exts ∧
    c.data ≠ []

/-- chunked-body = *chunk last-chunk trailer-section CRLF, strict form (what a
sender generates). trailer-section = *( field-line CRLF ) (7.1.2). -/
def ChunkedStrict (s : Bytes) (cb : ChunkedBody) : Prop :=
  ∃ parts last tlines, s = concat parts ++ last ++ CRLF ++ joinLines tlines ++ CRLF ∧
    Each2 (ChunkStrict (lit [])) parts cb.chunks ∧ LastChunkLine (lit []) last cb.lastExts ∧
    Each2 FieldLine tlines cb.trailers

/-! ## Recipient choices

Every leniency RFC 9112 and the RFC 9110 field rules give a recipient, as an
explicit choice. A recipient may choose per message.
-/

inductive BareCR where
  /-- consider the element invalid (RFC 9112 2.2) -/
  | reject
  /-- replace each bare CR with SP before processing (RFC 9112 2.2) -/
  | replaceWithSP
deriving DecidableEq, Repr

inductive WsAfterStartLine where
  /-- reject the message as invalid (RFC 9112 2.2) -/
  | reject
  /-- ignore each whitespace-preceded line until a proper field line or the end
  of the header section (RFC 9112 2.2) -/
  | ignore
deriving DecidableEq, Repr

inductive ObsFoldChoice where
  /-- server only: reject with 400 (RFC 9112 5.2) -/
  | reject
  /-- replace each obs-fold with one or more SP (RFC 9112 5.2) -/
  | replaceWithSP
deriving DecidableEq, Repr

inductive NulChoice where
  /-- reject the message (RFC 9110 5.5) -/
  | reject
  /-- replace each NUL with SP (RFC 9110 5.5) -/
  | replaceWithSP
deriving DecidableEq, Repr

inductive CtlChoice where
  /-- treat the field value as invalid (RFC 9110 5.5) -/
  | reject
  /-- retain the octet (RFC 9110 5.5 MAY) -/
  | retain
deriving DecidableEq, Repr

inductive ClTeChoice where
  /-- handle as an error: server rejects (RFC 9112 6.1 MAY), client discards
  (RFC 9112 6.3 item 3 "ought to be handled as an error") -/
  | reject
  /-- frame by Transfer-Encoding alone (RFC 9112 6.1, 6.3 item 3) -/
  | useTransferEncoding
deriving DecidableEq, Repr

inductive RepeatedClChoice where
  /-- reject the message as invalid (RFC 9110 8.6): the unrecoverable error of
  RFC 9112 6.3 item 5 -/
  | reject
  /-- use the single decimal value (RFC 9112 6.3 item 5, RFC 9110 8.6) -/
  | accept
deriving DecidableEq, Repr

structure Choices where
  /-- MAY recognize a single LF as a line terminator for the start-line and field
  lines, ignoring a preceding CR (RFC 9112 2.2). -/
  lfAlone : Bool
  /-- A bare CR in a protocol element other than content (RFC 9112 2.2). -/
  bareCR : BareCR
  /-- Number of empty lines a server ignores before the request-line (RFC 9112 2.2:
  SHOULD ignore at least one). -/
  emptyLinesBeforeRequest : Nat
  /-- Number of empty lines a client discards before a status-line (RFC 9112 9.2:
  data "consists only of one or more CRLF (which can be discarded per Section
  2.2)"). -/
  emptyLinesBeforeResponse : Nat
  /-- MAY parse the start-line on whitespace boundaries, taking SP, HTAB, VT, FF
  and bare CR as the separator and ignoring leading and trailing whitespace
  (RFC 9112 3, 4). -/
  lenientStartLine : Bool
  wsAfterStartLine : WsAfterStartLine
  /-- obs-fold handling; a user agent MUST replace (RFC 9112 5.2), so for a
  client only `replaceWithSP` applies. -/
  obsFold : ObsFoldChoice
  nul : NulChoice
  otherCtl : CtlChoice
  bothClTe : ClTeChoice
  repeatedCl : RepeatedClChoice
  /-- A client given a response whose Transfer-Encoding value does not parse:
  `true` reads the body until the server closes (RFC 9112 6.3 item 4: chunked
  is not the final encoding as far as it can tell); `false` treats the invalid
  field as an error, closing and discarding (RFC 9112 9.5). Requests always get
  the 400 of item 4. -/
  invalidTeUntilClose : Bool
  /-- Whether to honor the HTTP/1.0 "keep-alive" mechanism (RFC 9112 9.3). -/
  honorKeepAlive : Bool
  /-- The largest request content the server is willing to process for this
  request; larger content MAY get 413 (RFC 9110 15.5.14). Per message, since
  the server's willingness can depend on the request. -/
  maxContent : Nat
deriving DecidableEq, Repr

/-- The recipient replaces obs-fold rather than rejecting it. -/
def Choices.foldAllowed (ch : Choices) : Bool := ch.obsFold == .replaceWithSP

/-- Size limits a server is configured with (fixed for the server, not per
message). -/
structure Limits where
  /-- Longest request-target the server parses; beyond it the server MUST answer
  414 (RFC 9112 3). -/
  maxTarget : Nat
  /-- Longest header field section, including its terminating empty line, that
  the server processes; excludes the request-line (RFC 9112 2.1);
  beyond it the server MUST answer with a 4xx (RFC 9110 5.4). -/
  maxHeader : Nat
  /-- Longest method the server implements; beyond it the server SHOULD answer
  501 (RFC 9112 3). -/
  maxMethod : Nat
  /-- Longest trailer section the server processes (RFC 9110 5.4). -/
  maxTrailer : Nat
  /-- Longest single field line the server processes (RFC 9110 5.4). -/
  maxFieldLine : Nat
  /-- Most octets of chunk extensions the server takes in one request, over all its
  chunks; beyond it the server answers with a 4xx (RFC 9112 7.1.1). -/
  maxChunkExt : Nat
deriving DecidableEq, Repr

/-! ## Recipient line handling (RFC 9112 2.2, 5.2; RFC 9110 5.5) -/

/-- A line terminator a recipient accepts after line content `l`: CRLF, or a lone
LF when chosen (RFC 9112 2.2). -/
def LineEnd (ch : Choices) (l t : Bytes) : Prop :=
  t = CRLF ∨ (ch.lfAlone = true ∧ t = [bLF] ∧ l.getLast? ≠ some bCR)

/-- `s` is a sequence of non-empty lines, each with its terminator. A line holds
no LF; any CR in it is a bare CR. -/
inductive Lines (ch : Choices) : Bytes → List Bytes → Prop
  | nil : Lines ch [] []
  | cons {l t rest : Bytes} {ls : List Bytes} :
      l ≠ [] → bLF ∉ l → LineEnd ch l t → Lines ch rest ls → Lines ch (l ++ t ++ rest) (l :: ls)

/-- Bare-CR handling of one line (RFC 9112 2.2): with `reject` the line must hold
no CR; with `replaceWithSP` each CR becomes SP. -/
def NormCR (ch : Choices) (raw norm : Bytes) : Prop :=
  match ch.bareCR with
  | .reject => bCR ∉ raw ∧ norm = raw
  | .replaceWithSP => norm = raw.map (fun x => if x == bCR then bSP else x)

/-- How many empty lines the recipient ignores before a start-line: a server before
a request-line (RFC 9112 2.2), a client before a status-line (RFC 9112 9.2). -/
def Choices.emptyLinesBefore (ch : Choices) (isServer : Bool) : Nat :=
  if isServer then ch.emptyLinesBeforeRequest else ch.emptyLinesBeforeResponse

/-- The header section as raw lines: `s = empties ++ start ++ t ++ lines ++ end ++ rest`,
where `empties` are ignored empty lines before the start-line, the
start-line and field lines are non-empty, and the header section ends at the
first empty line (RFC 9112 2.1, 2.2, 9.2). `isServer` marks a request recipient. -/
def HeadSplitAny (ch : Choices) (isServer : Bool) (s : Bytes) (start : Bytes)
    (fieldLines : List Bytes) (rest : Bytes) : Prop :=
  ∃ empties ts startT lines endT,
    s = concat empties ++ start ++ startT ++ lines ++ endT ++ rest ∧
    empties.length = ts ∧ ts ≤ ch.emptyLinesBefore isServer ∧
    (∀ e ∈ empties, LineEnd ch [] e) ∧
    -- the recipient ignores as many leading empty lines as it chose, so the
    -- start-line is empty only when it has used them all up
    (start = [] → ts = ch.emptyLinesBefore isServer) ∧
    bLF ∉ start ∧ LineEnd ch start startT ∧
    Lines ch lines fieldLines ∧ LineEnd ch [] endT

/-- A header section with a non-empty start-line. A split with an empty start-line
(more empty lines than the recipient ignores) is a complete but malformed
header section. -/
def HeadSplit (ch : Choices) (isServer : Bool) (s : Bytes) (start : Bytes)
    (fieldLines : List Bytes) (rest : Bytes) : Prop :=
  HeadSplitAny ch isServer s start fieldLines rest ∧ start ≠ []

/-- Leading empty request lines ignored under RFC 9112 2.2. -/
def dropEmptyLines (ch : Choices) : Nat → Bytes → Bytes
  | 0, s => s
  | n + 1, s =>
    if s.take 2 == CRLF then dropEmptyLines ch n (s.drop 2)
    else if ch.lfAlone && s.head? == some bLF then dropEmptyLines ch n (s.drop 1)
    else s

/-- RFC 9112 2.1: the field section begins after the request-line terminator.
An unfinished request-line has supplied no field-section octets yet. -/
def headFieldBytes (ch : Choices) (s : Bytes) : Bytes :=
  ((dropEmptyLines ch ch.emptyLinesBeforeRequest s).dropWhile (· != bLF)).drop 1

/-- RFC 9110 5.4: the received field-section prefix, bounded at its first empty
line when complete. Start-line bytes are governed by RFC 9112 3 instead. -/
def headPart (ch : Choices) (s : Bytes) (h : Bytes) : Prop :=
  (∃ start fls rest, HeadSplitAny ch true s start fls rest ∧
    h = (headFieldBytes ch s).take ((headFieldBytes ch s).length - rest.length)) ∨
  ((¬ ∃ start fls rest, HeadSplitAny ch true s start fls rest) ∧ h = headFieldBytes ch s)

def startsWs (l : Bytes) : Bool :=
  match l with
  | x :: _ => isWsp x
  | [] => false

def dropWsLeft (l : Bytes) : Bytes := l.dropWhile isWsp
def dropWsRight (l : Bytes) : Bytes := (l.reverse.dropWhile isWsp).reverse

/-- `joinFold` with `acc` the part already joined: each fold takes the OWS
that ends the line before it and the RWS that starts the next, never the SP an
earlier fold put in. -/
def joinFoldAcc : Bytes → Bytes → List Bytes → List Nat → Bytes
  | acc, l, c :: cs, k :: ks =>
      joinFoldAcc (acc ++ dropWsRight l ++ List.replicate k bSP) (dropWsLeft c) cs ks
  | acc, l, _, _ => acc ++ l

/-- Replace each obs-fold (OWS CRLF RWS, RFC 9112 5.2) between a field line and its
continuation lines with `k ≥ 1` SP octets: "A user agent that receives an obs-fold
in a response message ... MUST replace each received obs-fold with one or more SP
octets prior to interpreting the field value." Each fold gives its own SP, so a
continuation line that holds only whitespace still leaves the SP of both folds
around it. -/
def joinFold (l : Bytes) (cs : List Bytes) (ks : List Nat) : Bytes := joinFoldAcc [] l cs ks

theorem joinFoldAcc_acc : ∀ (acc l : Bytes) (cs : List Bytes) (ks : List Nat),
    joinFoldAcc acc l cs ks = acc ++ joinFoldAcc [] l cs ks
  | _, _, [], [] => by simp [joinFoldAcc]
  | _, _, [], _ :: _ => by simp [joinFoldAcc]
  | _, _, _ :: _, [] => by simp [joinFoldAcc]
  | acc, l, c :: cs, k :: ks => by
    simp only [joinFoldAcc]
    rw [joinFoldAcc_acc _ _ cs ks, joinFoldAcc_acc ([] ++ dropWsRight l ++ _) _ cs ks]
    simp [List.append_assoc]

/-- A line with no continuation lines is itself. -/
theorem joinFold_nil (l : Bytes) (ks : List Nat) : joinFold l [] ks = l := by
  cases ks <;> rfl

/-- The first fold: the line without its closing whitespace, the fold's SP, and
the continuation line, without its leading whitespace, joined with the rest. -/
theorem joinFold_cons (l c : Bytes) (cs : List Bytes) (k : Nat) (ks : List Nat) :
    joinFold l (c :: cs) (k :: ks) =
      dropWsRight l ++ List.replicate k bSP ++ joinFold (dropWsLeft c) cs ks := by
  unfold joinFold
  simp only [joinFoldAcc]
  rw [joinFoldAcc_acc]
  simp

/-- Group field lines with their continuation lines (lines that start with SP or
HTAB) and replace each obs-fold. With `allowFold = false` there may be no
continuation lines. -/
inductive Unfold (allowFold : Bool) : List Bytes → List Bytes → Prop
  | nil : Unfold allowFold [] []
  | line {l : Bytes} {conts rest logical : List Bytes} {ks : List Nat} :
      startsWs l = false → conts.all startsWs = true →
      (∀ r, rest.head? = some r → startsWs r = false) →
      (allowFold = true ∨ conts = []) →
      ks.length = conts.length → ks.all (· ≥ 1) = true →
      Unfold allowFold rest logical →
      Unfold allowFold (l :: (conts ++ rest)) (joinFold l conts ks :: logical)

/-- Whitespace-preceded lines right after the start-line (RFC 9112 2.2): with
`reject` there may be none; with `ignore` they are dropped. -/
def DropLeadingWs (ch : Choices) (ls kept : List Bytes) : Prop :=
  ∃ pre, ls = pre ++ kept ∧ pre.all startsWs = true ∧
    (∀ r, kept.head? = some r → startsWs r = false) ∧
    (ch.wsAfterStartLine = .ignore ∨ pre = [])

/-- A field value as a recipient takes it, after NUL and other-CTL handling
(RFC 9110 5.5). CR and LF never reach here: lines hold no LF, and bare CR was
handled by `NormCR`. -/
def RecvFieldValue (ch : Choices) (raw value : Bytes) : Prop :=
  let afterNul := match ch.nul with
    | .reject => if bNUL ∈ raw then none else some raw
    | .replaceWithSP => some (raw.map (fun x => if x == bNUL then bSP else x))
  match afterNul with
  | none => False
  | some v =>
    -- whitespace a NUL replacement leaves at either end is not part of the value
    -- (RFC 9110 5.5: a field value does not include leading or trailing whitespace)
    value = dropWsRight (dropWsLeft v) ∧
    (fieldValue value ∨
     (ch.otherCtl = .retain ∧
       value.all (fun x => isFieldVchar x || isWsp x || (isCtl x && x != bNUL)) = true))

/-- A logical field line as a recipient parses it: field-line with the value
taken by `RecvFieldValue` (RFC 9112 5, 5.1). -/
def RecvFieldLine (ch : Choices) (s : Bytes) (f : Field) : Prop :=
  ∃ w1 raw w2, s = f.name ++ [bColon] ++ w1 ++ raw ++ w2 ∧ fieldName f.name ∧ OWS w1 ∧ OWS w2 ∧
    (raw = [] ∨ (startsWs raw = false ∧ startsWs raw.reverse = false)) ∧
    RecvFieldValue ch raw f.value

/-- A field section (header or trailer) from its raw lines, under the choices:
bare CR, whitespace-preceded lines after the start-line (header only), obs-fold
(`allowFold`), then each logical line parsed. -/
def RecvFieldSection (ch : Choices) (afterStart : Bool) (allowFold : Bool)
    (raws : List Bytes) (fs : List Field) : Prop :=
  ∃ norms kept logical, Each2 (NormCR ch) raws norms ∧
    (if afterStart then DropLeadingWs ch norms kept else kept = norms) ∧
    Unfold allowFold kept logical ∧ Each2 (RecvFieldLine ch) logical fs

/-- `RecvFieldSection` with the physical lines that belong to field lines
(`kept`, after bare-CR handling and dropping whitespace-preceded lines after the
start-line) and the logical field lines after obs-fold replacement (`logical`)
exposed, for the size limits of RFC 9110 5.4. -/
def RecvFieldSectionL (ch : Choices) (afterStart : Bool) (allowFold : Bool)
    (raws : List Bytes) (kept logical : List Bytes) (fs : List Field) : Prop :=
  ∃ norms, Each2 (NormCR ch) raws norms ∧
    (if afterStart then DropLeadingWs ch norms kept else kept = norms) ∧
    Unfold allowFold kept logical ∧ Each2 (RecvFieldLine ch) logical fs

/-- RFC 9110 5.4: "A server that receives a request header field line, field
value, or set of fields larger than it wishes to process MUST respond with an
appropriate 4xx (Client Error) status code." Every field line as the server
processes it, the logical line after any obs-fold is replaced, is within the
limit, and so is each physical line that is part of a received field line. A
field value is part of its field line, so the line limit bounds it too. -/
def FieldLinesWithin (max : Nat) (kept logical : List Bytes) : Prop :=
  ∀ l ∈ kept ++ logical, l.length ≤ max

/-- RFC 9110 5.4: a physical field line already exceeds its limit, even if the
line or section is unfinished. Leading whitespace-only junk that can be
discarded under RFC 9112 2.2 is not counted as a field line. A trailing CR might
still become the line terminator and is therefore not counted here. -/
def FieldLineTooLong (ch : Choices) (max : Nat) (s : Bytes) : Prop :=
  ∃ before lines line rest norm, s = before ++ line ++ rest ∧ Lines ch before lines ∧
    bLF ∉ line ∧
    NormCR ch (if line.getLast? = some bCR then line.dropLast else line) norm ∧
    (startsWs norm = false ∨ ∃ l ∈ lines, ∃ n, NormCR ch l n ∧ startsWs n = false) ∧
    (line.length - (if line.getLast? = some bCR then 1 else 0)) > max

/-! ### Start lines as a recipient parses them -/

/-- Whitespace for lenient start-line parsing: SP, HTAB, VT, FF, or bare CR
(RFC 9112 3, 4). -/
def isLenientWs (x : Byte) : Bool := x == bSP || x == bHTAB || x == bVT || x == bFF || x == bCR

/-- The request-line as a recipient parses it (RFC 9112 3): strictly, or, when
chosen, as three words split on lenient whitespace with leading and trailing
whitespace ignored. -/
def RecvRequestLine (ch : Choices) (raw : Bytes) (r : RequestLine) : Prop :=
  r.Valid ∧
  ((∃ norm, NormCR ch raw norm ∧ norm = r.render) ∨
   (ch.lenientStartLine = true ∧
     ∃ w0 w1 w2 w3 mt tt vt, raw = w0 ++ mt ++ w1 ++ tt ++ w2 ++ vt ++ w3 ∧
       w0.all isLenientWs = true ∧ w3.all isLenientWs = true ∧
       w1 ≠ [] ∧ w1.all isLenientWs = true ∧ w2 ≠ [] ∧ w2.all isLenientWs = true ∧
       mt = r.method ∧ tt = r.target.render ∧ vt = r.version.render))

/-- RFC 9112 3: recognize method and target boundaries for length checks
without requiring the target to be a valid URI. An overlong malformed URI
still triggers the required 414 response. -/
def RecvRequestWords (ch : Choices) (raw method target : Bytes) (v : Version) : Prop :=
  token method ∧ target ≠ [] ∧ v.Valid ∧
  ((target.all (fun x => x != bSP) = true ∧
    ∃ norm, NormCR ch raw norm ∧ norm = method ++ [bSP] ++ target ++ [bSP] ++ v.render) ∨
   (ch.lenientStartLine = true ∧ target.all (fun x => !isLenientWs x) = true ∧
    ∃ w0 w1 w2 w3, raw = w0 ++ method ++ w1 ++ target ++ w2 ++ v.render ++ w3 ∧
      w0.all isLenientWs = true ∧ w3.all isLenientWs = true ∧
      w1 ≠ [] ∧ w1.all isLenientWs = true ∧ w2 ≠ [] ∧ w2.all isLenientWs = true))

/-- The status-line as a recipient parses it (RFC 9112 4), strictly or leniently. -/
def RecvStatusLine (ch : Choices) (raw : Bytes) (s : StatusLine) : Prop :=
  s.Valid ∧
  ((∃ norm, NormCR ch raw norm ∧ norm = s.render) ∨
   (ch.lenientStartLine = true ∧
     ∃ w0 w1 vt ct tail, raw = w0 ++ vt ++ w1 ++ ct ++ tail ∧
       w0.all isLenientWs = true ∧ w1 ≠ [] ∧ w1.all isLenientWs = true ∧
       vt = s.version.render ∧ ct = code3 s.code ∧
       (tail.all isLenientWs = true ∧ s.reason = [] ∨
        ∃ w2 w3, tail = w2 ++ s.reason ++ w3 ∧ w2 ≠ [] ∧ w2.all isLenientWs = true ∧
          w3.all isLenientWs = true ∧ s.reason ≠ [] ∧
          (s.reason.head?.map isLenientWs) = some false ∧
          (s.reason.getLast?.map isLenientWs) = some false)))

/-! ## RFC 9112 Section 6: message framing -/

/-- How the message body is delimited (RFC 9112 6.3). -/
inductive BodyKind where
  /-- No body: the message ends at the end of the header section. -/
  | none
  /-- 2xx response to CONNECT: the connection becomes a tunnel (item 2). -/
  | tunnel
  /-- 101 response: the connection switches protocol after the header section
  (RFC 9110 7.8, 15.2.2). -/
  | switched
  /-- Chunked is the final coding; the other codings remain on the content
  (item 4). -/
  | chunked (others : List TransferCoding)
  /-- The body runs until the server closes the connection (items 4, 8); the
  codings (possibly none) remain on the content. -/
  | untilClose (codings : List TransferCoding)
  /-- A response whose Transfer-Encoding value does not parse: chunked is not
  the final encoding as far as the recipient can tell, so the body runs until
  the server closes the connection (item 4); the content still carries the
  codings the field names, which the recipient cannot name. -/
  | untilCloseOpaque
  /-- Content-Length gives the length (item 6). -/
  | length (n : Nat)
deriving DecidableEq, Repr

/-- Framing errors with the action RFC 9112 6.3 requires. -/
inductive FramingError where
  /-- Request with Transfer-Encoding whose final coding is not chunked: 400, then
  close (item 4). -/
  | teNotChunkedFinal
  /-- Invalid Content-Length, no Transfer-Encoding: unrecoverable; a server answers
  400 and closes, a user agent closes and discards (item 5). -/
  | invalidContentLength
  /-- Both Transfer-Encoding and Content-Length and the recipient chose to treat it
  as an error (6.1, item 3). -/
  | bothClTe
  /-- A Content-Length list of one repeated value and the recipient chose to reject
  the message as invalid (RFC 9110 8.6). The exception of RFC 9112 6.3 item 5 is
  then not used, so this is that item's unrecoverable error: a server answers 400
  and closes, a user agent closes and discards. -/
  | repeatedClRejected
  /-- The Transfer-Encoding field value does not parse, so chunked is not shown
  to be the final coding. In a request this is RFC 9112 6.3 item 4: "the message
  body length cannot be determined reliably; the server MUST respond with the
  400 (Bad Request) status code and then close the connection." In a response,
  item 4 gives the body length by reading until the server closes
  (`BodyKind.untilCloseOpaque`, `Choices.invalidTeUntilClose`); a client may instead treat the invalid field
  as an error, closing and discarding (RFC 9112 9.5: it MAY close at any time),
  so no later bytes are taken as a next response. -/
  | invalidTransferEncoding
deriving DecidableEq, Repr

/-- Content-Length = 1*DIGIT (RFC 9110 8.6). -/
def contentLengthValue : Lang := repMin 1 DIGIT

/-- The Content-Length of a message without Transfer-Encoding (RFC 9112 6.3 item 5,
RFC 9110 8.6): a single valid value; or a comma-separated list whose members are
all valid and of the same decimal value, which a recipient may accept as that
value or reject; or invalid. -/
inductive ClResult where
  | absent
  | value (n : Nat)
  | rejected
  | invalid
deriving DecidableEq, Repr

def ContentLength (ch : Choices) (fields : List Field) (r : ClResult) : Prop :=
  match combinedValue fields (str "Content-Length") with
  | none => r = .absent
  | some v =>
    (contentLengthValue v ∧ r = .value (decValue v)) ∨
    (¬ contentLengthValue v ∧
      ((∃ es n, RecipientList contentLengthValue v es ∧ es ≠ [] ∧ (∀ e ∈ es, decValue e = n) ∧
          (ch.repeatedCl = .accept ∧ r = .value n ∨ ch.repeatedCl = .reject ∧ r = .rejected)) ∨
       ((¬ ∃ es n, RecipientList contentLengthValue v es ∧ es ≠ [] ∧ (∀ e ∈ es, decValue e = n)) ∧
          r = .invalid)))

/-- RFC 9110 8.6; RFC 9112 6.3: accepting repeated Content-Length values uses
one decimal field value, not the invalid list. No normalization is required
when framing ignores Content-Length (Transfer-Encoding, HEAD, 1xx, 204, 304,
or a successful CONNECT response). -/
def NeedsClNormalization (active : Prop) (fs : List Field) (n : Nat) : Prop :=
  active ∧ combinedValue fs (str "Transfer-Encoding") = none ∧
  ∃ v es, combinedValue fs (str "Content-Length") = some v ∧
    ¬ contentLengthValue v ∧ RecipientList contentLengthValue v es ∧ es ≠ [] ∧
    ∀ e ∈ es, decValue e = n

/-- RFC 9110 8.6: preserve other received fields and replace the accepted
Content-Length list by a single numeral of the same value. -/
def NormalizeContentLength (active : Prop) (fs normalized : List Field) : Prop :=
  ((¬ ∃ n, NeedsClNormalization active fs n) ∧ normalized = fs) ∨
  (∃ n v, NeedsClNormalization active fs n ∧ contentLengthValue v ∧ decValue v = n ∧
    valuesOf normalized (str "Content-Length") = [v] ∧
    ∀ name, ciEq name (str "Content-Length") = false →
      valuesOf normalized name = valuesOf fs name)

/-- Facts about the message the framing depends on. For a response, the request
method it answers. -/
structure FramingCtx where
  isRequest : Bool
  /-- method of the request a response answers -/
  requestMethod : Bytes
  /-- status code of a response -/
  status : Nat
  fields : List Field

/-- Message body length, RFC 9112 6.3, in its order of precedence. -/
def Framing (ch : Choices) (c : FramingCtx) (r : Except FramingError BodyKind) : Prop :=
  let te := combinedValue c.fields (str "Transfer-Encoding")
  let hasCl := countOf c.fields (str "Content-Length") > 0
  -- item 1
  if c.isRequest = false ∧ (c.requestMethod = str "HEAD" ∨ isInformational c.status = true ∨
      c.status = 204 ∨ c.status = 304) then
    (if c.status = 101 then r = .ok .switched
     -- RFC 9110 9.3.6: even 204 switches a successful CONNECT to tunnel mode;
     -- tunnel octets are not an HTTP message body, so item 1 still holds.
     else if c.requestMethod = str "CONNECT" ∧ isSuccessful c.status = true then r = .ok .tunnel
     else r = .ok .none)
  -- item 2
  else if c.isRequest = false ∧ c.requestMethod = str "CONNECT" ∧ isSuccessful c.status = true then
    r = .ok .tunnel
  else match te with
  | some tv =>
    -- item 3: both present
    (hasCl ∧ ch.bothClTe = .reject ∧ r = .error .bothClTe) ∨
    ((¬ hasCl ∨ ch.bothClTe = .useTransferEncoding) ∧
      ((¬ ∃ tcs, TransferEncodingValue tv tcs) ∧
        (if c.isRequest = false ∧ ch.invalidTeUntilClose = true then r = .ok .untilCloseOpaque
         else r = .error .invalidTransferEncoding) ∨
       ∃ tcs, TransferEncodingValue tv tcs ∧
        -- item 4
        (if chunkedFinal tcs then r = .ok (.chunked tcs.dropLast)
         else if c.isRequest then r = .error .teNotChunkedFinal
         else r = .ok (.untilClose tcs))))
  | none =>
    ∃ cl, ContentLength ch c.fields cl ∧
      match cl with
      | .invalid => r = .error .invalidContentLength          -- item 5
      | .rejected => r = .error .repeatedClRejected
      | .value n => r = .ok (.length n)                       -- item 6
      | .absent => if c.isRequest then r = .ok .none          -- item 7
                   else r = .ok (.untilClose [])               -- item 8

/-- The chunked transfer coding does not define parameters; their presence SHOULD
be treated as an error (RFC 9112 7.1). -/
def chunkedHasParams (fields : List Field) : Prop :=
  ∃ tv tcs, combinedValue fields (str "Transfer-Encoding") = some tv ∧
    TransferEncodingValue tv tcs ∧ ∃ tc ∈ tcs, isChunked tc = true ∧ tc.params ≠ []

/-- The compression codings: "compress" (and "x-compress"), "deflate", "gzip"
(and "x-gzip") (RFC 9112 7.2). -/
def isCompressionCoding (tc : TransferCoding) : Bool :=
  ciEq tc.name (str "compress") || ciEq tc.name (str "x-compress") ||
    ciEq tc.name (str "deflate") || ciEq tc.name (str "gzip") || ciEq tc.name (str "x-gzip")

/-- "The compression codings do not define any parameters. The presence of
parameters with any of these compression codings SHOULD be treated as an error."
(RFC 9112 7.2) -/
def compressionHasParams (fields : List Field) : Prop :=
  ∃ tv tcs, combinedValue fields (str "Transfer-Encoding") = some tv ∧
    TransferEncodingValue tv tcs ∧ ∃ tc ∈ tcs, isCompressionCoding tc = true ∧ tc.params ≠ []

/-! ### The message body as a recipient reads it -/

/-- One chunk as a recipient reads it: the size line through bare-CR handling,
BWS allowed (RFC 9112 2.2, 7.1, 7.1.1). -/
def RecvChunk (ch : Choices) (s : Bytes) (c : Chunk) : Prop :=
  ∃ raw line, s = raw ++ CRLF ++ c.data ++ CRLF ∧ bLF ∉ raw ∧ NormCR ch raw line ∧
    ChunkSizeLine BWS line c.data.length c.exts ∧ c.data ≠ []

/-- A chunked body as a recipient reads it, with the bytes after it. The trailer
section's lines get the same field-line handling as header lines; the trailer
section ends at the first empty line (RFC 9112 7.1, 7.1.2). -/
def RecvChunked (ch : Choices) (allowFold : Bool) (s : Bytes) (cb : ChunkedBody)
    (rest : Bytes) (tlen : Nat) : Prop :=
  ∃ parts lastRaw lastLine tsect tlines endT,
    s = concat parts ++ lastRaw ++ CRLF ++ tsect ++ endT ++ rest ∧
    Each2 (RecvChunk ch) parts cb.chunks ∧
    bLF ∉ lastRaw ∧ NormCR ch lastRaw lastLine ∧ LastChunkLine BWS lastLine cb.lastExts ∧
    Lines ch tsect tlines ∧ LineEnd ch [] endT ∧
    RecvFieldSection ch false allowFold tlines cb.trailers ∧
    tsect.length = tlen

/-- The raw trailer lines of a chunked body at the start of `s` (RFC 9112 7.1,
7.1.2), before obs-fold handling. -/
def ChunkedTrailerLines (ch : Choices) (s : Bytes) (tlines : List Bytes) : Prop :=
  ∃ parts chunks lastRaw lastLine exts tsect endT rest,
    s = concat parts ++ lastRaw ++ CRLF ++ tsect ++ endT ++ rest ∧
    Each2 (RecvChunk ch) parts chunks ∧
    bLF ∉ lastRaw ∧ NormCR ch lastRaw lastLine ∧ LastChunkLine BWS lastLine exts ∧
    Lines ch tsect tlines ∧ LineEnd ch [] endT

/-- RFC 9110 5.4; RFC 9112 7.1.2: bytes of a trailer section already received,
without waiting for its terminating empty line to enforce a size limit. -/
def ChunkedTrailerPart (ch : Choices) (s part : Bytes) : Prop :=
  ∃ parts chunks lastRaw lastLine exts trailer,
    s = concat parts ++ lastRaw ++ CRLF ++ trailer ∧
    Each2 (RecvChunk ch) parts chunks ∧ bLF ∉ lastRaw ∧ NormCR ch lastRaw lastLine ∧
    LastChunkLine BWS lastLine exts ∧
    ((∃ sect ls endT rest, trailer = sect ++ endT ++ rest ∧ Lines ch sect ls ∧
        LineEnd ch [] endT ∧ part = sect) ∨
     ((¬ ∃ sect ls endT rest, trailer = sect ++ endT ++ rest ∧ Lines ch sect ls ∧
        LineEnd ch [] endT) ∧
       -- A lone CR at a line boundary can become the excluded final CRLF.
       ((∃ sect ls, trailer = sect ++ [bCR] ∧ Lines ch sect ls ∧ part = sect) ∨
        ((¬ ∃ sect ls, trailer = sect ++ [bCR] ∧ Lines ch sect ls) ∧ part = trailer))))

/-- The chunked body is malformed: no extension of the bytes received starts with a
chunked body (RFC 9112 7.1; for a client this is "decoding a supposedly chunked
transfer coding fails", RFC 9112 8). -/
def ChunkedBroken (ch : Choices) (allowFold : Bool) (s : Bytes) : Prop :=
  ¬ ∃ ext cb rest tlen, RecvChunked ch allowFold (s ++ ext) cb rest tlen

/-- The state of the connection after the bytes received so far. -/
inductive ConnEnd where
  /-- still open: more bytes may come -/
  | open
  /-- the peer closed the connection and the layer below indicated no error;
  over TLS, a valid closure alert was received (RFC 9112 9.8) -/
  | closed
  /-- the connection ended with an error indicated by the layer below: a reset,
  or over TLS a close without a valid closure alert received (RFC 9112 8 gives
  an "incomplete close" in TLS as such an error; 9.8) -/
  | closedWithError
deriving DecidableEq, Repr

/-- Reading a body of the given kind from the bytes after the header section:
`content` is the body after removing the chunked coding, `trailers` the trailer
fields, `after` what the connection carries next (`none`: the body ran until the
close), `tlen` the size of the trailer section. `conn` says whether and how the
connection ended after these bytes. A body delimited by the close is complete
only after a close with no error from the layer below: RFC 9112 8, "if the
header section was received intact, is considered complete unless an error was
indicated by the underlying connection", and 9.8, "A response that has neither
chunked transfer coding nor Content-Length is complete only if a valid closure
alert has been received." A body framed by Content-Length or chunked is complete
once its bytes are in, however the connection ends (9.8 items 1 and 2). -/
inductive ReadBody (ch : Choices) (allowFold : Bool) (conn : ConnEnd) :
    BodyKind → Bytes → Bytes → List Field → Option Bytes → Nat → Prop
  | none {s : Bytes} : ReadBody ch allowFold conn .none s [] [] (some s) 0
  | tunnel {s : Bytes} : ReadBody ch allowFold conn .tunnel s [] [] (some s) 0
  | switched {s : Bytes} : ReadBody ch allowFold conn .switched s [] [] (some s) 0
  | length {n : Nat} {body rest : Bytes} :
      body.length = n → ReadBody ch allowFold conn (.length n) (body ++ rest) body [] (some rest) 0
  | chunked {others : List TransferCoding} {s rest : Bytes} {cb : ChunkedBody} {tlen : Nat} :
      RecvChunked ch allowFold s cb rest tlen →
      ReadBody ch allowFold conn (.chunked others) s cb.content cb.trailers (some rest) tlen
  | untilClose {tcs : List TransferCoding} {s : Bytes} :
      conn = .closed → ReadBody ch allowFold conn (.untilClose tcs) s s [] none 0
  | untilCloseOpaque {s : Bytes} :
      conn = .closed → ReadBody ch allowFold conn .untilCloseOpaque s s [] none 0

/-! ## Messages as a recipient decodes them -/

/-- A request as delivered to the application. -/
structure Request where
  method : Bytes
  target : Target
  version : Version
  headers : List Field
  /-- the content after removing the chunked coding -/
  content : Bytes
  /-- codings still applied to `content`, in order applied (RFC 9112 6.1) -/
  codings : List TransferCoding
  trailers : List Field
  /-- The host information the server uses for the request: for an
  absolute-form target, the target's authority without userinfo (empty when it
  has none), ignoring any received Host field (RFC 9112 3.2.2); otherwise the
  Host field value, if any. -/
  hostInfo : Option Bytes
deriving DecidableEq, Repr

/-- A response as delivered to the application. -/
structure Response where
  version : Version
  status : Nat
  reason : Bytes
  headers : List Field
  content : Bytes
  /-- codings still applied to `content`, in order applied; `none` when the
  Transfer-Encoding value does not parse (`BodyKind.untilCloseOpaque`), so the
  content carries codings the recipient cannot name -/
  codings : Option (List TransferCoding)
  trailers : List Field
deriving DecidableEq, Repr

def codingsOf : BodyKind → List TransferCoding
  | .chunked others => others
  | .untilClose tcs => tcs
  | _ => []

/-- The codings of a response body; `none` for an unparseable Transfer-Encoding. -/
def respCodingsOf : BodyKind → Option (List TransferCoding)
  | .untilCloseOpaque => none
  | k => some (codingsOf k)

/-- Connection options of a message, from its combined Connection field value
(RFC 9110 7.6.1; options are case-insensitive). -/
def hasConnectionOption (fields : List Field) (opt : Bytes) : Prop :=
  ∃ v opts, combinedValue fields (str "Connection") = some v ∧ ConnectionValue v opts ∧
    ∃ o ∈ opts, ciEq o opt = true

/-- Host = uri-host [ ":" port ] (RFC 9110 7.2). -/
def hostValue : Lang := cat host (opt (cat (lit [bColon]) port))

/-- The Host rules a server enforces (RFC 9112 3.2): an HTTP/1.1 request has a
Host field; no request has more than one Host field line; the Host value is
valid. -/
def HostOk (version : Version) (fields : List Field) : Prop :=
  (version.atLeast11 = true → countOf fields (str "Host") ≥ 1) ∧
  countOf fields (str "Host") ≤ 1 ∧
  (∀ v ∈ valuesOf fields (str "Host"), hostValue v)

/-- An authority without its userinfo and "@" (RFC 9112 3.2, 3.2.2). -/
def Authority.withoutUserinfo (a : Authority) : Bytes := ({ a with userinfo := none } : Authority).render

/-- The host information of a URI: its authority without userinfo, or empty when
it has no authority (RFC 9112 3.2, 3.2.2). -/
def AbsUri.hostInfo (u : AbsUri) : Bytes := (u.authority.map Authority.withoutUserinfo).getD []

/-- The host information an origin server uses for a request (RFC 9112 3.2.2):
"When an origin server receives a request with an absolute-form of
request-target, the origin server MUST ignore the received Host header field
(if any) and instead use the host information of the request-target."
Otherwise the Host field. -/
def hostInfoOf : Target → List Field → Option Bytes
  | .absolute u, _ => some u.hostInfo
  | _, fs => (valuesOf fs (str "Host")).head?

/-- Connection context for reconstructing the target URI (RFC 9112 3.3).
The fixed scheme is provided by configuration or a trusted outbound gateway;
the optional default authority is the server's configured authority for this
connection, not a choice made by the parser. -/
structure TargetContext where
  fixedScheme : Option Bytes
  secured : Bool
  defaultAuthority : Option Authority
  /-- the connection is from a trusted gateway (RFC 9110 7.4) -/
  trustedGateway : Bool := false
  /-- the connection was secured via a certificate valid for the origin with this
  host information (RFC 9110 4.2.2, 7.4) -/
  certificateValidFor : Bytes → Bool := fun _ => false

/-- Reconstruct the target URI, including the configured-default alternative
for an empty authority (RFC 9112 3.3). A missing applicable default for http(s)
leaves no target URI and the server rejects the request. -/
def ReconstructedTarget (ctx : TargetContext) (r : Request) (u : AbsUri) : Prop :=
  match r.target with
  | .absolute a => u = a ∧ a.Valid ∧ a.httpHostOk
  | t =>
    let sc := ctx.fixedScheme.getD (if ctx.secured then str "https" else str "http")
    let auth := match t with
      | .authority h p => h ++ [bColon] ++ p
      | _ => ((valuesOf r.headers (str "Host")).head?).getD []
    ∃ a, a.Valid ∧ a.userinfo = none ∧
      ((auth ≠ [] ∧ hostValue auth ∧ a.render = auth) ∨
       ((auth = [] ∨ ¬ hostValue auth) ∧
        (if ciEq sc (str "http") || ciEq sc (str "https") then
          ctx.defaultAuthority = some a ∧ a.host ≠ []
         else a.render = []))) ∧
      u = ⟨sc, some a, (match t with | .origin p _ => p | _ => []),
        (match t with | .origin _ q => q | _ => none)⟩ ∧ u.Valid ∧ u.httpHostOk

/-- The decoded head of a request from its raw lines, before framing. -/
def RecvRequestHead (ch : Choices) (start : Bytes) (fls : List Bytes) (rl : RequestLine)
    (fields : List Field) : Prop :=
  RecvRequestLine ch start rl ∧
  RecvFieldSection ch true ch.foldAllowed fls fields

/-- The connection persists after this message (RFC 9112 9.3), from the recipient's
point of view, for a recipient that is not a proxy. -/
def persists (ch : Choices) (version : Version) (fields : List Field) : Prop :=
  ¬ hasConnectionOption fields (str "close") ∧
  (version.atLeast11 = true ∨
   (version = http10 ∧ hasConnectionOption fields (str "keep-alive") ∧ ch.honorKeepAlive = true))

/-- The server must close the connection after responding to a request with this
version and these fields. -/
def closeRequired (ch : Choices) (version : Version) (fields : List Field) : Prop :=
  -- RFC 9112 6.1: both Content-Length and Transfer-Encoding
  (countOf fields (str "Content-Length") > 0 ∧ countOf fields (str "Transfer-Encoding") > 0) ∨
  -- RFC 9112 6.1: an HTTP/1.0 message with Transfer-Encoding
  (version = http10 ∧ countOf fields (str "Transfer-Encoding") > 0) ∨
  -- RFC 9112 9.3, 9.6: "close", or a connection that does not persist
  ¬ persists ch version fields

/-- A complete, valid request at the start of `input`, under the choices and within
the limits: request-line, field section, Host rules, target rules, framing and
body. `rest` is what follows the request: the next pipelined request, unless the
server's response to this request is 101 (the bytes belong to the new protocol,
RFC 9110 7.8) or a 2xx to CONNECT (tunnel data, RFC 9110 9.3.6); see
`ServerTraceOk`.
`mustClose` says the server must close the connection after its response. -/
def RecvRequest (lim : Limits) (ch : Choices) (input : Bytes) (conn : ConnEnd) (req : Request)
    (rest : Bytes) (mustClose : Prop) : Prop :=
  ∃ start fls afterHead rl kind tlen,
    HeadSplit ch true input start fls afterHead ∧
    RecvRequestLine ch start rl ∧
    (∃ kept logical, RecvFieldSectionL ch true ch.foldAllowed fls kept logical req.headers ∧
      -- RFC 9110 5.4: field lines as processed, after obs-fold replacement
      FieldLinesWithin lim.maxFieldLine kept logical) ∧
    req.method = rl.method ∧ req.target = rl.target ∧ req.version = rl.version ∧
    req.hostInfo = hostInfoOf rl.target req.headers ∧
    -- limits (RFC 9112 3, RFC 9110 5.4); the method limit is only a SHOULD (see
    -- `RequestError.methodTooLong`)
    rl.target.render.length ≤ lim.maxTarget ∧
    (headFieldBytes ch input).length - afterHead.length ≤ lim.maxHeader ∧
    -- Host (RFC 9112 3.2)
    HostOk rl.version req.headers ∧
    -- CONNECT port (RFC 9110 9.3.6); http(s) host (RFC 9110 4.2.1, 4.2.2)
    (∀ h p, rl.target = .authority h p → connectPortValid p) ∧
    (∀ u, rl.target = .absolute u → u.httpHostOk) ∧
    -- framing (RFC 9112 6.3)
    Framing ch ⟨true, [], 0, req.headers⟩ (.ok kind) ∧
    ReadBody ch ch.foldAllowed conn kind afterHead req.content req.trailers (some rest) tlen ∧
    req.codings = codingsOf kind ∧
    tlen ≤ lim.maxTrailer ∧
    -- RFC 9110 5.4: individual trailer field limits apply as well as total size
    (∀ others, kind = .chunked others → ∃ tlines kept logical,
      ChunkedTrailerLines ch afterHead tlines ∧
      RecvFieldSectionL ch false ch.foldAllowed tlines kept logical req.trailers ∧
      FieldLinesWithin lim.maxFieldLine kept logical) ∧
    (mustClose ↔ closeRequired ch rl.version req.headers)

/-- What a recipient knows about field definitions beyond the fields this spec
knows. -/
structure FieldDefs where
  /-- fields whose definition allows a comma-separated list (RFC 9110 5.3),
  beyond `listBasedKnown` -/
  listBased : Bytes → Bool
  /-- fields whose definition "explicitly permits and instructs how the trailer
  field value can be safely merged" into the header section (RFC 9112 7.1.2;
  RFC 9110 6.5.1) -/
  mergeable : Bytes → Bool
  /-- `merge n hs ts out`: `out` are the header line values of field `n` after
  merging the trailer values `ts` into the header values `hs`, as the field's
  definition instructs -/
  merge : Bytes → List Bytes → List Bytes → List Bytes → Prop
  /-- RFC 9110 5.5: application-specific contexts in which retained controls
  cannot be reinterpreted by a downstream HTTP parser. This is knowledge of
  the field's use, not a per-message parsing choice. -/
  safeCtlContext : Field → Bool := fun _ => false

/-- RFC 9110 6.5.1: "A sender MUST NOT generate a trailer field unless the sender
knows the corresponding header field name's definition permits the field to be
sent in trailers." and "A recipient MUST NOT merge a trailer field into a header
section unless the recipient understands the corresponding header field
definition and that definition explicitly permits and defines how trailer field
values can be safely merged." These
are the fields RFC 9110 (18.4, Table 9), RFC 9111 (8.1) and RFC 9112 (12.1)
define, by the section of their definition, less the four whose definitions
permit them in trailers: ETag (RFC 9110 8.8.3), Accept-Ranges (14.3), and
Authentication-Info (11.6.3) and Proxy-Authentication-Info (11.7.3) when the
authentication scheme allows it, which the application's field knowledge says.
External field definitions cannot override the definitions in these
specifications. -/
def headerOnlyNames : List Bytes := [
  -- RFC 9110
  str "Accept", -- 12.5.1
  str "Accept-Charset", -- 12.5.2
  str "Accept-Encoding", -- 12.5.3
  str "Accept-Language", -- 12.5.4
  str "Allow", -- 10.2.1
  str "Authorization", -- 11.6.2
  str "Connection", -- 7.6.1
  str "Content-Encoding", -- 8.4
  str "Content-Language", -- 8.5
  str "Content-Length", -- 8.6
  str "Content-Location", -- 8.7
  str "Content-Range", -- 14.4
  str "Content-Type", -- 8.3
  str "Date", -- 6.6.1
  str "Expect", -- 10.1.1
  str "From", -- 10.1.2
  str "Host", -- 7.2
  str "If-Match", -- 13.1.1
  str "If-Modified-Since", -- 13.1.3
  str "If-None-Match", -- 13.1.2
  str "If-Range", -- 13.1.5
  str "If-Unmodified-Since", -- 13.1.4
  str "Last-Modified", -- 8.8.2
  str "Location", -- 10.2.2
  str "Max-Forwards", -- 7.6.2
  str "Proxy-Authenticate", -- 11.7.1
  str "Proxy-Authorization", -- 11.7.2
  str "Range", -- 14.2
  str "Referer", -- 10.1.3
  str "Retry-After", -- 10.2.3
  str "Server", -- 10.2.4
  str "TE", -- 10.1.4
  str "Trailer", -- 6.6.2
  str "Upgrade", -- 7.8
  str "User-Agent", -- 10.1.5
  str "Vary", -- 12.5.5
  str "Via", -- 7.6.3
  str "WWW-Authenticate", -- 11.6.1
  str "*", -- 12.5.5, reserved
  -- RFC 9111
  str "Age", -- 5.1
  str "Cache-Control", -- 5.2
  str "Expires", -- 5.3
  str "Pragma", -- 5.4
  str "Warning", -- 5.5
  -- RFC 9112
  str "Close", -- 9.6, reserved
  str "MIME-Version", -- B.1
  str "Transfer-Encoding"] -- 6.1

/-- A field the specifications define only for the header section
(`headerOnlyNames`); names compare without regard to case (RFC 9110 5.1). -/
def headerOnlyField (n : Bytes) : Bool := headerOnlyNames.any (fun c => ciEq n c)

/-- RFC 9110 5.5: retained CTLs require a safe application-specific context.
CR, LF and NUL are never retained, even in such a context. -/
def FieldsSafe (defs : FieldDefs) (fs : List Field) : Prop :=
  ∀ f ∈ fs, bCR ∉ f.value ∧ bLF ∉ f.value ∧ bNUL ∉ f.value ∧
    (f.value.all (fun x => !isCtl x || x == bHTAB) = true ∨
      (headerOnlyField f.name = false ∧ defs.safeCtlContext f = true))

/-- RFC 9112 7.1.2: decide separately for each trailer occurrence whether to
store, merge or discard it, preserving order and never duplicating an occurrence.
RFC 9110 6.5.1: advertising TE trailers disables discarding. -/
inductive TrailerPartition (preserve : Prop) : List Field → List Field → List Field → Prop
  | nil : TrailerPartition preserve [] [] []
  | keep {f fs kept merged} : TrailerPartition preserve fs kept merged →
      TrailerPartition preserve (f :: fs) (f :: kept) merged
  | merge {f fs kept merged} : TrailerPartition preserve fs kept merged →
      TrailerPartition preserve (f :: fs) kept (f :: merged)
  | discard {f fs kept merged} : ¬ preserve → TrailerPartition preserve fs kept merged →
      TrailerPartition preserve (f :: fs) kept merged

/-- The header and trailer fields a recipient delivers (`dh`, `dt`) for the
received ones (`rh`, `rt`). Header lines follow RFC 9110 5.3 (`FieldsEquiv`:
lines combined only for list-based fields). Trailer fields (RFC 9112 7.1.2): "A
recipient that removes the chunked coding from a message MAY selectively retain
or discard the received trailer fields. A recipient that retains a received
trailer field MUST either store/forward the trailer field separately from the
received header fields or merge the received trailer field into the header
section. A recipient MUST NOT merge a received trailer field into the header
section unless its corresponding header field definition explicitly permits and
instructs how the trailer field value can be safely merged." So each retained
trailer is either among `dt` or in `merged`, only for a mergeable field, and the
header values of a merged field are the ones its definition gives. Names with
`skip` are not compared. -/
def FieldsDelivered (defs : FieldDefs) (skip : Bytes → Bool) (rh rt dh dt : List Field)
    (preserve : Prop := False) :
    Prop :=
  ∃ kept merged : List Field, TrailerPartition preserve rt kept merged ∧
    FieldsEquiv (listBasedKnown defs.listBased) (fun _ => false) kept dt ∧
    (∀ f ∈ merged, headerOnlyField f.name = false ∧ defs.mergeable f.name = true) ∧
    FieldsEquiv (listBasedKnown defs.listBased)
      (fun n => skip n || !(valuesOf merged n).isEmpty) rh dh ∧
    (∀ n, skip n = false → valuesOf merged n ≠ [] →
      defs.merge n (valuesOf rh n) (valuesOf merged n) (valuesOf dh n))

/-- What the server may deliver for a decoded request: the same request, with
the fields as `FieldsDelivered` allows. The host information is the one RFC
9112 3.2.2 requires; for an absolute-form target the received Host field is
ignored, so the delivered Host lines are dropped or carry that host
information. -/
def Delivers (defs : FieldDefs) (r d : Request) : Prop :=
  FieldsSafe defs (r.headers ++ r.trailers) ∧
  d.method = r.method ∧ d.target = r.target ∧ d.version = r.version ∧
  d.hostInfo = r.hostInfo ∧
  (∃ normalized, NormalizeContentLength True r.headers normalized ∧
   match r.target with
   | .absolute _ =>
     FieldsDelivered defs (fun n => ciEq n (str "Host")) normalized r.trailers d.headers d.trailers ∧
     (valuesOf d.headers (str "Host") = [] ∨ valuesOf d.headers (str "Host") = r.hostInfo.toList)
   | _ => FieldsDelivered defs (fun _ => false) normalized r.trailers d.headers d.trailers) ∧
  d.content = r.content ∧ d.codings = r.codings

/-! ## Server: what it may do with received bytes -/

/-- What a server does with the bytes received on a connection. -/
inductive ServerOutcome where
  /-- Process this request; `close` says the server closes the connection after
  responding. `rest` is the next request, or, when the server answers 101 or a
  2xx to CONNECT, the start of the new protocol's or the tunnel's data
  (RFC 9110 7.8, 9.3.6; `ServerTraceOk`). -/
  | accept (req : Request) (rest : Bytes) (close : Bool)
  /-- Send an error response with this status, then close (`none`) or keep reading
  at the given remainder. -/
  | reject (status : Nat) (rest : Option Bytes)
  /-- Send an interim 100 (Continue) response and keep reading the request
  (RFC 9110 10.1.1, 15.2.1). -/
  | continue100
  /-- Send a final response with this status before the request content has been
  read, determined from the request head (RFC 9110 10.1.1: "an immediate
  response with a final status code, if that status can be determined by
  examining just the method, target URI, and header fields"; RFC 9112 9.3: the
  server then reads the entire body or closes). `head` is the request head
  delivered to the application (content and trailers empty), `none` when the
  response answers an error in the request. `close`: the server closes the
  connection after it; otherwise it goes on reading the body (`Progress.answered`). -/
  | respondEarly (head : Option Request) (status : Nat) (close : Bool)
  /-- The request answered by `respondEarly` has been read to its end; the next
  request starts at `rest` (RFC 9112 9.3: "A server MUST read the entire request
  message body or close the connection after sending its response"). -/
  | finish (rest : Bytes)
  /-- Close without a response (allowed at any time, RFC 9112 9.5). -/
  | closeQuietly
  /-- Wait for more bytes. -/
  | wait
deriving DecidableEq, Repr

/-- What the server has already sent for the request at the start of the input. -/
inductive Progress where
  /-- nothing yet -/
  | fresh
  /-- an interim 100 (Continue) response -/
  | sent100
  /-- a final response (`ServerOutcome.respondEarly`), keeping the connection open -/
  | answered
deriving DecidableEq, Repr

/-- A header-level error in a request, with the action the RFC requires. -/
inductive RequestError where
  /-- whitespace between a field name and the colon: MUST 400 (RFC 9112 5.1) -/
  | wsBeforeColon
  /-- obs-fold anywhere in the request message (header or trailer section), with
  the server choosing to reject: MUST 400 (RFC 9112 5.2) -/
  | obsFold
  /-- missing Host in HTTP/1.1, more than one Host line, or invalid Host value:
  MUST 400 (RFC 9112 3.2) -/
  | host
  /-- request-target longer than the server parses: MUST 414 (RFC 9112 3) -/
  | targetTooLong
  /-- header section larger than the server processes: MUST 4xx (RFC 9110 5.4) -/
  | headerTooLarge
  /-- trailer section larger than the server processes: MUST 4xx (RFC 9110 5.4) -/
  | trailerTooLarge
  /-- method longer than any implemented: SHOULD 501 (RFC 9112 3) -/
  | methodTooLong
  /-- CONNECT with an empty or invalid port: MUST reject (RFC 9110 9.3.6) -/
  | connectPort
  /-- http or https absolute-form with an empty host: MUST reject (RFC 9110 4.2.1,
  4.2.2) -/
  | httpEmptyHost
  /-- http or https absolute-form with userinfo: "Before making use of an \"http\"
  or \"https\" URI reference received from an untrusted source, a recipient
  SHOULD parse for userinfo and treat its presence as an error" (RFC 9110 4.2.4);
  a request from the network is from an untrusted source -/
  | userinfo
  /-- the Expect field has a member other than 100-continue: the server MAY answer
  417 (RFC 9110 10.1.1) -/
  | expectationFailed
  /-- a framing error (RFC 9112 6.3) -/
  | framing (e : FramingError)
  /-- the request uses a transfer coding the server does not understand: SHOULD 501
  (RFC 9112 6.1) -/
  | unknownCoding
  /-- the chunked coding has parameters: SHOULD be treated as an error (RFC 9112 7.1) -/
  | chunkedParams
  /-- a compression coding (compress, x-compress, deflate, gzip, x-gzip) has
  parameters: SHOULD be treated as an error (RFC 9112 7.2) -/
  | compressionParams
  /-- the chunked body is malformed (RFC 9112 7.1) -/
  | badChunked
  /-- the request-line is invalid: SHOULD 400, or a 301 redirect with the
  request-target properly encoded (RFC 9112 3.2); also SHOULD 400 and close
  (RFC 9112 2.2) -/
  | badRequestLine
  /-- the request's major version is not 1: the server MAY answer 505 (RFC 9110
  15.6.6) -/
  | versionNotSupported
  /-- the request has a message body but no Content-Length: the server MAY answer
  411 (RFC 9112 6.3; RFC 9110 15.5.12) -/
  | lengthRequired
  /-- the request content is larger than the server is willing to process
  (`Choices.maxContent`): the server MAY answer 413 and terminate the request
  or close (RFC 9110 15.5.14) -/
  | contentTooLarge
  /-- the chunk extensions of the request are longer in total than the server
  takes (`Limits.maxChunkExt`): "A server ought to limit the total length of chunk
  extensions received in a request to an amount reasonable for the services
  provided, in the same way that it applies length limitations and timeouts for
  other parts of a message, and generate an appropriate 4xx (Client Error)
  response if that amount is exceeded." (RFC 9112 7.1.1) -/
  | chunkExtTooLarge
  /-- the scheme-specific requirements of the target URI are not met on this
  connection: "Unless the connection is from a trusted gateway, an origin server
  MUST reject a request if any scheme-specific requirements for the target URI
  are not met. In particular, a request for an \"https\" resource MUST be rejected
  unless it has been received over a connection that has been secured via a
  certificate valid for that target URI's origin" (RFC 9110 7.4); 421 is the
  status for it (15.5.20) -/
  | misdirected
  /-- anything else in the header section that does not match the HTTP-message
  grammar, including an element made invalid by a bare CR or whitespace after the
  start-line: SHOULD 400 and close (RFC 9112 2.2). Applies as soon as no extension
  of the octets received can be a valid request head. -/
  | malformed
deriving DecidableEq, Repr

/-- The header section has ended (under the choices), so the server can judge it. -/
def headComplete (ch : Choices) (input : Bytes) : Prop :=
  ∃ start fls rest, HeadSplitAny ch true input start fls rest

/-- Some field line has whitespace between its name and the colon: a line, after
bare-CR handling, of the form token RWS ":" ... (RFC 9112 5.1). -/
def hasWsBeforeColon (ch : Choices) (input : Bytes) : Prop :=
  ∃ start fls rest, HeadSplit ch true input start fls rest ∧
    ∃ raw ∈ fls, ∃ norm, NormCR ch raw norm ∧ ∃ n w tail, norm = n ++ w ++ [bColon] ++ tail ∧
      token n ∧ RWS w

/-- The header section has an obs-fold: a whitespace-preceded line after a field
line (RFC 9112 5.2). -/
def hasObsFold (ch : Choices) (input : Bytes) : Prop :=
  ∃ start fls rest norms, HeadSplit ch true input start fls rest ∧ Each2 (NormCR ch) fls norms ∧
    ∃ pre a c post, norms = pre ++ a :: c :: post ∧ startsWs a = false ∧ startsWs c = true

/-- The request decodes as far as its head under these choices, with these
fields and this request-line (the head is well-formed, ignoring the semantic
checks). -/
def headDecodes (ch : Choices) (input : Bytes) (rl : RequestLine) (fields : List Field)
    (afterHead : Bytes) : Prop :=
  ∃ start fls, HeadSplit ch true input start fls afterHead ∧ RecvRequestHead ch start fls rl fields

/-- A field line as the server reads it to find where a rejected request ends:
a field line, or a field line with whitespace between the name and the colon
with that whitespace removed (the field name is the token before it, RFC 9112
5.1). -/
def RecvFieldLineFraming (ch : Choices) (s : Bytes) (f : Field) : Prop :=
  RecvFieldLine ch s f ∨
  ∃ w tail, s = f.name ++ w ++ tail ∧ RWS w ∧ RecvFieldLine ch (f.name ++ tail) f

/-- The head as the server reads it to frame the request after answering it with
an error: the request-line is valid, and the field lines decode with any
obs-fold replaced by SP and whitespace before a colon removed. RFC 9112 5.1 asks
only "reject, with a response status code of 400" for whitespace before the
colon, and RFC 9112 5.2 only "reject the message by sending a 400" for an
obs-fold the server does not replace; neither requires closing, so a server
that reads the rest of the request this way may keep the connection. For a
head that `headDecodes`, this gives the same fields. -/
def headFrames (ch : Choices) (input : Bytes) (rl : RequestLine) (fields : List Field)
    (afterHead : Bytes) : Prop :=
  ∃ start fls norms kept logical, HeadSplit ch true input start fls afterHead ∧
    RecvRequestLine ch start rl ∧
    Each2 (NormCR ch) fls norms ∧ DropLeadingWs ch norms kept ∧
    Unfold true kept logical ∧ Each2 (RecvFieldLineFraming ch) logical fields

/-- `P` holds for every way the bytes received so far can go on to complete the
header section (and some way exists). An error the RFC ties to receiving
certain octets applies as soon as the octets received make it unavoidable, not
only once the header section has ended (RFC 9112 2.2, 3). For an input whose
header section has ended, this is `P` of the input. -/
def Inevitably (ch : Choices) (input : Bytes) (P : Bytes → Prop) : Prop :=
  (∃ ext, headComplete ch (input ++ ext)) ∧
  ∀ ext, headComplete ch (input ++ ext) → P (input ++ ext)

/-- The start-line of a complete header section is not a valid request-line. -/
def badRequestLineIn (ch : Choices) (s : Bytes) : Prop :=
  ∃ start fls rest, HeadSplitAny ch true s start fls rest ∧ ¬ ∃ rl, RecvRequestLine ch start rl

/-- The trailer section of the request's chunked body has an obs-fold: a
whitespace-preceded line after a field line (RFC 9112 5.2 covers the whole
request message). -/
def hasTrailerObsFold (ch : Choices) (input : Bytes) : Prop :=
  ∃ rl fs ah others, headDecodes ch input rl fs ah ∧
    Framing ch ⟨true, [], 0, fs⟩ (.ok (.chunked others)) ∧
    ∃ tlines norms, ChunkedTrailerLines ch ah tlines ∧ Each2 (NormCR ch) tlines norms ∧
      ∃ pre a c post, norms = pre ++ a :: c :: post ∧ startsWs a = false ∧ startsWs c = true

/-- obs-fold in the request, with the server choosing to reject (RFC 9112 5.2). -/
def obsFoldErrorAt (ch : Choices) (input : Bytes) : Prop :=
  ch.obsFold = .reject ∧ (Inevitably ch input (hasObsFold ch) ∨ hasTrailerObsFold ch input)

/-- The header section, or one field line in it, is larger than the server
processes (RFC 9110 5.4). The header section is judged on the bytes received so
far. A field line is judged as the server processes it, after obs-fold
replacement (`FieldLinesWithin`): the field section decodes, and every way of
decoding it (every number of SP replacing each obs-fold) leaves a line over
the limit, so the server cannot accept the request. -/
def headerTooLargeAt (lim : Limits) (ch : Choices) (input : Bytes) : Prop :=
  (∃ h, headPart ch input h ∧ h.length > lim.maxHeader) ∨
  FieldLineTooLong ch lim.maxFieldLine (headFieldBytes ch input) ∨
  (∃ start fls rest, HeadSplitAny ch true input start fls rest ∧
    (∃ kept logical fs, RecvFieldSectionL ch true ch.foldAllowed fls kept logical fs) ∧
    ∀ kept logical fs, RecvFieldSectionL ch true ch.foldAllowed fls kept logical fs →
      ¬ FieldLinesWithin lim.maxFieldLine kept logical)

/-- The chunk extension octets of a chunk-size line: what follows its chunk-size
(`ChunkSizeLine`: chunk-size = 1*HEXDIG, then chunk-ext; RFC 9112 7.1, 7.1.1),
BWS and separators included. -/
def chunkExtOctets (line : Bytes) : Nat := (line.dropWhile isHexdig).length

/-- The line that starts at the front of `s`, as far as it has arrived, without
its line end. -/
def lineStart (s : Bytes) : Bytes :=
  let l := s.takeWhile (fun x => x != bLF)
  if l.getLast? = some bCR then l.dropLast else l

/-- `n` octets of chunk extensions have arrived in the chunked body at the front
of `s` (RFC 9112 7.1.1: "the total length of chunk extensions received in a
request"): those of whole chunks, and those of the chunk-size or last-chunk
line that follows them, as far as it has arrived. -/
def ChunkExtReceived (ch : Choices) (s : Bytes) (n : Nat) : Prop :=
  ∃ parts chunks tail, s = concat parts ++ tail ∧ Each2 (RecvChunk ch) parts chunks ∧
    n = ((parts.map (fun p => chunkExtOctets (lineStart p))).sum) +
      chunkExtOctets (lineStart tail)

/-- The scheme of the request's target URI as the server reconstructs it (RFC
9112 3.3): the absolute-form's own, else the connection's. -/
def targetScheme (tctx : TargetContext) : Target → Bytes
  | .absolute u => u.scheme
  | _ => tctx.fixedScheme.getD (if tctx.secured then str "https" else str "http")

/-- RFC 9110 7.4: the request is for an "https" resource and the connection is
not secured via a certificate valid for that origin, and is not from a trusted
gateway. A CONNECT target names a tunnel destination, not a resource of this
origin. -/
def MisdirectedAt (tctx : TargetContext) (rl : RequestLine) (fs : List Field) : Prop :=
  tctx.trustedGateway = false ∧ (∀ h p, rl.target ≠ .authority h p) ∧
  ciEq (targetScheme tctx rl.target) (str "https") = true ∧
  ¬ (tctx.secured = true ∧
    ∃ a, hostInfoOf rl.target fs = some a ∧ tctx.certificateValidFor a = true)

/-- Which request errors apply to `input` under the choices. Errors about the
header section's syntax and the request-line apply as soon as the bytes received
make them unavoidable (`Inevitably`, and for `malformed` as soon as no extension
of the input can decode as a request head); the others are judged on a complete
header section, and the body errors on the body. -/
def RequestErrorAt (lim : Limits) (ch : Choices) (understood : TransferCoding → Bool)
    (tctx : TargetContext) (input : Bytes) (_conn : ConnEnd) : RequestError → Prop
  | .wsBeforeColon => Inevitably ch input (hasWsBeforeColon ch)
  | .obsFold => obsFoldErrorAt ch input
  | .host => ∃ rl fs ah, headDecodes ch input rl fs ah ∧ ¬ HostOk rl.version fs
  | .targetTooLong =>
      -- RFC 9112 3: MUST 414 for "a request-target longer than any URI it wishes
      -- to parse", as soon as every valid request-line the input can still
      -- become has such a target
      (∃ ext start fls rest m t v, HeadSplit ch true (input ++ ext) start fls rest ∧
        RecvRequestWords ch start m t v) ∧
      ∀ ext start fls rest m t v, HeadSplit ch true (input ++ ext) start fls rest →
        RecvRequestWords ch start m t v → t.length > lim.maxTarget
  | .headerTooLarge => headerTooLargeAt lim ch input
  | .trailerTooLarge =>
      ∃ rl fs ah others, headDecodes ch input rl fs ah ∧
        Framing ch ⟨true, [], 0, fs⟩ (.ok (.chunked others)) ∧
        ((∃ part, ChunkedTrailerPart ch ah part ∧
           (part.length > lim.maxTrailer ∨ FieldLineTooLong ch lim.maxFieldLine part)) ∨
         (∃ tlines, ChunkedTrailerLines ch ah tlines ∧
           (∃ kept logical ts, RecvFieldSectionL ch false ch.foldAllowed tlines kept logical ts) ∧
           ∀ kept logical ts, RecvFieldSectionL ch false ch.foldAllowed tlines kept logical ts →
             ¬ FieldLinesWithin lim.maxFieldLine kept logical))
  | .methodTooLong =>
      (∃ ext start fls rest m t v, HeadSplit ch true (input ++ ext) start fls rest ∧
        RecvRequestWords ch start m t v) ∧
      ∀ ext start fls rest m t v, HeadSplit ch true (input ++ ext) start fls rest →
        RecvRequestWords ch start m t v → m.length > lim.maxMethod
  | .connectPort => ∃ rl fs ah h p, headDecodes ch input rl fs ah ∧ rl.target = .authority h p ∧
      ¬ connectPortValid p
  | .httpEmptyHost => ∃ rl fs ah u, headDecodes ch input rl fs ah ∧ rl.target = .absolute u ∧
      ¬ u.httpHostOk
  | .userinfo => ∃ rl fs ah u a ui, headDecodes ch input rl fs ah ∧ rl.target = .absolute u ∧
      u.isHttpOrHttps = true ∧ u.authority = some a ∧ a.userinfo = some ui
  | .expectationFailed => ∃ rl fs ah, headDecodes ch input rl fs ah ∧ hasOtherExpectation fs
  | .framing e => ∃ rl fs ah, headDecodes ch input rl fs ah ∧ Framing ch ⟨true, [], 0, fs⟩ (.error e)
  | .unknownCoding => ∃ rl fs ah k, headDecodes ch input rl fs ah ∧
      Framing ch ⟨true, [], 0, fs⟩ (.ok k) ∧ ∃ tc ∈ codingsOf k, understood tc = false
  | .chunkedParams => ∃ rl fs ah, headDecodes ch input rl fs ah ∧ chunkedHasParams fs
  | .compressionParams => ∃ rl fs ah, headDecodes ch input rl fs ah ∧ compressionHasParams fs
  | .badChunked => ∃ rl fs ah others, headDecodes ch input rl fs ah ∧
      Framing ch ⟨true, [], 0, fs⟩ (.ok (.chunked others)) ∧
      ChunkedBroken ch ch.foldAllowed ah ∧
      -- an obs-fold in the trailer section that the server rejects is the 400 of
      -- RFC 9112 5.2, not a generic chunked error
      ¬ obsFoldErrorAt ch input
  | .badRequestLine => Inevitably ch input (badRequestLineIn ch)
  | .versionNotSupported => ∃ rl fs ah, headDecodes ch input rl fs ah ∧ rl.version.major ≠ 1
  | .lengthRequired => ∃ rl fs ah others, headDecodes ch input rl fs ah ∧
      Framing ch ⟨true, [], 0, fs⟩ (.ok (.chunked others)) ∧
      countOf fs (str "Content-Length") = 0
  | .contentTooLarge => ∃ rl fs ah kind, headDecodes ch input rl fs ah ∧
      Framing ch ⟨true, [], 0, fs⟩ (.ok kind) ∧
      -- every way the body can still complete carries more content than the
      -- server is willing to process (judged as soon as that is certain, e.g.
      -- from Content-Length or a chunk-size)
      (∃ ext c t r tl, ReadBody ch ch.foldAllowed .open kind (ah ++ ext) c t (some r) tl) ∧
      ∀ ext c t r tl, ReadBody ch ch.foldAllowed .open kind (ah ++ ext) c t (some r) tl →
        c.length > ch.maxContent
  | .chunkExtTooLarge => ∃ rl fs ah others n, headDecodes ch input rl fs ah ∧
      Framing ch ⟨true, [], 0, fs⟩ (.ok (.chunked others)) ∧
      ChunkExtReceived ch ah n ∧ n > lim.maxChunkExt
  | .misdirected => ∃ rl fs ah, headDecodes ch input rl fs ah ∧ MisdirectedAt tctx rl fs
  | .malformed =>
      -- RFC 9112 2.2: the octets received do not match the HTTP-message grammar,
      -- as soon as no extension of them can be a valid request head
      (¬ ∃ ext rl fs ah, headDecodes ch (input ++ ext) rl fs ah) ∧
      ¬ Inevitably ch input (hasWsBeforeColon ch) ∧
      ¬ (ch.obsFold = .reject ∧ Inevitably ch input (hasObsFold ch)) ∧
      ¬ Inevitably ch input (badRequestLineIn ch)

/-- The status codes a required error response may carry (MUST level). -/
def ErrorStatusOk : RequestError → Nat → Prop
  | .wsBeforeColon, s => s = 400
  | .obsFold, s => s = 400
  | .host, s => s = 400
  | .targetTooLong, s => s = 414
  | .headerTooLarge, s => isClientError s = true
  | .trailerTooLarge, s => isClientError s = true
  | .chunkExtTooLarge, s => isClientError s = true
  | .framing .teNotChunkedFinal, s => s = 400
  | .framing .invalidContentLength, s => s = 400
  | .framing .repeatedClRejected, s => s = 400
  | .framing .invalidTransferEncoding, s => s = 400
  | .badRequestLine, s => isErrorStatus s = true ∨ s = 301
  | .versionNotSupported, s => isErrorStatus s = true
  | .lengthRequired, s => s = 411
  | .contentTooLarge, s => s = 413
  | .expectationFailed, s => s = 417
  | _, s => isErrorStatus s = true

/-- The error requires closing the connection after the response (RFC 9112 6.1,
6.3 items 4 and 5). For the other errors the connection can only stay open when
the server can read the whole request (`RequestEnd`, `headFrames`), which a head
that does not decode even leniently, or a malformed body, rules out. -/
def ErrorMustClose : RequestError → Bool
  | .framing .teNotChunkedFinal => true
  | .framing .invalidContentLength => true
  | .framing .repeatedClRejected => true
  | .framing .invalidTransferEncoding => true
  | .framing .bothClTe => true
  | _ => false

/-- The SHOULD-level answer to an error (RFC 9112 2.2, 3, 3.2, 6.1, 7.1, 7.2; RFC 9110
4.2.4, 9.3.6): status, and whether the server closes the connection after it.
Whitespace before a colon and a rejected obs-fold are octets that do not match
the HTTP-message grammar, so RFC 9112 2.2 adds "SHOULD respond with a 400 (Bad
Request) response and close the connection". -/
def RecommendedAnswer : RequestError → Nat → Bool → Prop
  | .methodTooLong, s, _ => s = 501
  | .unknownCoding, s, _ => s = 501
  | .malformed, s, c => s = 400 ∧ c = true
  | .badChunked, s, c => s = 400 ∧ c = true
  | .badRequestLine, s, c => (s = 400 ∧ c = true) ∨ s = 301
  | .wsBeforeColon, s, c => s = 400 ∧ c = true
  | .obsFold, s, c => s = 400 ∧ c = true
  | .connectPort, s, _ => s = 400
  | .httpEmptyHost, s, _ => s = 400
  | .chunkedParams, s, _ => s = 400
  | .compressionParams, s, _ => s = 400
  | e, s, c => ErrorStatusOk e s ∧ (ErrorMustClose e = true → c = true)

/-- Where the request ends when the server keeps the connection after responding
to it: only when the server can frame it and has read the whole body (RFC 9112
9.3: "A server MUST read the entire request message body or close the
connection after sending its response"). The head is read as `headFrames` reads
it, so an error the RFC answers with only a 400 (whitespace before a colon, a
rejected obs-fold, also in the trailer section) does not force a close. The
connection must persist after the request (RFC 9112 9.3, 6.1): a request-line
that does not parse gives no received protocol version, and then "The
connection will close after the current response". -/
def RequestEnd (ch : Choices) (input : Bytes) (conn : ConnEnd) (rest : Bytes) : Prop :=
  ∃ rl fs ah kind content trailers, headFrames ch input rl fs ah ∧
    ¬ closeRequired ch rl.version fs ∧
    Framing ch ⟨true, [], 0, fs⟩ (.ok kind) ∧
    ∃ tlen, ReadBody ch true conn kind ah content trailers (some rest) tlen

/-- The head frames the request and its body has not fully arrived, and more
bytes could still complete it. A server may keep reading such a body before it
answers, even when an error already applies (RFC 9112 9.3: it MUST read the
entire body or close after responding). -/
def bodyPending (ch : Choices) (input : Bytes) (conn : ConnEnd) : Prop :=
  ∃ rl fs ah kind, headFrames ch input rl fs ah ∧ Framing ch ⟨true, [], 0, fs⟩ (.ok kind) ∧
    (¬ ∃ c t r tl, ReadBody ch true conn kind ah c t (some r) tl) ∧
    (∃ ext c t r tl, ReadBody ch true conn kind (ah ++ ext) c t (some r) tl)

/-- The request can be read to its end after an early response without closing:
its head frames it and the connection persists after it. -/
def canFinish (ch : Choices) (input : Bytes) : Prop :=
  ∃ rl fs ah kind, headFrames ch input rl fs ah ∧ ¬ closeRequired ch rl.version fs ∧
    Framing ch ⟨true, [], 0, fs⟩ (.ok kind)

/-- An outcome answers an applicable error: an error response, after which the
server closes or reads to the request's end; sent at once or before the content
has arrived (RFC 9110 10.1.1: "A server that responds with a final status code
before reading the entire request content ..."). -/
def AnswersError (ch : Choices) (input : Bytes) (conn : ConnEnd) (e : RequestError) :
    ServerOutcome → Prop
  | .reject s r => ErrorStatusOk e s ∧
      (match r with
       | none => True
       | some rest => ErrorMustClose e = false ∧ RequestEnd ch input conn rest)
  | .respondEarly h s c => h = none ∧ ErrorStatusOk e s ∧ conn = .open ∧ bodyPending ch input conn ∧
      (c = false → ErrorMustClose e = false ∧ canFinish ch input)
  | _ => False

/-- Errors that the server may choose to ignore and process the request anyway:
the SHOULD-only and MAY-only ones. -/
def ErrorOptional : RequestError → Bool
  | .methodTooLong => true
  | .unknownCoding => true
  | .chunkedParams => true
  | .compressionParams => true
  | .versionNotSupported => true
  | .lengthRequired => true
  | .contentTooLarge => true
  | .userinfo => true
  | .expectationFailed => true
  | _ => false

/-- Errors the RFC only permits answering (MAY), with no SHOULD to do so. -/
def ErrorMayOnly : RequestError → Bool
  | .versionNotSupported => true
  | .lengthRequired => true
  | .contentTooLarge => true
  | .expectationFailed => true
  | _ => false

/-- Errors with an explicitly required status or status class take precedence
over optional and generic error responses (RFC 9112 3, 3.2, 5.1, 5.2, 6.3;
RFC 9110 5.4). The RFC does not prescribe precedence between simultaneous
mandatory errors; one applicable mandatory error is answered. -/
def ErrorHasRequiredStatus : RequestError → Bool
  | .wsBeforeColon | .obsFold | .host | .targetTooLong | .headerTooLarge | .trailerTooLarge => true
  | .framing .teNotChunkedFinal | .framing .invalidContentLength | .framing .repeatedClRejected |
    .framing .invalidTransferEncoding => true
  | _ => false

/-- Specific required statuses outrank a general 4xx requirement when both
apply (RFC 9112 3, 3.2, 5.1, 5.2, 6.3; RFC 9110 5.4). If two different exact
statuses apply, the RFC supplies no relative precedence. -/
def ErrorExactStatus : RequestError → Option Nat
  | .wsBeforeColon | .obsFold | .host => some 400
  | .targetTooLong => some 414
  | .framing .teNotChunkedFinal | .framing .invalidContentLength | .framing .repeatedClRejected |
    .framing .invalidTransferEncoding => some 400
  | _ => none

/-- The framing indicates that request content will follow: chunked, or a
Content-Length above 0 (RFC 9110 10.1.1: "an indication that request content will
follow"; "if the framing indicates that there is no content" the server may omit
100). -/
def contentFollows : BodyKind → Prop
  | .chunked _ => True
  | .length n => n > 0
  | _ => False

/-- RFC 9110 10.1.1: "Upon receiving an HTTP/1.1 (or later) request that has a
method, target URI, and complete header section that contains a 100-continue
expectation and an indication that request content will follow, an origin server
MUST send either: an immediate response with a final status code, if that status
can be determined by examining just the method, target URI, and header fields,
or an immediate 100 (Continue) response to encourage the client to send the
request content. The origin server MUST NOT wait for the content before sending
the 100 (Continue) response." The rule binds while none of the content has
arrived ("A server MAY omit sending a 100 (Continue) response if it has already
received some or all of the content"). "A server that receives a 100-continue
expectation in an HTTP/1.0 request MUST ignore that expectation", so the version
is at least 1.1. -/
def expectsContinue (ch : Choices) (input : Bytes) : Prop :=
  ∃ rl fs ah kind, headFrames ch input rl fs ah ∧ rl.version.atLeast11 = true ∧
    hasExpect100 fs ∧ Framing ch ⟨true, [], 0, fs⟩ (.ok kind) ∧ contentFollows kind ∧ ah = []

/-- The request head as delivered before its content: the decoded head with no
content and no trailers yet. -/
def headRequest (rl : RequestLine) (fs : List Field) (kind : BodyKind) : Request :=
  ⟨rl.method, rl.target, rl.version, fs, [], codingsOf kind, [], hostInfoOf rl.target fs⟩

/-- The header section has not ended and is not yet too large: the server may
keep reading it before judging it, even when an error is already unavoidable
(the RFC sets no deadline for the response; `headerTooLarge` is the bound). -/
def headPending (lim : Limits) (ch : Choices) (input : Bytes) : Prop :=
  ¬ headComplete ch input ∧ ¬ headerTooLargeAt lim ch input

/-- What the server may do (MUST level plus the explicit choices) with the bytes
`input` received so far on a connection, starting at the current request;
`prog` is what it has already sent for that request; `conn` says whether the
client closed after them (a request is never delimited by the close, so the kind
of close does not matter here); `understood` is the set of transfer codings it
decodes (chunked always, RFC 9112 6.1); `defs` what it knows of field
definitions (list-based beyond `listBasedKnown`, mergeable trailers).

After a final response sent before the content (`Progress.answered`), the
server reads the rest of the request and goes on at the next one, or closes
(RFC 9112 9.3). Before that, a 100 (Continue) response may go to an HTTP/1.1
request whose content is still to come (RFC 9110 15.2: "A server MUST NOT send
a 1xx response to an HTTP/1.0 client"), and while `expectsContinue` holds and no
100 has been sent, the server does not wait (RFC 9110 10.1.1). A server that sent
100 "MUST ultimately send a final status code, once it receives and processes the
request content, unless the connection is closed prematurely": after 100 the
outcomes allowed are the same as before it, and each of them leads to a final
response except closing the connection. -/
def ServerAllowedUnder (lim : Limits) (ch : Choices) (understood : TransferCoding → Bool)
    (tctx : TargetContext) (defs : FieldDefs) (prog : Progress) (input : Bytes) (conn : ConnEnd) (out : ServerOutcome) :
    Prop :=
  let mandatory := fun e => RequestErrorAt lim ch understood tctx input conn e ∧ ErrorOptional e = false
  let undecided := (¬ ∃ req rest mc, RecvRequest lim ch input conn req rest mc) ∧
    ((¬ ∃ e, RequestErrorAt lim ch understood tctx input conn e) ∨ bodyPending ch input conn ∨
      headPending lim ch input)
  -- RFC 9110 10.1.1: "The origin server MUST NOT wait for the content before
  -- sending the 100 (Continue) response."
  let mustAnswerNow := prog = .fresh ∧ expectsContinue ch input
  match prog with
  | .answered =>
    -- RFC 9112 9.5
    out = .closeQuietly ∨
    -- RFC 9112 9.3: read the entire request, then go on at the next one
    (∃ rest, RequestEnd ch input conn rest ∧ out = .finish rest) ∨
    (conn = .open ∧ bodyPending ch input conn ∧ out = .wait)
  | _ =>
    -- a valid request: deliver it
    (∃ req rest mustClose d close, RecvRequest lim ch input conn req rest mustClose ∧
        (¬ ∃ e, mandatory e) ∧ out = .accept d rest close ∧ Delivers defs req d ∧
        (mustClose → close = true)) ∨
    -- an error the RFC gives a rule for
    (∃ e, RequestErrorAt lim ch understood tctx input conn e ∧
      ((¬ ∃ e', mandatory e') ∨ ErrorOptional e = false) ∧
      ((¬ ∃ e', RequestErrorAt lim ch understood tctx input conn e' ∧ ErrorHasRequiredStatus e' = true) ∨
        ErrorHasRequiredStatus e = true) ∧
      ((¬ ∃ e', RequestErrorAt lim ch understood tctx input conn e' ∧ ErrorExactStatus e' ≠ none) ∨
        ErrorExactStatus e ≠ none) ∧
      AnswersError ch input conn e out) ∨
    -- RFC 9110 5.5: controls without a safe field context make the message invalid
    ((¬ ∃ e, mandatory e) ∧ ∃ req rest mc s,
      RecvRequest lim ch input conn req rest mc ∧ ¬ FieldsSafe defs (req.headers ++ req.trailers) ∧
      isErrorStatus s = true ∧ out = .reject s none) ∨
    -- RFC 9112 9.5: "A client, server, or proxy MAY close the transport connection
    -- at any time."
    (out = .closeQuietly ∧
      (¬ ∃ e, RequestErrorAt lim ch understood tctx input conn e ∧ ErrorHasRequiredStatus e = true) ∧
      ¬ mustAnswerNow) ∨
    -- an incomplete request at end of input: MAY send an error response, then close
    -- (RFC 9112 8)
    (conn ≠ .open ∧ undecided ∧ (¬ ∃ e, mandatory e) ∧
      ∃ s, isErrorStatus s = true ∧ out = .reject s none) ∨
    -- not yet complete: wait, unless a 100-continue expectation must be answered
    (conn = .open ∧ undecided ∧ ¬ mustAnswerNow ∧ out = .wait) ∨
    -- an interim 100 (Continue) while the content is still to come (RFC 9110
    -- 10.1.1, 15.2.1; never to HTTP/1.0, 15.2)
    (conn = .open ∧ out = .continue100 ∧ bodyPending ch input conn ∧
      ∃ rl fs ah, headFrames ch input rl fs ah ∧ rl.version.atLeast11 = true) ∨
    -- a final response determined from the head, before the content (RFC 9110
    -- 10.1.1); afterwards the server reads the body or closes (RFC 9112 9.3)
    (conn = .open ∧ bodyPending ch input conn ∧ (¬ ∃ e, mandatory e) ∧
      ∃ rl fs ah kind d s c, headDecodes ch input rl fs ah ∧
        Framing ch ⟨true, [], 0, fs⟩ (.ok kind) ∧
        out = .respondEarly (some d) s c ∧ Delivers defs (headRequest rl fs kind) d ∧
        statusValid s = true ∧ isInformational s = false ∧ (c = false → canFinish ch input))

def ServerAllowed (lim : Limits) (understood : TransferCoding → Bool) (tctx : TargetContext)
    (defs : FieldDefs)
    (prog : Progress) (input : Bytes) (conn : ConnEnd) (out : ServerOutcome) : Prop :=
  ∃ ch, ServerAllowedUnder lim ch understood tctx defs prog input conn out

/-- The SHOULD-level server: also ignores at least one empty line before the
request-line (RFC 9112 2.2), answers errors with the recommended status, closes
after a request that does not match the grammar (RFC 9112 2.2), treats
parameters on chunked or a compression coding as an error (7.1, 7.2), treats
userinfo in an http(s) target as an error (RFC 9110 4.2.4), answers 501 for a
too-long method or unknown coding (3, 6.1), and supports request-lines of at
least 8000 octets (3). -/
def ServerRecommended (lim : Limits) (understood : TransferCoding → Bool)
    (tctx : TargetContext) (defs : FieldDefs) (prog : Progress) (input : Bytes) (conn : ConnEnd) (out : ServerOutcome) :
    Prop :=
  (∀ rl : RequestLine, rl.Valid → rl.render.length ≤ 8000 →
    rl.target.render.length ≤ lim.maxTarget ∧ rl.method.length ≤ lim.maxMethod) ∧
  ∃ ch, ch.emptyLinesBeforeRequest ≥ 1 ∧
    ServerAllowedUnder lim ch understood tctx defs prog input conn out ∧
    (prog ≠ .answered →
      ∀ e, RequestErrorAt lim ch understood tctx input conn e → ErrorMayOnly e = false →
      ((out = .wait ∨ out = .continue100) ∧ (bodyPending ch input conn ∨ headPending lim ch input)) ∨
      ∃ e', RequestErrorAt lim ch understood tctx input conn e' ∧ ErrorMayOnly e' = false ∧
        ((∃ s r, out = .reject s r ∧ RecommendedAnswer e' s r.isNone) ∨
         (∃ h s c, out = .respondEarly h s c ∧ RecommendedAnswer e' s c)))

/-- A server conforms when, with one fixed set of limits, each of its decisions is
allowed, whatever it has already sent for the current request. -/
def ServerConforms (impl : Progress → Bytes → ConnEnd → ServerOutcome)
    (understood : TransferCoding → Bool) (tctx : TargetContext) (defs : FieldDefs) : Prop :=
  (∀ tc, isChunked tc = true ∧ tc.params = [] → understood tc = true) ∧
  ∃ lim, ∀ prog input conn,
    ServerAllowed lim understood tctx defs prog input conn (impl prog input conn)

/-! ## Client: what it may do with received bytes -/

/-- What follows a response on the connection. -/
inductive After where
  /-- the next response starts here -/
  | next (rest : Bytes)
  /-- 2xx to CONNECT: the bytes are tunnel data (RFC 9112 6.3 item 2) -/
  | tunnel (rest : Bytes)
  /-- 101: the bytes belong to the new protocol (RFC 9110 7.8) -/
  | switched (rest : Bytes)
  /-- the client must close (the response was close-delimited, or the connection
  does not persist) -/
  | close
deriving DecidableEq, Repr

inductive ClientOutcome where
  /-- deliver the response `r`, processed as status `treatedAs` (RFC 9110 15) -/
  | response (r : Response) (treatedAs : Nat) (after : After)
  /-- record the response as incomplete; the connection is closed (RFC 9112 8) -/
  | incomplete
  /-- close the connection and discard the response (RFC 9112 6.3 item 5) -/
  | discard
  /-- close the connection on the client's own initiative (RFC 9112 9.5) -/
  | abort
  | wait
deriving DecidableEq, Repr

/-- A complete, valid response at the start of `input`, answering a request with
method `method`. -/
def RecvResponse (ch : Choices) (method : Bytes) (input : Bytes) (conn : ConnEnd) (resp : Response)
    (after : After) : Prop :=
  ∃ start fls afterHead sl kind next,
    HeadSplit ch false input start fls afterHead ∧
    RecvStatusLine ch start sl ∧
    -- a user agent MUST replace obs-fold (RFC 9112 5.2)
    RecvFieldSection ch true true fls resp.headers ∧
    resp.version = sl.version ∧ resp.status = sl.code ∧ resp.reason = sl.reason ∧
    Framing ch ⟨false, method, sl.code, resp.headers⟩ (.ok kind) ∧
    (∃ tlen, ReadBody ch true conn kind afterHead resp.content resp.trailers next tlen) ∧
    resp.codings = respCodingsOf kind ∧
    (if sl.version = http10 ∧ countOf resp.headers (str "Transfer-Encoding") > 0 then
      after = .close
     else match kind, next with
     | .tunnel, some r => after = .tunnel r
     | .switched, some r => after = .switched r
     | _, none => after = .close
     | _, some r =>
        -- RFC 9112 9.3 persistence; RFC 9112 6.1: an HTTP/1.0 message with
        -- Transfer-Encoding is treated as faulty framing and the connection closed
        let keep := persists ch sl.version resp.headers ∧
          ¬ (sl.version = http10 ∧ countOf resp.headers (str "Transfer-Encoding") > 0)
        (keep → after = .next r) ∧ (¬ keep → after = .close))

/-- The client's limit on received field lines (RFC 9110 5.4): "A client MAY
discard or truncate received field lines that are larger than the client wishes
to process if the field semantics are such that the dropped value(s) can be
safely ignored without changing the message framing or response semantics." -/
structure ClientFieldLimit where
  /-- the largest field line (name, colon, value) the client wishes to process -/
  maxFieldLine : Nat
  /-- fields whose values the client knows can be safely ignored without
  changing the response semantics -/
  ignorable : Bytes → Bool
  /-- RFC 9110 6.6.1: receipt time, when the recipient has a clock. -/
  clockNow : Option HttpDate := none

/-- Fields that frame the message or control the connection, which can never
be dropped without changing the message framing (RFC 9112 6.1, 6.3; RFC 9110
7.6.1, 7.8, 8.6). -/
def framingField (n : Bytes) : Bool :=
  ciEq n (str "Content-Length") || ciEq n (str "Transfer-Encoding") ||
    ciEq n (str "Connection") || ciEq n (str "Upgrade")

/-- A field line the client may discard or truncate (RFC 9110 5.4). -/
def ClientFieldLimit.mayTrim (cl : ClientFieldLimit) (f : Field) : Bool :=
  decide (f.name.length + 1 + f.value.length > cl.maxFieldLine) && cl.ignorable f.name &&
    !framingField f.name

/-- Received field lines after the client's discarding and truncating
(RFC 9110 5.4): each line is kept, or, when `mayTrim` allows, dropped or cut to
a prefix of its value. -/
inductive TrimFields (cl : ClientFieldLimit) (preserve : Prop) : List Field → List Field → Prop
  | nil : TrimFields cl preserve [] []
  | keep {f : Field} {rs ds : List Field} :
      TrimFields cl preserve rs ds → TrimFields cl preserve (f :: rs) (f :: ds)
  | drop {f : Field} {rs ds : List Field} :
      ¬ preserve → cl.mayTrim f = true → TrimFields cl preserve rs ds →
      TrimFields cl preserve (f :: rs) ds
  | truncate {f : Field} {v : Bytes} {rs ds : List Field} :
      cl.mayTrim f = true → v <+: f.value → TrimFields cl preserve rs ds →
      TrimFields cl preserve (f :: rs) ({ f with value := v } :: ds)

/-- What a client may deliver for a decoded response: field lines trimmed as RFC
9110 5.4 allows, then the fields as `FieldsDelivered` allows (RFC 9110 5.3,
RFC 9112 7.1.2). -/
def DeliversResponse (cl : ClientFieldLimit) (defs : FieldDefs) (method : Bytes)
    (requestFields : List Field)
    (r d : Response) : Prop :=
  FieldsSafe defs (r.headers ++ r.trailers) ∧
  d.version = r.version ∧ d.status = r.status ∧ d.reason = r.reason ∧
  (∃ normalized refreshed h t,
    NormalizeContentLength (method ≠ str "HEAD" ∧ isInformational r.status = false ∧
      r.status ≠ 204 ∧ r.status ≠ 304 ∧
      ¬ (method = str "CONNECT" ∧ isSuccessful r.status = true)) r.headers normalized ∧
    RefreshResponseDate cl.clockNow normalized refreshed ∧
    TrimFields cl False refreshed h ∧
    TrimFields cl (hasTeTrailers requestFields) r.trailers t ∧
    FieldsDelivered defs (fun _ => false) h t d.headers d.trailers
      (hasTeTrailers requestFields)) ∧
  d.content = r.content ∧ d.codings = r.codings

/-- The head of a response decodes, with these fields. -/
def respHeadDecodes (ch : Choices) (input : Bytes) (sl : StatusLine) (fields : List Field)
    (afterHead : Bytes) : Prop :=
  ∃ start fls, HeadSplit ch false input start fls afterHead ∧ RecvStatusLine ch start sl ∧
    RecvFieldSection ch true true fls fields

/-- What a user agent may do with the bytes received for the first outstanding
request (method `method`: the method of the first request in
`outstandingMethods`, RFC 9112 9.2), MUST level plus the explicit choices.
`known` is the set of status codes the client recognizes; `cl` its limit on
field lines; `defs` what it knows of field definitions. `conn` says whether and
how the connection ended: a response delimited by the close is delivered only
after a clean close, and after a close with an error it is incomplete (RFC 9112
8, 9.8; see `ReadBody`). -/
def ClientAllowedUnder (ch : Choices) (known : Nat → Bool) (cl : ClientFieldLimit)
    (defs : FieldDefs)
    (method : Bytes) (requestFields : List Field) (input : Bytes) (conn : ConnEnd)
    (out : ClientOutcome) : Prop :=
  ch.obsFold = .replaceWithSP ∧ ch.emptyLinesBeforeRequest = 0 ∧
  (-- a valid response: deliver it, with an unrecognized status code treated as the
   -- x00 code of its class (RFC 9110 15)
   (∃ r a d t, RecvResponse ch method input conn r a ∧ out = .response d t a ∧
      DeliversResponse cl defs method requestFields r d ∧ StatusTreatment known r.status t) ∨
   -- RFC 9112 9.5: the client MAY close the connection at any time
   (out = .abort ∧
     -- RFC 9112 6.3, 8: voluntary closure does not erase a known framing
     -- error or the obligation to record a received incomplete response
     (¬ ∃ sl fs ah e, respHeadDecodes ch input sl fs ah ∧
       Framing ch ⟨false, method, sl.code, fs⟩ (.error e)) ∧
     (¬ ∃ sl fs ah others, respHeadDecodes ch input sl fs ah ∧
       Framing ch ⟨false, method, sl.code, fs⟩ (.ok (.chunked others)) ∧
       ChunkedBroken ch true ah) ∧
     (conn = .open ∨ ∃ r a, RecvResponse ch method input conn r a)) ∨
   -- invalid Content-Length, or both fields treated as an error, or a rejected
   -- repeated Content-Length: close and discard (RFC 9112 6.3 items 3, 5; RFC 9110 8.6);
   -- an unparseable Transfer-Encoding treated as an error: close and discard
   -- (RFC 9112 9.5), or else read until close (6.3 item 4) as a valid response
   (∃ sl fs ah e, respHeadDecodes ch input sl fs ah ∧
      Framing ch ⟨false, method, sl.code, fs⟩ (.error e) ∧ out = .discard) ∨
   -- RFC 9110 5.5: retaining controls is permitted only in a safe context
   (∃ r a, RecvResponse ch method input conn r a ∧
      ¬ FieldsSafe defs (r.headers ++ r.trailers) ∧ out = .discard) ∨
   -- a malformed chunked body: incomplete (RFC 9112 8)
   (∃ sl fs ah others, respHeadDecodes ch input sl fs ah ∧
      Framing ch ⟨false, method, sl.code, fs⟩ (.ok (.chunked others)) ∧
      ChunkedBroken ch true ah ∧ out = .incomplete) ∨
   -- a malformed header section: discard (no recovery, see the header)
   (headCompleteResp ch input ∧ (¬ ∃ sl fs ah, respHeadDecodes ch input sl fs ah) ∧
      out = .discard) ∨
   -- the connection closed before the message was complete: incomplete
   -- (RFC 9112 6.3 item 6, 8)
   (conn ≠ .open ∧ (¬ ∃ r a, RecvResponse ch method input conn r a) ∧
      (¬ ∃ sl fs ah e, respHeadDecodes ch input sl fs ah ∧
          Framing ch ⟨false, method, sl.code, fs⟩ (.error e)) ∧
      (headCompleteResp ch input → ∃ sl fs ah, respHeadDecodes ch input sl fs ah) ∧
      out = .incomplete) ∨
   -- not yet complete
   (conn = .open ∧ (¬ ∃ r a, RecvResponse ch method input conn r a) ∧
      (¬ ∃ sl fs ah others, respHeadDecodes ch input sl fs ah ∧
        Framing ch ⟨false, method, sl.code, fs⟩ (.ok (.chunked others)) ∧
        ChunkedBroken ch true ah) ∧
      (¬ ∃ sl fs ah e, respHeadDecodes ch input sl fs ah ∧
          Framing ch ⟨false, method, sl.code, fs⟩ (.error e)) ∧
      (headCompleteResp ch input → ∃ sl fs ah, respHeadDecodes ch input sl fs ah) ∧
      out = .wait))
where
  headCompleteResp (ch : Choices) (input : Bytes) : Prop :=
    ∃ start fls rest, HeadSplitAny ch false input start fls rest

def ClientAllowed (known : Nat → Bool) (cl : ClientFieldLimit) (defs : FieldDefs)
    (method : Bytes) (requestFields : List Field) (input : Bytes) (conn : ConnEnd)
    (out : ClientOutcome) : Prop :=
  ∃ ch, ClientAllowedUnder ch known cl defs method requestFields input conn out

/-- The SHOULD-level client: an invalid status code is processed as a 5xx
(RFC 9110 15), and parameters on the chunked coding or a compression coding are
treated as an error, so such a response is not delivered as valid (RFC 9112 7.1,
7.2). -/
def ClientRecommended (known : Nat → Bool) (cl : ClientFieldLimit) (defs : FieldDefs)
    (method : Bytes) (requestFields : List Field) (input : Bytes) (conn : ConnEnd)
    (out : ClientOutcome) : Prop :=
  ClientAllowed known cl defs method requestFields input conn out ∧
  ∀ r t a, out = .response r t a → StatusTreatmentRecommended known r.status t ∧
    ∀ ch r0, RecvResponse ch method input conn r0 a →
      ¬ chunkedHasParams r0.headers ∧ ¬ compressionHasParams r0.headers


/-! ## Senders: what a request must look like -/

/-- RFC 9110 5.3: a sender MUST NOT generate several lines of one name in a message,
headers and trailers together, unless the field is list-based, with the stated
Set-Cookie exception. Set-Cookie remains non-combinable. -/
def NoForbiddenRepeats (listBased : Bytes → Bool) (fs : List Field) : Prop :=
  ∀ f ∈ fs, countOf fs f.name ≥ 2 →
    listBased f.name = true ∨ ciEq f.name (str "Set-Cookie") = true

/-- The field line a sender SHOULD write (RFC 9112 5; RFC 9110 5.6.3). RFC 9112
5.1: "A field line value might be preceded and/or followed by optional
whitespace (OWS); a single SP preceding the field line value is preferred for
consistent readability by humans." RFC 9110 5.6.3: "For protocol elements where
optional whitespace is preferred to improve readability, a sender SHOULD
generate the optional whitespace as a single SP; otherwise, a sender SHOULD NOT
generate optional whitespace except as needed to overwrite invalid or unwanted
protocol elements during in-place message filtering." So: the name, a colon,
one SP, the value, and nothing after it. An endpoint of this spec generates its
messages and filters none in place. -/
def FieldLineSpare (s : Bytes) (f : Field) : Prop :=
  s = f.name ++ [bColon, bSP] ++ f.value ∧ fieldName f.name ∧ fieldValue f.value

/-- The line a sender SHOULD write is a field-line. -/
theorem FieldLineSpare.fieldLine {s : Bytes} {f : Field} (h : FieldLineSpare s f) :
    FieldLine s f := by
  obtain ⟨hs, hn, hv⟩ := h
  refine ⟨[bSP], [], ?_, hn, ⟨1, [bSP], [], rfl, ⟨bSP, rfl, rfl⟩, rfl⟩, hv, ⟨0, rfl⟩⟩
  rw [hs]
  simp

/-- A field section a sender generates: each line matches `line`, which is
field-line (RFC 9112 5) for the MUST-level rules and `FieldLineSpare` for the
SHOULD-level ones. No obs-fold (5.2) or bare CR (2.2) can occur, since
field-value excludes CR and LF. `lines` are the raw lines. -/
def SendFields (line : Bytes → Field → Prop) (lines : List Bytes) (fs : List Field) : Prop :=
  Each2 line lines fs

/-- RFC 9110 5.6.3, 5.6.4, for a field value whose grammar this spec knows
(`knownSyntaxField`): outside its quoted-strings every run of whitespace is one
SP, never HTAB (5.6.3: optional whitespace is a single SP where it is preferred
for readability and absent elsewhere; "A sender SHOULD generate RWS as a
single SP"); inside a quoted-string a backslash is followed only by DQUOTE or
backslash (5.6.4: "A sender SHOULD NOT generate a quoted-pair in a
quoted-string except where necessary to quote DQUOTE and backslash octets
occurring within that string"). In these grammars a DQUOTE outside a
quoted-string opens one (tokens hold no DQUOTE), so the scan follows the
quoted-strings of any value that matches its grammar. `quoted`: inside a
quoted-string; `escaped`: right after its backslash. -/
def spareFrom : Bool → Bool → Bytes → Bool
  | _, _, [] => true
  | quoted, escaped, x :: rest =>
    if escaped then (x == bDQUOTE || x == bBackslash) && spareFrom true false rest
    else if quoted then
      if x == bBackslash then spareFrom true true rest
      else spareFrom (x != bDQUOTE) false rest
    else
      x != bHTAB && !(x == bSP && rest.head? == some bSP) &&
        spareFrom (x == bDQUOTE) false rest

/-- A known field's value has no whitespace and no quoted-pair it could do
without (`spareFrom`). -/
def spareValue (v : Bytes) : Bool := spareFrom false false v

/-- The fields whose value grammar this spec states (`KnownFieldsGrammar`). -/
def knownSyntaxField (n : Bytes) : Bool :=
  ciEq n (str "Host") || ciEq n (str "Content-Type") || ciEq n (str "Content-Length") ||
    ciEq n (str "Transfer-Encoding") || ciEq n (str "Connection") || ciEq n (str "TE") ||
    ciEq n (str "Upgrade") || ciEq n (str "Trailer") || ciEq n (str "Date") ||
    ciEq n (str "Expect") || ciEq n (str "Allow") || ciEq n (str "Content-Range")

/-- RFC 9110 5.6.3, 5.6.4: every known field of a message a sender generates
is written sparingly. -/
def SpareFields (fs : List Field) : Prop :=
  ∀ f ∈ fs, knownSyntaxField f.name = true → spareValue f.value = true

/-- Transfer-Encoding as a sender generates it: `#transfer-coding` in the sender
list syntax, without BWS (RFC 9112 6.1, RFC 9110 5.6.1.1, 5.6.3). -/
def SenderTransferEncoding (s : Bytes) (tcs : List TransferCoding) : Prop :=
  ∃ raws, SenderList (fun r => ∃ tc, TransferCodingParseB (lit []) r tc) s raws ∧
    Each2 (TransferCodingParseB (lit [])) raws tcs

/-- A Content-Range field value (RFC 9110 14.4). -/
inductive ContentRange where
  /-- range-resp = incl-range "/" ( complete-length / "*" ), with incl-range =
  first-pos "-" last-pos, in units of `unit`; `complete` is `none` for "*" -/
  | range (unit : Bytes) (first last : Nat) (complete : Option Nat)
  /-- unsatisfied-range = "*/" complete-length -/
  | unsatisfied (unit : Bytes) (complete : Nat)
deriving DecidableEq, Repr

/-- Content-Range = range-unit SP ( range-resp / unsatisfied-range ), with
range-unit = token and first-pos, last-pos, complete-length = 1*DIGIT
(RFC 9110 14.1, 14.4). -/
def ContentRangeValue (s : Bytes) (cr : ContentRange) : Prop :=
  (∃ unit first last, token unit ∧ contentLengthValue first ∧ contentLengthValue last ∧
    ((s = unit ++ [bSP] ++ first ++ str "-" ++ last ++ [bSlash, bStar] ∧
        cr = .range unit (decValue first) (decValue last) none) ∨
     (∃ complete, contentLengthValue complete ∧
        s = unit ++ [bSP] ++ first ++ str "-" ++ last ++ [bSlash] ++ complete ∧
        cr = .range unit (decValue first) (decValue last) (some (decValue complete))))) ∨
  (∃ unit complete, token unit ∧ contentLengthValue complete ∧
    s = unit ++ [bSP, bStar, bSlash] ++ complete ∧ cr = .unsatisfied unit (decValue complete))

/-- RFC 9110 14.4: "A Content-Range field value is invalid if it contains a
range-resp that has a last-pos value less than its first-pos value, or a
complete-length value less than or equal to its last-pos value." -/
def ContentRange.Valid : ContentRange → Prop
  | .range _ first last complete => first ≤ last ∧ ∀ n, complete = some n → last < n
  | .unsatisfied _ _ => True

/-- RFC 9110 2.2: a sender MUST NOT generate an element that does not match its
grammar. For the fields this spec knows: Host (7.2), Content-Length (8.6),
Transfer-Encoding (RFC 9112 6.1), Connection (7.6.1), TE (10.1.4), Upgrade (7.8),
Date (6.6.1), Expect (10.1.1), Allow (10.2.1), Content-Range (14.4), each value
in the sender list syntax where it is a list. -/
def KnownFieldsGrammar (fs : List Field) : Prop :=
  (∀ v ∈ valuesOf fs (str "Host"), hostValue v) ∧
  (∀ v ∈ valuesOf fs (str "Content-Type"), mediaType v) ∧
  (∀ v ∈ valuesOf fs (str "Content-Length"), contentLengthValue v) ∧
  (∀ v ∈ valuesOf fs (str "Transfer-Encoding"), ∃ tcs, SenderTransferEncoding v tcs) ∧
  (∀ v ∈ valuesOf fs (str "Connection"), ∃ es, SenderList token v es) ∧
  (∀ v ∈ valuesOf fs (str "TE"),
    ∃ raws ms, SenderList (fun r => ∃ m, TEMemberParseB (lit []) r m) v raws ∧
      Each2 (TEMemberParseB (lit [])) raws ms) ∧
  (∀ v ∈ valuesOf fs (str "Upgrade"), ∃ es, SenderList protocol v es) ∧
  -- RFC 9110 6.6.2: Trailer = #field-name
  (∀ v ∈ valuesOf fs (str "Trailer"), ∃ es, SenderList fieldName v es) ∧
  -- RFC 9110 6.6.1, 5.6.7: Date = HTTP-date, generated as IMF-fixdate
  (∀ v ∈ valuesOf fs (str "Date"), ∃ d, ImfFixdate v d) ∧
  -- RFC 9110 10.1.1: Expect = #expectation
  (∀ v ∈ valuesOf fs (str "Expect"), ∃ es, SenderList expectation v es) ∧
  -- RFC 9110 10.2.1: Allow = #method; method = token (9.1)
  (∀ v ∈ valuesOf fs (str "Allow"), ∃ es, SenderList token v es) ∧
  -- RFC 9110 14.4: Content-Range, and not one the section calls invalid
  (∀ v ∈ valuesOf fs (str "Content-Range"), ∃ cr, ContentRangeValue v cr ∧ cr.Valid) ∧
  -- RFC 9112 9.6: Close is reserved as a field name
  countOf fs (str "Close") = 0

/-- RFC 9110 2.3: "At a minimum, a recipient MUST be able to parse and process
protocol element lengths that are at least as long as the values that it
generates for those same protocol elements in other messages." The elements an
endpoint of this spec both generates and receives are the field line, the
header section and the trailer section; `Limits` is what its recipient holds
of each. A field section a sender generates, `lines` making up `sect`, is
within those limits, measured as the recipient measures them
(`headerTooLargeAt`, `FieldLinesWithin`, `RequestError.trailerTooLarge`): the
section in octets, each line without its CRLF. -/
def SectionWithin (maxSection maxLine : Nat) (sect : Bytes) (lines : List Bytes) : Prop :=
  sect.length ≤ maxSection ∧ ∀ l ∈ lines, l.length ≤ maxLine

/-- The chunked body a sender generates (`ChunkedStrict`, RFC 9112 7.1), with a
trailer section its own recipient would hold (RFC 9110 2.3, `SectionWithin`):
the trailer section is the field lines with their CRLFs, without the empty line
that ends the body (`ChunkedTrailerPart`). -/
def ChunkedSend (line : Bytes → Field → Prop) (own : Limits) (s : Bytes) (cb : ChunkedBody) :
    Prop :=
  ∃ parts last tlines, s = concat parts ++ last ++ CRLF ++ joinLines tlines ++ CRLF ∧
    Each2 (ChunkStrict (lit [])) parts cb.chunks ∧ LastChunkLine (lit []) last cb.lastExts ∧
    SendFields line tlines cb.trailers ∧
    SectionWithin own.maxTrailer own.maxFieldLine (joinLines tlines) tlines

/-- A field section written in one line form is written in any form that
includes it. -/
theorem SendFields.mono {line line' : Bytes → Field → Prop}
    (h : ∀ s f, line s f → line' s f) {lines : List Bytes} {fs : List Field}
    (hs : SendFields line lines fs) : SendFields line' lines fs := by
  unfold SendFields at hs ⊢
  induction hs with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (h _ _ hr) ih

theorem ChunkedSend.mono {line line' : Bytes → Field → Prop}
    (h : ∀ s f, line s f → line' s f) {own : Limits} {s : Bytes} {cb : ChunkedBody}
    (hc : ChunkedSend line own s cb) : ChunkedSend line' own s cb := by
  obtain ⟨parts, last, tlines, hs, hp, hl, ht, hw⟩ := hc
  exact ⟨parts, last, tlines, hs, hp, hl, ht.mono h, hw⟩

/-- A sender's chunked body is a strict chunked body. -/
theorem ChunkedSend.strict {own : Limits} {s : Bytes} {cb : ChunkedBody}
    (h : ChunkedSend FieldLine own s cb) : ChunkedStrict s cb := by
  obtain ⟨parts, last, tlines, hs, hp, hl, ht, _⟩ := h
  exact ⟨parts, last, tlines, hs, hp, hl, ht⟩

/-- The body a sender generates under the framing fields of `fs`. `content` is the
content with the codings `codings` (the Transfer-Encoding codings other than a
final chunked) already applied. With chunked final: a chunked body carrying
`content` (any partition into chunks, RFC 9112 7.1) with trailers `trailers`,
chunk extensions without BWS, and a trailer section within the sender's own
limits `own` (RFC 9110 2.3). Otherwise the body is `content` itself, with no
trailers. -/
def SendBody (line : Bytes → Field → Prop) (own : Limits) (fs : List Field) (content : Bytes)
    (codings : List TransferCoding) (trailers : List Field) (body : Bytes) : Prop :=
  match combinedValue fs (str "Transfer-Encoding") with
  | some tv =>
    ∃ tcs, SenderTransferEncoding tv tcs ∧
      (if chunkedFinal tcs then
        codings = tcs.dropLast ∧
        ∃ cb, ChunkedSend line own body cb ∧ cb.content = content ∧ cb.trailers = trailers
       else codings = tcs ∧ body = content ∧ trailers = [])
  | none => codings = [] ∧ body = content ∧ trailers = []

theorem SendBody.mono {line line' : Bytes → Field → Prop}
    (h : ∀ s f, line s f → line' s f) {own : Limits} {fs : List Field} {content : Bytes}
    {codings : List TransferCoding} {trailers : List Field} {body : Bytes}
    (hb : SendBody line own fs content codings trailers body) :
    SendBody line' own fs content codings trailers body := by
  unfold SendBody at hb ⊢
  cases hte : combinedValue fs (str "Transfer-Encoding") with
  | none =>
    rw [hte] at hb
    exact hb
  | some tv =>
    rw [hte] at hb
    obtain ⟨tcs, hs, hrest⟩ := hb
    refine ⟨tcs, hs, ?_⟩
    cases hc : chunkedFinal tcs with
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      exact hrest
    | true =>
      simp only [hc, ↓reduceIte] at hrest ⊢
      obtain ⟨hcod, cb, hcs, h1, h2⟩ := hrest
      exact ⟨hcod, cb, hcs.mono h, h1, h2⟩

/-- Fields that supply control information for or about the current connection
(RFC 9110 7.6.1). Known to this spec: TE (RFC 9110 10.1.4, 7.6.1), Upgrade
(7.8), Keep-Alive (7.6.1, the HTTP/1.0 mechanism of RFC 9112 9.3). Other fields:
the caller says. -/
def connectionSpecificKnown (other : Bytes → Bool) (n : Bytes) : Bool :=
  ciEq n (str "TE") || ciEq n (str "Upgrade") || ciEq n (str "Keep-Alive") || other n

/-- Fields intended for all recipients of the content (RFC 9110 7.6.1). Known to
this spec: Cache-Control, the RFC's example. Other fields: the caller says. -/
def endToEndKnown (other : Bytes → Bool) (n : Bytes) : Bool :=
  ciEq n (str "Cache-Control") || ciEq n (str "Content-Type") ||
    ciEq n (str "Content-Length") || ciEq n (str "Content-Encoding") ||
    ciEq n (str "Content-Language") || ciEq n (str "Content-Location") ||
    ciEq n (str "Date") || ciEq n (str "Trailer") || ciEq n (str "Expect") ||
    ciEq n (str "Host") || other n

/-- RFC 9110 7.6.1, for a sender: "When a field aside from Connection is used to
supply control information for or about the current connection, the sender MUST
list the corresponding field name within the Connection header field", and "A
sender MUST NOT send a connection option corresponding to a field that is
intended for all recipients of the content." -/
def ConnectionOptionsOk (connSpecific endToEnd : Bytes → Bool) (fs trailers : List Field) :
    Prop :=
  (∀ f ∈ fs ++ trailers, connectionSpecificKnown connSpecific f.name = true →
    ciEq f.name (str "Connection") = false → hasConnectionOption fs f.name) ∧
  (∀ v opts, combinedValue fs (str "Connection") = some v → ConnectionValue v opts →
    ∀ o ∈ opts, endToEndKnown endToEnd o = false)

/-- The default port of a scheme: 80 for "http" (RFC 9110 4.2.1), 443 for
"https" (RFC 9110 4.2.2); other schemes: the caller says. -/
def defaultPortOf (other : Bytes → Option Bytes) (scheme : Bytes) : Option Bytes :=
  if ciEq scheme (str "http") then some (str "80")
  else if ciEq scheme (str "https") then some (str "443")
  else other scheme

/-- Context a client generates a request in. -/
structure ClientSendCtx where
  /-- the client knows the server handles HTTP/1.1 (from configuration or a prior
  response; RFC 9112 6.1, 6.3) -/
  peerIs11 : Bool
  /-- the request goes to a proxy (RFC 9112 3.2.2) -/
  toProxy : Bool
  /-- the target URI the request is for (RFC 9112 3.2: "The client derives a
  request-target from its desired target URI") -/
  targetUri : AbsUri
  /-- the request is OPTIONS for the server as a whole (RFC 9112 3.2.4) -/
  serverWide : Bool
  /-- default ports of schemes other than http and https -/
  otherDefaultPort : Bytes → Option Bytes
  /-- the field definitions the client knows to be list-based -/
  listBased : Bytes → Bool
  /-- trailer field names whose definitions permit them in trailers (RFC 9110 6.5.1) -/
  trailerAllowed : Bytes → Bool
  /-- the client supports persistent connections (RFC 9112 9.3) -/
  persistent : Bool
  /-- connection-specific fields beyond `connectionSpecificKnown` (RFC 9110 7.6.1) -/
  connectionSpecific : Bytes → Bool
  /-- end-to-end fields beyond `endToEndKnown` (RFC 9110 7.6.1) -/
  endToEnd : Bytes → Bool
  /-- the client will wait for a 100 (Continue) response before sending the
  content (RFC 9110 10.1.1) -/
  waitsFor100 : Bool
  /-- RFC 9110 6.2: a normal request was tried and its response established
  that the server improperly handles the higher version. -/
  serverRejectedHigherVersion : Bool := false
  /-- RFC 9110 9.3.8: application-specific sensitive fields, in addition to
  credentials and cookies, that a TRACE echo could disclose. -/
  sensitiveField : Field → Bool := fun _ => false
  /-- RFC 9110 4.2.2: the connection the request is sent on is secured for the
  target URI's origin: TLS below, with the server authenticated as that origin
  (4.3.4), established before any octet of the request is written. From the
  owner of the connection. A response is read from the connection its request
  was sent on (RFC 9112 9.3), so the responses to requests sent on a secured
  connection are secured too. -/
  secured : Bool := false
  /-- RFC 9110 2.3: the size limits this client's own recipient applies to the
  responses it reads. -/
  ownLimits : Limits
  /-- RFC 9112 9.6: the client intends to close the connection once this
  request is answered. -/
  closesAfter : Bool := false
  /-- RFC 9112 6.3: the message body length is known in advance, when the
  request is generated. -/
  lengthKnown : Bool := true
  /-- RFC 9110 8.6, 9.3: methods, beyond POST and PUT (9.3.3, 9.3.4), whose
  definition gives enclosed content a meaning (PATCH of RFC 5789, say). -/
  anticipatesContent : Bytes → Bool := fun _ => false
  /-- RFC 9110 9.3.1, 9.3.2, 9.3.5: the origin server "has previously indicated,
  in or out of band, that such a request has a purpose and will be adequately
  supported": content in this GET, HEAD or DELETE request. -/
  originAcceptsContent : Bool := false

/-- The methods whose definition gives enclosed content a meaning (RFC 9110
8.6): POST (9.3.3) and PUT (9.3.4); others: the caller says. Method names are
case-sensitive (9.1). -/
def anticipatesContentKnown (other : Bytes → Bool) (m : Bytes) : Bool :=
  m == str "POST" || m == str "PUT" || other m

/-- Request a user agent generates, as bytes on the wire, with field lines
that each match `line` (`SendFields`). -/
def RequestSendWith (line : Bytes → Field → Prop) (ctx : ClientSendCtx) (req : Request)
    (bytes : Bytes) : Prop :=
  let rl : RequestLine := ⟨req.method, req.target, req.version⟩
  let te := combinedValue req.headers (str "Transfer-Encoding")
  ∃ lines body,
    -- RFC 9112 2.1, 2.2: no extra CRLF before or after; no whitespace between the
    -- start-line and the first field (field-line starts with a token)
    bytes = rl.render ++ CRLF ++ joinLines lines ++ CRLF ++ body ∧
    -- RFC 9112 3; RFC 9110 2.5: the client's own version
    rl.Valid ∧ (req.version = http11 ∨
      (req.version = http10 ∧ ctx.serverRejectedHigherVersion = true)) ∧
    ctx.targetUri.Valid ∧ ctx.targetUri.httpHostOk ∧
    SendFields line lines req.headers ∧ KnownFieldsGrammar (req.headers ++ req.trailers) ∧
    NoForbiddenRepeats (listBasedKnown ctx.listBased) (req.headers ++ req.trailers) ∧
    -- RFC 9112 3.2: exactly one Host, equal to the target URI's authority without
    -- userinfo, or empty when the target URI has no authority
    valuesOf req.headers (str "Host") = [ctx.targetUri.hostInfo] ∧
    -- RFC 9112 3.2.4: server-wide OPTIONS
    (ctx.serverWide = true → req.method = str "OPTIONS") ∧
    -- RFC 9112 3.2.1 - 3.2.4: the request-target, derived from the target URI
    (match req.target with
     | .authority h p =>
         -- RFC 9112 3.2.3: host and port from the target URI's authority, "except
         -- that it sends the scheme's default port if the target URI elides the
         -- port"; RFC 9110 9.3.6: the port is always sent
         req.method = str "CONNECT" ∧ connectPortValid p ∧
         ∃ a, ctx.targetUri.authority = some a ∧ h = a.host ∧
           ((∃ ap, a.port = some ap ∧ ap ≠ [] ∧ p = ap) ∨
            ((a.port = none ∨ a.port = some []) ∧
              defaultPortOf ctx.otherDefaultPort ctx.targetUri.scheme = some p))
     | .asterisk => req.method = str "OPTIONS" ∧ ctx.serverWide = true
     | .absolute u =>
         -- RFC 9112 3.2.2: to a proxy, the target URI in absolute-form
         ctx.toProxy = true ∧ req.method ≠ str "CONNECT" ∧ u = ctx.targetUri ∧
         -- RFC 9112 3.2.4: server-wide OPTIONS through a proxy names the server
         -- with an empty path and no query
         (ctx.serverWide = true → u.path = [] ∧ u.query = none) ∧
         -- RFC 9110 4.2.1, 4.2.2: no empty host; 4.2.4: no userinfo
         (u.isHttpOrHttps = true → ∃ a, u.authority = some a ∧ a.userinfo = none ∧ a.host ≠ [])
     | .origin p q =>
         -- RFC 9112 3.2.1: directly to the origin, "only the absolute path and query
         -- components of the target URI"; an empty path is sent as "/"
         ctx.toProxy = false ∧ req.method ≠ str "CONNECT" ∧ ctx.serverWide = false ∧
         p = (if ctx.targetUri.path = [] then [bSlash] else ctx.targetUri.path) ∧
         q = ctx.targetUri.query) ∧
    -- RFC 9112 6.1: Transfer-Encoding only to an HTTP/1.1 server; chunked at most
    -- once; no Content-Length with it (6.2). RFC 9112 6, 6.3: "The presence of a
    -- message body in a request is signaled by a Content-Length or
    -- Transfer-Encoding header field", and a request with a message body "MUST
    -- send either a valid Content-Length header field or use the chunked
    -- transfer coding": with Content-Length barred, a request that has
    -- Transfer-Encoding uses chunked, as the final coding (6.1; 6.3 item 4). An
    -- empty Transfer-Encoding value names no coding and is not sent.
    (∀ tv, te = some tv →
      ctx.peerIs11 = true ∧ req.version.atLeast11 = true ∧
      countOf req.headers (str "Content-Length") = 0 ∧
      ∃ tcs, SenderTransferEncoding tv tcs ∧ (tcs.filter isChunked).length ≤ 1 ∧
        chunkedFinal tcs = true) ∧
    -- RFC 9112 6.3: a request with a body has a valid Content-Length or chunked
    (te = none →
      (req.content ≠ [] → combinedValue req.headers (str "Content-Length") ≠ none) ∧
      (∀ v, combinedValue req.headers (str "Content-Length") = some v →
        contentLengthValue v ∧ decValue v = req.content.length)) ∧
    -- RFC 9110 9.3.6: "A CONNECT request message does not have content."
    (req.method = str "CONNECT" →
      req.content = [] ∧ req.trailers = [] ∧ te = none ∧ body = []) ∧
    -- RFC 9110 9.3.8: a client MUST NOT send content in TRACE
    (req.method = str "TRACE" → req.content = [] ∧
      ∀ f ∈ req.headers ++ req.trailers, ctx.sensitiveField f = false ∧
        ciEq f.name (str "Authorization") = false ∧
        ciEq f.name (str "Proxy-Authorization") = false ∧ ciEq f.name (str "Cookie") = false) ∧
    -- RFC 9110 9.3.7: OPTIONS content is accompanied by a valid Content-Type
    (req.method = str "OPTIONS" → req.content ≠ [] →
      ∃ v, valuesOf req.headers (str "Content-Type") = [v] ∧ mediaType v) ∧
    -- RFC 9110 6.5.1: trailers only where the definition permits
    (∀ f ∈ req.trailers, headerOnlyField f.name = false ∧ ctx.trailerAllowed f.name = true) ∧
    SendBody line ctx.ownLimits req.headers req.content req.codings req.trailers body ∧
    -- RFC 9112 7.4: no "chunked" in TE; TE goes with the "TE" connection option
    (∀ tv ms, combinedValue req.headers (str "TE") = some tv → TEValue tv ms →
      (∀ tc w, TEMember.coding tc w ∈ ms → isChunked tc = false) ∧
      hasConnectionOption req.headers (str "TE")) ∧
    -- RFC 9110 12.4.2: at most three digits after the decimal point (by QValue)
    -- RFC 9110 7.8: Upgrade goes with the "upgrade" connection option
    (countOf req.headers (str "Upgrade") > 0 → hasConnectionOption req.headers (str "Upgrade")) ∧
    -- RFC 9110 7.6.1
    ConnectionOptionsOk ctx.connectionSpecific ctx.endToEnd req.headers req.trailers ∧
    -- RFC 9112 9.3
    (ctx.persistent = false → hasConnectionOption req.headers (str "close")) ∧
    -- RFC 9110 10.1.1: "A client MUST NOT generate a 100-continue expectation in a
    -- request that does not include content."
    (hasExpect100 req.headers → req.content ≠ []) ∧
    -- RFC 9110 10.1.1: "A client that will wait for a 100 (Continue) response
    -- before sending the request content MUST send an Expect header field
    -- containing a 100-continue expectation."
    (ctx.waitsFor100 = true → hasExpect100 req.headers) ∧
    -- RFC 9110 4.2.2: "A client MUST ensure that its HTTP requests for an "https"
    -- resource are secured, prior to being communicated". A CONNECT request asks
    -- a proxy for a tunnel to the authority (9.3.6); it is not a request for the
    -- resource, and the requests for the resource then travel inside the tunnel,
    -- on a connection of their own to which this rule applies.
    (ciEq ctx.targetUri.scheme (str "https") = true → req.method ≠ str "CONNECT" →
      ctx.secured = true) ∧
    -- RFC 9110 2.3: the header section, with the empty line that ends it, and
    -- each of its field lines are no longer than this client's own recipient
    -- holds; the trailer section is bounded in `SendBody`
    SectionWithin ctx.ownLimits.maxHeader ctx.ownLimits.maxFieldLine
      (joinLines lines ++ CRLF) lines

theorem RequestSendWith.mono {line line' : Bytes → Field → Prop}
    (h : ∀ s f, line s f → line' s f) {ctx : ClientSendCtx} {req : Request} {bytes : Bytes}
    (hw : RequestSendWith line ctx req bytes) : RequestSendWith line' ctx req bytes := by
  obtain ⟨lines, body, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, rest⟩ := hw
  exact ⟨lines, body, h1, h2, h3, h4, h5, h6.mono h, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18.mono h, rest⟩

/-- Request a user agent generates, as bytes on the wire: the MUST-level rules. -/
def RequestSendOk (ctx : ClientSendCtx) (req : Request) (bytes : Bytes) : Prop :=
  RequestSendWith FieldLine ctx req bytes

/-- The SHOULD-level request: `RequestSendOk` with every field line written as
`FieldLineSpare` (RFC 9112 5.1; RFC 9110 5.6.3), and
* RFC 9110 5.6.3, 5.6.4: known field values without whitespace or quoted-pairs
  they could do without (`SpareFields`).
* RFC 9110 7.2: "A user agent that sends Host SHOULD send it as the first field
  in the header section of a request."
* RFC 9112 9.6: "A sender SHOULD send a Connection header field (Section 7.6.1
  of [HTTP]) containing the "close" connection option when it intends to close
  a connection."
* RFC 9112 6.3: "Unless a transfer coding other than chunked has been applied,
  a client that sends a request containing a message body SHOULD use a valid
  Content-Length header field if the message body length is known in advance,
  rather than the chunked transfer coding".
* RFC 9110 8.6: "A user agent SHOULD send Content-Length in a request when the
  method defines a meaning for enclosed content and it is not sending
  Transfer-Encoding. ... A user agent SHOULD NOT send a Content-Length header
  field when the request message does not contain content and the method
  semantics do not anticipate such data."
* RFC 9110 9.3.1, 9.3.2, 9.3.5: "A client SHOULD NOT generate content in a GET
  request unless it is made directly to an origin server that has previously
  indicated, in or out of band, that such a request has a purpose and will be
  adequately supported"; the same for HEAD and for DELETE. -/
def RequestSendRecommended (ctx : ClientSendCtx) (req : Request) (bytes : Bytes) : Prop :=
  let te := combinedValue req.headers (str "Transfer-Encoding")
  RequestSendWith FieldLineSpare ctx req bytes ∧
  SpareFields (req.headers ++ req.trailers) ∧
  (∃ f rest, req.headers = f :: rest ∧ ciEq f.name (str "Host") = true) ∧
  (ctx.closesAfter = true → hasConnectionOption req.headers (str "close")) ∧
  (ctx.lengthKnown = true → ∀ tv tcs, te = some tv → SenderTransferEncoding tv tcs →
    ∃ tc ∈ tcs, isChunked tc = false) ∧
  (anticipatesContentKnown ctx.anticipatesContent req.method = true → te = none →
    countOf req.headers (str "Content-Length") ≥ 1) ∧
  (req.content = [] → anticipatesContentKnown ctx.anticipatesContent req.method = false →
    countOf req.headers (str "Content-Length") = 0) ∧
  (req.method = str "GET" ∨ req.method = str "HEAD" ∨ req.method = str "DELETE" →
    req.content ≠ [] → ctx.toProxy = false ∧ ctx.originAcceptsContent = true)

/-- The SHOULD-level request meets the MUST-level rules. -/
theorem RequestSendRecommended.ok {ctx : ClientSendCtx} {req : Request} {bytes : Bytes}
    (h : RequestSendRecommended ctx req bytes) : RequestSendOk ctx req bytes :=
  h.1.mono fun _ _ => FieldLineSpare.fieldLine

/-! ## Senders: what a response must look like -/

/-- Context a server generates a response in. -/
structure ServerSendCtx where
  /-- the request's method -/
  method : Bytes
  /-- the request's version -/
  requestVersion : Version
  /-- the request's fields (Upgrade, TE) -/
  requestFields : List Field
  /-- for HEAD and 304: the content length a GET (200) response would have
  (RFC 9110 8.6) -/
  getLength : Option Nat
  listBased : Bytes → Bool
  trailerAllowed : Bytes → Bool
  persistent : Bool
  /-- connection-specific fields beyond `connectionSpecificKnown` (RFC 9110 7.6.1) -/
  connectionSpecific : Bytes → Bool
  /-- end-to-end fields beyond `endToEndKnown` (RFC 9110 7.6.1) -/
  endToEnd : Bytes → Bool
  /-- `layerBelow p q`: protocol `p` is a lower layer than protocol `q`
  (RFC 9110 7.8: protocols switched together are listed "in layer-ascending
  order") -/
  layerBelow : Bytes → Bytes → Bool
  /-- `prefers p q`: the server prefers protocol `p` to protocol `q` (RFC 9110
  7.8: Upgrade in a 426 or other response lists protocols "in order of
  descending preference") -/
  prefers : Bytes → Bytes → Bool
  /-- the protocols the server would accept, for a 426 response (RFC 9110 7.8,
  15.5.22) -/
  upgradeAcceptable : List Bytes
  /-- the origin server has a clock: "an implementation capable of providing a
  reasonable approximation of the current instant in UTC" (RFC 9110 5.6.7) -/
  hasClock : Bool
  /-- the clock's reading when the response is generated, if it has one -/
  clockNow : Option HttpDate
  /-- the response is sent before the server has read the entire request content
  (RFC 9110 10.1.1) -/
  beforeContentRead : Bool
  /-- RFC 9112 2.3: known or suspected inability to process HTTP/1.1 responses. -/
  clientNeedsDowngrade : Bool := false
  /-- RFC 9110 7.8: the selected protocol stack can honor this request's
  semantics. Supplied by the protocol implementations, not the HTTP parser. -/
  honorsRequest : List Bytes → Bool := fun _ => false
  /-- RFC 9110 2.3: the size limits this server's own recipient applies to the
  requests it reads. -/
  ownLimits : Limits
  /-- RFC 9110 15.5.2, 11.6.1: this WWW-Authenticate field value holds at least
  one challenge applicable to the target resource. The challenge grammar (11.3)
  and the authentication schemes are the application's. -/
  challengeApplies : Bytes → Bool := fun _ => false
  /-- RFC 9110 15.5.6, 10.2.1: the target resource's currently supported
  methods. -/
  allowedMethods : List Bytes := []
  /-- RFC 9110 15.3.7, 15.4.5: the names of the header fields that would have
  been sent in a 200 (OK) response to the same request. -/
  fieldsIn200 : List Bytes := []
  /-- RFC 9110 15.3.7: representation header fields beyond
  `representationHeaderKnown`. -/
  representationHeader : Bytes → Bool := fun _ => false
  /-- RFC 9110 15.3.7.2: a 206 response to this request transfers multiple
  parts; otherwise a single part (15.3.7.1). From the application's range
  handling (14.2). -/
  multipleParts : Bool := false
  /-- RFC 9110 15.3.7.2: the request asks for a single range (14.1.1, 14.2). -/
  singleRangeRequest : Bool := true
  /-- RFC 9110 14.6: this Content-Type value carries the boundary parameter
  the "multipart/byteranges" media type requires. Media type parameters are
  the application's; this spec knows the Content-Type grammar and the type
  and subtype (`isMultipartByteranges`). -/
  boundaryParam : Bytes → Bool := fun _ => false
  /-- RFC 9110 9.3.4: the representation data of the PUT request this responds
  to "was saved without any transformation applied to the content". -/
  putSavedUnchanged : Bool := false
  /-- RFC 9112 6.3: the length of the response's content is known when its head
  is generated, so the response can be length-delimited. -/
  lengthKnown : Bool := true
  /-- RFC 9110 9.3.2, for a final response to HEAD: the header fields with these
  names, in this order, are the ones the server would have sent "if the request
  method had been GET", less any "for which a value is determined only while
  generating the content". From the application, which knows its GET
  response. -/
  fieldsAsGet : List Bytes → Bool := fun _ => false

/-- A transfer coding is acceptable to the client that sent the request fields
`reqFields` (RFC 9112 7.4): chunked always ("chunked is always acceptable for
HTTP/1.1 recipients"); another coding only when the request's TE lists it with
a weight other than 0 ("a value of 0 means \"not acceptable\""; "If the TE field
value is empty or if no TE field is present, the only acceptable transfer coding
is chunked"). Names compare case-insensitively (RFC 9112 7: "All transfer-coding
names are case-insensitive"). -/
def acceptableCoding (reqFields : List Field) (tc : TransferCoding) : Prop :=
  isChunked tc = true ∨
  ∃ tv ms, combinedValue reqFields (str "TE") = some tv ∧ TEValue tv ms ∧
    (∃ tc' w, TEMember.coding tc' w ∈ ms ∧ ciEq tc'.name tc.name = true ∧ w ≠ some 0) ∧
    (∀ tc' w, TEMember.coding tc' w ∈ ms → ciEq tc'.name tc.name = true → w ≠ some 0)

/-- The protocols of an Upgrade field value as a sender lists them, parsed. -/
def upgradeList (fs : List Field) (ps : List Bytes) : Prop :=
  ∃ v, combinedValue fs (str "Upgrade") = some v ∧ UpgradeValue v ps

/-- RFC 9110 7.8: protocol-name comparisons can ignore case; protocol-version
is an opaque token and is not implicitly case-folded with the name. -/
def ProtocolMatches (p q : Bytes) : Prop :=
  ∃ pn qn suffix, token pn ∧ token qn ∧ ciEq pn qn = true ∧
    (suffix = [] ∨ ∃ v, token v ∧ suffix = bSlash :: v) ∧
    p = pn ++ suffix ∧ q = qn ++ suffix

/-- RFC 9110 15.3.7, 15.4.5: the header fields a 206 and a 304 response carry
whenever the 200 (OK) response to the same request would: "Date, Cache-Control,
ETag, Expires, Content-Location, and Vary" (15.3.7); "Content-Location, Date,
ETag, and Vary", "Cache-Control and Expires" (15.4.5). -/
def sameAsIn200 (n : Bytes) : Bool :=
  ciEq n (str "Date") || ciEq n (str "Cache-Control") || ciEq n (str "ETag") ||
    ciEq n (str "Expires") || ciEq n (str "Content-Location") || ciEq n (str "Vary")

/-- Representation header fields (RFC 9110 8.3 to 8.8): Content-Type,
Content-Encoding, Content-Language, Content-Location and the validators
Last-Modified and ETag. Content-Length (8.6) is left out: in a 206 it is the
length of the content sent, not the selected representation's (15.3.7), and a
206 may be chunked. Other fields: the caller says. -/
def representationHeaderKnown (other : Bytes → Bool) (n : Bytes) : Bool :=
  ciEq n (str "Content-Type") || ciEq n (str "Content-Encoding") ||
    ciEq n (str "Content-Language") || ciEq n (str "Content-Location") ||
    ciEq n (str "Last-Modified") || ciEq n (str "ETag") || other n

/-- The media type of this Content-Type value (media-type = type "/" subtype
parameters, RFC 9110 8.3.1) is "multipart/byteranges" (14.6); type and subtype
are case-insensitive, and the subtype ends where the tokens end. -/
def isMultipartByteranges (v : Bytes) : Bool :=
  ciEq (v.take 20) (str "multipart/byteranges") && !((v.drop 20).head?.any isTchar)

/-- Response an origin server generates, as bytes on the wire, with field lines
that each match `line` (`SendFields`); `closes` says the server closes the
connection right after it. -/
def ResponseSendWith (line : Bytes → Field → Prop) (ctx : ServerSendCtx) (resp : Response)
    (bytes : Bytes) (closes : Bool) : Prop :=
  let sl : StatusLine := ⟨resp.version, resp.status, resp.reason⟩
  let fs := resp.headers
  let te := combinedValue fs (str "Transfer-Encoding")
  let hasCl := countOf fs (str "Content-Length") > 0
  let noBody := ctx.method = str "HEAD" ∨ isInformational resp.status = true ∨
    resp.status = 204 ∨ resp.status = 304
  let connect2xx := ctx.method = str "CONNECT" ∧ isSuccessful resp.status = true
  ∃ lines body,
    bytes = sl.render ++ CRLF ++ joinLines lines ++ CRLF ++ body ∧
    -- RFC 9112 4: the SP after the status code is always sent (in `render`);
    -- RFC 9110 15: a valid status code
    sl.Valid ∧ statusValid resp.status = true ∧
    -- RFC 9112 2.3: HTTP/1.1, or HTTP/1.0 as an allowed downgrade
    (resp.version = http11 ∨
      (resp.version = http10 ∧ (ctx.requestVersion = http10 ∨ ctx.clientNeedsDowngrade = true))) ∧
    SendFields line lines fs ∧ KnownFieldsGrammar (fs ++ resp.trailers) ∧
    NoForbiddenRepeats (listBasedKnown ctx.listBased) (fs ++ resp.trailers) ∧
    -- RFC 9110 15.2: no 1xx to an HTTP/1.0 client
    (isInformational resp.status = true → ctx.requestVersion.atLeast11 = true) ∧
    -- RFC 9112 6.1: no Transfer-Encoding in 1xx, 204, or 2xx to CONNECT; only to an
    -- HTTP/1.1 request; no Content-Length with it
    (te ≠ none →
      isInformational resp.status = false ∧ resp.status ≠ 204 ∧ ¬ connect2xx ∧
      ctx.requestVersion.atLeast11 = true ∧ resp.version.atLeast11 = true ∧ ¬ hasCl) ∧
    -- RFC 9112 7.4: only transfer codings the request's TE makes acceptable
    (∀ tv tcs, te = some tv → SenderTransferEncoding tv tcs →
      (tcs.filter isChunked).length ≤ 1 ∧
      ∀ tc ∈ tcs, acceptableCoding ctx.requestFields tc) ∧
    -- RFC 9110 8.6: no Content-Length in 1xx, 204, or 2xx to CONNECT; in HEAD and
    -- 304 responses only the GET length
    (hasCl → isInformational resp.status = false ∧ resp.status ≠ 204 ∧ ¬ connect2xx) ∧
    (∀ v, combinedValue fs (str "Content-Length") = some v →
      contentLengthValue v ∧
      (if ctx.method = str "HEAD" ∨ resp.status = 304 then ctx.getLength = some (decValue v)
       else decValue v = resp.content.length)) ∧
    -- RFC 9112 6.3 item 1, 2: no body
    (noBody ∨ connect2xx →
      body = [] ∧ resp.content = [] ∧ resp.codings = some [] ∧ resp.trailers = []) ∧
    -- RFC 9110 15.3.6: 205 has no content, but uses normal HTTP/1.1 framing
    (resp.status = 205 → resp.content = []) ∧
    -- RFC 9112 6.1, 6.3: framing of a body; chunked at most once; a response whose
    -- final coding is not chunked, or with no length, ends by closing the connection
    (¬ noBody ∧ ¬ connect2xx →
      (∃ cs, resp.codings = some cs ∧
        SendBody line ctx.ownLimits fs resp.content cs resp.trailers body) ∧
      (∀ tv tcs, te = some tv → SenderTransferEncoding tv tcs →
        (tcs.filter isChunked).length ≤ 1 ∧ (chunkedFinal tcs = false → closes = true)) ∧
      (te = none ∧ ¬ hasCl → closes = true)) ∧
    (∀ f ∈ resp.trailers, headerOnlyField f.name = false ∧ ctx.trailerAllowed f.name = true) ∧
    -- RFC 9110 7.8: 101 carries Upgrade, naming only protocols the client offered,
    -- "if multiple protocol layers are being switched, the sender MUST list the
    -- protocols in layer-ascending order"; a server ignores Upgrade in an
    -- HTTP/1.0 request
    (resp.status = 101 →
      ctx.requestVersion.atLeast11 = true ∧
      ∃ ps, upgradeList fs ps ∧ ps ≠ [] ∧
        ps.Pairwise (fun p q => ctx.layerBelow p q = true) ∧
        (ctx.method = str "OPTIONS" ∨ ctx.honorsRequest ps = true) ∧
        ∃ cps, upgradeList ctx.requestFields cps ∧ ∀ p ∈ ps, ∃ q ∈ cps, ProtocolMatches p q) ∧
    -- RFC 9110 7.8: "A server that sends a 426 (Upgrade Required) response MUST
    -- send an Upgrade header field to indicate the acceptable protocols, in order
    -- of descending preference."
    (resp.status = 426 →
      ∃ ps, upgradeList fs ps ∧ ps ≠ [] ∧
        (∀ p ∈ ps, ∃ a ∈ ctx.upgradeAcceptable, ProtocolMatches p a) ∧
        (∀ a ∈ ctx.upgradeAcceptable, ∃ p ∈ ps, ProtocolMatches p a) ∧
        ps.Pairwise (fun p q => ctx.prefers q p = false)) ∧
    -- RFC 9110 7.8: Upgrade in any other response advertises protocols "in order
    -- of descending preference"
    (resp.status ≠ 101 → resp.status ≠ 426 → ∀ ps, upgradeList fs ps →
      ps.Pairwise (fun p q => ctx.prefers q p = false)) ∧
    (countOf fs (str "Upgrade") > 0 → hasConnectionOption fs (str "Upgrade")) ∧
    -- RFC 9110 7.6.1
    ConnectionOptionsOk ctx.connectionSpecific ctx.endToEnd fs resp.trailers ∧
    -- RFC 9112 9.3, 9.6
    (ctx.persistent = false ∧ isInformational resp.status = false →
      hasConnectionOption fs (str "close")) ∧
    (hasConnectionOption fs (str "close") → closes = true) ∧
    -- RFC 9110 6.6.1: "An origin server with a clock (as defined in Section
    -- 5.6.7) MUST generate a Date header field in all 2xx (Successful), 3xx
    -- (Redirection), and 4xx (Client Error) responses, and MAY generate a Date
    -- header field in 1xx (Informational) and 5xx (Server Error) responses."
    (ctx.hasClock = true → 200 ≤ resp.status → resp.status ≤ 499 →
      countOf fs (str "Date") ≥ 1) ∧
    -- RFC 9110 6.6.1: "An origin server without a clock MUST NOT generate a Date
    -- header field."
    (ctx.hasClock = false → countOf fs (str "Date") = 0 ∧ countOf resp.trailers (str "Date") = 0) ∧
    -- RFC 9110 2.3: the header section, with the empty line that ends it, and
    -- each of its field lines are no longer than this server's own recipient
    -- holds; the trailer section is bounded in `SendBody`
    SectionWithin ctx.ownLimits.maxHeader ctx.ownLimits.maxFieldLine
      (joinLines lines ++ CRLF) lines ∧
    -- RFC 9110 15.5.2: "The server generating a 401 response MUST send a
    -- WWW-Authenticate header field (Section 11.6.1) containing at least one
    -- challenge applicable to the target resource."
    (resp.status = 401 →
      ∃ v ∈ valuesOf fs (str "WWW-Authenticate"), ctx.challengeApplies v = true) ∧
    -- RFC 9110 15.5.6: "The origin server MUST generate an Allow header field in
    -- a 405 response containing a list of the target resource's currently
    -- supported methods."
    (resp.status = 405 →
      ∃ v ms, combinedValue fs (str "Allow") = some v ∧ SenderList token v ms ∧
        (∀ m ∈ ms, m ∈ ctx.allowedMethods) ∧ (∀ m ∈ ctx.allowedMethods, m ∈ ms)) ∧
    -- RFC 9110 15.3.7: "A server that generates a 206 response MUST generate the
    -- following header fields ... if the field would have been sent in a 200
    -- (OK) response to the same request"; 15.4.5: "The server generating a 304
    -- response MUST generate any of the following header fields that would have
    -- been sent in a 200 (OK) response to the same request"
    (resp.status = 206 ∨ resp.status = 304 →
      ∀ n ∈ ctx.fieldsIn200, sameAsIn200 n = true → countOf fs n ≥ 1) ∧
    -- RFC 9110 15.3.7: for a 206 to a request without If-Range, "a sender MUST
    -- generate all of the representation header fields that would have been
    -- sent in a 200 (OK) response to the same request."
    (resp.status = 206 → countOf ctx.requestFields (str "If-Range") = 0 →
      ∀ n ∈ ctx.fieldsIn200, representationHeaderKnown ctx.representationHeader n = true →
        countOf fs n ≥ 1) ∧
    -- RFC 9110 15.3.7.1: "If a single part is being transferred, the server
    -- generating the 206 response MUST generate a Content-Range header field,
    -- describing what range of the selected representation is enclosed": a
    -- range-resp, not an unsatisfied-range (14.4)
    (resp.status = 206 → ctx.multipleParts = false →
      ∃ v unit first last complete, valuesOf fs (str "Content-Range") = [v] ∧
        ContentRangeValue v (.range unit first last complete)) ∧
    -- RFC 9110 15.3.7.2: "If multiple parts are being transferred, the server
    -- generating the 206 response MUST generate "multipart/byteranges" content
    -- ... and a Content-Type header field containing the "multipart/byteranges"
    -- media type and its required boundary parameter. ... a server MUST NOT
    -- generate a Content-Range header field in the HTTP header section of a
    -- multiple part response"; "A server MUST NOT generate a multipart response
    -- to a request for a single range"
    (resp.status = 206 → ctx.multipleParts = true →
      ctx.singleRangeRequest = false ∧ countOf fs (str "Content-Range") = 0 ∧
      ∃ v, valuesOf fs (str "Content-Type") = [v] ∧ isMultipartByteranges v = true ∧
        ctx.boundaryParam v = true) ∧
    -- RFC 9110 9.3.4: "An origin server MUST NOT send a validator field (Section
    -- 8.8), such as an ETag or Last-Modified field, in a successful response to
    -- PUT unless the request's representation data was saved without any
    -- transformation applied to the content"
    (ctx.method = str "PUT" → isSuccessful resp.status = true →
      ctx.putSavedUnchanged = false →
      countOf (fs ++ resp.trailers) (str "ETag") = 0 ∧
      countOf (fs ++ resp.trailers) (str "Last-Modified") = 0)

theorem ResponseSendWith.mono {line line' : Bytes → Field → Prop}
    (h : ∀ s f, line s f → line' s f) {ctx : ServerSendCtx} {resp : Response} {bytes : Bytes}
    {closes : Bool} (hw : ResponseSendWith line ctx resp bytes closes) :
    ResponseSendWith line' ctx resp bytes closes := by
  obtain ⟨lines, body, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    rest⟩ := hw
  refine ⟨lines, body, h1, h2, h3, h4, h5.mono h, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    fun hn => ?_, rest⟩
  obtain ⟨⟨cs, hc, hb⟩, hr⟩ := h15 hn
  exact ⟨⟨cs, hc, hb.mono h⟩, hr⟩

/-- Response an origin server generates, as bytes on the wire: the MUST-level
rules. -/
def ResponseSendOk (ctx : ServerSendCtx) (resp : Response) (bytes : Bytes) (closes : Bool) : Prop :=
  ResponseSendWith FieldLine ctx resp bytes closes

/-- The SHOULD-level response: `ResponseSendOk` with every field line written
as `FieldLineSpare` (RFC 9112 5.1; RFC 9110 5.6.3), and
* RFC 9110 6.6.1: "A sender that generates a Date header field SHOULD generate
  its field value as the best available approximation of the date and time of
  message generation": the clock's reading.
* RFC 9110 10.1.1: "A server that responds with a final status code before
  reading the entire request content SHOULD indicate whether it intends to close
  the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue reading the
  request content": it sends "close" exactly when it closes.
* RFC 9112 9.6: "A sender SHOULD send a Connection header field (Section 7.6.1
  of [HTTP]) containing the "close" connection option when it intends to close
  a connection": every final response the server closes after says "close".
* RFC 9110 5.6.3, 5.6.4: known field values without whitespace or quoted-pairs
  they could do without (`SpareFields`).
* RFC 9112 6.3: "a server SHOULD generate encoding or length-delimited messages
  whenever possible." A response with a body is delimited by a final chunked
  coding or by Content-Length. A length is possible when the content's length
  is known (`lengthKnown`); chunked is possible when the request and the
  response are HTTP/1.1 (6.1). Only when neither is does the response end by
  closing, and one that has Transfer-Encoding always ends in chunked.
* RFC 9110 9.3.2: "The server SHOULD send the same header fields in response
  to a HEAD request as it would have sent if the request method had been GET.
  However, a server MAY omit header fields for which a value is determined
  only while generating the content" (`fieldsAsGet`). -/
def ResponseSendRecommended (ctx : ServerSendCtx) (resp : Response) (bytes : Bytes)
    (closes : Bool) : Prop :=
  let fs := resp.headers
  let te := combinedValue fs (str "Transfer-Encoding")
  let noBody := ctx.method = str "HEAD" ∨ isInformational resp.status = true ∨
    resp.status = 204 ∨ resp.status = 304
  let connect2xx := ctx.method = str "CONNECT" ∧ isSuccessful resp.status = true
  ResponseSendWith FieldLineSpare ctx resp bytes closes ∧
  (∀ now, ctx.clockNow = some now → ∀ v ∈ valuesOf fs (str "Date"),
    v = now.renderImf) ∧
  (ctx.beforeContentRead = true → isInformational resp.status = false →
    closes = true → hasConnectionOption fs (str "close")) ∧
  (closes = true → isInformational resp.status = false →
    hasConnectionOption fs (str "close")) ∧
  SpareFields (fs ++ resp.trailers) ∧
  (¬ noBody ∧ ¬ connect2xx →
    (∀ tv tcs, te = some tv → SenderTransferEncoding tv tcs → chunkedFinal tcs = true) ∧
    (te = none ∧ countOf fs (str "Content-Length") = 0 →
      ctx.lengthKnown = false ∧
      (ctx.requestVersion.atLeast11 = false ∨ resp.version.atLeast11 = false))) ∧
  (ctx.method = str "HEAD" → isInformational resp.status = false →
    ctx.fieldsAsGet (fs.map (·.name)) = true)

/-- The SHOULD-level response meets the MUST-level rules. -/
theorem ResponseSendRecommended.ok {ctx : ServerSendCtx} {resp : Response} {bytes : Bytes}
    {closes : Bool} (h : ResponseSendRecommended ctx resp bytes closes) :
    ResponseSendOk ctx resp bytes closes :=
  h.1.mono fun _ _ => FieldLineSpare.fieldLine

/-! ## Checks that the definitions are not vacuous

A plain request, `GET / HTTP/1.1` with one Host line, decodes to the expected
request. -/

theorem rep_oneOf (p : Byte → Bool) : ∀ s : Bytes, s.all p = true → rep s.length (oneOf p) s
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨[x], xs, rfl, ⟨x, rfl, h.1⟩, rep_oneOf p xs h.2⟩

theorem star_oneOf (p : Byte → Bool) (s : Bytes) (h : s.all p = true) : star (oneOf p) s :=
  ⟨s.length, rep_oneOf p s h⟩

theorem repMin1_oneOf (p : Byte → Bool) (s : Bytes) (hne : s ≠ []) (h : s.all p = true) :
    repMin 1 (oneOf p) s := by
  refine ⟨s.length, ?_, rep_oneOf p s h⟩
  cases s with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

theorem token_of (s : Bytes) (hne : s ≠ []) (h : s.all isTchar = true) : token s :=
  repMin1_oneOf isTchar s hne h

/-- A strict, conservative set of choices. -/
def strictChoices : Choices :=
  ⟨false, .reject, 1, 0, false, .reject, .reject, .reject, .reject, .reject, .reject, false, false,
    65536⟩

/-- RFC 9112 6.1: Transfer-Encoding = #transfer-coding, so the grammar has the
empty list. No request carries it (`RequestSendOk`: a request with
Transfer-Encoding ends in chunked, RFC 9112 6.3), and a server answers one
with 400 (6.3 item 4). -/
theorem empty_transfer_encoding_sender : SenderTransferEncoding [] [] :=
  ⟨[], Or.inl ⟨rfl, rfl⟩, Each2.nil⟩


/-- RFC 9110 9.3.6: a successful CONNECT with no HTTP content still tunnels. -/
theorem connect_no_content_tunnels :
    Framing strictChoices ⟨false, str "CONNECT", 204, []⟩ (.ok .tunnel) := by
  simp [Framing, isInformational, isSuccessful, str, chr]


def bigLimits : Limits := ⟨8000, 65536, 64, 65536, 8192, 65536⟩

def exInput : Bytes := str "GET / HTTP/1.1\r\nHost: a\r\n\r\n"

def exRequest : Request :=
  ⟨str "GET", .origin (str "/") none, http11, [⟨str "Host", str "a"⟩], [], [], [], some (str "a")⟩

theorem ex_requestLine_valid : (RequestLine.mk (str "GET") (.origin (str "/") none) http11).Valid := by
  refine ⟨token_of _ (by decide) (by decide), ⟨?_, ?_⟩, ⟨by decide, by decide⟩, ?_⟩
  · refine ⟨1, Nat.le_refl _, ?_⟩
    exact ⟨str "/", [], rfl, ⟨[bSlash], [], rfl, rfl, ⟨0, rfl⟩⟩, rfl⟩
  · intro x hx; cases hx
  · show str "GET" ≠ str "CONNECT"; decide

theorem ex_fieldValue : fieldValue (str "a") :=
  ⟨1, str "a", [], rfl, ⟨str "a", [], rfl, ⟨chr 'a', rfl, by decide⟩, Or.inl rfl⟩, rfl⟩

theorem ex_hostValue : hostValue (str "a") :=
  ⟨str "a", [], rfl, Or.inr (Or.inr (Or.inl
    ⟨1, str "a", [], rfl, Or.inl ⟨chr 'a', rfl, by decide⟩, rfl⟩)), Or.inl rfl⟩

theorem ex_recv :
    RecvRequest bigLimits strictChoices exInput .open exRequest []
      (closeRequired strictChoices http11 exRequest.headers) := by
  refine ⟨str "GET / HTTP/1.1", [str "Host: a"], [], ⟨str "GET", .origin (str "/") none, http11⟩,
    .none, 0, ?head, ?rline, ?fields, rfl, rfl, rfl, by decide, by decide, by decide, ?host, ?conn,
    ?abs, ?fr,
    ReadBody.none, rfl, by decide, ?trailerLimits, Iff.rfl⟩
  case trailerLimits => intro others h; cases h
  case head =>
    refine ⟨⟨[], 0, CRLF, str "Host: a\r\n", CRLF, by decide, rfl, by decide,
      by simp, fun h => absurd h (by decide), by decide, Or.inl rfl, ?_, Or.inl rfl⟩, by decide⟩
    exact Lines.cons (l := str "Host: a") (t := CRLF) (rest := []) (by decide) (by decide)
      (Or.inl rfl) Lines.nil
  case rline => exact ⟨ex_requestLine_valid, Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
  case fields =>
    refine ⟨[str "Host: a"], [str "Host: a"], ⟨[str "Host: a"],
      Each2.cons ⟨by decide, rfl⟩ Each2.nil,
      ⟨[], rfl, rfl, fun r hr => by simp at hr; subst hr; decide, Or.inr rfl⟩, ?_, ?_⟩, ?_⟩
    · exact Unfold.line (conts := []) (rest := []) (ks := []) (by decide) rfl (by simp)
        (Or.inr rfl) rfl rfl Unfold.nil
    · refine Each2.cons ?_ Each2.nil
      refine ⟨[bSP], str "a", [], rfl, token_of _ (by decide) (by decide),
        ⟨1, [bSP], [], rfl, ⟨bSP, rfl, rfl⟩, rfl⟩, ⟨0, rfl⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩
      show RecvFieldValue strictChoices (str "a") (str "a")
      simp only [RecvFieldValue, strictChoices]
      exact ⟨rfl, Or.inl ex_fieldValue⟩
    · intro l hl; simp at hl; subst hl; decide
  case host =>
    refine ⟨fun _ => by decide, by decide, ?_⟩
    intro v hv
    have : valuesOf exRequest.headers (str "Host") = [str "a"] := by decide
    rw [this] at hv; simp at hv; subst hv; exact ex_hostValue
  case conn => intro h p hp; cases hp
  case abs => intro u hu; cases hu
  case fr =>
    have hte : combinedValue exRequest.headers (str "Transfer-Encoding") = none := by decide
    have hcl : combinedValue exRequest.headers (str "Content-Length") = none := by decide
    simp only [Framing, hte]
    refine ⟨.absent, ?_, ?_⟩
    · simp only [ContentLength, hcl]
    · simp

/-! ## RFC examples

These checks use the grammar and message relations above, with the RFC's
literal octets. Rejection checks below exercise the same relations.
-/

private theorem rep_mono {p q : Lang} (h : ∀ s, p s → q s) :
    ∀ n s, rep n p s → rep n q s
  | 0, _, hs => hs
  | n + 1, _, ⟨a, b, hs, ha, hb⟩ => ⟨a, b, hs, h a ha, rep_mono h n b hb⟩

private theorem plain_segment (s : Bytes) (h : s.all isUnreserved = true) : segment s := by
  refine ⟨s.length, rep_mono ?_ _ _ (rep_oneOf _ s h)⟩
  rintro _ ⟨x, rfl, hx⟩
  exact Or.inl ⟨x, rfl, by simp [hx]⟩

private theorem plain_query (s : Bytes) (h : s.all
    (fun x => isUnreserved x || isSubDelim x) = true) : query s := by
  refine ⟨s.length, rep_mono ?_ _ _ (rep_oneOf _ s h)⟩
  rintro _ ⟨x, rfl, hx⟩
  exact Or.inl (Or.inl ⟨x, rfl, by simp [hx]⟩)

private theorem named_host (s : Bytes) (h : s.all isUnreserved = true) : host s := by
  refine Or.inr (Or.inr (Or.inl ⟨s.length, rep_mono ?_ _ _ (rep_oneOf _ s h)⟩))
  rintro _ ⟨x, rfl, hx⟩
  exact Or.inl ⟨x, rfl, by simp [hx]⟩

private theorem plain_path : ∀ parts : List Bytes,
    (∀ p ∈ parts, p.all isUnreserved = true) →
    rep parts.length (cat (lit [bSlash]) segment)
      (concat (parts.map (fun p => bSlash :: p)))
  | [], _ => rfl
  | p :: ps, h =>
    ⟨bSlash :: p, concat (ps.map (fun p => bSlash :: p)), rfl,
      ⟨[bSlash], p, rfl, rfl, plain_segment p (h p (by simp))⟩,
      plain_path ps (fun p hp => h p (by simp [hp]))⟩

private theorem example_authority :
    (Authority.mk none (str "www.example.org") none).Valid :=
  ⟨by simp, named_host _ (by decide), by simp⟩

private theorem example_path : absolutePath (str "/pub/WWW/TheProject.html") := by
  exact ⟨3, by decide, plain_path
    [str "pub", str "WWW", str "TheProject.html"] (by decide)⟩

private theorem example_uri (secure : Bool) :
    (AbsUri.mk (if secure then str "https" else str "http")
      (some ⟨none, str "www.example.org", none⟩)
      (str "/pub/WWW/TheProject.html") none).Valid := by
  refine ⟨?_, ⟨example_authority, ⟨3, plain_path
    [str "pub", str "WWW", str "TheProject.html"] (by decide)⟩⟩, by simp⟩
  cases secure
  · exact ⟨str "h", str "ttp", rfl, ⟨chr 'h', rfl, by decide⟩,
      star_oneOf _ _ (by decide)⟩
  · exact ⟨str "h", str "ttps", rfl, ⟨chr 'h', rfl, by decide⟩,
      star_oneOf _ _ (by decide)⟩

/-- RFC 9112 3.2.1: the origin-form request for the example resource. -/
example :
    let r : RequestLine := ⟨str "GET", .origin (str "/where") (some (str "q=now")), http11⟩
    r.Valid ∧ r.render = str "GET /where?q=now HTTP/1.1" := by
  refine ⟨⟨token_of _ (by decide) (by decide), ⟨?_, ?_⟩, ⟨by decide, by decide⟩,
    by dsimp [Target.fitsMethod]; decide⟩, by decide⟩
  · exact ⟨1, by decide, plain_path [str "where"] (by decide)⟩
  · intro q h; cases h
    exact plain_query _ (by decide)

/-- RFC 9112 3.2.2: absolute-form is valid even at an origin server. -/
example :
    let u : AbsUri := ⟨str "http", some ⟨none, str "www.example.org", none⟩,
      str "/pub/WWW/TheProject.html", none⟩
    let r : RequestLine := ⟨str "GET", .absolute u, http11⟩
    r.Valid ∧ r.render = str "GET http://www.example.org/pub/WWW/TheProject.html HTTP/1.1" ∧
      hostInfoOf r.target [⟨str "Host", str "other.example"⟩] = some (str "www.example.org") := by
  exact ⟨⟨token_of _ (by decide) (by decide), example_uri false,
    ⟨by decide, by decide⟩, by dsimp [Target.fitsMethod]; decide⟩, by decide, by decide⟩

/-- RFC 9112 3.2.3: CONNECT supplies port 80 for the example http URI. -/
example :
    let r : RequestLine := ⟨str "CONNECT", .authority (str "www.example.com") (str "80"), http11⟩
    r.Valid ∧ connectPortValid (str "80") ∧
      defaultPortOf (fun _ => none) (str "http") = some (str "80") ∧
      r.render = str "CONNECT www.example.com:80 HTTP/1.1" := by
  exact ⟨⟨token_of _ (by decide) (by decide),
    ⟨named_host _ (by decide), star_oneOf _ _ (by decide)⟩,
    ⟨by decide, by decide⟩, rfl⟩, by dsimp [connectPortValid]; decide, by decide, by decide⟩

/-- RFC 9112 3.2.4: server-wide OPTIONS uses the asterisk. -/
example :
    let r : RequestLine := ⟨str "OPTIONS", .asterisk, http11⟩
    r.Valid ∧ r.render = str "OPTIONS * HTTP/1.1" := by
  exact ⟨⟨token_of _ (by decide) (by decide), trivial, ⟨by decide, by decide⟩, rfl⟩, by decide⟩

/-- RFC 9112 3.3: secure origin-form reconstructs an https target URI. -/
example :
    ReconstructedTarget { fixedScheme := none, secured := true, defaultAuthority := none }
      { exRequest with
        target := .origin (str "/pub/WWW/TheProject.html") none
        headers := [⟨str "Host", str "www.example.org"⟩] }
      ⟨str "https", some ⟨none, str "www.example.org", none⟩,
        str "/pub/WWW/TheProject.html", none⟩ := by
  refine ⟨⟨none, str "www.example.org", none⟩, example_authority, rfl,
    Or.inl ⟨by decide, ?_, by decide⟩, rfl, example_uri true, ?_⟩
  · exact ⟨str "www.example.org", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  · exact fun _ => ⟨_, rfl, by decide⟩

/-- RFC 9112 3.3: insecure server-wide OPTIONS reconstructs no path. -/
example :
    ReconstructedTarget { fixedScheme := none, secured := false, defaultAuthority := none }
      { exRequest with
        method := str "OPTIONS", target := .asterisk
        headers := [⟨str "Host", str "www.example.org:8080"⟩] }
      ⟨str "http", some ⟨none, str "www.example.org", some (str "8080")⟩, [], none⟩ := by
  have ha : (Authority.mk none (str "www.example.org") (some (str "8080"))).Valid := by
    refine ⟨by simp, named_host _ (by decide), ?_⟩
    intro p hp; cases hp
    exact star_oneOf _ _ (by decide)
  refine ⟨_, ha, rfl, Or.inl ⟨by decide, ?_, by decide⟩, rfl, ?_, ?_⟩
  · exact ⟨str "www.example.org", str ":8080", rfl, named_host _ (by decide),
      Or.inr ⟨str ":", str "8080", rfl, rfl, star_oneOf _ _ (by decide)⟩⟩
  · exact ⟨⟨str "h", str "ttp", rfl, ⟨chr 'h', rfl, by decide⟩,
      star_oneOf _ _ (by decide)⟩, ⟨ha, ⟨0, rfl⟩⟩, by simp⟩
  · exact fun _ => ⟨_, rfl, by decide⟩

private theorem coding_token (s : Bytes) (h : token s) :
    TransferCodingParseB BWS s ⟨s, []⟩ := ⟨[], by simp, h, TransferParams.nil⟩

private theorem encoding_example :
    TransferEncodingValue (str "gzip, chunked")
      [⟨str "gzip", []⟩, ⟨str "chunked", []⟩] := by
  have hg := coding_token _ (token_of (str "gzip") (by decide) (by decide))
  have hc := coding_token _ (token_of (str "chunked") (by decide) (by decide))
  refine ⟨[str "gzip", str "chunked"], ?_, Each2.cons hg (Each2.cons hc Each2.nil)⟩
  refine ⟨str "gzip", str ", chunked", some (str "gzip"), [str "chunked"], rfl,
    Or.inr ⟨by decide, ⟨_, hg⟩, rfl⟩, ?_, rfl⟩
  exact RecipientListTail.cons (w1 := []) (w2 := [bSP]) (x := str "chunked") (rest := [])
    ⟨0, rfl⟩ (star_oneOf _ _ (by decide)) (Or.inr ⟨by decide, ⟨_, hc⟩, rfl⟩) RecipientListTail.nil

/-- RFC 9112 6.1: remove final chunked, retaining gzip on the content. -/
example : Framing strictChoices
    ⟨true, str "POST", 0, [⟨str "Transfer-Encoding", str "gzip, chunked"⟩]⟩
    (.ok (.chunked [⟨str "gzip", []⟩])) := by
  simp only [Framing, combinedValue, valuesOf, ciEq, lowerBytes, str]
  exact Or.inr ⟨Or.inl (by decide), Or.inr ⟨_, encoding_example, rfl⟩⟩

/-- RFC 9112 7.4: the empty TE example is a valid empty list. -/
example : TEValue [] [] :=
  ⟨[], ⟨[], [], none, [], rfl, Or.inl ⟨rfl, rfl⟩, RecipientListTail.nil, rfl⟩, Each2.nil⟩

private theorem recipient_single {p : Lang} {s : Bytes} (hne : s ≠ []) (h : p s) :
    RecipientList p s [s] :=
  ⟨s, [], some s, [], by simp, Or.inr ⟨hne, h, rfl⟩, RecipientListTail.nil, rfl⟩

/-- RFC 9110 5.2 and 5.3: combine the repeated field with comma SP in order. -/
example :
    let fs : List Field := [⟨str "Example-Field", str "Foo, Bar"⟩,
      ⟨str "Example-Field", str "Baz"⟩]
    valuesOf fs (str "example-field") = [str "Foo, Bar", str "Baz"] ∧
    JoinRel (valuesOf fs (str "example-field")) (str "Foo, Bar, Baz") := by
  refine ⟨by decide, ?_⟩
  exact JoinRel.more (w := [bSP]) (star_oneOf _ _ (by decide)) (JoinRel.one _)

private theorem quoted_plain (s : Bytes) (h : s.all isQdtext = true) :
    QuotedString ([bDQUOTE] ++ s ++ [bDQUOTE]) s := by
  refine ⟨s, rfl, ?_⟩
  induction s with
  | nil => exact QuotedBody.nil
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact QuotedBody.qdtext h.1 (ih h.2)

private theorem quoted_list_pair (a b : Bytes)
    (ha : a.all isQdtext = true) (hb : b.all isQdtext = true) :
    let qa := [bDQUOTE] ++ a ++ [bDQUOTE]
    let qb := [bDQUOTE] ++ b ++ [bDQUOTE]
    RecipientList quotedString (qa ++ [bComma, bSP] ++ qb) [qa, qb] ∧
      Each2 QuotedString [qa, qb] [a, b] := by
  let qa := [bDQUOTE] ++ a ++ [bDQUOTE]
  let qb := [bDQUOTE] ++ b ++ [bDQUOTE]
  change RecipientList quotedString (qa ++ [bComma, bSP] ++ qb) [qa, qb] ∧
    Each2 QuotedString [qa, qb] [a, b]
  have hqa := quoted_plain a ha
  have hqb := quoted_plain b hb
  refine ⟨⟨qa, [bComma, bSP] ++ qb, some qa, [qb], by simp [List.append_assoc],
    Or.inr ⟨by simp [qa], ⟨a, hqa⟩, rfl⟩, ?_, rfl⟩,
    Each2.cons hqa (Each2.cons hqb Each2.nil)⟩
  simpa [qb] using RecipientListTail.cons (p := quotedString)
    (w1 := []) (w2 := [bSP]) (x := [bDQUOTE] ++ b ++ [bDQUOTE]) (rest := [])
    (e := some ([bDQUOTE] ++ b ++ [bDQUOTE]))
    ⟨0, rfl⟩ (star_oneOf _ _ (by decide))
    (Or.inr ⟨by simp, ⟨b, hqb⟩, rfl⟩) RecipientListTail.nil

/-- RFC 9110 5.5: Example-URIs has two quoted members; the first URI's
comma stays inside its decoded value. -/
example :
    RecipientList quotedString
      (str "\"http://example.com/a.html,foo\", \"http://without-a-comma.example.com/\"")
      [str "\"http://example.com/a.html,foo\"", str "\"http://without-a-comma.example.com/\""] ∧
    Each2 QuotedString
      [str "\"http://example.com/a.html,foo\"", str "\"http://without-a-comma.example.com/\""]
      [str "http://example.com/a.html,foo", str "http://without-a-comma.example.com/"] := by
  exact quoted_list_pair (str "http://example.com/a.html,foo")
    (str "http://without-a-comma.example.com/") (by decide) (by decide)

/-- RFC 9110 5.5: Example-Dates has two quoted members, preserving each
date's embedded comma in its decoded value. -/
example :
    RecipientList quotedString (str "\"Sat, 04 May 1996\", \"Wed, 14 Sep 2005\"")
      [str "\"Sat, 04 May 1996\"", str "\"Wed, 14 Sep 2005\""] ∧
    Each2 QuotedString [str "\"Sat, 04 May 1996\"", str "\"Wed, 14 Sep 2005\""]
      [str "Sat, 04 May 1996", str "Wed, 14 Sep 2005"] := by
  exact quoted_list_pair (str "Sat, 04 May 1996") (str "Wed, 14 Sep 2005")
    (by decide) (by decide)

private theorem media_with_parameter (ty sub name raw : Bytes)
    (space : Bytes) (ht : token ty) (hs : token sub) (hn : token name)
    (hv : token raw ∨ quotedString raw) (hw : OWS space) :
    mediaType (ty ++ [bSlash] ++ sub ++ [bSemi] ++ space ++ name ++ [bEq] ++ raw) := by
  let ps := [bSemi] ++ space ++ name ++ [bEq] ++ raw
  refine ⟨ty, [bSlash] ++ sub ++ ps, by simp [ps, List.append_assoc], ht,
    [bSlash], sub ++ ps, rfl, rfl, sub, ps, rfl, hs, ps, [], by simp, ?_, rfl⟩
  refine ⟨1, ps, [], by simp, ?_, rfl⟩
  exact ⟨[], [bSemi] ++ space ++ (name ++ [bEq] ++ raw), by simp [ps, List.append_assoc],
    ⟨0, rfl⟩, [bSemi], space ++ (name ++ [bEq] ++ raw), rfl, rfl,
    space, name ++ [bEq] ++ raw, rfl, hw, name ++ [bEq] ++ raw, [], by simp,
    Or.inr ⟨name, [bEq] ++ raw, by simp [List.append_assoc], hn,
      [bEq], raw, rfl, rfl, raw, [], by simp, hv, rfl⟩, rfl⟩

/-- RFC 9110 5.6.6 and 8.3.1: quoted and token parameter values carry
the same octets; case comparisons use the existing ASCII relation. -/
example : TokenOrQuoted (str "utf-8") (str "utf-8") ∧
    TokenOrQuoted (str "\"utf-8\"") (str "utf-8") ∧
    ciEq (str "Text") (str "text") = true ∧
    ciEq (str "HTML") (str "html") = true ∧
    ciEq (str "Charset") (str "charset") = true ∧
    ciEq (str "UTF-8") (str "utf-8") = true := by
  exact ⟨Or.inl ⟨token_of _ (by decide) (by decide), rfl⟩,
    Or.inr (quoted_plain (str "utf-8") (by decide)), by decide, by decide, by decide, by decide⟩

/-- RFC 9110 8.3 and 8.3.1: the Content-Type example and all four
media-type spellings belong to the existing grammar. -/
example : mediaType (str "text/html; charset=ISO-8859-4") ∧
    mediaType (str "text/html;charset=utf-8") ∧
    mediaType (str "Text/HTML;Charset=\"utf-8\"") ∧
    mediaType (str "text/html; charset=\"utf-8\"") ∧
    mediaType (str "text/html;charset=UTF-8") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact media_with_parameter (str "text") (str "html") (str "charset")
      (str "ISO-8859-4") [bSP] (token_of _ (by decide) (by decide))
      (token_of _ (by decide) (by decide)) (token_of _ (by decide) (by decide))
      (Or.inl (token_of _ (by decide) (by decide))) (star_oneOf _ _ (by decide))
  · exact media_with_parameter (str "text") (str "html") (str "charset")
      (str "utf-8") [] (token_of _ (by decide) (by decide))
      (token_of _ (by decide) (by decide)) (token_of _ (by decide) (by decide))
      (Or.inl (token_of _ (by decide) (by decide))) ⟨0, rfl⟩
  · exact media_with_parameter (str "Text") (str "HTML") (str "Charset")
      (str "\"utf-8\"") [] (token_of _ (by decide) (by decide))
      (token_of _ (by decide) (by decide)) (token_of _ (by decide) (by decide))
      (Or.inr ⟨_, quoted_plain (str "utf-8") (by decide)⟩) ⟨0, rfl⟩
  · exact media_with_parameter (str "text") (str "html") (str "charset")
      (str "\"utf-8\"") [bSP] (token_of _ (by decide) (by decide))
      (token_of _ (by decide) (by decide)) (token_of _ (by decide) (by decide))
      (Or.inr ⟨_, quoted_plain (str "utf-8") (by decide)⟩) (star_oneOf _ _ (by decide))
  · exact media_with_parameter (str "text") (str "html") (str "charset")
      (str "UTF-8") [] (token_of _ (by decide) (by decide))
      (token_of _ (by decide) (by decide)) (token_of _ (by decide) (by decide))
      (Or.inl (token_of _ (by decide) (by decide))) ⟨0, rfl⟩

/-- RFC 9110 6.6.1: the Date field example denotes Tuesday's stated instant. -/
example : ImfFixdate (str "Tue, 15 Nov 1994 08:12:31 GMT")
    ⟨1, 15, 11, 1994, 8, 12, 31⟩ := by
  exact ⟨by dsimp [HttpDate.Valid]; decide, by decide⟩

/-- RFC 9110 5.6.1.2: list examples ignore empty elements and preserve order. -/
example :
    RecipientList token (str "foo,bar") [str "foo", str "bar"] ∧
    RecipientList token (str "foo ,bar,") [str "foo", str "bar"] ∧
    RecipientList token (str "foo , ,bar,charlie") [str "foo", str "bar", str "charlie"] := by
  have hf : OptElem token (str "foo") (some (str "foo")) :=
    Or.inr ⟨by decide, token_of _ (by decide) (by decide), rfl⟩
  have hb : OptElem token (str "bar") (some (str "bar")) :=
    Or.inr ⟨by decide, token_of _ (by decide) (by decide), rfl⟩
  have hc : OptElem token (str "charlie") (some (str "charlie")) :=
    Or.inr ⟨by decide, token_of _ (by decide) (by decide), rfl⟩
  have he : OptElem token [] none := Or.inl ⟨rfl, rfl⟩
  have ws : OWS [bSP] := star_oneOf _ _ (by decide)
  have empty : OWS [] := ⟨0, rfl⟩
  refine ⟨⟨str "foo", str ",bar", some (str "foo"), [str "bar"], rfl, hf, ?_, rfl⟩,
    ⟨str "foo", str " ,bar,", some (str "foo"), [str "bar"], rfl, hf, ?_, rfl⟩,
    ⟨str "foo", str " , ,bar,charlie", some (str "foo"), [str "bar", str "charlie"], rfl, hf, ?_, rfl⟩⟩
  · exact RecipientListTail.cons (w1 := []) (w2 := []) (rest := []) empty empty hb
      RecipientListTail.nil
  · exact RecipientListTail.cons (w1 := [bSP]) (w2 := []) ws empty hb
      (RecipientListTail.cons (w1 := []) (w2 := []) (rest := []) empty empty he
        RecipientListTail.nil)
  · exact RecipientListTail.cons (w1 := [bSP]) (w2 := [bSP]) ws ws he
      (RecipientListTail.cons (w1 := []) (w2 := []) empty empty hb
        (RecipientListTail.cons (w1 := []) (w2 := []) (rest := []) empty empty hc
          RecipientListTail.nil))

private theorem te_deflate : TEMemberParse (str "deflate")
    (.coding ⟨str "deflate", []⟩ none) := by
  refine Or.inr ⟨by dsimp [litCI]; decide, str "deflate", [], ⟨str "deflate", []⟩, none, by simp,
    coding_token _ (token_of _ (by decide) (by decide)), ?_, Or.inl ⟨rfl, rfl⟩, rfl⟩
  intro p hp; cases hp

private theorem te_weighted : TEMemberParse (str "deflate;q=0.5")
    (.coding ⟨str "deflate", []⟩ (some 500)) := by
  refine Or.inr ⟨by dsimp [litCI]; decide, str "deflate", str ";q=0.5", ⟨str "deflate", []⟩, some 500,
    rfl, coding_token _ (token_of _ (by decide) (by decide)), ?_, Or.inr ?_, rfl⟩
  · intro p hp; cases hp
  · refine ⟨500, ⟨[], [], str "q=", str "0.5", rfl, ⟨0, rfl⟩, ⟨0, rfl⟩,
      by dsimp [litCI]; decide, Or.inl ?_⟩, rfl⟩
    exact ⟨str "5", Or.inr rfl, by decide, by decide, by decide⟩

/-- RFC 9112 7.4: the nonempty TE examples preserve coding and weight. -/
example :
    TEValue (str "deflate") [.coding ⟨str "deflate", []⟩ none] ∧
    TEValue (str "trailers, deflate;q=0.5") [.trailers, .coding ⟨str "deflate", []⟩ (some 500)] := by
  refine ⟨⟨[str "deflate"], recipient_single (by decide) ⟨_, te_deflate⟩,
    Each2.cons te_deflate Each2.nil⟩, ?_⟩
  have ht : TEMemberParse (str "trailers") .trailers :=
    Or.inl ⟨by dsimp [litCI]; decide, rfl⟩
  refine ⟨[str "trailers", str "deflate;q=0.5"], ?_,
    Each2.cons ht (Each2.cons te_weighted Each2.nil)⟩
  refine ⟨str "trailers", str ", deflate;q=0.5", some (str "trailers"),
    [str "deflate;q=0.5"], rfl, Or.inr ⟨by decide, ⟨_, ht⟩, rfl⟩, ?_, rfl⟩
  exact RecipientListTail.cons (w1 := []) (w2 := [bSP]) (x := str "deflate;q=0.5")
    (rest := []) ⟨0, rfl⟩ (star_oneOf _ _ (by decide))
    (Or.inr ⟨by decide, ⟨_, te_weighted⟩, rfl⟩) RecipientListTail.nil

/-- RFC 9112 9.6: Connection close is a parsed connection option. -/
example : ConnectionValue (str "close") [str "close"] :=
  recipient_single (by decide) (token_of _ (by decide) (by decide))

/-- RFC 9110 12.4.2: fractional quality has at most three digits. -/
example : QValue (str "0.5") 500 ∧ QValue (str "1.000") 1000 := by
  exact ⟨Or.inl ⟨str "5", Or.inr rfl, by decide, by decide, by decide⟩,
    Or.inr ⟨str "000", Or.inr rfl, by decide, by decide, rfl⟩⟩

/-- RFC 9110 8.6, RFC 5234 3.6: every octet of a repeated byte class is in
that class. Shared-meaning bridges use this fact rather than copying it. -/
theorem rep_oneOf_all (p : Byte → Bool) :
    ∀ n s, rep n (oneOf p) s → s.all p = true
  | 0, _, rfl => rfl
  | n + 1, _, ⟨_, rest, rfl, ⟨x, rfl, hx⟩, hr⟩ => by
    simpa [hx] using rep_oneOf_all p n rest hr

private theorem repeated_length_list : RecipientList contentLengthValue (str "42, 42")
    [str "42", str "42"] := by
  have ht : contentLengthValue (str "42") := repMin1_oneOf _ _ (by decide) (by decide)
  refine ⟨str "42", str ", 42", some (str "42"), [str "42"], rfl,
    Or.inr ⟨by decide, ht, rfl⟩, ?_, rfl⟩
  exact RecipientListTail.cons (w1 := []) (w2 := [bSP]) (x := str "42") (rest := [])
    ⟨0, rfl⟩ (star_oneOf _ _ (by decide)) (Or.inr ⟨by decide, ht, rfl⟩) RecipientListTail.nil

/-- RFC 9110 8.6: a repeated length can be accepted as a single value or rejected. -/
example :
    ContentLength { strictChoices with repeatedCl := .accept }
      [⟨str "Content-Length", str "42, 42"⟩] (.value 42) ∧
    ContentLength strictChoices [⟨str "Content-Length", str "42, 42"⟩] .rejected := by
  have hn : ¬ contentLengthValue (str "42, 42") := by
    rintro ⟨n, _, h⟩
    have := rep_oneOf_all isDigit n _ h
    contradiction
  have hall : ∀ e ∈ [str "42", str "42"], decValue e = 42 := by decide
  constructor
  · exact Or.inr ⟨hn, Or.inl ⟨_, 42, repeated_length_list, by decide, hall,
      Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact Or.inr ⟨hn, Or.inl ⟨_, 42, repeated_length_list, by decide, hall,
      Or.inr ⟨rfl, rfl⟩⟩⟩

/-- RFC 9110 8.6: the example Content-Length is a valid decimal numeral. -/
example : contentLengthValue (str "3495") ∧ decValue (str "3495") = 3495 :=
  ⟨repMin1_oneOf _ _ (by decide) (by decide), by decide⟩

/-- RFC 9110 5.6.7: all three date examples denote the same instant. -/
example :
    let d : HttpDate := ⟨6, 6, 11, 1994, 8, 49, 37⟩
    ImfFixdate (str "Sun, 06 Nov 1994 08:49:37 GMT") d ∧
    HttpDateRecv d (str "Sunday, 06-Nov-94 08:49:37 GMT") d ∧
    HttpDateRecv d (str "Sun Nov  6 08:49:37 1994") d := by
  have hd : HttpDate.Valid ⟨6, 6, 11, 1994, 8, 49, 37⟩ := by dsimp [HttpDate.Valid]; decide
  refine ⟨⟨hd, by decide⟩, ⟨hd, Or.inr (Or.inl ?_)⟩,
    ⟨hd, Or.inr (Or.inr ?_)⟩⟩
  · exact ⟨94, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨str " 6", Or.inr ⟨by decide, by decide⟩, by decide⟩

/-- RFC 9110 15: the unknown status example is treated as its class's 400. -/
example : StatusTreatment (fun _ => false) 471 400 := by
  intro _
  decide

/-- RFC 9112 7.1: chunk sizes use exact hexadecimal arithmetic. -/
example : ChunkSizeLine BWS (str "A") 10 [] ∧
    hexValue (str "10000000000000000") = 18446744073709551616 := by
  exact ⟨⟨str "A", [], by simp, repMin1_oneOf _ _ (by decide) (by decide),
    by decide, ⟨[], rfl, Each2.nil⟩⟩, by decide⟩

/-! Rejected inputs: missing and repeated Host, invalid method/target
combinations, empty http hosts, invalid dates, NUL in a field, and short bodies. -/

private theorem token_needs_tchar {s : Bytes}
    (h : ∀ b ∈ s, isTchar b = false) : ¬ token s := by
  rintro ⟨n, hn, hs⟩
  cases n with
  | zero => omega
  | succ n =>
    rcases hs with ⟨a, rest, rfl, ⟨x, rfl, hx⟩, hr⟩
    have := h x (by simp)
    simp_all

private theorem empty_option_of_no_tchar {s : Bytes} {e : Option Bytes}
    (h : OptElem token s e) (hs : ∀ b ∈ s, isTchar b = false) : e = none := by
  rcases h with ⟨_, he⟩ | ⟨_, ht, _⟩
  · exact he
  · exact False.elim (token_needs_tchar hs ht)

private theorem empty_tail_of_no_tchar {s : Bytes} {es : List Bytes}
    (h : RecipientListTail token s es) (hs : ∀ b ∈ s, isTchar b = false) : es = [] := by
  induction h with
  | nil => rfl
  | cons hw1 hw2 he ht ih =>
    have he' := empty_option_of_no_tchar he (fun b hb => hs b (by simp [hb]))
    have ht' := ih (fun b hb => hs b (by simp [hb]))
    simp [he', ht']

private theorem empty_list_of_no_tchar {s : Bytes} {es : List Bytes}
    (h : RecipientList token s es) (hs : ∀ b ∈ s, isTchar b = false) : es = [] := by
  rcases h with ⟨x, rest, e, tail, rfl, he, ht, rfl⟩
  have he' := empty_option_of_no_tchar he (fun b hb => hs b (by simp [hb]))
  have ht' := empty_tail_of_no_tchar ht (fun b hb => hs b (by simp [hb]))
  simp [he', ht']

/-- RFC 9110 5.6.1.2: none of the three invalid examples has the
nonempty element required by the example list grammar. -/
example : ∀ raw ∈ [str "", str ",", str ",   ,"],
    ¬ ∃ es, RecipientList token raw es ∧ es ≠ [] := by
  intro raw hraw
  have hs : ∀ b ∈ raw, isTchar b = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw
    rcases hraw with rfl | rfl | rfl
    all_goals decide
  rintro ⟨es, h, hne⟩
  exact hne (empty_list_of_no_tchar h hs)

example : ¬ HostOk http11 [] := by
  intro h
  have := h.1 (by decide)
  contradiction

example : ¬ HostOk http11 [⟨str "Host", str "a"⟩, ⟨str "Host", str "b"⟩] := by
  intro h
  have := h.2.1
  contradiction

example : ¬ Target.fitsMethod (str "GET") (.authority (str "www.example.com") (str "80")) ∧
    ¬ Target.fitsMethod (str "GET") .asterisk ∧ ¬ connectPortValid [] := by
  dsimp [Target.fitsMethod, connectPortValid]
  decide

example : ¬ (AbsUri.mk (str "http") (some ⟨none, [], none⟩) [] none).httpHostOk := by
  intro h
  rcases h (by decide) with ⟨a, ha, hn⟩
  cases ha
  exact hn rfl

example : ¬ HttpDate.Valid ⟨6, 30, 2, 1994, 8, 49, 37⟩ := by
  dsimp [HttpDate.Valid]
  decide

example : ¬ RecvFieldValue strictChoices [bNUL] [bNUL] := by
  simp [RecvFieldValue, strictChoices]

private theorem fixed_body_length {ch : Choices} {fold : Bool} {conn : ConnEnd}
    {n : Nat} {input content : Bytes} {trailers : List Field} {after : Option Bytes} {tlen : Nat}
    (h : ReadBody ch fold conn (.length n) input content trailers after tlen) :
    content.length = n := by
  cases h with
  | length hn => exact hn

example : ¬ ReadBody strictChoices false .closed (.length 5) (str "four")
    (str "four") [] (some []) 0 := by
  intro h
  have := fixed_body_length h
  contradiction

private theorem visible_value (s : Bytes) (h : s.all isFieldVchar = true) : fieldValue s := by
  refine ⟨s.length, rep_mono ?_ _ _ (rep_oneOf _ s h)⟩
  rintro _ ⟨x, rfl, hx⟩
  exact ⟨[x], [], rfl, ⟨x, rfl, hx⟩, Or.inl rfl⟩

private theorem spaced_value (s : Bytes)
    (heq : s = [s.head!] ++ s.tail.dropLast ++ [s.getLast!])
    (hf : isFieldVchar s.head! = true) (hl : isFieldVchar s.getLast! = true)
    (hne : s.tail.dropLast ≠ [])
    (hm : s.tail.dropLast.all (fun x => isWsp x || isFieldVchar x) = true) : fieldValue s := by
  refine ⟨1, s, [], by simp, ?_, rfl⟩
  exact ⟨[s.head!], s.tail.dropLast ++ [s.getLast!], heq,
    ⟨_, rfl, hf⟩, Or.inr ⟨s.tail.dropLast, [s.getLast!], rfl,
      repMin1_oneOf _ _ hne hm, ⟨_, rfl, hl⟩⟩⟩

private def exampleLines (fs : List Field) : List Bytes :=
  fs.map (fun f => f.name ++ str ": " ++ f.value)

private theorem plain_field (f : Field) (hn : token f.name) (hv : fieldValue f.value)
    (hnul : bNUL ∉ f.value)
    (htrim : dropWsRight (dropWsLeft f.value) = f.value)
    (hw : startsWs f.value = false ∧ startsWs f.value.reverse = false) :
    RecvFieldLine strictChoices (f.name ++ str ": " ++ f.value) f := by
  refine ⟨[bSP], f.value, [], by simp [str, chr, bColon, bSP, List.append_assoc], hn,
    star_oneOf _ _ (by decide), ⟨0, rfl⟩, Or.inr hw, ?_⟩
  simp only [RecvFieldValue, strictChoices, ite_eq_right hnul]
  exact ⟨htrim.symm, Or.inl hv⟩

private theorem unfold_plain (fold : Bool) (ls : List Bytes)
    (h : ∀ l ∈ ls, startsWs l = false) : Unfold fold ls ls := by
  induction ls with
  | nil => exact Unfold.nil
  | cons l ls ih =>
    refine Unfold.line (conts := []) (ks := []) (h l (by simp)) rfl ?_
      (Or.inr rfl) rfl rfl (ih (fun l hl => h l (by simp [hl])))
    intro r hr
    exact h r (by simp [List.mem_of_head? hr])

private theorem plain_fields (fold : Bool) (fs : List Field)
    (hc : ∀ l ∈ exampleLines fs, bCR ∉ l)
    (hw : ∀ l ∈ exampleLines fs, startsWs l = false)
    (hf : ∀ f ∈ fs, RecvFieldLine strictChoices (f.name ++ str ": " ++ f.value) f) :
    RecvFieldSectionL strictChoices true fold (exampleLines fs)
      (exampleLines fs) (exampleLines fs) fs := by
  refine ⟨exampleLines fs, ?_, ?_, unfold_plain fold _ hw, ?_⟩
  · have identity : ∀ ls : List Bytes, (∀ l ∈ ls, bCR ∉ l) →
        Each2 (NormCR strictChoices) ls ls := by
      intro ls h
      induction ls with
      | nil => exact Each2.nil
      | cons l ls ih =>
        exact Each2.cons ⟨h l (by simp), rfl⟩ (ih (fun l hl => h l (by simp [hl])))
    exact identity _ hc
  · refine ⟨[], rfl, rfl, ?_, Or.inr rfl⟩
    intro r hr
    exact hw r (List.mem_of_head? hr)
  · induction fs with
    | nil => exact Each2.nil
    | cons f fs ih =>
      exact Each2.cons (hf f (by simp))
        (ih (fun l hl => hc l (by simp [exampleLines] at hl ⊢; exact Or.inr hl))
          (fun l hl => hw l (by simp [exampleLines] at hl ⊢; exact Or.inr hl))
          (fun f hf' => hf f (by simp [hf'])))

private theorem head_from_lines (server : Bool) (start : Bytes) (ls : List Bytes) (body : Bytes)
    (hs : start ≠ []) (hlf : bLF ∉ start)
    (hl : ∀ l ∈ ls, l ≠ [] ∧ bLF ∉ l) :
    HeadSplit strictChoices server (start ++ CRLF ++ joinLines ls ++ CRLF ++ body)
      start ls body := by
  refine ⟨⟨[], 0, CRLF, joinLines ls, CRLF, rfl, rfl, Nat.zero_le _,
    by simp, fun h => False.elim (hs h), hlf, Or.inl rfl, ?_, Or.inl rfl⟩, hs⟩
  induction ls with
  | nil => exact Lines.nil
  | cons l ls ih =>
    exact Lines.cons (hl l (by simp)).1 (hl l (by simp)).2 (Or.inl rfl)
      (ih (fun l hl' => hl l (by simp [hl'])))

private def helloRequest : Request :=
  ⟨str "GET", .origin (str "/hello.txt") none, http11,
    [⟨str "User-Agent", str "curl/7.64.1"⟩, ⟨str "Host", str "www.example.com"⟩,
     ⟨str "Accept-Language", str "en, mi"⟩], [], [], [], some (str "www.example.com")⟩

private def helloResponse : Response :=
  ⟨http11, 200, str "OK",
    [⟨str "Date", str "Mon, 27 Jul 2009 12:28:53 GMT"⟩,
     ⟨str "Server", str "Apache"⟩,
     ⟨str "Last-Modified", str "Wed, 22 Jul 2009 19:15:56 GMT"⟩,
     ⟨str "ETag", str "\"34aa387-d-1568eb00\""⟩,
     ⟨str "Accept-Ranges", str "bytes"⟩, ⟨str "Content-Length", str "51"⟩,
     ⟨str "Vary", str "Accept-Encoding"⟩, ⟨str "Content-Type", str "text/plain"⟩],
    str "Hello World! My content includes a trailing CRLF.\r\n", some [], []⟩

private theorem hello_request_fields :
    RecvFieldSectionL strictChoices true false (exampleLines helloRequest.headers)
      (exampleLines helloRequest.headers) (exampleLines helloRequest.headers) helloRequest.headers := by
  apply plain_fields <;> try decide
  intro f hf
  simp only [helloRequest, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  all_goals
    apply plain_field
    · exact token_of _ (by decide) (by decide)
    · first
      | apply visible_value; decide
      | apply spaced_value <;> decide
    · decide
    · decide
    · decide

private theorem hello_response_fields :
    RecvFieldSectionL strictChoices true true (exampleLines helloResponse.headers)
      (exampleLines helloResponse.headers) (exampleLines helloResponse.headers) helloResponse.headers := by
  apply plain_fields <;> try decide
  intro f hf
  simp only [helloResponse, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply plain_field
    · exact token_of _ (by decide) (by decide)
    · first
      | apply visible_value; decide
      | apply spaced_value <;> decide
    · decide
    · decide
    · decide

/-- RFC 9110 3.9: decode the literal request octets, including all fields. -/
example : RecvRequest bigLimits strictChoices
    (str "GET /hello.txt HTTP/1.1\r\nUser-Agent: curl/7.64.1\r\nHost: www.example.com\r\nAccept-Language: en, mi\r\n\r\n")
    .open helloRequest [] (closeRequired strictChoices http11 helloRequest.headers) := by
  refine ⟨str "GET /hello.txt HTTP/1.1", exampleLines helloRequest.headers, [],
    ⟨str "GET", .origin (str "/hello.txt") none, http11⟩, .none, 0,
    ?_, ?_,
    ⟨_, _, hello_request_fields, ?_⟩, rfl, rfl, rfl, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, ReadBody.none, rfl, by decide, ?_, Iff.rfl⟩
  · apply head_from_lines true (str "GET /hello.txt HTTP/1.1")
      (exampleLines helloRequest.headers) [] <;> decide
  · refine ⟨⟨token_of _ (by decide) (by decide), ⟨?_, by simp⟩,
      ⟨by decide, by decide⟩, by dsimp [Target.fitsMethod]; decide⟩,
      Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
    exact ⟨1, by decide, plain_path [str "hello.txt"] (by decide)⟩
  · dsimp [FieldLinesWithin]; decide
  · refine ⟨fun _ => by decide, by decide, ?_⟩
    intro v hv
    have h : valuesOf helloRequest.headers (str "Host") = [str "www.example.com"] := by decide
    rw [h] at hv
    have heq : v = str "www.example.com" := by simpa using hv
    subst v
    exact ⟨str "www.example.com", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  · intro h p hp; cases hp
  · intro u hu; cases hu
  · refine ⟨.absent, ?_, rfl⟩
    show ContentLength strictChoices helloRequest.headers .absent
    simp only [ContentLength, show combinedValue helloRequest.headers (str "Content-Length") = none by decide]
  · intro others h; cases h

set_option maxRecDepth 4096 in
/-- RFC 9110 3.9: decode the complete response octets and consume exactly
the declared content, including its trailing CRLF. -/
example : RecvResponse strictChoices (str "GET")
    (str "HTTP/1.1 200 OK\r\nDate: Mon, 27 Jul 2009 12:28:53 GMT\r\nServer: Apache\r\nLast-Modified: Wed, 22 Jul 2009 19:15:56 GMT\r\nETag: \"34aa387-d-1568eb00\"\r\nAccept-Ranges: bytes\r\nContent-Length: 51\r\nVary: Accept-Encoding\r\nContent-Type: text/plain\r\n\r\nHello World! My content includes a trailing CRLF.\r\n")
    .open helloResponse (.next []) := by
  refine ⟨str "HTTP/1.1 200 OK", exampleLines helloResponse.headers, helloResponse.content,
    ⟨http11, 200, str "OK"⟩, .length 51, some [],
    ?_, ?_, ?_,
    rfl, rfl, rfl, ?_, ⟨0, ?_⟩, rfl, ?_⟩
  · apply head_from_lines false (str "HTTP/1.1 200 OK")
      (exampleLines helloResponse.headers) helloResponse.content <;> decide
  · exact ⟨⟨⟨by decide, by decide⟩, by decide,
      Or.inr (repMin1_oneOf _ (str "OK") (by decide) (by decide))⟩,
      Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
  · rcases hello_response_fields with ⟨norms, hn, hd, hu, hf⟩
    exact ⟨norms, _, _, hn, hd, hu, hf⟩
  · refine ⟨.value 51, ?_, rfl⟩
    show ContentLength strictChoices helloResponse.headers (.value 51)
    simp only [ContentLength, show combinedValue helloResponse.headers (str "Content-Length") =
      some (str "51") by decide]
    exact Or.inl ⟨repMin1_oneOf isDigit (str "51") (by decide) (by decide), rfl⟩
  · exact ReadBody.length (body := helloResponse.content) (rest := []) (by decide)
  · refine ⟨fun _ => rfl, ?_⟩
    intro h
    exact False.elim (h ⟨⟨by rintro ⟨v, opts, hv, _, _⟩; contradiction,
      Or.inl rfl⟩, by decide⟩)

/-- RFC 9110 6.6.1: the literal Date line is received without its leading SP. -/
example : RecvFieldLine strictChoices (str "Date: Tue, 15 Nov 1994 08:12:31 GMT")
    ⟨str "Date", str "Tue, 15 Nov 1994 08:12:31 GMT"⟩ := by
  apply plain_field ⟨str "Date", str "Tue, 15 Nov 1994 08:12:31 GMT"⟩
  · exact token_of _ (by decide) (by decide)
  · apply spaced_value <;> decide
  all_goals decide

/-- RFC 9110 9.3.2: HEAD framing ignores even a nonzero Content-Length. -/
example : Framing strictChoices
    ⟨false, str "HEAD", 200, [⟨str "Content-Length", str "51"⟩]⟩ (.ok .none) := by
  simp [Framing, isInformational, isSuccessful, str, chr]

/-- RFC 9110 9.3.6: CONNECT port errors require an error response;
400 is the existing recommended answer. -/
example : ErrorStatusOk .connectPort 400 ∧ ¬ ErrorStatusOk .connectPort 200 ∧
    RecommendedAnswer .connectPort 400 true := by
  dsimp [ErrorStatusOk, RecommendedAnswer]
  decide

private def upgradeRequiredResponse : Response :=
  ⟨http11, 426, str "Upgrade Required",
    [⟨str "Upgrade", str "HTTP/3.0"⟩, ⟨str "Connection", str "Upgrade"⟩,
     ⟨str "Content-Length", str "53"⟩, ⟨str "Content-Type", str "text/plain"⟩],
    str "This service requires use of the HTTP/3.0 protocol.\r\n", some [], []⟩

private theorem upgrade_required_fields :
    RecvFieldSectionL strictChoices true true (exampleLines upgradeRequiredResponse.headers)
      (exampleLines upgradeRequiredResponse.headers) (exampleLines upgradeRequiredResponse.headers)
      upgradeRequiredResponse.headers := by
  apply plain_fields <;> try decide
  intro f hf
  simp only [upgradeRequiredResponse, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  all_goals
    apply plain_field
    · exact token_of _ (by decide) (by decide)
    · apply visible_value; decide
    · decide
    · decide
    · decide

private theorem recipient_without_comma {p : Lang} {raw : Bytes} {es : List Bytes}
    (hc : bComma ∉ raw) (hn : raw ≠ []) (h : RecipientList p raw es) : es = [raw] := by
  rcases h with ⟨x, rest, e, tail, heq, he, ht, hopt⟩
  cases ht with
  | cons hw1 hw2 helem htail =>
    exact False.elim (hc (by rw [heq]; simp))
  | nil =>
    simp only [List.append_nil] at heq
    subst raw
    rcases he with ⟨rfl, _⟩ | ⟨_, _, rfl⟩
    · exact False.elim (hn rfl)
    · exact hopt

set_option maxRecDepth 4096 in
/-- RFC 9110 15.5.22: decode the literal 426 response, preserving the
required Upgrade, its Connection option and exactly 53 content octets. -/
example : RecvResponse strictChoices (str "GET")
    (str "HTTP/1.1 426 Upgrade Required\r\nUpgrade: HTTP/3.0\r\nConnection: Upgrade\r\nContent-Length: 53\r\nContent-Type: text/plain\r\n\r\nThis service requires use of the HTTP/3.0 protocol.\r\n")
    .open upgradeRequiredResponse (.next []) := by
  refine ⟨str "HTTP/1.1 426 Upgrade Required", exampleLines upgradeRequiredResponse.headers,
    upgradeRequiredResponse.content, ⟨http11, 426, str "Upgrade Required"⟩, .length 53, some [],
    ?_, ?_, ?_, rfl, rfl, rfl, ?_, ⟨0, ?_⟩, rfl, ?_⟩
  · apply head_from_lines false (str "HTTP/1.1 426 Upgrade Required")
      (exampleLines upgradeRequiredResponse.headers) upgradeRequiredResponse.content <;> decide
  · exact ⟨⟨⟨by decide, by decide⟩, by decide,
      Or.inr (repMin1_oneOf _ (str "Upgrade Required") (by decide) (by decide))⟩,
      Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
  · rcases upgrade_required_fields with ⟨norms, hn, hd, hu, hf⟩
    exact ⟨norms, _, _, hn, hd, hu, hf⟩
  · refine ⟨.value 53, ?_, rfl⟩
    show ContentLength strictChoices upgradeRequiredResponse.headers (.value 53)
    simp only [ContentLength, show combinedValue upgradeRequiredResponse.headers
      (str "Content-Length") = some (str "53") by decide]
    exact Or.inl ⟨repMin1_oneOf isDigit (str "53") (by decide) (by decide), rfl⟩
  · exact ReadBody.length (body := upgradeRequiredResponse.content) (rest := []) (by decide)
  · refine ⟨fun _ => rfl, ?_⟩
    intro h
    exfalso
    apply h
    refine ⟨⟨?_, Or.inl rfl⟩, by decide⟩
    rintro ⟨v, opts, hv, hp, o, ho, hci⟩
    have hv' : v = str "Upgrade" := by simpa [upgradeRequiredResponse, combinedValue,
      valuesOf, ciEq, lowerBytes, str, lowerByte, bComma, chr] using hv.symm
    subst v
    have optsEq := recipient_without_comma (by decide) (by decide) hp
    subst opts
    simp only [List.mem_singleton] at ho
    subst o
    contradiction

/-- RFC 9110 15.5.22 and 7.8: the advertised protocol parses as HTTP
version 3.0 and is marked connection-specific. -/
example : upgradeList upgradeRequiredResponse.headers [str "HTTP/3.0"] ∧
    hasConnectionOption upgradeRequiredResponse.headers (str "Upgrade") := by
  constructor
  · refine ⟨str "HTTP/3.0", by decide, recipient_single (by decide) ?_⟩
    exact ⟨str "HTTP", str "/3.0", rfl, token_of _ (by decide) (by decide),
      Or.inr ⟨[bSlash], str "3.0", rfl, rfl, token_of _ (by decide) (by decide)⟩⟩
  · exact ⟨str "Upgrade", [str "Upgrade"], by decide,
      recipient_single (by decide) (token_of _ (by decide) (by decide)),
      str "Upgrade", by simp, by decide⟩

private theorem example_host_ok (h : Bytes) (hh : hostValue h) :
    HostOk http11 [⟨str "Host", h⟩] := by
  refine ⟨fun _ => ?_, ?_, ?_⟩
  · simp [countOf, valuesOf, ciEq, lowerBytes, str, chr, lowerByte]
  · simp [countOf, valuesOf, ciEq, lowerBytes, str, chr, lowerByte]
  case refine_3 =>
    intro v hv
    have heq : v = h := by simpa [valuesOf, ciEq, lowerBytes, str, chr, lowerByte] using hv
    subst v
    exact hh

/-- RFC 9112 3.2.1: the Host line accompanying GET /where?q=now. -/
example : HostOk http11 [⟨str "Host", str "www.example.org"⟩] ∧
    RecvFieldLine strictChoices (str "Host: www.example.org")
      ⟨str "Host", str "www.example.org"⟩ := by
  constructor
  · exact example_host_ok _
      ⟨str "www.example.org", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  · apply plain_field ⟨str "Host", str "www.example.org"⟩
    · exact token_of _ (by decide) (by decide)
    · exact visible_value _ (by decide)
    all_goals decide

/-- RFC 9112 3.2.3: the Host line accompanying CONNECT www.example.com:80. -/
example : HostOk http11 [⟨str "Host", str "www.example.com"⟩] ∧
    RecvFieldLine strictChoices (str "Host: www.example.com")
      ⟨str "Host", str "www.example.com"⟩ := by
  constructor
  · exact example_host_ok _
      ⟨str "www.example.com", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  · apply plain_field ⟨str "Host", str "www.example.com"⟩
    · exact token_of _ (by decide) (by decide)
    · exact visible_value _ (by decide)
    all_goals decide

/-- RFC 9110 9.3.6: the explicit destination port and the unported Host. -/
example :
    let r : RequestLine :=
      ⟨str "CONNECT", .authority (str "server.example.com") (str "80"), http11⟩
    r.Valid ∧ connectPortValid (str "80") ∧
      r.render ++ CRLF ++ str "Host: server.example.com" =
        str "CONNECT server.example.com:80 HTTP/1.1\r\nHost: server.example.com" ∧
      HostOk http11 [⟨str "Host", str "server.example.com"⟩] ∧
      RecvFieldLine strictChoices (str "Host: server.example.com")
        ⟨str "Host", str "server.example.com"⟩ := by
  refine ⟨⟨token_of _ (by decide) (by decide),
    ⟨named_host _ (by decide), star_oneOf _ _ (by decide)⟩,
    ⟨by decide, by decide⟩, rfl⟩, by dsimp [connectPortValid]; decide, by decide,
    example_host_ok _
      ⟨str "server.example.com", [], rfl, named_host _ (by decide), Or.inl rfl⟩, ?_⟩
  apply plain_field ⟨str "Host", str "server.example.com"⟩
  · exact token_of _ (by decide) (by decide)
  · exact visible_value _ (by decide)
  all_goals decide

/-- RFC 9110 9.3.6: the secured destination's explicit port and Host. -/
example :
    let r : RequestLine :=
      ⟨str "CONNECT", .authority (str "server.example.com") (str "443"), http11⟩
    r.Valid ∧ connectPortValid (str "443") ∧
      r.render ++ CRLF ++ str "Host: server.example.com:443" =
        str "CONNECT server.example.com:443 HTTP/1.1\r\nHost: server.example.com:443" ∧
      HostOk http11 [⟨str "Host", str "server.example.com:443"⟩] ∧
      RecvFieldLine strictChoices (str "Host: server.example.com:443")
        ⟨str "Host", str "server.example.com:443"⟩ ∧
      RecvFieldLine strictChoices (str "Proxy-Authorization: basic aGVsbG86d29ybGQ=")
        ⟨str "Proxy-Authorization", str "basic aGVsbG86d29ybGQ="⟩ := by
  refine ⟨⟨token_of _ (by decide) (by decide),
    ⟨named_host _ (by decide), star_oneOf _ _ (by decide)⟩,
    ⟨by decide, by decide⟩, rfl⟩, by dsimp [connectPortValid]; decide, by decide,
    example_host_ok _ ⟨str "server.example.com", str ":443", rfl,
      named_host _ (by decide), Or.inr ⟨str ":", str "443", rfl, rfl,
        star_oneOf _ _ (by decide)⟩⟩, ?_, ?_⟩
  · apply plain_field ⟨str "Host", str "server.example.com:443"⟩
    · exact token_of _ (by decide) (by decide)
    · exact visible_value _ (by decide)
    all_goals decide
  · apply plain_field ⟨str "Proxy-Authorization", str "basic aGVsbG86d29ybGQ="⟩
    · exact token_of _ (by decide) (by decide)
    · apply spaced_value <;> decide
    all_goals decide

private def hostRoutingRequest : Request :=
  ⟨str "GET", .origin (str "/pub/WWW/") none, http11,
    [⟨str "Host", str "www.example.org"⟩], [], [], [], some (str "www.example.org")⟩

/-- RFC 9110 7.2: receive the example request with its routing Host. -/
example : HostOk http11 hostRoutingRequest.headers ∧
    RecvRequest bigLimits strictChoices
      (str "GET /pub/WWW/ HTTP/1.1\r\nHost: www.example.org\r\n\r\n")
      .open hostRoutingRequest []
      (closeRequired strictChoices http11 hostRoutingRequest.headers) := by
  have hh : HostOk http11 hostRoutingRequest.headers := example_host_ok _
    ⟨str "www.example.org", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  refine ⟨hh, str "GET /pub/WWW/ HTTP/1.1", exampleLines hostRoutingRequest.headers, [],
    ⟨str "GET", .origin (str "/pub/WWW/") none, http11⟩, .none, 0,
    ?_, ?_, ⟨exampleLines hostRoutingRequest.headers,
      exampleLines hostRoutingRequest.headers, ?_, ?_⟩, rfl, rfl, rfl, by decide,
    by decide, by decide, hh, ?_, ?_, ?_, ReadBody.none, rfl, by decide, ?_, Iff.rfl⟩
  · apply head_from_lines true (str "GET /pub/WWW/ HTTP/1.1")
      (exampleLines hostRoutingRequest.headers) [] <;> decide
  · refine ⟨⟨token_of _ (by decide) (by decide), ⟨?_, by simp⟩,
      ⟨by decide, by decide⟩, by dsimp [Target.fitsMethod]; decide⟩,
      Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
    exact ⟨3, by decide, plain_path [str "pub", str "WWW", []] (by decide)⟩
  · apply plain_fields <;> try decide
    intro f hf
    have heq : f = ⟨str "Host", str "www.example.org"⟩ := by simpa [hostRoutingRequest] using hf
    subst f
    apply plain_field
    · exact token_of _ (by decide) (by decide)
    · exact visible_value _ (by decide)
    all_goals decide
  · dsimp [FieldLinesWithin]; decide
  · intro h p hp; cases hp
  · intro u hu; cases hu
  · refine ⟨.absent, ?_, rfl⟩
    show ContentLength strictChoices hostRoutingRequest.headers .absent
    simp only [ContentLength, show combinedValue hostRoutingRequest.headers
      (str "Content-Length") = none by decide]
  · intro others h; cases h

private def hostRoutingContext : ClientSendCtx :=
  { peerIs11 := true
    toProxy := false
    targetUri := ⟨str "http", some ⟨none, str "www.example.org", none⟩,
      str "/pub/WWW/", none⟩
    serverWide := false
    otherDefaultPort := fun _ => none
    listBased := fun _ => false
    trailerAllowed := fun _ => false
    persistent := true
    connectionSpecific := fun _ => false
    endToEnd := fun _ => false
    waitsFor100 := false
    ownLimits := bigLimits }

/-- RFC 9110 7.2: generate the example request for its stated target URI. -/
example : RequestSendOk hostRoutingContext hostRoutingRequest
    (str "GET /pub/WWW/ HTTP/1.1\r\nHost: www.example.org\r\n\r\n") := by
  have hp : absolutePath (str "/pub/WWW/") :=
    ⟨3, by decide, plain_path [str "pub", str "WWW", []] (by decide)⟩
  have hh : hostValue (str "www.example.org") :=
    ⟨str "www.example.org", [], rfl, named_host _ (by decide), Or.inl rfl⟩
  refine ⟨[str "Host: www.example.org"], [], by decide,
    ⟨token_of _ (by decide) (by decide), ⟨hp, by simp⟩,
      ⟨by decide, by decide⟩, by change str "GET" ≠ str "CONNECT"; decide⟩,
    Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨str "h", str "ttp", rfl, ⟨chr 'h', rfl, by decide⟩,
      star_oneOf _ _ (by decide)⟩,
      ⟨example_authority, ⟨3, plain_path [str "pub", str "WWW", []] (by decide)⟩⟩,
      by intro q h; cases h⟩
  · exact fun _ => ⟨_, rfl, by decide⟩
  · exact Each2.cons ⟨[bSP], [], by decide, token_of _ (by decide) (by decide),
      star_oneOf _ _ (by decide), visible_value _ (by decide), ⟨0, rfl⟩⟩ Each2.nil
  · simpa [KnownFieldsGrammar, hostRoutingRequest, countOf, valuesOf,
      ciEq, lowerBytes, str, chr, lowerByte] using hh
  · simp [hostRoutingRequest, hostRoutingContext, NoForbiddenRepeats, valuesOf,
      countOf, combinedValue, SendBody, ConnectionOptionsOk, connectionSpecificKnown,
      endToEndKnown, hasExpect100, hasConnectionOption, ciEq, lowerBytes, str, chr,
      lowerByte, AbsUri.hostInfo, Authority.withoutUserinfo, Authority.render, SectionWithin,
      bigLimits, joinLines, CRLF]

/-! ## INTERFACE

The codec as the HTTP/1 connection engine (`engines/http1/verification`) uses it.
Every obligation below is stated with the predicates above, so each rule stays
where it is.

* Below: an ordered, reliable byte stream that says how it ended (`ConnEnd`;
  RFC 9112 8, 9.8).
* Above: the engine. It names the message to read next (`Side`), consumes the
  decoder's `Event`s in order, and submits messages to the encoder.
* Decoder: reads one message from its first octet. It reports the head as soon
  as the head is complete, the content as it arrives, and the end of the body;
  or a diagnosed error. It stops at the message boundary. The octets after it
  belong to the next message, or to the new protocol after a 101 or a
  successful CONNECT (RFC 9112 6.3, 9.2; RFC 9110 7.8, 9.3.6). A decoder
  that stops and closes reads no further, so that report is judged on the
  octets it had read, not on octets that arrive after them (`ReadTo`;
  RFC 9112 9.3, 9.5). A client decoder may give up on a response it will not
  hold, a head or a body with its trailer section, and close
  (`ClientOutcome.abort`; RFC 9112 9.5, RFC 9110 5.4). Rust:
  `Message::<CAP>::request()` or `Message::<CAP>::response(method)`, stepped
  over the stream, with `end()` when the stream ends. Its `Event` spans resolve
  to the octets they name, and its field events make up the head.
* Encoder: turns a submitted message into octets: the head, then each piece of
  content, then the end of the body. It refuses what it cannot send correctly,
  and a refused call writes nothing (RFC 9112 2-7; RFC 9110 5-8).
* Configuration: fixed for the connection. `DecoderConfig` holds the limits,
  the recipient choices, the understood codings and the field definitions; for
  a client also the known status codes and its field-line limit.

`CodecObligations`, at the end, is what a codec
implementation proves.
-/

namespace Interface

/-- The message the decoder reads next (RFC 9112 6.3 item 1, 9.2): a request,
or the response to the oldest outstanding request, given that request's method
and fields. -/
inductive Side where
  | request
  | response (method : Bytes) (requestFields : List Field)
deriving DecidableEq, Repr

/-- Decoder configuration, fixed for one connection. -/
structure DecoderConfig where
  limits : Limits
  choices : Choices
  /-- The transfer codings a server decodes; chunked always (RFC 9112 6.1). -/
  understood : TransferCoding → Bool
  defs : FieldDefs
  /-- The status codes a client recognizes (RFC 9110 15). -/
  knownStatus : Nat → Bool
  /-- A client's limit on received field lines (RFC 9110 5.4). -/
  fieldLimit : ClientFieldLimit
  /-- What a server knows of the connection its requests arrive on (RFC 9110 7.4;
  RFC 9112 3.3). -/
  connection : TargetContext := { fixedScheme := none, secured := false, defaultAuthority := none }

/-- What the decoder reports, in stream order. The engine consumes these as its
codec inputs. -/
inductive Event where
  /-- A request head as delivered, with content and trailers empty (RFC 9112
  2.1, 3, 5, 6.3). -/
  | requestHead (r : Request) (kind : BodyKind)
  /-- A request head with an error whose answer may keep the connection. The
  head frames the request, so its body is read and dropped (RFC 9112 9.3). The
  request is never delivered. -/
  | rejectedRequest (r : Request) (kind : BodyKind) (e : RequestError)
  /-- A request error after which the stream is not read further. `method` is
  the request's method when the request-line was read, else empty
  (`MethodRead`). -/
  | rejectedHead (e : RequestError) (method : Bytes)
  /-- A complete request whose fields hold control characters outside a safe
  context, which makes it invalid (RFC 9110 5.5). `method` as for
  `rejectedHead`. -/
  | unsafeRequest (method : Bytes)
  /-- A response head as delivered, with content and trailers empty (RFC 9112
  4, 5, 6.3). -/
  | responseHead (r : Response) (kind : BodyKind)
  /-- A response the client closes the connection on and discards (RFC 9112 6.3
  items 3 and 5; RFC 9110 5.5, 8.6), or whose head it gives up on because it
  will not hold it (RFC 9112 9.5; RFC 9110 5.4). `framing` is the framing error
  when that is the reason; a client that gives up reports `none`. -/
  | rejectedResponse (framing : Option FramingError)
  /-- Content octets, never empty, after removing the final chunked coding
  (RFC 9112 7.1). -/
  | content (data : Bytes)
  /-- The body ended, with its trailer fields (RFC 9112 6.3, 7.1.2). A body that
  runs to the close has no such event: the end of the stream ends it. -/
  | endBody (trailers : List Field)
  /-- The body cannot be read to its end (RFC 9112 7.1, 8; RFC 9110 5.4,
  15.5.14). For a response, `e` is `badChunked` and the response is
  incomplete. -/
  | brokenBody (e : RequestError)
  /-- The body ended, but its trailer fields hold control characters outside a
  safe context, which makes the message invalid (RFC 9110 5.5). The message is
  dropped and the connection closed. -/
  | unsafeTrailers
deriving DecidableEq, Repr

/-- The kinds that frame no octets after the head, so the message is complete
with its head (RFC 9112 6.3 items 1, 2, 6 and 7; RFC 9110 7.8). -/
def headOnly : BodyKind → Bool
  | .none | .length 0 | .tunnel | .switched => true
  | _ => false

/-- The kinds whose body runs until the server closes (RFC 9112 6.3 items 4
and 8). -/
def toClose : BodyKind → Bool
  | .untilClose _ | .untilCloseOpaque => true
  | _ => false

/-- Content events, each nonempty, carrying these octets in order. -/
def ContentEvents (content : Bytes) (evs : List Event) : Prop :=
  ∃ pieces : List Bytes, (∀ p ∈ pieces, p ≠ []) ∧ concat pieces = content ∧
    evs = pieces.map Event.content

/-- Adjacent content events joined into one. Content is a sequence of octets; where a
chunk, a segment or a report cuts it carries no meaning (RFC 9112 2.2, 6.3, 7.1). -/
def joinContent : List Event → List Event
  | [] => []
  | .content a :: rest =>
    match joinContent rest with
    | .content b :: rest' => .content (a ++ b) :: rest'
    | rest' => .content a :: rest'
  | e :: rest => e :: joinContent rest

/-- `new` reports everything `old` reported, in order, and possibly more. Content may be
cut differently: RFC 9112 2.2 parses a message as a sequence of octets, 6.3 gives a body
its length in octets, and 7.1 has the recipient remove the chunk framing, so the
boundaries between content events are the reader's own and carry no meaning. -/
def EventsGrow (old new : List Event) : Prop :=
  ∃ more, joinContent (old ++ more) = joinContent new

/-- RFC 9112 7.1: content already available in a chunked wire prefix. Complete
chunks precede at most one partially delivered chunk. A malformed size line,
delimiter or trailer may follow delivered content; it cannot justify inventing
content. The old partial-report alternatives chose content independently of
the wire, including on terminal errors where no later completion checked it. -/
inductive ChunkContentPrefix (ch : Choices) : Bytes → Bytes → Prop where
  | empty (input : Bytes) : ChunkContentPrefix ch input []
  | data {raw line tail content : Bytes} {size : Nat} {exts : List ChunkExt} :
      bLF ∉ raw → NormCR ch raw line → ChunkSizeLine BWS line size exts →
      0 < size → content <+: tail.take size →
      ChunkContentPrefix ch (raw ++ CRLF ++ tail) content
  | chunk {part rest content : Bytes} {c : Chunk} :
      RecvChunk ch part c → ChunkContentPrefix ch rest content →
      ChunkContentPrefix ch (part ++ rest) (c.data ++ content)

/-- RFC 9112 6.3, 7.1, 8: a content prefix comes from the body octets already
received, with chunk metadata removed. EOF and decoding failure do not license
additional octets. This is provenance, independent of delivery fragmentation;
consumption and prompt delivery are separate incremental obligations. -/
def BodyContentPrefix (ch : Choices) (kind : BodyKind) (input content : Bytes) : Prop :=
  match kind with
  | .none | .tunnel | .switched => content = []
  | .length n => content <+: input.take n
  | .chunked _ => ChunkContentPrefix ch input content
  | .untilClose _ | .untilCloseOpaque => content <+: input

/-- RFC 9112 2.2, 6.3, 7.1: locate the request body using the same framing
grammar used when draining rejected requests, then check every emitted content
octet. In the old partial and failure alternatives there was no wire witness. -/
def RequestContentPrefix (cfg : DecoderConfig) (input : Bytes) (kind : BodyKind)
    (content : Bytes) : Prop :=
  ∃ rl fs ah, headFrames cfg.choices input rl fs ah ∧
    Framing cfg.choices ⟨true, [], 0, fs⟩ (.ok kind) ∧
    BodyContentPrefix cfg.choices kind ah content

/-- RFC 9112 4, 6.3, 7.1, 8: response content has the same prefix provenance,
using the oldest request's method and the received status for framing. The old
contract constrained complete responses but left failing prefixes arbitrary. -/
def ResponseContentPrefix (cfg : DecoderConfig) (method : Bytes) (input : Bytes)
    (kind : BodyKind) (content : Bytes) : Prop :=
  ∃ sl fs ah, respHeadDecodes cfg.choices input sl fs ah ∧
    Framing cfg.choices ⟨false, method, sl.code, fs⟩ (.ok kind) ∧
    BodyContentPrefix cfg.choices kind ah content

/-- The events after a head of this kind, for a body read to its end with this
content and these trailers (RFC 9112 6.3, 7.1). -/
def BodyEvents (kind : BodyKind) (content : Bytes) (trailers : List Field)
    (evs : List Event) : Prop :=
  if headOnly kind = true then content = [] ∧ trailers = [] ∧ evs = []
  else if toClose kind = true then trailers = [] ∧ ContentEvents content evs
  else ∃ pre, ContentEvents content pre ∧ evs = pre ++ [.endBody trailers]

/-- What the decoder has reported after reading octets from a message's first
octet. -/
structure Report where
  events : List Event
  /-- `none`: the message needs more octets. Otherwise what follows the message
  on the stream (RFC 9112 6.3, 9.3; RFC 9110 7.8, 9.3.6). -/
  stop : Option After

/-- A decoder, as the obligations see it. `read cfg side input conn` is its
report when the stream holds `input` from the first octet of a message, and has
ended when `conn` is not `open`. A decoder that stopped and closed before the
end of `input` did not read the rest (`ReadTo`). -/
structure Decoder where
  read : DecoderConfig → Side → Bytes → ConnEnd → Report

/-- The server outcomes this protocol allows for the octets of the current
request, before anything was sent for it. -/
abbrev ServerOk (cfg : DecoderConfig) (input : Bytes) (conn : ConnEnd)
    (out : ServerOutcome) : Prop :=
  ServerAllowedUnder cfg.limits cfg.choices cfg.understood cfg.connection cfg.defs .fresh input conn out

/-- The client outcomes this protocol allows for the octets of the current
response. -/
abbrev ClientOk (cfg : DecoderConfig) (method : Bytes) (requestFields : List Field)
    (input : Bytes) (conn : ConnEnd) (out : ClientOutcome) : Prop :=
  ClientAllowedUnder cfg.choices cfg.knownStatus cfg.fieldLimit cfg.defs method requestFields
    input conn out

/-- The body of the current request can be read to its end on these octets. -/
def RequestBodyEnds (cfg : DecoderConfig) (input : Bytes) (conn : ConnEnd) : Prop :=
  ∃ rl fs ah kind, headFrames cfg.choices input rl fs ah ∧
    Framing cfg.choices ⟨true, [], 0, fs⟩ (.ok kind) ∧
    ∃ c t r tl, ReadBody cfg.choices cfg.choices.foldAllowed conn kind ah c t (some r) tl

/-- A request head the decoder may deliver: it decodes, its framing is valid,
it is delivered as RFC 9110 5.3 and RFC 9112 3.2.2 allow, and no mandatory error
applies to the head's own octets. Errors found later in the body are reported
with `brokenBody`. -/
def RequestHeadOk (cfg : DecoderConfig) (input : Bytes) (conn : ConnEnd) (r : Request)
    (kind : BodyKind) : Prop :=
  ∃ rl fs ah, headDecodes cfg.choices input rl fs ah ∧
    Framing cfg.choices ⟨true, [], 0, fs⟩ (.ok kind) ∧
    Delivers cfg.defs (headRequest rl fs kind) r ∧
    ¬ ∃ e, RequestErrorAt cfg.limits cfg.choices cfg.understood cfg.connection
      (input.take (input.length - ah.length)) conn e ∧ ErrorOptional e = false

/-- A rejected request head whose body the decoder still frames, on a
connection that persists after it, so the server reads on at the next request
(RFC 9112 5.1, 5.2, 9.3, 9.6; `RequestEnd`). -/
def RejectedRequestOk (cfg : DecoderConfig) (input : Bytes) (conn : ConnEnd) (r : Request)
    (kind : BodyKind) (e : RequestError) : Prop :=
  RequestErrorAt cfg.limits cfg.choices cfg.understood cfg.connection input conn e ∧
  ErrorMustClose e = false ∧
  ∃ rl fs ah, headFrames cfg.choices input rl fs ah ∧ ¬ closeRequired cfg.choices rl.version fs ∧
    Framing cfg.choices ⟨true, [], 0, fs⟩ (.ok kind) ∧ r = headRequest rl fs kind

/-- The last event of a request the decoder stops after its head, and what the
server may then answer: an error found on the octets so far, also in a body
that frames correctly (RFC 9112 5.2, 7.1; RFC 9110 5.4, 15.5.14), or trailer
fields with unsafe controls (RFC 9110 5.5). Either way the server closes. -/
def RequestStopOk (cfg : DecoderConfig) (input : Bytes) (conn : ConnEnd) : Event → Prop
  | .brokenBody e => RequestErrorAt cfg.limits cfg.choices cfg.understood cfg.connection input conn e ∧
      ∀ s, ErrorStatusOk e s → ServerOk cfg input conn (.reject s none)
  | .unsafeTrailers => ∀ s, isErrorStatus s = true → ServerOk cfg input conn (.reject s none)
  | _ => False

/-- After a request head: the rest of the request, more content to come, a stop
on an error, or a body cut short by the end of the stream (RFC 9112 6.3, 7.1, 8,
9.3). `whole` states the outcome of a request read to its end. -/
def RequestBodyOk (cfg : DecoderConfig) (input : Bytes) (conn : ConnEnd) (kind : BodyKind)
    (whole : Bytes → List Field → Bytes → Prop) (rep : Report) (evs : List Event) : Prop :=
  (∃ content trailers rest, BodyEvents kind content trailers evs ∧
    rep.stop = some (.next rest) ∧ whole content trailers rest) ∨
  (∃ c, ContentEvents c evs ∧ RequestContentPrefix cfg input kind c ∧
    rep.stop = none ∧ conn = .open ∧
    bodyPending cfg.choices input conn) ∨
  (∃ c pre last, headOnly kind = false ∧ ContentEvents c pre ∧
    RequestContentPrefix cfg input kind c ∧ evs = pre ++ [last] ∧
    rep.stop = some .close ∧ RequestStopOk cfg input conn last) ∨
  (∃ c, ContentEvents c evs ∧ RequestContentPrefix cfg input kind c ∧
    conn ≠ .open ∧ rep.stop = some .close ∧
    ¬ RequestBodyEnds cfg input conn)

/-- The request-line at the start of `input` has arrived, after empty lines
the server ignores, and reads as method `m`, a target and a version (RFC 9112
2.2, 3). The target need not be valid, as for the length checks. -/
def StartLineWords (ch : Choices) (input : Bytes) (m : Bytes) : Prop :=
  ∃ empties start startT more t v, input = concat empties ++ start ++ startT ++ more ∧
    empties.length ≤ ch.emptyLinesBefore true ∧ (∀ e ∈ empties, LineEnd ch [] e) ∧
    start ≠ [] ∧ bLF ∉ start ∧ LineEnd ch start startT ∧ RecvRequestWords ch start m t v

/-- The method a rejected request reports: the request-line's method once that
line has been read, else empty. The engine frames its error response by it
(RFC 9110 8.6, 9.3.2: no content in a response to HEAD). -/
def MethodRead (ch : Choices) (input : Bytes) (m : Bytes) : Prop :=
  StartLineWords ch input m ∨ (m = [] ∧ ¬ ∃ m', StartLineWords ch input m')

/-- A server decoder's report on the octets of the current request
(RFC 9112 2.2-9.3; RFC 9110 5.4, 5.5, 10.1.1). -/
def RequestReportOk (cfg : DecoderConfig) (input : Bytes) (conn : ConnEnd) (rep : Report) :
    Prop :=
  match rep.events with
  | [] =>
    -- waiting, also when reading on to the end of a request it cannot deliver
    (conn = .open ∧ rep.stop = none ∧ ServerOk cfg input conn .wait) ∨
    -- the stream ended before a request head (RFC 9112 8)
    (conn ≠ .open ∧ rep.stop = some .close ∧
      (input ≠ [] → ∀ s, isErrorStatus s = true → ServerOk cfg input conn (.reject s none)))
  | .requestHead r kind :: evs =>
    r.content = [] ∧ r.trailers = [] ∧ RequestHeadOk cfg input conn r kind ∧
    RequestBodyOk cfg input conn kind
      (fun content trailers rest =>
        ∃ close, ServerOk cfg input conn (.accept { r with content, trailers } rest close))
      rep evs
  | .rejectedRequest r kind e :: evs =>
    RejectedRequestOk cfg input conn r kind e ∧
    RequestBodyOk cfg input conn kind
      (fun content trailers rest =>
        (∃ rl fs ah tlen, headFrames cfg.choices input rl fs ah ∧
          ReadBody cfg.choices true conn kind ah content trailers (some rest) tlen) ∧
        ∀ s, ErrorStatusOk e s → ServerOk cfg input conn (.reject s (some rest)))
      rep evs
  | .rejectedHead e m :: evs =>
    MethodRead cfg.choices input m ∧ evs = [] ∧ rep.stop = some .close ∧
    ∀ s, ErrorStatusOk e s → ServerOk cfg input conn (.reject s none)
  | .unsafeRequest m :: evs =>
    MethodRead cfg.choices input m ∧ evs = [] ∧ rep.stop = some .close ∧
    ∀ s, isErrorStatus s = true → ServerOk cfg input conn (.reject s none)
  | _ :: _ => False

/-- The octets a report is judged on, for a server decoder and for a client decoder. A
decoder that has stopped and closed reads no further (RFC 9112 9.5: "A client, server, or
proxy MAY close the transport connection at any time"; 9.3: a server reads the entire
request body "or close[s] the connection after sending its response"), so its report is
judged on the octets it had read: `seen`, a proper prefix of `input`, with the stream still
open after them. Any other report is judged on all of `input`. A client that gave up on a
response needs this as much as a server that rejected a request: on a longer input its
`abort` can stop being allowed, since a framing error may appear in the octets it did not
read. -/
def ReadTo (input : Bytes) (conn : ConnEnd) (rep : Report) (seen : Bytes) (conn' : ConnEnd) :
    Prop :=
  (seen = input ∧ conn' = conn) ∨
  (rep.stop = some .close ∧ conn' = .open ∧ ∃ more, more ≠ [] ∧ input = seen ++ more)

/-- A response head the decoder may deliver (RFC 9112 4, 5, 6.3; RFC 9110 5.4). -/
def ResponseHeadOk (cfg : DecoderConfig) (method : Bytes) (requestFields : List Field)
    (input : Bytes) (r : Response) (kind : BodyKind) : Prop :=
  ∃ sl fs ah, respHeadDecodes cfg.choices input sl fs ah ∧
    Framing cfg.choices ⟨false, method, sl.code, fs⟩ (.ok kind) ∧
    DeliversResponse cfg.fieldLimit cfg.defs method requestFields
      ⟨sl.version, sl.code, sl.reason, fs, [], respCodingsOf kind, []⟩ r

/-- A client decoder's report on the octets of the current response
(RFC 9112 4-9; RFC 9110 5.4, 5.5, 15). The client may give up on a response it
will not hold and close (RFC 9112 9.5: "A client, server, or proxy MAY close the
transport connection at any time"): on a head, with `rejectedResponse none`; on
a body or its trailer section, after the content it reported. Both are
`ClientOutcome.abort`, which `ClientAllowedUnder` allows while no framing error
and no failed chunked decoding is known. RFC 9110 5.4 gives a client no other
bound: it may discard or truncate field lines "larger than the client wishes to
process" only when that changes neither framing nor semantics. A body delimited
by closure cannot silently stop while the stream is open: its normal completion
has the same content-only events (RFC 9112 6.3 item 8, 8). An application that
abandons such a response closes through the engine and records it incomplete. -/
def ResponseReportOk (cfg : DecoderConfig) (method : Bytes) (requestFields : List Field)
    (input : Bytes) (conn : ConnEnd) (rep : Report) : Prop :=
  match rep.events with
  | [] =>
    (rep.stop = none ∧ ClientOk cfg method requestFields input conn .wait) ∨
    (conn ≠ .open ∧ rep.stop = some .close ∧
      ClientOk cfg method requestFields input conn .incomplete)
  | .responseHead r kind :: evs =>
    r.content = [] ∧ r.trailers = [] ∧ ResponseHeadOk cfg method requestFields input r kind ∧
    ((∃ content trailers a, BodyEvents kind content trailers evs ∧ rep.stop = some a ∧
        ∃ t, ClientOk cfg method requestFields input conn
          (.response { r with content, trailers } t a)) ∨
      (∃ c, ContentEvents c evs ∧ ResponseContentPrefix cfg method input kind c ∧
        rep.stop = none ∧
        ClientOk cfg method requestFields input conn .wait) ∨
      ((∃ c, ResponseContentPrefix cfg method input kind c ∧
          (ContentEvents c evs ∨ ∃ pre, ContentEvents c pre ∧ evs = pre ++ [.brokenBody .badChunked])) ∧
        rep.stop = some .close ∧ ClientOk cfg method requestFields input conn .incomplete ∧
        (toClose kind = true → conn ≠ .open)) ∨
      -- RFC 9110 5.5: trailer fields with unsafe controls; close and discard
      (∃ c pre, headOnly kind = false ∧ ContentEvents c pre ∧
        ResponseContentPrefix cfg method input kind c ∧ evs = pre ++ [.unsafeTrailers] ∧
        rep.stop = some .close ∧ ClientOk cfg method requestFields input conn .discard) ∨
      -- RFC 9112 9.5: the client gives up on a body it will not hold (RFC 9110 5.4:
      -- a trailer section larger than it wishes to process); close
      (∃ c, ContentEvents c evs ∧ ResponseContentPrefix cfg method input kind c ∧
        rep.stop = some .close ∧ ClientOk cfg method requestFields input conn .abort ∧
        toClose kind = false))
  | .rejectedResponse framing :: evs =>
    evs = [] ∧ rep.stop = some .close ∧
    (ClientOk cfg method requestFields input conn .discard ∨
      -- RFC 9112 9.5: the client gives up on a head it will not hold (RFC 9110 5.4)
      (framing = none ∧ ClientOk cfg method requestFields input conn .abort)) ∧
    ∀ x, framing = some x → ∃ sl fs ah, respHeadDecodes cfg.choices input sl fs ah ∧
      Framing cfg.choices ⟨false, method, sl.code, fs⟩ (.error x)
  | _ :: _ => False

/-- An encoder, as the obligations see it, over its own state `σ`. Each call
gives the octets to write, or refuses (`none`) and writes nothing. After a head,
`none` as the next state means the message is complete. Rust: the `Put*`
emitters, driven by a writer that tracks the body. -/
structure Encoder (σ : Type) where
  request : ClientSendCtx → Request → BodyKind → Option (Bytes × Option σ)
  /-- The `Bool` says the server closes the connection after this response. -/
  response : ServerSendCtx → Response → BodyKind → Bool → Option (Bytes × Option σ)
  content : σ → Bytes → Option (Bytes × σ)
  finish : σ → List Field → Option Bytes

/-- The octets of these content pieces and the state after them, when every
call succeeds. -/
def Encoder.contents {σ : Type} (enc : Encoder σ) : σ → List Bytes → Option (Bytes × σ)
  | st, [] => some ([], st)
  | st, p :: ps =>
    match enc.content st p with
    | some (out, st') => (enc.contents st' ps).map (fun r => (out ++ r.1, r.2))
    | none => none

/-- The octets of a whole message of this kind from its head's encoding, when
every call succeeds. A complete head takes no content and no trailers. A body
that runs to the close has no end of its own: closing the connection ends it
(RFC 9112 6.3 item 8), so it takes no trailers and no `finish`. -/
def Encoder.message {σ : Type} (enc : Encoder σ) (kind : BodyKind) :
    Option (Bytes × Option σ) → List Bytes → List Field → Option Bytes
  | some (h, none), [], [] => some h
  | some (h, some st), pieces, trailers =>
    match enc.contents st pieces with
    | some (out, st') =>
      if toClose kind = true then
        match trailers with
        | [] => some (h ++ out)
        | _ :: _ => none
      else (enc.finish st' trailers).map (fun e => h ++ out ++ e)
    | none => none
  | _, _, _ => none

/-- The obligations of a codec implementation for one connection: its decoder
`dec` with configuration `cfg`, and its encoder `enc`. `server` says which side
the connection is: a server reads requests, a client reads responses. The
encoder fields hold for every sender context; the engine fixes the context from
its state and configuration (the engine's `Interface.RequestCtxOk` and
`Interface.ResponseCtxOk`). -/
structure CodecObligations (dec : Decoder) (cfg : DecoderConfig) (server : Bool)
    {σ : Type} (enc : Encoder σ) : Prop where
  /-- RFC 9112 6.1: a server decodes chunked. -/
  understandsChunked : server = true →
    ∀ tc, isChunked tc = true → tc.params = [] → cfg.understood tc = true
  /-- RFC 9112 2.2: a server ignores at least one empty line before the
  request-line. -/
  ignoresEmptyLine : server = true → cfg.choices.emptyLinesBeforeRequest ≥ 1
  /-- RFC 9112 3: a server supports request-lines of at least 8000 octets. -/
  requestLines : server = true → ∀ rl : RequestLine, rl.Valid → rl.render.length ≤ 8000 →
    rl.target.render.length ≤ cfg.limits.maxTarget ∧ rl.method.length ≤ cfg.limits.maxMethod
  /-- RFC 9112 5.2: a user agent replaces each obs-fold with SP
  (`ClientAllowedUnder`). -/
  clientObsFold : server = false → cfg.choices.obsFold = .replaceWithSP
  /-- A client reads no request-line, so it ignores no empty lines before one
  (`ClientAllowedUnder`); before a status-line it uses
  `emptyLinesBeforeResponse` (RFC 9112 9.2). -/
  clientNoRequestLines : server = false → cfg.choices.emptyLinesBeforeRequest = 0
  /-- Reading more octets, or the end of the stream, only adds to an unfinished
  message's report: no event is retracted or changed, up to where content is cut
  (`EventsGrow`; RFC 9112 2.2, 6.3, 7.1). The earlier form asked for an exact
  prefix of the event list. `dec.read` is a function of all the octets so far, so
  only a reader that never re-cuts content met it; one that reports the content
  received so far as one event did not (`Http1ContentCuts.exact_prefix_rejects_recut`). -/
  streams : ∀ side input more conn, (dec.read cfg side input .open).stop = none →
    EventsGrow (dec.read cfg side input .open).events
      (dec.read cfg side (input ++ more) conn).events
  /-- Every report on a request, judged on the octets the decoder read (`ReadTo`). -/
  request : server = true →
    ∀ input conn, ∃ seen conn', ReadTo input conn (dec.read cfg .request input conn) seen conn' ∧
      RequestReportOk cfg seen conn' (dec.read cfg .request input conn)
  /-- Every report on a response, judged on the octets the decoder read (`ReadTo`). -/
  response : server = false → ∀ method requestFields input conn, ∃ seen conn',
    ReadTo input conn (dec.read cfg (.response method requestFields) input conn) seen conn' ∧
      ResponseReportOk cfg method requestFields seen conn'
        (dec.read cfg (.response method requestFields) input conn)
  /-- RFC 9112 6.3: a request head is complete exactly when its kind frames no
  octets after it. -/
  requestHeadOnly : ∀ ctx r kind h st, enc.request ctx r kind = some (h, st) →
    (st = none ↔ headOnly kind = true)
  responseHeadOnly : ∀ ctx r kind closes h st, enc.response ctx r kind closes = some (h, st) →
    (st = none ↔ headOnly kind = true)
  /-- Every request written is one a user agent may send, with the SHOULD-level
  rules (`RequestSendRecommended`). -/
  requestSound : ∀ ctx r kind pieces trailers bytes, r.content = [] → r.trailers = [] →
    (∀ p ∈ pieces, p ≠ []) →
    enc.message kind (enc.request ctx r kind) pieces trailers = some bytes →
    RequestSendRecommended ctx { r with content := concat pieces, trailers } bytes
  /-- Every response written is one an origin server may send, with the
  SHOULD-level rules (`ResponseSendRecommended`). -/
  responseSound : ∀ ctx r kind closes pieces trailers bytes, r.content = [] → r.trailers = [] →
    (∀ p ∈ pieces, p ≠ []) →
    enc.message kind (enc.response ctx r kind closes) pieces trailers = some bytes →
    ResponseSendRecommended ctx { r with content := concat pieces, trailers } bytes closes
  /-- A request a user agent may send, framed as its kind says, is not
  refused. -/
  requestComplete : ∀ ctx r kind pieces trailers bytes, r.content = [] → r.trailers = [] →
    (∀ p ∈ pieces, p ≠ []) → (headOnly kind = true → pieces = [] ∧ trailers = []) →
    Framing strictChoices ⟨true, [], 0, r.headers⟩ (.ok kind) →
    RequestSendRecommended ctx { r with content := concat pieces, trailers } bytes →
    enc.message kind (enc.request ctx r kind) pieces trailers ≠ none
  /-- A response an origin server may send, framed as its kind says, is not
  refused. -/
  responseComplete : ∀ ctx r kind closes pieces trailers bytes, r.content = [] →
    r.trailers = [] → (∀ p ∈ pieces, p ≠ []) →
    (headOnly kind = true → pieces = [] ∧ trailers = []) →
    Framing strictChoices ⟨false, ctx.method, r.status, r.headers⟩ (.ok kind) →
    ResponseSendRecommended ctx { r with content := concat pieces, trailers } bytes closes →
    enc.message kind (enc.response ctx r kind closes) pieces trailers ≠ none

end Interface

end Http1Spec
