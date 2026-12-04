/-!
# HTTP/1.1 messaging: the RFC 9112 rules, in Lean

## MUST and MUST NOT coverage

The table indexes the endpoint messaging scope described below. Each row
paraphrases the mandatory requirement and names its existing definition in
`Http1Spec`. Alternatives permitted by the RFC remain alternatives. Connection
requirements are indexed in `Http1Connection` (rfc/http1/Http1Connection.lean).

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
| 9112 6.1 | Treat HTTP/1.0 Transfer-Encoding as faulty framing and close after processing. | `framingForbidsReuse`, `closeRequired`, `RequestError.oldTransferEncoding` (a server may answer it as faulty framing, or decode it; it closes either way), `RecvResponse` |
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
| 9110 2.2 | Do not generate elements that violate their grammar or syntax reserved for another role. | `RequestSendOk`, `ResponseSendOk`, `KnownFieldsGrammar` |
| 9110 2.3 | Parse and process element lengths at least as long as those generated for the same elements in other messages. | `SectionWithin`, `ChunkedSend`, `ClientSendCtx.ownLimits`, `ServerSendCtx.ownLimits`, `RequestSendOk`, `ResponseSendOk`: a field line, header section or trailer section is generated only within the endpoint's own `Limits`. A server's received-element limits are at least those (`ServerHoldsOwnLengths`, required by `ServerConforms`), and it holds everything within its limits (`RequestErrorAt`). A user agent generates within the limits its recipient holds (`ClientAllowed`'s `lim`); it processes received field lines at least as long as the ones it generates (`ClientHoldsOwnLengths`, required by `ClientConforms`), and does not drop by closing (RFC 9112 9.5) a complete valid response whose header section, field lines and trailer section are within them and whose status-line is within its `maxStatusLine` (a client generates no status-line, and 2.3 lets a recipient expect an element to fit a reasonable buffer) (`ResponseWithin`, the `abort` alternative of `ClientAllowedUnder`). |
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
| 9110 10.1.1 | After 100, ultimately send a final response once content is processed unless the connection closes. | `FinalAfterContinue` (over a connection's run, `Http1Connection`); message prefixes use `Progress`, `ServerAllowed` |
| 9110 10.1.1 | An origin sends an immediate final response or 100; it does not wait for content before 100. | `ServerAllowed`, `Progress`; a pipelined request waits behind earlier responses (RFC 9112 9.3.2, `Progress.behind`) and its immediate answer is due once they are sent (`ServerEvent.continueDue`) |
| 9110 10.1.4, 12.4.2 | No chunked in TE; include its Connection option; generate at most three fractional quality digits. | `RequestSendOk`, `QValue` |
| 9110 15 | Understand status classes and treat an unknown valid status as its class's x00. | `StatusTreatment`, `statusTreatedAs` |
| 9110 15.5, 15.6, 15.6.6 | (SHOULD) Except to HEAD, an error response carries a representation explaining the error and whether it is temporary or permanent; a 505 says why and what is supported. | `ServerSendCtx.explainsError`, `ResponseSendRecommended` |
| 9110 15.5.14 | (SHOULD) A 413 for a temporary condition carries Retry-After. | `ServerSendCtx.conditionTemporary`, `ResponseSendRecommended` |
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
* Expect: 100-continue on the server (RFC 9110 10.1.1): the interim 100
  (Continue) response (`ServerOutcome.continue100`), a final response sent
  before the content (`ServerOutcome.respondEarly`), the rule that an origin
  server does not wait for the content before answering an HTTP/1.1 request
  that expects 100-continue, and that an HTTP/1.0 request's expectation is
  ignored. Which of these the server has already done for the current request
  is `Progress`.
* The connection rules (`ClientTraceOk`, `ServerTraceOk`, `Http1Connection`): association of
  responses to requests, persistence, "close", pipelining order, parallel
  processing of pipelined requests only for safe methods, the switch
  to another protocol after 101 and to a tunnel after a 2xx to CONNECT,
  interim responses only before the final one, and 100 (Continue) before 101
  when Expect: 100-continue came with Upgrade.
* Target URI reconstruction, including configured schemes and default
  authorities (`ReconstructedTarget`, RFC 9112 3.3).
* Transport closure (RFC 9112 9.5), without losing the mandatory response,
  discard or incomplete-recording action once the corresponding received
  condition is known, and without a client dropping a complete response within
  the lengths it generates (RFC 9110 2.3). HTTP over TLS actions are stated in `TlsTraceOk`.

Requirement levels. `ServerAllowed`/`ClientAllowed` and the `...SendOk`
predicates hold the MUST-level rules plus the RFC's explicit choices.
Where the RFC names an error status only with SHOULD (400 for a malformed
request, 501 for an unknown transfer coding, 501 for a too-long method, 400
for an invalid request-line, an error for userinfo in an http(s) target, close after a
request that does not match the grammar), `ServerRecommended` adds it on top.

Scope: an HTTP/1.1 user agent (client) and origin server, as a stock client
or server uses them.

Left out, with reasons:

* Rules addressed only to intermediaries (proxies, gateways, tunnels,
  caches): forwarding, Via, rewriting Host and request-targets, 502
  responses, removing hop-by-hop fields, absolute-form to asterisk-form
  rewriting (RFC 9112 3.2.2, 3.2.4, 5.1 last sentence, 5.2 proxy paragraph,
  6.3 item 3 last sentence, 9.3.2 last paragraph; RFC 9110 7.6). Reason:
  this spec states a user agent and an origin server, not an intermediary.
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

/- RFC 5234 §B.1, verbatim:

         ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/

/-- ALPHA = %x41-5A / %x61-7A -/
def isAlpha (x : Byte) : Bool := (0x41 ≤ x && x ≤ 0x5A) || (0x61 ≤ x && x ≤ 0x7A)
/- RFC 5234 §3.4, verbatim:

         DIGIT       =  %x30-39

         DIGIT       =  "0" / "1" / "2" / "3" / "4" / "5" / "6" /
-/

/-- DIGIT = %x30-39 -/
def isDigit (x : Byte) : Bool := 0x30 ≤ x && x ≤ 0x39
/- RFC 5234 §2.3, verbatim:

   Rules resolve into a string of terminal values, sometimes called
   characters.  In ABNF, a character is merely a non-negative integer.
   In certain contexts, a specific mapping (encoding) of values into a
   character set (such as ASCII) will be specified.

   Terminals are specified by one or more numeric characters, with the
   base interpretation of those characters indicated explicitly.  The
   following bases are currently defined:

         b           =  binary

         d           =  decimal

         x           =  hexadecimal

   Hence:

         CR          =  %d13

         CR          =  %x0D

   respectively specify the decimal and hexadecimal representation of
   [US-ASCII] for carriage return.

   A concatenated string of such values is specified compactly, using a
   period (".") to indicate a separation of characters within that
   value.  Hence:

         CRLF        =  %d13.10

   ABNF permits the specification of literal text strings directly,
   enclosed in quotation marks.  Hence:

         command     =  "command string"

   Literal text strings are interpreted as a concatenated set of
   printable characters.

   NOTE:

      ABNF strings are case insensitive and the character set for these
      strings is US-ASCII.

   Hence:

         rulename = "abc"

   and:

         rulename = "aBc"

   will match "abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC", and
   "ABC".

      To specify a rule that is case sensitive, specify the characters
      individually.

   For example:

         rulename    =  %d97 %d98 %d99

   or

         rulename    =  %d97.98.99

   will match only the string that comprises only the lowercase
   characters, abc.
-/

/- RFC 5234 §B.1, verbatim:

         HEXDIG         =  DIGIT / "A" / "B" / "C" / "D" / "E" / "F"
-/

/-- HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F". ABNF quoted strings are
case-insensitive (RFC 5234 2.3), so a-f are included. -/
def isHexdig (x : Byte) : Bool :=
  isDigit x || (0x41 ≤ x && x ≤ 0x46) || (0x61 ≤ x && x ≤ 0x66)
/- RFC 5234 §B.1, verbatim:

         VCHAR          =  %x21-7E
                                ; visible (printing) characters
-/

/-- VCHAR = %x21-7E -/
def isVchar (x : Byte) : Bool := 0x21 ≤ x && x ≤ 0x7E
/- RFC 9110 §5.5, verbatim:

     field-value    = *field-content
     field-content  = field-vchar
                      [ 1*( SP / HTAB / field-vchar ) field-vchar ]
     field-vchar    = VCHAR / obs-text
     obs-text       = %x80-FF
-/

/-- obs-text = %x80-FF (RFC 9110 5.5). -/
def isObsText (x : Byte) : Bool := 0x80 ≤ x
/- RFC 5234 §B.1, verbatim:

         CTL            =  %x00-1F / %x7F
                                ; controls
-/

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
/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

     Content-Length = 1*DIGIT

   An example is

   Content-Length: 3495

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MAY send a Content-Length header field in a response to a
   HEAD request (Section 9.3.2); a server MUST NOT send Content-Length
   in such a response unless its field value equals the decimal number
   of octets that would have been sent in the content of a response if
   the same request had used the GET method.

   A server MAY send a Content-Length header field in a 304 (Not
   Modified) response to a conditional GET request (Section 15.4.5); a
   server MUST NOT send Content-Length in such a response unless its
   field value equals the decimal number of octets that would have been
   sent in the content of a 200 (OK) response to the same request.

   A server MUST NOT send a Content-Length header field in any response
   with a status code of 1xx (Informational) or 204 (No Content).  A
   server MUST NOT send a Content-Length header field in any 2xx
   (Successful) response to a CONNECT request (Section 9.3.6).

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Any Content-Length field value greater than or equal to zero is
   valid.  Since there is no predefined limit to the length of content,
   a recipient MUST anticipate potentially large decimal numerals and
   prevent parsing errors due to integer conversion overflows or
   precision loss due to integer conversion (Section 17.5).

   Because Content-Length is used for message delimitation in HTTP/1.1,
   its field value can impact how the message is parsed by downstream
   recipients even when the immediate connection is not using HTTP/1.1.
   If the message is forwarded by a downstream intermediary, a Content-
   Length field value that is inconsistent with the received message
   framing might cause a security failure due to request smuggling or
   response splitting.

   As a result, a sender MUST NOT forward a message with a Content-
   Length header field value that is known to be incorrect.

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/-- Value of a decimal numeral, unbounded (RFC 9110 8.6: no overflow allowed). -/
def decValue (s : Bytes) : Nat := s.foldl (fun acc x => acc * 10 + digitVal x) 0
/- RFC 9112 §7.1, verbatim:

   The chunked transfer coding wraps content in order to transfer it as
   a series of chunks, each with its own size indicator, followed by an
   OPTIONAL trailer section containing trailer fields.  Chunked enables
   content streams of unknown size to be transferred as a sequence of
   length-delimited buffers, which enables the sender to retain
   connection persistence and the recipient to know when it has received
   the entire message.

     chunked-body   = *chunk
                      last-chunk
                      trailer-section
                      CRLF

     chunk          = chunk-size [ chunk-ext ] CRLF
                      chunk-data CRLF
     chunk-size     = 1*HEXDIG
     last-chunk     = 1*("0") [ chunk-ext ] CRLF

     chunk-data     = 1*OCTET ; a sequence of chunk-size octets

   The chunk-size field is a string of hex digits indicating the size of
   the chunk-data in octets.  The chunked transfer coding is complete
   when a chunk with a chunk-size of zero is received, possibly followed
   by a trailer section, and finally terminated by an empty line.

   A recipient MUST be able to parse and decode the chunked transfer
   coding.

   HTTP/1.1 does not define any means to limit the size of a chunked
   response such that an intermediary can be assured of buffering the
   entire response.  Additionally, very large chunk sizes may cause
   overflows or loss of precision if their values are not represented
   accurately in a receiving implementation.  Therefore, recipients MUST
   anticipate potentially large hexadecimal numerals and prevent parsing
   errors due to integer conversion overflows or precision loss due to
   integer representation.

   The chunked coding does not define any parameters.  Their presence
   SHOULD be treated as an error.
-/

/-- Value of a hex numeral, unbounded (RFC 9112 7.1: no overflow allowed). -/
def hexValue (s : Bytes) : Nat := s.foldl (fun acc x => acc * 16 + hexDigitVal x) 0

/-! ## ABNF operators (RFC 5234 Section 3) over byte strings -/

/-- A grammar rule: the set of byte strings it matches. -/
abbrev Lang := Bytes → Prop

/-- One byte from a class. -/
def oneOf (p : Byte → Bool) : Lang := fun s => ∃ x, s = [x] ∧ p x = true
/-- Case-sensitive literal (`%s"..."` or `%x..`). -/
def lit (t : Bytes) : Lang := fun s => s = t
/- RFC 5234 §2.3, verbatim:

   Rules resolve into a string of terminal values, sometimes called
   characters.  In ABNF, a character is merely a non-negative integer.
   In certain contexts, a specific mapping (encoding) of values into a
   character set (such as ASCII) will be specified.

   Terminals are specified by one or more numeric characters, with the
   base interpretation of those characters indicated explicitly.  The
   following bases are currently defined:

         b           =  binary

         d           =  decimal

         x           =  hexadecimal

   Hence:

         CR          =  %d13

         CR          =  %x0D

   respectively specify the decimal and hexadecimal representation of
   [US-ASCII] for carriage return.

   A concatenated string of such values is specified compactly, using a
   period (".") to indicate a separation of characters within that
   value.  Hence:

         CRLF        =  %d13.10

   ABNF permits the specification of literal text strings directly,
   enclosed in quotation marks.  Hence:

         command     =  "command string"

   Literal text strings are interpreted as a concatenated set of
   printable characters.

   NOTE:

      ABNF strings are case insensitive and the character set for these
      strings is US-ASCII.

   Hence:

         rulename = "abc"

   and:

         rulename = "aBc"

   will match "abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC", and
   "ABC".

      To specify a rule that is case sensitive, specify the characters
      individually.

   For example:

         rulename    =  %d97 %d98 %d99

   or

         rulename    =  %d97.98.99

   will match only the string that comprises only the lowercase
   characters, abc.
-/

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

/- RFC 5234 §3.4, verbatim:

         DIGIT       =  %x30-39

         DIGIT       =  "0" / "1" / "2" / "3" / "4" / "5" / "6" /
-/

def DIGIT : Lang := oneOf isDigit
/- RFC 5234 §B.1, verbatim:

         HEXDIG         =  DIGIT / "A" / "B" / "C" / "D" / "E" / "F"
-/

def HEXDIG : Lang := oneOf isHexdig
/- RFC 5234 §B.1, verbatim:

         ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/

def ALPHA : Lang := oneOf isAlpha

/-! ## RFC 9110 Section 5.6: common rules -/

/- RFC 9110 §5.6.2, verbatim:

     tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                    / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
                    / DIGIT / ALPHA
                    ; any VCHAR, except delimiters
-/

/-- tchar = "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." / "^" /
"_" / "`" / "|" / "~" / DIGIT / ALPHA (RFC 9110 5.6.2). -/
def isTchar (x : Byte) : Bool := isDigit x || isAlpha x || (str "!#$%&'*+-.^_`|~").contains x
/- RFC 9110 §5.6.2, verbatim:

     token          = 1*tchar
-/

/-- token = 1*tchar (RFC 9110 5.6.2). -/
def token : Lang := repMin 1 (oneOf isTchar)

/- RFC 9110 §5.6.3, verbatim:

     OWS            = *( SP / HTAB )
                    ; optional whitespace
     RWS            = 1*( SP / HTAB )
                    ; required whitespace
     BWS            = OWS
                    ; "bad" whitespace
-/

/-- OWS = *( SP / HTAB ) (RFC 9110 5.6.3). -/
def OWS : Lang := star (oneOf isWsp)
/- RFC 9110 §5.6.3, verbatim:

     OWS            = *( SP / HTAB )
                    ; optional whitespace
     RWS            = 1*( SP / HTAB )
                    ; required whitespace
     BWS            = OWS
                    ; "bad" whitespace
-/

/-- RWS = 1*( SP / HTAB ) (RFC 9110 5.6.3). -/
def RWS : Lang := repMin 1 (oneOf isWsp)
/- RFC 9110 §5.6.3, verbatim:

     OWS            = *( SP / HTAB )
                    ; optional whitespace
     RWS            = 1*( SP / HTAB )
                    ; required whitespace
     BWS            = OWS
                    ; "bad" whitespace
-/

/-- BWS = OWS (RFC 9110 5.6.3). A sender MUST NOT generate BWS; a recipient MUST
parse it and remove it. Sender rules use `lit []` where the grammar has BWS. -/
def BWS : Lang := OWS

/- RFC 9110 §5.6.4, verbatim:

     quoted-string  = DQUOTE *( qdtext / quoted-pair ) DQUOTE
     qdtext         = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text
-/

/-- qdtext = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text (RFC 9110 5.6.4). -/
def isQdtext (x : Byte) : Bool :=
  x == bHTAB || x == bSP || x == 0x21 || (0x23 ≤ x && x ≤ 0x5B) || (0x5D ≤ x && x ≤ 0x7E) ||
    isObsText x
/- RFC 9110 §5.6.4, verbatim:

     quoted-string  = DQUOTE *( qdtext / quoted-pair ) DQUOTE
     qdtext         = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text

   The backslash octet ("\") can be used as a single-octet quoting
   mechanism within quoted-string and comment constructs.  Recipients
   that process the value of a quoted-string MUST handle a quoted-pair
   as if it were replaced by the octet following the backslash.

     quoted-pair    = "\" ( HTAB / SP / VCHAR / obs-text )
-/

/-- The octet after "\" in quoted-pair: HTAB / SP / VCHAR / obs-text (RFC 9110 5.6.4). -/
def isQuotedPairChar (x : Byte) : Bool := x == bHTAB || x == bSP || isVchar x || isObsText x

/- RFC 9110 §5.6.4, verbatim:

   The backslash octet ("\") can be used as a single-octet quoting
   mechanism within quoted-string and comment constructs.  Recipients
   that process the value of a quoted-string MUST handle a quoted-pair
   as if it were replaced by the octet following the backslash.
-/

/-- The inside of a quoted-string, `*( qdtext / quoted-pair )`, and its value:
a recipient MUST handle a quoted-pair as if it were replaced by the octet
following the backslash (RFC 9110 5.6.4). -/
inductive QuotedBody : Bytes → Bytes → Prop
  | nil : QuotedBody [] []
  | qdtext {x : Byte} {r v : Bytes} : isQdtext x = true → QuotedBody r v → QuotedBody (x :: r) (x :: v)
  | pair {x : Byte} {r v : Bytes} :
      isQuotedPairChar x = true → QuotedBody r v → QuotedBody (bBackslash :: x :: r) (x :: v)

/- RFC 9110 §5.6.4, verbatim:

     quoted-string  = DQUOTE *( qdtext / quoted-pair ) DQUOTE
     qdtext         = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text
-/

/-- quoted-string = DQUOTE *( qdtext / quoted-pair ) DQUOTE, with its value
(RFC 9110 5.6.4). -/
def QuotedString (raw value : Bytes) : Prop :=
  ∃ body, raw = [bDQUOTE] ++ body ++ [bDQUOTE] ∧ QuotedBody body value

/- RFC 9112 §1.2, verbatim:

     BWS           = <BWS, see [HTTP], Section 5.6.3>
     OWS           = <OWS, see [HTTP], Section 5.6.3>
     RWS           = <RWS, see [HTTP], Section 5.6.3>
     absolute-path = <absolute-path, see [HTTP], Section 4.1>
     field-name    = <field-name, see [HTTP], Section 5.1>
     field-value   = <field-value, see [HTTP], Section 5.5>
     obs-text      = <obs-text, see [HTTP], Section 5.6.4>
     quoted-string = <quoted-string, see [HTTP], Section 5.6.4>
     token         = <token, see [HTTP], Section 5.6.2>
     transfer-coding =
                     <transfer-coding, see [HTTP], Section 10.1.4>
-/

def quotedString : Lang := fun s => ∃ v, QuotedString s v

/- RFC 9110 §5.6.1, verbatim:

   A #rule extension to the ABNF rules of [RFC5234] is used to improve
   readability in the definitions of some list-based field values.

   A construct "#" is defined, similar to "*", for defining comma-
   delimited lists of elements.  The full form is "<n>#<m>element"
   indicating at least <n> and at most <m> elements, each separated by a
   single comma (",") and optional whitespace (OWS, defined in
   Section 5.6.3).
-/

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

/- RFC 9110 §5.6.1.2, verbatim:

   Empty elements do not contribute to the count of elements present.  A
   recipient MUST parse and ignore a reasonable number of empty list
   elements: enough to handle common mistakes by senders that merge
   values, but not so much that they could be used as a denial-of-
   service mechanism.  In other words, a recipient MUST accept lists
   that satisfy the following syntax:

   Note that because of the potential presence of empty list elements,
   the RFC 5234 ABNF cannot enforce the cardinality of list elements,
   and consequently all cases are mapped as if there was no cardinality
   specified.

   In contrast, the following values would be invalid, since at least
   one non-empty element is required by the example-list production:
-/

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

/- RFC 9110 §5.6.1.1, verbatim:

   In any production that uses the list construct, a sender MUST NOT
   generate empty list elements.  In other words, a sender has to
   generate lists that satisfy the following syntax:
-/

/-- What a sender may generate for `1#element`: `element *( OWS "," OWS element )`
(RFC 9110 5.6.1.1: no empty elements). -/
def SenderList1 (p : Lang) (s : Bytes) (es : List Bytes) : Prop :=
  ∃ x rest es', s = x ++ rest ∧ p x ∧ SenderListTail p rest es' ∧ es = x :: es'

/- RFC 9110 §5.5, verbatim:

   HTTP field values consist of a sequence of characters in a format
   defined by the field's grammar.  Each field's grammar is usually
   defined using ABNF ([RFC5234]).

     field-value    = *field-content
     field-content  = field-vchar
                      [ 1*( SP / HTAB / field-vchar ) field-vchar ]
     field-vchar    = VCHAR / obs-text
     obs-text       = %x80-FF

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.

   Field values are usually constrained to the range of US-ASCII
   characters [USASCII].  Fields needing a greater range of characters
   can use an encoding, such as the one defined in [RFC8187].
   Historically, HTTP allowed field content with text in the ISO-8859-1
   charset [ISO-8859-1], supporting other charsets only through use of
   [RFC2047] encoding.  Specifications for newly defined fields SHOULD
   limit their values to visible US-ASCII octets (VCHAR), SP, and HTAB.
   A recipient SHOULD treat other allowed octets in field content (i.e.,
   obs-text) as opaque data.

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).

   Fields that only anticipate a single member as the field value are
   referred to as "singleton fields".

   Fields that allow multiple members as the field value are referred to
   as "list-based fields".  The list operator extension of Section 5.6.1
   is used as a common notation for defining field values that can
   contain multiple members.

   Because commas (",") are used as the delimiter between members, they
   need to be treated with care if they are allowed as data within a
   member.  This is true for both list-based and singleton fields, since
   a singleton field might be erroneously sent with multiple members and
   detecting such errors improves interoperability.  Fields that expect
   to contain a comma within a member, such as within an HTTP-date or
   URI-reference element, ought to be defined with delimiters around
   that element to distinguish any comma within that data from potential
   list separators.

   For example, a textual date and a URI (either of which might contain
   a comma) could be safely carried in list-based field values like
   these:

   Example-URIs: "http://example.com/a.html,foo",
                 "http://without-a-comma.example.com/"
   Example-Dates: "Sat, 04 May 1996", "Wed, 14 Sep 2005"

   Note that double-quote delimiters are almost always used with the
   quoted-string production (Section 5.6.4); using a different syntax
   inside double-quotes will likely cause unnecessary confusion.

   Many fields (such as Content-Type, defined in Section 8.3) use a
   common syntax for parameters that allows both unquoted (token) and
   quoted (quoted-string) syntax for a parameter value (Section 5.6.6).
   Use of common syntax allows recipients to reuse existing parser
   components.  When allowing both forms, the meaning of a parameter
   value ought to be the same whether it was received as a token or a
   quoted string.

      |  *Note:* For defining field value syntax, this specification
      |  uses an ABNF rule named after the field name to define the
      |  allowed grammar for that field's value (after said value has
      |  been extracted from the underlying messaging syntax and
      |  multiple instances combined into a list).
-/

/- RFC 9110 §5.6.1.1, verbatim:

   In any production that uses the list construct, a sender MUST NOT
   generate empty list elements.  In other words, a sender has to
   generate lists that satisfy the following syntax:

     1#element => element *( OWS "," OWS element )

   and:

     #element => [ 1#element ]

   and for n >= 1 and m > 1:

     <n>#<m>element => element <n-1>*<m-1>( OWS "," OWS element )

   Appendix A shows the collected ABNF for senders after the list
   constructs have been expanded.
-/

/-- What a sender may generate for `#element`: `[ 1#element ]` (RFC 9110 5.6.1.1). -/
def SenderList (p : Lang) (s : Bytes) (es : List Bytes) : Prop :=
  (s = [] ∧ es = []) ∨ SenderList1 p s es

/-! ### RFC 9110 5.5: field values -/

/- RFC 9110 §5.5, verbatim:

     field-value    = *field-content
     field-content  = field-vchar
                      [ 1*( SP / HTAB / field-vchar ) field-vchar ]
     field-vchar    = VCHAR / obs-text
     obs-text       = %x80-FF
-/

/-- field-vchar = VCHAR / obs-text -/
def isFieldVchar (x : Byte) : Bool := isVchar x || isObsText x
/- RFC 9110 §5.5, verbatim:

     field-value    = *field-content
     field-content  = field-vchar
                      [ 1*( SP / HTAB / field-vchar ) field-vchar ]
     field-vchar    = VCHAR / obs-text
     obs-text       = %x80-FF
-/

/-- field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ] -/
def fieldContent : Lang :=
  cat (oneOf isFieldVchar)
    (opt (cat (repMin 1 (oneOf (fun x => isWsp x || isFieldVchar x))) (oneOf isFieldVchar)))
/- RFC 9110 §5.5, verbatim:

     field-value    = *field-content
     field-content  = field-vchar
                      [ 1*( SP / HTAB / field-vchar ) field-vchar ]
     field-vchar    = VCHAR / obs-text
     obs-text       = %x80-FF
-/

/-- field-value = *field-content (RFC 9110 5.5). -/
def fieldValue : Lang := star fieldContent

/- RFC 9110 §5.1, verbatim:

     field-name     = token
-/

/-- field-name = token (RFC 9110 5.1); names are case-insensitive. -/
def fieldName : Lang := token

/- RFC 9112 §5, verbatim:

     field-line   = field-name ":" OWS field-value OWS
-/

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

/- RFC 9110 §5.2, verbatim:

   When a field name is only present once in a section, the combined
   "field value" for that field consists of the corresponding field line
   value.  When a field name is repeated within a section, its combined
   field value consists of the list of corresponding field line values
   within that section, concatenated in order, with each field line
   value separated by a comma.
-/

/-- The combined field value of a repeated field: the line values in order,
separated by a comma (RFC 9110 5.2). `none` when the field is absent. -/
def combinedValue (fs : List Field) (n : Bytes) : Option Bytes :=
  match valuesOf fs n with
  | [] => none
  | v :: vs => some (vs.foldl (fun acc w => acc ++ [bComma] ++ w) v)

/- RFC 9110 §5.3, verbatim:

   A recipient MAY combine multiple field lines within a field section
   that have the same field name into one field line, without changing
   the semantics of the message, by appending each subsequent field line
   value to the initial field line value in order, separated by a comma
   (",") and optional whitespace (OWS, defined in Section 5.6.3).  For
   consistency, use comma SP.
-/

/-- RFC 9110 5.3: a recipient MAY combine lines of the same name by appending each
later value to the first, separated by a comma and OWS. `JoinRel vs c`: `c` is
one such combination of `vs`. -/
inductive JoinRel : List Bytes → Bytes → Prop
  | one (v : Bytes) : JoinRel [v] v
  | more {v w c : Bytes} {rest : List Bytes} :
      OWS w → JoinRel rest c → JoinRel (v :: rest) (v ++ [bComma] ++ w ++ c)

/- RFC 9110 §5.3, verbatim:

   This means that, aside from the well-known exception noted below, a
   sender MUST NOT generate multiple field lines with the same name in a
   message (whether in the headers or trailers) or append a field line
   when a field line of the same name already exists in the message,
   unless that field's definition allows multiple field line values to
   be recombined as a comma-separated list (i.e., at least one
   alternative of the field's definition allows a comma-separated list,
   such as an ABNF rule of #(values) defined in Section 5.6.1).

      |  *Note:* In practice, the "Set-Cookie" header field ([COOKIE])
      |  often appears in a response message across multiple field lines
      |  and does not use the list syntax, violating the above
      |  requirements on multiple field lines with the same field name.
      |  Since it cannot be combined into a single field value,
      |  recipients ought to handle "Set-Cookie" as a special case while
      |  processing fields.  (See Appendix A.2.3 of [Kri2001] for
      |  details.)
-/

/- RFC 9110 §6.6.1, verbatim:

     Date = HTTP-date
-/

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

/- RFC 9112 §6.1, verbatim:

   The Transfer-Encoding header field lists the transfer coding names
   corresponding to the sequence of transfer codings that have been (or
   will be) applied to the content in order to form the message body.
   Transfer codings are defined in Section 7.

   Transfer-Encoding is analogous to the Content-Transfer-Encoding field
   of MIME, which was designed to enable safe transport of binary data
   over a 7-bit transport service ([RFC2045], Section 6).  However, safe
   transport has a different focus for an 8bit-clean transfer protocol.
   In HTTP's case, Transfer-Encoding is primarily intended to accurately
   delimit dynamically generated content.  It also serves to distinguish
   encodings that are only applied in transit from the encodings that
   are a characteristic of the selected representation.

   Unlike Content-Encoding (Section 8.4.1 of [HTTP]), Transfer-Encoding
   is a property of the message, not of the representation.  Any
   recipient along the request/response chain MAY decode the received
   transfer coding(s) or apply additional transfer coding(s) to the
   message body, assuming that corresponding changes are made to the
   Transfer-Encoding field value.  Additional information about the
   encoding parameters can be provided by other header fields not
   defined by this specification.

   Transfer-Encoding MAY be sent in a response to a HEAD request or in a
   304 (Not Modified) response (Section 15.4.5 of [HTTP]) to a GET
   request, neither of which includes a message body, to indicate that
   the origin server would have applied a transfer coding to the message
   body if the request had been an unconditional GET.  This indication
   is not required, however, because any recipient on the response chain
   (including the origin server) can remove transfer codings when they
   are not needed.

   Transfer-Encoding was added in HTTP/1.1.  It is generally assumed
   that implementations advertising only HTTP/1.0 support will not
   understand how to process transfer-encoded content, and that an
   HTTP/1.0 message received with a Transfer-Encoding is likely to have
   been forwarded without proper handling of the chunked transfer coding
   in transit.
-/

/- RFC 9110 §5.1, verbatim:

   Field names are case-insensitive and ought to be registered within
   the "Hypertext Transfer Protocol (HTTP) Field Name Registry"; see
   Section 16.3.1.

   New fields can be introduced without changing the protocol version if
   their defined semantics allow them to be safely ignored by recipients
   that do not recognize them; see Section 16.3.
-/

/- RFC 9110 §5.3, verbatim:

   A recipient MAY combine multiple field lines within a field section
   that have the same field name into one field line, without changing
   the semantics of the message, by appending each subsequent field line
   value to the initial field line value in order, separated by a comma
   (",") and optional whitespace (OWS, defined in Section 5.6.3).  For
   consistency, use comma SP.
-/

/- RFC 9110 §10.1.4, verbatim:

   The "TE" header field describes capabilities of the client with
   regard to transfer codings and trailer sections.

   TE is also used within HTTP/1.1 to advise servers about which
   transfer codings the client is able to accept in a response.  As of
   publication, only HTTP/1.1 uses transfer codings (see Section 7 of
   [HTTP/1.1]).
-/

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

/- RFC 9112 §1.2, verbatim:

     BWS           = <BWS, see [HTTP], Section 5.6.3>
     OWS           = <OWS, see [HTTP], Section 5.6.3>
     RWS           = <RWS, see [HTTP], Section 5.6.3>
     absolute-path = <absolute-path, see [HTTP], Section 4.1>
     field-name    = <field-name, see [HTTP], Section 5.1>
     field-value   = <field-value, see [HTTP], Section 5.5>
     obs-text      = <obs-text, see [HTTP], Section 5.6.4>
     quoted-string = <quoted-string, see [HTTP], Section 5.6.4>
     token         = <token, see [HTTP], Section 5.6.2>
     transfer-coding =
                     <transfer-coding, see [HTTP], Section 10.1.4>
-/

structure TransferCoding where
  name : Bytes
  /-- Parameter names and values (values unquoted). -/
  params : List (Bytes × Bytes)
deriving DecidableEq, Repr

/- RFC 9110 §5.6.3, verbatim:

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.
-/

/- RFC 9110 §10.1.4, verbatim:

     TE                 = #t-codings
     t-codings          = "trailers" / ( transfer-coding [ weight ] )
     transfer-coding    = token *( OWS ";" OWS transfer-parameter )
     transfer-parameter = token BWS "=" BWS ( token / quoted-string )
-/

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

/- RFC 9110 §10.1.4, verbatim:

     TE                 = #t-codings
     t-codings          = "trailers" / ( transfer-coding [ weight ] )
     transfer-coding    = token *( OWS ";" OWS transfer-parameter )
     transfer-parameter = token BWS "=" BWS ( token / quoted-string )
-/

/-- transfer-coding = token *( OWS ";" OWS transfer-parameter ) (RFC 9110 10.1.4). -/
def TransferCodingParseB (bws : Lang) (s : Bytes) (tc : TransferCoding) : Prop :=
  ∃ rest, s = tc.name ++ rest ∧ token tc.name ∧ TransferParams bws rest tc.params

/-- transfer-coding as a recipient parses it. -/
def TransferCodingParse (s : Bytes) (tc : TransferCoding) : Prop := TransferCodingParseB BWS s tc

def transferCoding : Lang := fun s => ∃ tc, TransferCodingParse s tc

/- RFC 9112 §7.1, verbatim:

   The chunked transfer coding wraps content in order to transfer it as
   a series of chunks, each with its own size indicator, followed by an
   OPTIONAL trailer section containing trailer fields.  Chunked enables
   content streams of unknown size to be transferred as a sequence of
   length-delimited buffers, which enables the sender to retain
   connection persistence and the recipient to know when it has received
   the entire message.

     chunked-body   = *chunk
                      last-chunk
                      trailer-section
                      CRLF

     chunk          = chunk-size [ chunk-ext ] CRLF
                      chunk-data CRLF
     chunk-size     = 1*HEXDIG
     last-chunk     = 1*("0") [ chunk-ext ] CRLF

     chunk-data     = 1*OCTET ; a sequence of chunk-size octets

   The chunk-size field is a string of hex digits indicating the size of
   the chunk-data in octets.  The chunked transfer coding is complete
   when a chunk with a chunk-size of zero is received, possibly followed
   by a trailer section, and finally terminated by an empty line.

   A recipient MUST be able to parse and decode the chunked transfer
   coding.

   HTTP/1.1 does not define any means to limit the size of a chunked
   response such that an intermediary can be assured of buffering the
   entire response.  Additionally, very large chunk sizes may cause
   overflows or loss of precision if their values are not represented
   accurately in a receiving implementation.  Therefore, recipients MUST
   anticipate potentially large hexadecimal numerals and prevent parsing
   errors due to integer conversion overflows or precision loss due to
   integer representation.

   The chunked coding does not define any parameters.  Their presence
   SHOULD be treated as an error.
-/

def isChunked (tc : TransferCoding) : Bool := ciEq tc.name (str "chunked")

/- RFC 9112 §6.1, verbatim:

     Transfer-Encoding = #transfer-coding
                          ; defined in [HTTP], Section 10.1.4
-/

/-- Transfer-Encoding = #transfer-coding (RFC 9112 6.1), as a recipient parses the
combined field value: the codings in the order applied. -/
def TransferEncodingValue (s : Bytes) (tcs : List TransferCoding) : Prop :=
  ∃ raws, RecipientList transferCoding s raws ∧ Each2 TransferCodingParse raws tcs

/- RFC 9112 §6.3, verbatim:

   4.  If a Transfer-Encoding header field is present and the chunked
       transfer coding (Section 7.1) is the final encoding, the message
       body length is determined by reading and decoding the chunked
       data until the transfer coding indicates the data is complete.

       If a Transfer-Encoding header field is present in a response and
       the chunked transfer coding is not the final encoding, the
       message body length is determined by reading the connection until
       it is closed by the server.

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.
-/

/-- Chunked is the final coding (RFC 9112 6.3 item 4). -/
def chunkedFinal (tcs : List TransferCoding) : Bool :=
  match tcs.getLast? with
  | some tc => isChunked tc
  | none => false

/- RFC 9110 §12.4.2, verbatim:

     weight = OWS ";" OWS "q=" qvalue
     qvalue = ( "0" [ "." 0*3DIGIT ] )
            / ( "1" [ "." 0*3("0") ] )
-/

/-- qvalue = ( "0" [ "." 0*3DIGIT ] ) / ( "1" [ "." 0*3("0") ] ), with its value in
thousandths (RFC 9110 12.4.2). -/
def QValue (s : Bytes) (q : Nat) : Prop :=
  (∃ f, (s = [chr '0'] ∧ f = [] ∨ s = [chr '0', bDot] ++ f) ∧ f.length ≤ 3 ∧
      f.all isDigit = true ∧ q = decValue (f ++ List.replicate (3 - f.length) bZero)) ∨
  (∃ f, (s = [chr '1'] ∧ f = [] ∨ s = [chr '1', bDot] ++ f) ∧ f.length ≤ 3 ∧
      f.all (· == bZero) = true ∧ q = 1000)

/- RFC 9110 §12.4.2, verbatim:

     weight = OWS ";" OWS "q=" qvalue
     qvalue = ( "0" [ "." 0*3DIGIT ] )
            / ( "1" [ "." 0*3("0") ] )
-/

/-- weight = OWS ";" OWS "q=" qvalue (RFC 9110 12.4.2; "q=" is case-insensitive). -/
def Weight (s : Bytes) (q : Nat) : Prop :=
  ∃ w1 w2 qn qs, s = w1 ++ [bSemi] ++ w2 ++ qn ++ qs ∧ OWS w1 ∧ OWS w2 ∧
    litCI (str "q=") qn ∧ QValue qs q

/- RFC 9110 §10.1.4, verbatim:

     TE                 = #t-codings
     t-codings          = "trailers" / ( transfer-coding [ weight ] )
     transfer-coding    = token *( OWS ";" OWS transfer-parameter )
     transfer-parameter = token BWS "=" BWS ( token / quoted-string )
-/

inductive TEMember where
  | trailers
  | coding (tc : TransferCoding) (weight : Option Nat)
deriving DecidableEq, Repr

/- RFC 9112 §7.3, verbatim:

   The "HTTP Transfer Coding Registry" defines the namespace for
   transfer coding names.  It is maintained at
   <https://www.iana.org/assignments/http-parameters>.

   Registrations MUST include the following fields:

   *  Name

   *  Description

   *  Pointer to specification text

   Names of transfer codings MUST NOT overlap with names of content
   codings (Section 8.4.1 of [HTTP]) unless the encoding transformation
   is identical, as is the case for the compression codings defined in
   Section 7.2.

   The TE header field (Section 10.1.4 of [HTTP]) uses a pseudo-
   parameter named "q" as the rank value when multiple transfer codings
   are acceptable.  Future registrations of transfer codings SHOULD NOT
   define parameters called "q" (case-insensitively) in order to avoid
   ambiguities.

   Values to be added to this namespace require IETF Review (see
   Section 4.8 of [RFC8126]) and MUST conform to the purpose of transfer
   coding defined in this specification.

   Use of program names for the identification of encoding formats is
   not desirable and is discouraged for future encodings.
-/

/- RFC 9112 §7.4, verbatim:

   The TE field (Section 10.1.4 of [HTTP]) is used in HTTP/1.1 to
   indicate what transfer codings, besides chunked, the client is
   willing to accept in the response and whether the client is willing
   to preserve trailer fields in a chunked transfer coding.

   A client MUST NOT send the chunked transfer coding name in TE;
   chunked is always acceptable for HTTP/1.1 recipients.

   Three examples of TE use are below.

   TE: deflate
   TE:
   TE: trailers, deflate;q=0.5

   When multiple transfer codings are acceptable, the client MAY rank
   the codings by preference using a case-insensitive "q" parameter
   (similar to the qvalues used in content negotiation fields; see
   Section 12.4.2 of [HTTP]).  The rank value is a real number in the
   range 0 through 1, where 0.001 is the least preferred and 1 is the
   most preferred; a value of 0 means "not acceptable".

   If the TE field value is empty or if no TE field is present, the only
   acceptable transfer coding is chunked.  A message with no transfer
   coding is always acceptable.

   The keyword "trailers" indicates that the sender will not discard
   trailer fields, as described in Section 6.5 of [HTTP].

   Since the TE header field only applies to the immediate connection, a
   sender of TE MUST also send a "TE" connection option within the
   Connection header field (Section 7.6.1 of [HTTP]) in order to prevent
   the TE header field from being forwarded by intermediaries that do
   not support its semantics.
-/

/- RFC 9110 §10.1.4, verbatim:

     TE                 = #t-codings
     t-codings          = "trailers" / ( transfer-coding [ weight ] )
     transfer-coding    = token *( OWS ";" OWS transfer-parameter )
     transfer-parameter = token BWS "=" BWS ( token / quoted-string )
-/

/-- t-codings = "trailers" / ( transfer-coding [ weight ] ) (RFC 9110 10.1.4). The
"q" parameter is the rank, not a coding parameter (RFC 9112 7.3, 7.4). -/
def TEMemberParseB (bws : Lang) (s : Bytes) (m : TEMember) : Prop :=
  (litCI (str "trailers") s ∧ m = .trailers) ∨
  (¬ litCI (str "trailers") s ∧
    ∃ c w tc q, s = c ++ w ∧ TransferCodingParseB bws c tc ∧
      (∀ p ∈ tc.params, ciEq p.1 (str "q") = false) ∧
      ((w = [] ∧ q = none) ∨ (∃ qv, Weight w qv ∧ q = some qv)) ∧ m = .coding tc q)

def TEMemberParse (s : Bytes) (m : TEMember) : Prop := TEMemberParseB BWS s m

/- RFC 9110 §10.1.4, verbatim:

     TE                 = #t-codings
     t-codings          = "trailers" / ( transfer-coding [ weight ] )
     transfer-coding    = token *( OWS ";" OWS transfer-parameter )
     transfer-parameter = token BWS "=" BWS ( token / quoted-string )
-/

/-- TE = #t-codings (RFC 9110 10.1.4), as a recipient parses it. -/
def TEValue (s : Bytes) (ms : List TEMember) : Prop :=
  ∃ raws, RecipientList (fun r => ∃ m, TEMemberParse r m) s raws ∧ Each2 TEMemberParse raws ms

/- RFC 9112 §7.4, verbatim:

   The TE field (Section 10.1.4 of [HTTP]) is used in HTTP/1.1 to
   indicate what transfer codings, besides chunked, the client is
   willing to accept in the response and whether the client is willing
   to preserve trailer fields in a chunked transfer coding.

   A client MUST NOT send the chunked transfer coding name in TE;
   chunked is always acceptable for HTTP/1.1 recipients.

   Three examples of TE use are below.

   TE: deflate
   TE:
   TE: trailers, deflate;q=0.5

   When multiple transfer codings are acceptable, the client MAY rank
   the codings by preference using a case-insensitive "q" parameter
   (similar to the qvalues used in content negotiation fields; see
   Section 12.4.2 of [HTTP]).  The rank value is a real number in the
   range 0 through 1, where 0.001 is the least preferred and 1 is the
   most preferred; a value of 0 means "not acceptable".

   If the TE field value is empty or if no TE field is present, the only
   acceptable transfer coding is chunked.  A message with no transfer
   coding is always acceptable.

   The keyword "trailers" indicates that the sender will not discard
   trailer fields, as described in Section 6.5 of [HTTP].

   Since the TE header field only applies to the immediate connection, a
   sender of TE MUST also send a "TE" connection option within the
   Connection header field (Section 7.6.1 of [HTTP]) in order to prevent
   the TE header field from being forwarded by intermediaries that do
   not support its semantics.
-/

/- RFC 9110 §6.5.1, verbatim:

   A trailer section is only possible when supported by the version of
   HTTP in use and enabled by an explicit framing mechanism.  For
   example, the chunked transfer coding in HTTP/1.1 allows a trailer
   section to be sent after the content (Section 7.1.2 of [HTTP/1.1]).

   Many fields cannot be processed outside the header section because
   their evaluation is necessary prior to receiving the content, such as
   those that describe message framing, routing, authentication, request
   modifiers, response controls, or content format.  A sender MUST NOT
   generate a trailer field unless the sender knows the corresponding
   header field name's definition permits the field to be sent in
   trailers.

   Trailer fields can be difficult to process by intermediaries that
   forward messages from one protocol version to another.  If the entire
   message can be buffered in transit, some intermediaries could merge
   trailer fields into the header section (as appropriate) before it is
   forwarded.  However, in most cases, the trailers are simply
   discarded.  A recipient MUST NOT merge a trailer field into a header
   section unless the recipient understands the corresponding header
   field definition and that definition explicitly permits and defines
   how trailer field values can be safely merged.

   The presence of the keyword "trailers" in the TE header field
   (Section 10.1.4) of a request indicates that the client is willing to
   accept trailer fields, on behalf of itself and any downstream
   clients.  For requests from an intermediary, this implies that all
   downstream clients are willing to accept trailer fields in the
   forwarded response.  Note that the presence of "trailers" does not
   mean that the client(s) will process any particular trailer field in
   the response; only that the trailer section(s) will not be dropped by
   any of the clients.

   Because of the potential for trailer fields to be discarded in
   transit, a server SHOULD NOT generate trailer fields that it believes
   are necessary for the user agent to receive.
-/

/-- RFC 9110 6.5.1; RFC 9112 7.4: the request promises to preserve trailers. -/
def hasTeTrailers (fs : List Field) : Prop :=
  ∃ tv ms, combinedValue fs (str "TE") = some tv ∧ TEValue tv ms ∧ TEMember.trailers ∈ ms

/- RFC 9110 §7.6.1, verbatim:

     Connection        = #connection-option
     connection-option = token
-/

/-- Connection = #connection-option; connection-option = token (RFC 9110 7.6.1). -/
def ConnectionValue (s : Bytes) (opts : List Bytes) : Prop := RecipientList token s opts

/- RFC 9110 §7.8, verbatim:

     protocol         = protocol-name ["/" protocol-version]
     protocol-name    = token
     protocol-version = token
-/

/-- protocol = protocol-name ["/" protocol-version] (RFC 9110 7.8). -/
def protocol : Lang := cat token (opt (cat (lit [bSlash]) token))

/- RFC 9110 §7.8, verbatim:

     Upgrade          = #protocol
-/

/-- Upgrade = #protocol (RFC 9110 7.8). -/
def UpgradeValue (s : Bytes) (ps : List Bytes) : Prop := RecipientList protocol s ps

/- RFC 9110 §5.6.6, verbatim:

     parameters      = *( OWS ";" OWS [ parameter ] )
     parameter       = parameter-name "=" parameter-value
     parameter-name  = token
     parameter-value = ( token / quoted-string )
-/

/-- parameter = parameter-name "=" parameter-value; parameter-name = token;
parameter-value = ( token / quoted-string ) (RFC 9110 5.6.6). -/
def parameter : Lang := cats [token, lit [bEq], alt token quotedString]
/- RFC 9110 §5.6.6, verbatim:

     parameters      = *( OWS ";" OWS [ parameter ] )
     parameter       = parameter-name "=" parameter-value
     parameter-name  = token
     parameter-value = ( token / quoted-string )
-/

/-- parameters = *( OWS ";" OWS [ parameter ] ) (RFC 9110 5.6.6). -/
def parameters : Lang := star (cats [OWS, lit [bSemi], OWS, opt parameter])

/- RFC 9110 §8.3, verbatim:

     Content-Type = media-type
-/

/-- Content-Type = media-type = type "/" subtype parameters (RFC 9110 8.3,
8.3.1). Both type and subtype are tokens. -/
def mediaType : Lang := cats [token, lit [bSlash], token, parameters]

/- RFC 9110 §10.1.1, verbatim:

     Expect =      #expectation
     expectation = token [ "=" ( token / quoted-string ) parameters ]
-/

/-- expectation = token [ "=" ( token / quoted-string ) parameters ]
(RFC 9110 10.1.1). -/
def expectation : Lang := cat token (opt (cats [lit [bEq], alt token quotedString, parameters]))

/- RFC 9110 §10.1.1, verbatim:

     Expect =      #expectation
     expectation = token [ "=" ( token / quoted-string ) parameters ]
-/

/-- The request carries the "100-continue" expectation: Expect = #expectation,
and the Expect field value is case-insensitive (RFC 9110 10.1.1). -/
def hasExpect100 (fields : List Field) : Prop :=
  ∃ v es, combinedValue fields (str "Expect") = some v ∧ RecipientList expectation v es ∧
    ∃ e ∈ es, ciEq e (str "100-continue") = true

/- RFC 9110 §5.6.7, verbatim:

   Prior to 1995, there were three different formats commonly used by
   servers to communicate timestamps.  For compatibility with old
   implementations, all three are defined here.  The preferred format is
   a fixed-length and single-zone subset of the date and time
   specification used by the Internet Message Format [RFC5322].

     HTTP-date    = IMF-fixdate / obs-date

   An example of the preferred format is

     Sun, 06 Nov 1994 08:49:37 GMT    ; IMF-fixdate

   Examples of the two obsolete formats are

     Sunday, 06-Nov-94 08:49:37 GMT   ; obsolete RFC 850 format
     Sun Nov  6 08:49:37 1994         ; ANSI C's asctime() format

   A recipient that parses a timestamp value in an HTTP field MUST
   accept all three HTTP-date formats.  When a sender generates a field
   that contains one or more timestamps defined as HTTP-date, the sender
   MUST generate those timestamps in the IMF-fixdate format.

   An HTTP-date value represents time as an instance of Coordinated
   Universal Time (UTC).  The first two formats indicate UTC by the
   three-letter abbreviation for Greenwich Mean Time, "GMT", a
   predecessor of the UTC name; values in the asctime format are assumed
   to be in UTC.

   A "clock" is an implementation capable of providing a reasonable
   approximation of the current instant in UTC.  A clock implementation
   ought to use NTP ([RFC5905]), or some similar protocol, to
   synchronize with UTC.

   Preferred format:

     IMF-fixdate  = day-name "," SP date1 SP time-of-day SP GMT
     ; fixed length/zone/capitalization subset of the format
     ; see Section 3.3 of [RFC5322]

     day-name     = %s"Mon" / %s"Tue" / %s"Wed"
                  / %s"Thu" / %s"Fri" / %s"Sat" / %s"Sun"

     date1        = day SP month SP year
                  ; e.g., 02 Jun 1982

     day          = 2DIGIT
     month        = %s"Jan" / %s"Feb" / %s"Mar" / %s"Apr"
                  / %s"May" / %s"Jun" / %s"Jul" / %s"Aug"
                  / %s"Sep" / %s"Oct" / %s"Nov" / %s"Dec"
     year         = 4DIGIT

     GMT          = %s"GMT"

     time-of-day  = hour ":" minute ":" second
                  ; 00:00:00 - 23:59:60 (leap second)

     hour         = 2DIGIT
     minute       = 2DIGIT
     second       = 2DIGIT

   Obsolete formats:

     obs-date     = rfc850-date / asctime-date

     rfc850-date  = day-name-l "," SP date2 SP time-of-day SP GMT
     date2        = day "-" month "-" 2DIGIT
                  ; e.g., 02-Jun-82

     day-name-l   = %s"Monday" / %s"Tuesday" / %s"Wednesday"
                  / %s"Thursday" / %s"Friday" / %s"Saturday"
                  / %s"Sunday"

     asctime-date = day-name SP date3 SP time-of-day SP year
     date3        = month SP ( 2DIGIT / ( SP 1DIGIT ))
                  ; e.g., Jun  2

   HTTP-date is case sensitive.  Note that Section 4.2 of [CACHING]
   relaxes this for cache recipients.

   A sender MUST NOT generate additional whitespace in an HTTP-date
   beyond that specifically included as SP in the grammar.  The
   semantics of day-name, day, month, year, and time-of-day are the same
   as those defined for the Internet Message Format constructs with the
   corresponding name ([RFC5322], Section 3.3).

   Recipients of a timestamp value in rfc850-date format, which uses a
   two-digit year, MUST interpret a timestamp that appears to be more
   than 50 years in the future as representing the most recent year in
   the past that had the same last two digits.

   Recipients of timestamp values are encouraged to be robust in parsing
   timestamps unless otherwise restricted by the field definition.  For
   example, messages are occasionally forwarded over HTTP from a non-
   HTTP source that might generate any of the date and time
   specifications defined by the Internet Message Format.

      |  *Note:* HTTP requirements for timestamp formats apply only to
      |  their usage within the protocol stream.  Implementations are
      |  not required to use these formats for user presentation,
      |  request logging, etc.
-/

/- RFC 9110 §10.1.1, verbatim:

   A server that receives an Expect field value containing a member
   other than 100-continue MAY respond with a 417 (Expectation Failed)
   status code to indicate that the unexpected expectation cannot be
   met.
-/

/-- A member of the Expect field other than "100-continue" (RFC 9110 10.1.1: "A
server that receives an Expect field value containing a member other than
100-continue MAY respond with a 417 (Expectation Failed) status code"). -/
def hasOtherExpectation (fields : List Field) : Prop :=
  ∃ v es, combinedValue fields (str "Expect") = some v ∧ RecipientList expectation v es ∧
    ∃ e ∈ es, ciEq e (str "100-continue") = false

/-! ## RFC 9110 5.6.7: HTTP-date -/

/- RFC 9110 §5.6.7, verbatim:

     HTTP-date    = IMF-fixdate / obs-date
-/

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

/- RFC 9110 §5.6.7, verbatim:

     day-name     = %s"Mon" / %s"Tue" / %s"Wed"
                  / %s"Thu" / %s"Fri" / %s"Sat" / %s"Sun"
-/

/-- day-name = %s"Mon" / %s"Tue" / %s"Wed" / %s"Thu" / %s"Fri" / %s"Sat" /
%s"Sun" (case-sensitive). -/
def dayNames : List Bytes :=
  [str "Mon", str "Tue", str "Wed", str "Thu", str "Fri", str "Sat", str "Sun"]
/- RFC 9110 §5.6.7, verbatim:

     day-name-l   = %s"Monday" / %s"Tuesday" / %s"Wednesday"
                  / %s"Thursday" / %s"Friday" / %s"Saturday"
                  / %s"Sunday"
-/

/-- day-name-l = %s"Monday" / %s"Tuesday" / %s"Wednesday" / %s"Thursday" /
%s"Friday" / %s"Saturday" / %s"Sunday" -/
def dayNamesLong : List Bytes :=
  [str "Monday", str "Tuesday", str "Wednesday", str "Thursday", str "Friday", str "Saturday",
   str "Sunday"]
/- RFC 9110 §5.6.7, verbatim:

     day          = 2DIGIT
     month        = %s"Jan" / %s"Feb" / %s"Mar" / %s"Apr"
                  / %s"May" / %s"Jun" / %s"Jul" / %s"Aug"
                  / %s"Sep" / %s"Oct" / %s"Nov" / %s"Dec"
     year         = 4DIGIT
-/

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

/- RFC 9110 §5.6.7, verbatim:

     day          = 2DIGIT
     month        = %s"Jan" / %s"Feb" / %s"Mar" / %s"Apr"
                  / %s"May" / %s"Jun" / %s"Jul" / %s"Aug"
                  / %s"Sep" / %s"Oct" / %s"Nov" / %s"Dec"
     year         = 4DIGIT

   A sender MUST NOT generate additional whitespace in an HTTP-date
   beyond that specifically included as SP in the grammar.  The
   semantics of day-name, day, month, year, and time-of-day are the same
   as those defined for the Internet Message Format constructs with the
   corresponding name ([RFC5322], Section 3.3).
-/

/- RFC 5322 §3.3, verbatim:

   The day is the numeric day of the month.  The year is any numeric
   year 1900 or later.

   A date-time specification MUST be semantically valid.  That is, the
   day-of-week (if included) MUST be the day implied by the date, the
   numeric day-of-month MUST be between 1 and the number of days allowed
   for the specified month (in the specified year), the time-of-day MUST
   be in the range 00:00:00 through 23:59:60 (the number of seconds
   allowing for a leap second; see [RFC1305]), and the last two digits
   of the zone MUST be within the range 00 through 59.
-/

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

/- RFC 9110 §5.6.7, verbatim:

     time-of-day  = hour ":" minute ":" second
                  ; 00:00:00 - 23:59:60 (leap second)
-/

/-- time-of-day = hour ":" minute ":" second, each 2DIGIT. -/
def HttpDate.renderTime (d : HttpDate) : Bytes :=
  d2 d.hour ++ [bColon] ++ d2 d.minute ++ [bColon] ++ d2 d.second

def HttpDate.monthName (d : HttpDate) : Bytes := monthNames.getD (d.month - 1) []

/- RFC 9110 §5.6.7, verbatim:

     IMF-fixdate  = day-name "," SP date1 SP time-of-day SP GMT
     ; fixed length/zone/capitalization subset of the format
     ; see Section 3.3 of [RFC5322]

     date1        = day SP month SP year
                  ; e.g., 02 Jun 1982

     GMT          = %s"GMT"

   A sender MUST NOT generate additional whitespace in an HTTP-date
   beyond that specifically included as SP in the grammar.  The
   semantics of day-name, day, month, year, and time-of-day are the same
   as those defined for the Internet Message Format constructs with the
   corresponding name ([RFC5322], Section 3.3).
-/

/-- IMF-fixdate = day-name "," SP date1 SP time-of-day SP GMT;
date1 = day SP month SP year; GMT = %s"GMT" (RFC 9110 5.6.7). No other
whitespace: "A sender MUST NOT generate additional whitespace in an HTTP-date
beyond that specifically included as SP in the grammar." -/
def HttpDate.renderImf (d : HttpDate) : Bytes :=
  dayNames.getD d.weekday [] ++ [bComma, bSP] ++ d2 d.day ++ [bSP] ++ d.monthName ++ [bSP] ++
    d4 d.year ++ [bSP] ++ d.renderTime ++ str " GMT"

/- RFC 9110 §5.6.7, verbatim:

     rfc850-date  = day-name-l "," SP date2 SP time-of-day SP GMT
     date2        = day "-" month "-" 2DIGIT
                  ; e.g., 02-Jun-82
-/

/-- rfc850-date = day-name-l "," SP date2 SP time-of-day SP GMT;
date2 = day "-" month "-" 2DIGIT, with the two-digit year `yy`. -/
def HttpDate.renderRfc850 (d : HttpDate) (yy : Nat) : Bytes :=
  dayNamesLong.getD d.weekday [] ++ [bComma, bSP] ++ d2 d.day ++ [chr '-'] ++ d.monthName ++
    [chr '-'] ++ d2 yy ++ [bSP] ++ d.renderTime ++ str " GMT"

/- RFC 9110 §5.6.7, verbatim:

     asctime-date = day-name SP date3 SP time-of-day SP year
     date3        = month SP ( 2DIGIT / ( SP 1DIGIT ))
                  ; e.g., Jun  2
-/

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

/- RFC 9110 §5.6.7, verbatim:

   A recipient that parses a timestamp value in an HTTP field MUST
   accept all three HTTP-date formats.  When a sender generates a field
   that contains one or more timestamps defined as HTTP-date, the sender
   MUST generate those timestamps in the IMF-fixdate format.
-/

/-- An HTTP-date a sender generates: "When a sender generates a field that
contains one or more timestamps defined as HTTP-date, the sender MUST generate
those timestamps in the IMF-fixdate format" (RFC 9110 5.6.7), semantically valid
(`HttpDate.Valid`). -/
def ImfFixdate (raw : Bytes) (d : HttpDate) : Prop := d.Valid ∧ raw = d.renderImf

/- RFC 9110 §5.6.7, verbatim:

   Prior to 1995, there were three different formats commonly used by
   servers to communicate timestamps.  For compatibility with old
   implementations, all three are defined here.  The preferred format is
   a fixed-length and single-zone subset of the date and time
   specification used by the Internet Message Format [RFC5322].

     HTTP-date    = IMF-fixdate / obs-date

   An example of the preferred format is

     Sun, 06 Nov 1994 08:49:37 GMT    ; IMF-fixdate

   Examples of the two obsolete formats are

     Sunday, 06-Nov-94 08:49:37 GMT   ; obsolete RFC 850 format
     Sun Nov  6 08:49:37 1994         ; ANSI C's asctime() format

   A recipient that parses a timestamp value in an HTTP field MUST
   accept all three HTTP-date formats.  When a sender generates a field
   that contains one or more timestamps defined as HTTP-date, the sender
   MUST generate those timestamps in the IMF-fixdate format.

   An HTTP-date value represents time as an instance of Coordinated
   Universal Time (UTC).  The first two formats indicate UTC by the
   three-letter abbreviation for Greenwich Mean Time, "GMT", a
   predecessor of the UTC name; values in the asctime format are assumed
   to be in UTC.

   A "clock" is an implementation capable of providing a reasonable
   approximation of the current instant in UTC.  A clock implementation
   ought to use NTP ([RFC5905]), or some similar protocol, to
   synchronize with UTC.

   Preferred format:

     IMF-fixdate  = day-name "," SP date1 SP time-of-day SP GMT
     ; fixed length/zone/capitalization subset of the format
     ; see Section 3.3 of [RFC5322]

     day-name     = %s"Mon" / %s"Tue" / %s"Wed"
                  / %s"Thu" / %s"Fri" / %s"Sat" / %s"Sun"

     date1        = day SP month SP year
                  ; e.g., 02 Jun 1982

     day          = 2DIGIT
     month        = %s"Jan" / %s"Feb" / %s"Mar" / %s"Apr"
                  / %s"May" / %s"Jun" / %s"Jul" / %s"Aug"
                  / %s"Sep" / %s"Oct" / %s"Nov" / %s"Dec"
     year         = 4DIGIT

     GMT          = %s"GMT"

     time-of-day  = hour ":" minute ":" second
                  ; 00:00:00 - 23:59:60 (leap second)

     hour         = 2DIGIT
     minute       = 2DIGIT
     second       = 2DIGIT

   Obsolete formats:

     obs-date     = rfc850-date / asctime-date

     rfc850-date  = day-name-l "," SP date2 SP time-of-day SP GMT
     date2        = day "-" month "-" 2DIGIT
                  ; e.g., 02-Jun-82

     day-name-l   = %s"Monday" / %s"Tuesday" / %s"Wednesday"
                  / %s"Thursday" / %s"Friday" / %s"Saturday"
                  / %s"Sunday"

     asctime-date = day-name SP date3 SP time-of-day SP year
     date3        = month SP ( 2DIGIT / ( SP 1DIGIT ))
                  ; e.g., Jun  2

   HTTP-date is case sensitive.  Note that Section 4.2 of [CACHING]
   relaxes this for cache recipients.

   A sender MUST NOT generate additional whitespace in an HTTP-date
   beyond that specifically included as SP in the grammar.  The
   semantics of day-name, day, month, year, and time-of-day are the same
   as those defined for the Internet Message Format constructs with the
   corresponding name ([RFC5322], Section 3.3).

   Recipients of a timestamp value in rfc850-date format, which uses a
   two-digit year, MUST interpret a timestamp that appears to be more
   than 50 years in the future as representing the most recent year in
   the past that had the same last two digits.

   Recipients of timestamp values are encouraged to be robust in parsing
   timestamps unless otherwise restricted by the field definition.  For
   example, messages are occasionally forwarded over HTTP from a non-
   HTTP source that might generate any of the date and time
   specifications defined by the Internet Message Format.

      |  *Note:* HTTP requirements for timestamp formats apply only to
      |  their usage within the protocol stream.  Implementations are
      |  not required to use these formats for user presentation,
      |  request logging, etc.
-/

/-- An order-preserving key for HTTP date components, in UTC (RFC 9110 5.6.7).
The weekday does not affect the instant. -/
def HttpDate.instantKey (d : HttpDate) : Nat :=
  (((((d.year * 13 + d.month) * 32 + d.day) * 24 + d.hour) * 60 + d.minute) * 61 + d.second)

/- RFC 9110 §5.6.7, verbatim:

     HTTP-date    = IMF-fixdate / obs-date

   A recipient that parses a timestamp value in an HTTP field MUST
   accept all three HTTP-date formats.  When a sender generates a field
   that contains one or more timestamps defined as HTTP-date, the sender
   MUST generate those timestamps in the IMF-fixdate format.

     obs-date     = rfc850-date / asctime-date

   HTTP-date is case sensitive.  Note that Section 4.2 of [CACHING]
   relaxes this for cache recipients.

   Recipients of a timestamp value in rfc850-date format, which uses a
   two-digit year, MUST interpret a timestamp that appears to be more
   than 50 years in the future as representing the most recent year in
   the past that had the same last two digits.
-/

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

/- RFC 9110 §6.6.1, verbatim:

   A recipient with a clock that receives a response message without a
   Date header field MUST record the time it was received and append a
   corresponding Date header field to the message's header section if it
   is cached or forwarded downstream.

   A recipient with a clock that receives a response with an invalid
   Date header field value MAY replace that value with the time that
   response was received.
-/

/-- RFC 9110 6.6.1: a recipient with a clock may replace an invalid received
Date value with its receipt time. Valid values and other fields are unchanged. -/
def RefreshResponseDate (clockNow : Option HttpDate) (received delivered : List Field) : Prop :=
  delivered = received ∨
  ∃ now, clockNow = some now ∧ now.Valid ∧
    Each2 (fun f g => g = f ∨
      (ciEq f.name (str "Date") = true ∧ (¬ ∃ d, HttpDateRecv now f.value d) ∧
        g = { f with value := now.renderImf })) received delivered

/-! ## RFC 3986: the URI grammar the request-target uses -/

/- RFC 3986 §2.3, verbatim:

   Characters that are allowed in a URI but do not have a reserved
   purpose are called unreserved.  These include uppercase and lowercase
   letters, decimal digits, hyphen, period, underscore, and tilde.

      unreserved  = ALPHA / DIGIT / "-" / "." / "_" / "~"
   URIs that differ in the replacement of an unreserved character with
   its corresponding percent-encoded US-ASCII octet are equivalent: they
   identify the same resource.  However, URI comparison implementations
   do not always perform normalization prior to comparison (see Section
   6).  For consistency, percent-encoded octets in the ranges of ALPHA
   (%41-%5A and %61-%7A), DIGIT (%30-%39), hyphen (%2D), period (%2E),
   underscore (%5F), or tilde (%7E) should not be created by URI
   producers and, when found in a URI, should be decoded to their
   corresponding unreserved characters by URI normalizers.
-/

def isUnreserved (x : Byte) : Bool := isAlpha x || isDigit x || (str "-._~").contains x
/- RFC 3986 §2.2, verbatim:

   URIs include components and subcomponents that are delimited by
   characters in the "reserved" set.  These characters are called
   "reserved" because they may (or may not) be defined as delimiters by
   the generic syntax, by each scheme-specific syntax, or by the
   implementation-specific syntax of a URI's dereferencing algorithm.
   If data for a URI component would conflict with a reserved
   character's purpose as a delimiter, then the conflicting data must be
   percent-encoded before the URI is formed.

      reserved    = gen-delims / sub-delims

      gen-delims  = ":" / "/" / "?" / "#" / "[" / "]" / "@"

      sub-delims  = "!" / "$" / "&" / "'" / "(" / ")"
                  / "*" / "+" / "," / ";" / "="

   The purpose of reserved characters is to provide a set of delimiting
   characters that are distinguishable from other data within a URI.
   URIs that differ in the replacement of a reserved character with its
   corresponding percent-encoded octet are not equivalent.  Percent-
   encoding a reserved character, or decoding a percent-encoded octet
   that corresponds to a reserved character, will change how the URI is
   interpreted by most applications.  Thus, characters in the reserved
   set are protected from normalization and are therefore safe to be
   used by scheme-specific and producer-specific algorithms for
   delimiting data subcomponents within a URI.

   A subset of the reserved characters (gen-delims) is used as
   delimiters of the generic URI components described in Section 3.  A
   component's ABNF syntax rule will not use the reserved or gen-delims
   rule names directly; instead, each syntax rule lists the characters
   allowed within that component (i.e., not delimiting it), and any of
   those characters that are also in the reserved set are "reserved" for
   use as subcomponent delimiters within the component.  Only the most
   common subcomponents are defined by this specification; other
   subcomponents may be defined by a URI scheme's specification, or by
   the implementation-specific syntax of a URI's dereferencing
   algorithm, provided that such subcomponents are delimited by
   characters in the reserved set allowed within that component.

   URI producing applications should percent-encode data octets that
   correspond to characters in the reserved set unless these characters
   are specifically allowed by the URI scheme to represent data in that
   component.  If a reserved character is found in a URI component and
   no delimiting role is known for that character, then it must be
   interpreted as representing the data octet corresponding to that
   character's encoding in US-ASCII.
-/

def isSubDelim (x : Byte) : Bool := (str "!$&'()*+,;=").contains x

/- RFC 3986 §2.1, verbatim:

      pct-encoded = "%" HEXDIG HEXDIG
-/

/-- pct-encoded = "%" HEXDIG HEXDIG -/
def pctEncoded : Lang := cats [lit [bPercent], HEXDIG, HEXDIG]
/- RFC 3986 §3.3, verbatim:

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/

/-- pchar = unreserved / pct-encoded / sub-delims / ":" / "@" -/
def pchar : Lang :=
  alt (oneOf (fun x => isUnreserved x || isSubDelim x || x == bColon || x == bAt)) pctEncoded
/- RFC 9110 §4.1, verbatim:

     URI-reference = <URI-reference, see [URI], Section 4.1>
     absolute-URI  = <absolute-URI, see [URI], Section 4.3>
     relative-part = <relative-part, see [URI], Section 4.2>
     authority     = <authority, see [URI], Section 3.2>
     uri-host      = <host, see [URI], Section 3.2.2>
     port          = <port, see [URI], Section 3.2.3>
     path-abempty  = <path-abempty, see [URI], Section 3.3>
     segment       = <segment, see [URI], Section 3.3>
     query         = <query, see [URI], Section 3.4>
-/

/-- segment = *pchar -/
def segment : Lang := star pchar
/- RFC 3986 §3.3, verbatim:

      path-abempty  = *( "/" segment )
      path-absolute = "/" [ segment-nz *( "/" segment ) ]
      path-noscheme = segment-nz-nc *( "/" segment )
      path-rootless = segment-nz *( "/" segment )
      path-empty    = 0<pchar>
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"
-/

/-- segment-nz = 1*pchar -/
def segmentNz : Lang := repMin 1 pchar
/- RFC 9112 §1.2, verbatim:

     absolute-URI  = <absolute-URI, see [URI], Section 4.3>
     authority     = <authority, see [URI], Section 3.2>
     uri-host      = <host, see [URI], Section 3.2.2>
     port          = <port, see [URI], Section 3.2.3>
     query         = <query, see [URI], Section 3.4>
-/

/-- query = *( pchar / "/" / "?" ) -/
def query : Lang := star (alt pchar (oneOf (fun x => x == bSlash || x == bQuestion)))
/- RFC 3986 §3.1, verbatim:

      scheme      = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )
-/

/-- scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) -/
def scheme : Lang :=
  cat ALPHA (star (oneOf (fun x => isAlpha x || isDigit x || (str "+-.").contains x)))
/- RFC 3986 §3.2.1, verbatim:

      userinfo    = *( unreserved / pct-encoded / sub-delims / ":" )
-/

/-- userinfo = *( unreserved / pct-encoded / sub-delims / ":" ) -/
def userinfo : Lang :=
  star (alt (oneOf (fun x => isUnreserved x || isSubDelim x || x == bColon)) pctEncoded)

/- RFC 3986 §3.2.2, verbatim:

      dec-octet   = DIGIT                 ; 0-9
                  / %x31-39 DIGIT         ; 10-99
                  / "1" 2DIGIT            ; 100-199
                  / "2" %x30-34 DIGIT     ; 200-249
                  / "25" %x30-35          ; 250-255
-/

/-- dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT / "25" %x30-35 -/
def decOctet : Lang :=
  alts [DIGIT,
        cat (oneOf (fun x => 0x31 ≤ x && x ≤ 0x39)) DIGIT,
        cat (lit [chr '1']) (rep 2 DIGIT),
        cats [lit [chr '2'], oneOf (fun x => 0x30 ≤ x && x ≤ 0x34), DIGIT],
        cat (lit (str "25")) (oneOf (fun x => 0x30 ≤ x && x ≤ 0x35))]

/- RFC 3986 §3.2.2, verbatim:

      IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet
-/

/-- IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet -/
def ipv4address : Lang :=
  cats [decOctet, lit [bDot], decOctet, lit [bDot], decOctet, lit [bDot], decOctet]

/- RFC 3986 §3.2.2, verbatim:

      h16         = 1*4HEXDIG
                  ; 16 bits of address represented in hexadecimal
-/

/-- h16 = 1*4HEXDIG -/
def h16 : Lang := repRange 1 4 HEXDIG
/- RFC 3986 §3.2.2, verbatim:

      ls32        = ( h16 ":" h16 ) / IPv4address
                  ; least-significant 32 bits of address
-/

/-- ls32 = ( h16 ":" h16 ) / IPv4address -/
def ls32 : Lang := alt (cats [h16, lit [bColon], h16]) ipv4address
def h16c : Lang := cat h16 (lit [bColon])
def dcolon : Lang := lit (str "::")
/-- `[ *k( h16 ":" ) h16 ]` -/
def h16pre (k : Nat) : Lang := opt (cat (repRange 0 k h16c) h16)

/- RFC 3986 §3.2.2, verbatim:

   The host subcomponent of authority is identified by an IP literal
   encapsulated within square brackets, an IPv4 address in dotted-
   decimal form, or a registered name.  The host subcomponent is case-
   insensitive.  The presence of a host subcomponent within a URI does
   not imply that the scheme requires access to the given host on the
   Internet.  In many cases, the host syntax is used only for the sake
   of reusing the existing registration process created and deployed for
   DNS, thus obtaining a globally unique name without the cost of
   deploying another registry.  However, such use comes with its own
   costs: domain name ownership may change over time for reasons not
   anticipated by the URI producer.  In other cases, the data within the
   host component identifies a registered name that has nothing to do
   with an Internet host.  We use the name "host" for the ABNF rule
   because that is its most common purpose, not its only purpose.

      host        = IP-literal / IPv4address / reg-name

   The syntax rule for host is ambiguous because it does not completely
   distinguish between an IPv4address and a reg-name.  In order to
   disambiguate the syntax, we apply the "first-match-wins" algorithm:
   If host matches the rule for IPv4address, then it should be
   considered an IPv4 address literal and not a reg-name.  Although host
   is case-insensitive, producers and normalizers should use lowercase
   for registered names and hexadecimal addresses for the sake of
   uniformity, while only using uppercase letters for percent-encodings.

   A host identified by an Internet Protocol literal address, version 6
   [RFC3513] or later, is distinguished by enclosing the IP literal
   within square brackets ("[" and "]").  This is the only place where
   square bracket characters are allowed in the URI syntax.  In
   anticipation of future, as-yet-undefined IP literal address formats,
   an implementation may use an optional version flag to indicate such a
   format explicitly rather than rely on heuristic determination.

      IP-literal = "[" ( IPv6address / IPvFuture  ) "]"

      IPvFuture  = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )

   The version flag does not indicate the IP version; rather, it
   indicates future versions of the literal format.  As such,
   implementations must not provide the version flag for the existing
   IPv4 and IPv6 literal address forms described below.  If a URI
   containing an IP-literal that starts with "v" (case-insensitive),
   indicating that the version flag is present, is dereferenced by an
   application that does not know the meaning of that version flag, then
   the application should return an appropriate error for "address
   mechanism not supported".

   A host identified by an IPv6 literal address is represented inside
   the square brackets without a preceding version flag.  The ABNF
   provided here is a translation of the text definition of an IPv6
   literal address provided in [RFC3513].  This syntax does not support
   IPv6 scoped addressing zone identifiers.

   A 128-bit IPv6 address is divided into eight 16-bit pieces.  Each
   piece is represented numerically in case-insensitive hexadecimal,
   using one to four hexadecimal digits (leading zeroes are permitted).
   The eight encoded pieces are given most-significant first, separated
   by colon characters.  Optionally, the least-significant two pieces
   may instead be represented in IPv4 address textual format.  A
   sequence of one or more consecutive zero-valued 16-bit pieces within
   the address may be elided, omitting all their digits and leaving
   exactly two consecutive colons in their place to mark the elision.

      IPv6address =                            6( h16 ":" ) ls32
                  /                       "::" 5( h16 ":" ) ls32
                  / [               h16 ] "::" 4( h16 ":" ) ls32
                  / [ *1( h16 ":" ) h16 ] "::" 3( h16 ":" ) ls32
                  / [ *2( h16 ":" ) h16 ] "::" 2( h16 ":" ) ls32
                  / [ *3( h16 ":" ) h16 ] "::"    h16 ":"   ls32
                  / [ *4( h16 ":" ) h16 ] "::"              ls32
                  / [ *5( h16 ":" ) h16 ] "::"              h16
                  / [ *6( h16 ":" ) h16 ] "::"

      ls32        = ( h16 ":" h16 ) / IPv4address
                  ; least-significant 32 bits of address

      h16         = 1*4HEXDIG
                  ; 16 bits of address represented in hexadecimal

   A host identified by an IPv4 literal address is represented in
   dotted-decimal notation (a sequence of four decimal numbers in the
   range 0 to 255, separated by "."), as described in [RFC1123] by
   reference to [RFC0952].  Note that other forms of dotted notation may
   be interpreted on some platforms, as described in Section 7.4, but
   only the dotted-decimal form of four octets is allowed by this
   grammar.

      IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet

      dec-octet   = DIGIT                 ; 0-9
                  / %x31-39 DIGIT         ; 10-99
                  / "1" 2DIGIT            ; 100-199
                  / "2" %x30-34 DIGIT     ; 200-249
                  / "25" %x30-35          ; 250-255

   A host identified by a registered name is a sequence of characters
   usually intended for lookup within a locally defined host or service
   name registry, though the URI's scheme-specific semantics may require
   that a specific registry (or fixed name table) be used instead.  The
   most common name registry mechanism is the Domain Name System (DNS).
   A registered name intended for lookup in the DNS uses the syntax
   defined in Section 3.5 of [RFC1034] and Section 2.1 of [RFC1123].
   Such a name consists of a sequence of domain labels separated by ".",
   each domain label starting and ending with an alphanumeric character
   and possibly also containing "-" characters.  The rightmost domain
   label of a fully qualified domain name in DNS may be followed by a
   single "." and should be if it is necessary to distinguish between
   the complete domain name and some local domain.

      reg-name    = *( unreserved / pct-encoded / sub-delims )

   If the URI scheme defines a default for host, then that default
   applies when the host subcomponent is undefined or when the
   registered name is empty (zero length).  For example, the "file" URI
   scheme is defined so that no authority, an empty host, and
   "localhost" all mean the end-user's machine, whereas the "http"
   scheme considers a missing authority or empty host invalid.

   This specification does not mandate a particular registered name
   lookup technology and therefore does not restrict the syntax of reg-
   name beyond what is necessary for interoperability.  Instead, it
   delegates the issue of registered name syntax conformance to the
   operating system of each application performing URI resolution, and
   that operating system decides what it will allow for the purpose of
   host identification.  A URI resolution implementation might use DNS,
   host tables, yellow pages, NetInfo, WINS, or any other system for
   lookup of registered names.  However, a globally scoped naming
   system, such as DNS fully qualified domain names, is necessary for
   URIs intended to have global scope.  URI producers should use names
   that conform to the DNS syntax, even when use of DNS is not
   immediately apparent, and should limit these names to no more than
   255 characters in length.

   The reg-name syntax allows percent-encoded octets in order to
   represent non-ASCII registered names in a uniform way that is
   independent of the underlying name resolution technology.  Non-ASCII
   characters must first be encoded according to UTF-8 [STD63], and then
   each octet of the corresponding UTF-8 sequence must be percent-
   encoded to be represented as URI characters.  URI producing
   applications must not use percent-encoding in host unless it is used
   to represent a UTF-8 character sequence.  When a non-ASCII registered
   name represents an internationalized domain name intended for
   resolution via the DNS, the name must be transformed to the IDNA
   encoding [RFC3490] prior to name lookup.  URI producers should
   provide these registered names in the IDNA encoding, rather than a
   percent-encoding, if they wish to maximize interoperability with
   legacy URI resolvers.
-/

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

/- RFC 3986 §3.2.2, verbatim:

      IPvFuture  = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )
-/

/-- IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) -/
def ipvFuture : Lang :=
  cats [litCI (str "v"), repMin 1 HEXDIG, lit [bDot],
        repMin 1 (oneOf (fun x => isUnreserved x || isSubDelim x || x == bColon))]

/- RFC 3986 §3.2.2, verbatim:

      IP-literal = "[" ( IPv6address / IPvFuture  ) "]"
-/

/-- IP-literal = "[" ( IPv6address / IPvFuture ) "]" -/
def ipLiteral : Lang := cats [lit [bLBracket], alt ipv6address ipvFuture, lit [bRBracket]]
/- RFC 3986 §3.2.2, verbatim:

      reg-name    = *( unreserved / pct-encoded / sub-delims )
-/

/-- reg-name = *( unreserved / pct-encoded / sub-delims ) -/
def regName : Lang := star (alt (oneOf (fun x => isUnreserved x || isSubDelim x)) pctEncoded)
/- RFC 9110 §4.1, verbatim:

   URI references are used to target requests, indicate redirects, and
   define relationships.

   The definitions of "URI-reference", "absolute-URI", "relative-part",
   "authority", "port", "host", "path-abempty", "segment", and "query"
   are adopted from the URI generic syntax.  An "absolute-path" rule is
   defined for protocol elements that can contain a non-empty path
   component.  (This rule differs slightly from the path-abempty rule of
   RFC 3986, which allows for an empty path, and path-absolute rule,
   which does not allow paths that begin with "//".)  A "partial-URI"
   rule is defined for protocol elements that can contain a relative URI
   but not a fragment component.

     URI-reference = <URI-reference, see [URI], Section 4.1>
     absolute-URI  = <absolute-URI, see [URI], Section 4.3>
     relative-part = <relative-part, see [URI], Section 4.2>
     authority     = <authority, see [URI], Section 3.2>
     uri-host      = <host, see [URI], Section 3.2.2>
     port          = <port, see [URI], Section 3.2.3>
     path-abempty  = <path-abempty, see [URI], Section 3.3>
     segment       = <segment, see [URI], Section 3.3>
     query         = <query, see [URI], Section 3.4>

     absolute-path = 1*( "/" segment )
     partial-URI   = relative-part [ "?" query ]

   Each protocol element in HTTP that allows a URI reference will
   indicate in its ABNF production whether the element allows any form
   of reference (URI-reference), only a URI in absolute form (absolute-
   URI), only the path and optional query components (partial-URI), or
   some combination of the above.  Unless otherwise indicated, URI
   references are parsed relative to the target URI (Section 7.1).

   It is RECOMMENDED that all senders and recipients support, at a
   minimum, URIs with lengths of 8000 octets in protocol elements.  Note
   that this implies some structures and on-wire representations (for
   example, the request line in HTTP/1.1) will necessarily be larger in
   some cases.
-/

/- RFC 3986 §3.2.2, verbatim:

      host        = IP-literal / IPv4address / reg-name
-/

/-- host = IP-literal / IPv4address / reg-name (uri-host in RFC 9110 4.1). -/
def host : Lang := alts [ipLiteral, ipv4address, regName]
/- RFC 9112 §1.2, verbatim:

     absolute-URI  = <absolute-URI, see [URI], Section 4.3>
     authority     = <authority, see [URI], Section 3.2>
     uri-host      = <host, see [URI], Section 3.2.2>
     port          = <port, see [URI], Section 3.2.3>
     query         = <query, see [URI], Section 3.4>
-/

/-- port = *DIGIT -/
def port : Lang := star DIGIT

/- RFC 9110 §4.1, verbatim:

     URI-reference = <URI-reference, see [URI], Section 4.1>
     absolute-URI  = <absolute-URI, see [URI], Section 4.3>
     relative-part = <relative-part, see [URI], Section 4.2>
     authority     = <authority, see [URI], Section 3.2>
     uri-host      = <host, see [URI], Section 3.2.2>
     port          = <port, see [URI], Section 3.2.3>
     path-abempty  = <path-abempty, see [URI], Section 3.3>
     segment       = <segment, see [URI], Section 3.3>
     query         = <query, see [URI], Section 3.4>
-/

/-- path-abempty = *( "/" segment ) -/
def pathAbempty : Lang := star (cat (lit [bSlash]) segment)
/- RFC 3986 §3.3, verbatim:

      path-abempty  = *( "/" segment )
      path-absolute = "/" [ segment-nz *( "/" segment ) ]
      path-noscheme = segment-nz-nc *( "/" segment )
      path-rootless = segment-nz *( "/" segment )
      path-empty    = 0<pchar>
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"
-/

/-- path-absolute = "/" [ segment-nz *( "/" segment ) ] -/
def pathAbsolute : Lang := cat (lit [bSlash]) (opt (cat segmentNz pathAbempty))
/- RFC 3986 §3.3, verbatim:

      path-abempty  = *( "/" segment )
      path-absolute = "/" [ segment-nz *( "/" segment ) ]
      path-noscheme = segment-nz-nc *( "/" segment )
      path-rootless = segment-nz *( "/" segment )
      path-empty    = 0<pchar>
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"
-/

/-- path-rootless = segment-nz *( "/" segment ) -/
def pathRootless : Lang := cat segmentNz pathAbempty
/- RFC 9110 §4.1, verbatim:

     absolute-path = 1*( "/" segment )
     partial-URI   = relative-part [ "?" query ]
-/

/-- absolute-path = 1*( "/" segment ) (RFC 9110 4.1). -/
def absolutePath : Lang := repMin 1 (cat (lit [bSlash]) segment)

/- RFC 9112 §1.2, verbatim:

     absolute-URI  = <absolute-URI, see [URI], Section 4.3>
     authority     = <authority, see [URI], Section 3.2>
     uri-host      = <host, see [URI], Section 3.2.2>
     port          = <port, see [URI], Section 3.2.3>
     query         = <query, see [URI], Section 3.4>
-/

/-- authority = [ userinfo "@" ] host [ ":" port ] -/
structure Authority where
  userinfo : Option Bytes
  host : Bytes
  port : Option Bytes
deriving DecidableEq, Repr

def Authority.render (a : Authority) : Bytes :=
  (match a.userinfo with | some u => u ++ [bAt] | none => []) ++ a.host ++
    (match a.port with | some p => bColon :: p | none => [])

/- RFC 3986 §3.2, verbatim:

   Many URI schemes include a hierarchical element for a naming
   authority so that governance of the name space defined by the
   remainder of the URI is delegated to that authority (which may, in
   turn, delegate it further).  The generic syntax provides a common
   means for distinguishing an authority based on a registered name or
   server address, along with optional port and user information.

   The authority component is preceded by a double slash ("//") and is
   terminated by the next slash ("/"), question mark ("?"), or number
   sign ("#") character, or by the end of the URI.

      authority   = [ userinfo "@" ] host [ ":" port ]

   URI producers and normalizers should omit the ":" delimiter that
   separates host from port if the port component is empty.  Some
   schemes do not allow the userinfo and/or port subcomponents.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  Non-
   validating parsers (those that merely separate a URI reference into
   its major components) will often ignore the subcomponent structure of
   authority, treating it as an opaque string from the double-slash to
   the first terminating delimiter, until such time as the URI is
   dereferenced.
-/

def Authority.Valid (a : Authority) : Prop :=
  (∀ u, a.userinfo = some u → Http1Spec.userinfo u) ∧ Http1Spec.host a.host ∧ (∀ p, a.port = some p → Http1Spec.port p)

/- RFC 9112 §1.2, verbatim:

     absolute-URI  = <absolute-URI, see [URI], Section 4.3>
     authority     = <authority, see [URI], Section 3.2>
     uri-host      = <host, see [URI], Section 3.2.2>
     port          = <port, see [URI], Section 3.2.3>
     query         = <query, see [URI], Section 3.4>
-/

/- RFC 3986 §3, verbatim:

      hier-part   = "//" authority path-abempty
                  / path-absolute
                  / path-rootless
                  / path-empty
-/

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

/- RFC 3986 §4.3, verbatim:

   Some protocol elements allow only the absolute form of a URI without
   a fragment identifier.  For example, defining a base URI for later
   use by relative references calls for an absolute-URI syntax rule that
   does not allow a fragment.

      absolute-URI  = scheme ":" hier-part [ "?" query ]

   URI scheme specifications must define their own syntax so that all
   strings matching their scheme-specific syntax will also match the
   <absolute-URI> grammar.  Scheme specifications will not define
   fragment identifier syntax or usage, regardless of its applicability
   to resources identifiable via that scheme, as fragment identification
   is orthogonal to scheme definition.  However, scheme specifications
   are encouraged to include a wide range of examples, including
   examples that show use of the scheme's URIs with fragment identifiers
   when such usage is appropriate.
-/

def AbsUri.Valid (u : AbsUri) : Prop :=
  Http1Spec.scheme u.scheme ∧
  (match u.authority with
   | some a => a.Valid ∧ pathAbempty u.path
   | none => pathAbsolute u.path ∨ pathRootless u.path ∨ u.path = []) ∧
  (∀ q, u.query = some q → Http1Spec.query q)

/- RFC 3986 §3.1, verbatim:

   Scheme names consist of a sequence of characters beginning with a
   letter and followed by any combination of letters, digits, plus
   ("+"), period ("."), or hyphen ("-").  Although schemes are case-
   insensitive, the canonical form is lowercase and documents that
   specify schemes must do so with lowercase letters.  An implementation
   should accept uppercase letters as equivalent to lowercase in scheme
   names (e.g., allow "HTTP" as well as "http") for the sake of
   robustness but should only produce lowercase scheme names for
   consistency.

   Individual schemes are not specified by this document.  The process
   for registration of new URI schemes is defined separately by [BCP35].
   The scheme registry maintains the mapping between scheme names and
   their specifications.  Advice for designers of new URI schemes can be
   found in [RFC2718].  URI scheme specifications must define their own
   syntax so that all strings matching their scheme-specific syntax will
   also match the <absolute-URI> grammar, as described in Section 4.3.
-/

/-- The scheme is "http" or "https" (schemes are case-insensitive, RFC 3986 3.1). -/
def AbsUri.isHttpOrHttps (u : AbsUri) : Bool :=
  ciEq u.scheme (str "http") || ciEq u.scheme (str "https")

/- RFC 9110 §4.2.1, verbatim:

     http-URI = "http" "://" authority path-abempty [ "?" query ]

   The origin server for an "http" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 80 (the reserved port
   for WWW services) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.2.

   A sender MUST NOT generate an "http" URI with an empty host
   identifier.  A recipient that processes such a URI reference MUST
   reject it as invalid.
-/

/- RFC 9110 §4.2.2, verbatim:

     https-URI = "https" "://" authority path-abempty [ "?" query ]

   The origin server for an "https" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 443 (the reserved port
   for HTTP over TLS) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.3.

   A sender MUST NOT generate an "https" URI with an empty host
   identifier.  A recipient that processes such a URI reference MUST
   reject it as invalid.
-/

/-- RFC 9110 4.2.1, 4.2.2: a recipient that processes an "http" or "https" URI
with an empty host MUST reject it as invalid. The http-URI and https-URI rules
also require the "//" authority form. -/
def AbsUri.httpHostOk (u : AbsUri) : Prop :=
  u.isHttpOrHttps = true → ∃ a, u.authority = some a ∧ a.host ≠ []

/-! ## RFC 9112: start lines -/

/- RFC 9112 §2.3, verbatim:

     HTTP-version  = HTTP-name "/" DIGIT "." DIGIT
     HTTP-name     = %s"HTTP"
-/

/-- HTTP-version = HTTP-name "/" DIGIT "." DIGIT; HTTP-name = %s"HTTP"
(case-sensitive, RFC 9112 2.3). -/
structure Version where
  major : Nat
  minor : Nat
deriving DecidableEq, Repr

def Version.render (v : Version) : Bytes :=
  str "HTTP/" ++ [(0x30 + v.major).toUInt8, bDot, (0x30 + v.minor).toUInt8]

/- RFC 9112 §2.3, verbatim:

     HTTP-version  = HTTP-name "/" DIGIT "." DIGIT
     HTTP-name     = %s"HTTP"
-/

def Version.Valid (v : Version) : Prop := v.major ≤ 9 ∧ v.minor ≤ 9

def http11 : Version := ⟨1, 1⟩
def http10 : Version := ⟨1, 0⟩

/- RFC 9110 §2.5, verbatim:

   HTTP's version number consists of two decimal digits separated by a
   "." (period or decimal point).  The first digit (major version)
   indicates the messaging syntax, whereas the second digit (minor
   version) indicates the highest minor version within that major
   version to which the sender is conformant (able to understand for
   future communication).

   While HTTP's core semantics don't change between protocol versions,
   their expression "on the wire" can change, and so the HTTP version
   number changes when incompatible changes are made to the wire format.
   Additionally, HTTP allows incremental, backwards-compatible changes
   to be made to the protocol without changing its version through the
   use of defined extension points (Section 16).

   HTTP's major version number is incremented when an incompatible
   message syntax is introduced.  The minor number is incremented when
   changes made to the protocol have the effect of adding to the message
   semantics or implying additional capabilities of the sender.

   The minor version advertises the sender's communication capabilities
   even when the sender is only using a backwards-compatible subset of
   the protocol, thereby letting the recipient know that more advanced
   features can be used in response (by servers) or in future requests
   (by clients).

   When a major version of HTTP does not define any minor versions, the
   minor version "0" is implied.  The "0" is used when referring to that
   protocol within elements that require a minor version identifier.
-/

/-- An HTTP/1.1 (or later minor) message: major 1, minor at least 1. RFC 9110 2.5:
the minor version is the highest one the sender conforms to, and later minor
versions are backwards compatible. -/
def Version.atLeast11 (v : Version) : Bool := v.major == 1 && v.minor ≥ 1

/- RFC 9112 §3.2, verbatim:

     request-target = origin-form
                    / absolute-form
                    / authority-form
                    / asterisk-form
-/

/- RFC 9112 §3.2.1, verbatim:

     origin-form    = absolute-path [ "?" query ]
-/

/- RFC 9112 §3.2.2, verbatim:

     absolute-form  = absolute-URI
-/

/- RFC 9112 §3.2.3, verbatim:

     authority-form = uri-host ":" port
-/

/- RFC 9112 §3.2.4, verbatim:

     asterisk-form  = "*"
-/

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

/- RFC 9112 §3.2, verbatim:

     request-target = origin-form
                    / absolute-form
                    / authority-form
                    / asterisk-form
-/

def Target.Valid : Target → Prop
  | .origin p q => absolutePath p ∧ (∀ x, q = some x → query x)
  | .absolute u => u.Valid
  | .authority h p => host h ∧ port p
  | .asterisk => True

/- RFC 9112 §3.2.3, verbatim:

   The "authority-form" of request-target is only used for CONNECT
   requests (Section 9.3.6 of [HTTP]).  It consists of only the uri-host
   and port number of the tunnel destination, separated by a colon
   (":").
-/

/- RFC 9112 §3.2.4, verbatim:

   The "asterisk-form" of request-target is only used for a server-wide
   OPTIONS request (Section 9.3.7 of [HTTP]).
-/

/- RFC 9110 §9.3.6, verbatim:

   The CONNECT method requests that the recipient establish a tunnel to
   the destination origin server identified by the request target and,
   if successful, thereafter restrict its behavior to blind forwarding
   of data, in both directions, until the tunnel is closed.  Tunnels are
   commonly used to create an end-to-end virtual connection, through one
   or more proxies, which can then be secured using TLS (Transport Layer
   Security, [TLS13]).

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,

   Responses to the CONNECT method are not cacheable.
-/

/-- Which form goes with which method. authority-form is only used for CONNECT
(RFC 9112 3.2.3) and CONNECT uses only that form (RFC 9110 9.3.6); asterisk-form
is only used for OPTIONS (RFC 9112 3.2.4). The method is case-sensitive (3.1). -/
def Target.fitsMethod (m : Bytes) : Target → Prop
  | .authority _ _ => m = str "CONNECT"
  | .asterisk => m = str "OPTIONS"
  | _ => m ≠ str "CONNECT"

/- RFC 9110 §9.3.6, verbatim:

   The CONNECT method requests that the recipient establish a tunnel to
   the destination origin server identified by the request target and,
   if successful, thereafter restrict its behavior to blind forwarding
   of data, in both directions, until the tunnel is closed.  Tunnels are
   commonly used to create an end-to-end virtual connection, through one
   or more proxies, which can then be secured using TLS (Transport Layer
   Security, [TLS13]).

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,

   A server MUST reject a CONNECT request that targets an empty or
   invalid port number, typically by responding with a 400 (Bad Request)
   status code.

   CONNECT is intended for use in requests to a proxy.  The recipient
   can establish a tunnel either by directly connecting to the server
   identified by the request target or, if configured to use another
   proxy, by forwarding the CONNECT request to the next inbound proxy.
   An origin server MAY accept a CONNECT request, but most origin
   servers do not implement CONNECT.
-/

/-- A CONNECT target port is valid: not empty (RFC 9110 9.3.6) and a TCP port
number, at most 65535. -/
def connectPortValid (p : Bytes) : Prop := p ≠ [] ∧ decValue p ≤ 65535

/- RFC 9112 §3, verbatim:

     request-line   = method SP request-target SP HTTP-version
-/

/- RFC 9112 §3.1, verbatim:

     method         = token
-/

/-- request-line = method SP request-target SP HTTP-version (RFC 9112 3);
method = token (3.1). -/
structure RequestLine where
  method : Bytes
  target : Target
  version : Version
deriving DecidableEq, Repr

def RequestLine.render (r : RequestLine) : Bytes :=
  r.method ++ [bSP] ++ r.target.render ++ [bSP] ++ r.version.render

/- RFC 9112 §3, verbatim:

     request-line   = method SP request-target SP HTTP-version
-/

def RequestLine.Valid (r : RequestLine) : Prop :=
  token r.method ∧ r.target.Valid ∧ r.version.Valid ∧ r.target.fitsMethod r.method

/- RFC 9112 §4, verbatim:

     reason-phrase  = 1*( HTAB / SP / VCHAR / obs-text )
-/

/-- reason-phrase = 1*( HTAB / SP / VCHAR / obs-text ) (RFC 9112 4). -/
def reasonPhrase : Lang := repMin 1 (oneOf (fun x => isWsp x || isVchar x || isObsText x))

/- RFC 9112 §4, verbatim:

     status-line = HTTP-version SP status-code SP [ reason-phrase ]

     status-code    = 3DIGIT
-/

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

/- RFC 9112 §4, verbatim:

     status-line = HTTP-version SP status-code SP [ reason-phrase ]
-/

def StatusLine.Valid (s : StatusLine) : Prop :=
  s.version.Valid ∧ s.code < 1000 ∧ (s.reason = [] ∨ reasonPhrase s.reason)

/-! ### RFC 9110 Section 15: status code classes -/

/- RFC 9110 §15, verbatim:

   The status code of a response is a three-digit integer code that
   describes the result of the request and the semantics of the
   response, including whether the request was successful and what
   content is enclosed (if any).  All valid status codes are within the
   range of 100 to 599, inclusive.

   The first digit of the status code defines the class of response.
   The last two digits do not have any categorization role.  There are
   five values for the first digit:

   *  1xx (Informational): The request was received, continuing process

   *  2xx (Successful): The request was successfully received,
      understood, and accepted

   *  3xx (Redirection): Further action needs to be taken in order to
      complete the request

   *  4xx (Client Error): The request contains bad syntax or cannot be
      fulfilled

   *  5xx (Server Error): The server failed to fulfill an apparently
      valid request

   HTTP status codes are extensible.  A client is not required to
   understand the meaning of all registered status codes, though such
   understanding is obviously desirable.  However, a client MUST
   understand the class of any status code, as indicated by the first
   digit, and treat an unrecognized status code as being equivalent to
   the x00 status code of that class.

   A single request can have multiple associated responses: zero or more
   "interim" (non-final) responses with status codes in the
   "informational" (1xx) range, followed by exactly one "final" response
   with a status code in one of the other ranges.
-/

/-- All valid status codes are 100 to 599 (RFC 9110 15). -/
def statusValid (c : Nat) : Bool := 100 ≤ c && c ≤ 599
/- RFC 9110 §15, verbatim:

   The first digit of the status code defines the class of response.
   The last two digits do not have any categorization role.  There are
   five values for the first digit:

   *  1xx (Informational): The request was received, continuing process

   *  2xx (Successful): The request was successfully received,
      understood, and accepted

   *  3xx (Redirection): Further action needs to be taken in order to
      complete the request

   *  4xx (Client Error): The request contains bad syntax or cannot be
      fulfilled

   *  5xx (Server Error): The server failed to fulfill an apparently
      valid request
-/

def isInformational (c : Nat) : Bool := 100 ≤ c && c ≤ 199
/- RFC 9110 §15, verbatim:

   The first digit of the status code defines the class of response.
   The last two digits do not have any categorization role.  There are
   five values for the first digit:

   *  1xx (Informational): The request was received, continuing process

   *  2xx (Successful): The request was successfully received,
      understood, and accepted

   *  3xx (Redirection): Further action needs to be taken in order to
      complete the request

   *  4xx (Client Error): The request contains bad syntax or cannot be
      fulfilled

   *  5xx (Server Error): The server failed to fulfill an apparently
      valid request
-/

def isSuccessful (c : Nat) : Bool := 200 ≤ c && c ≤ 299
/- RFC 9110 §15, verbatim:

   The first digit of the status code defines the class of response.
   The last two digits do not have any categorization role.  There are
   five values for the first digit:

   *  1xx (Informational): The request was received, continuing process

   *  2xx (Successful): The request was successfully received,
      understood, and accepted

   *  3xx (Redirection): Further action needs to be taken in order to
      complete the request

   *  4xx (Client Error): The request contains bad syntax or cannot be
      fulfilled

   *  5xx (Server Error): The server failed to fulfill an apparently
      valid request
-/

def isClientError (c : Nat) : Bool := 400 ≤ c && c ≤ 499
/- RFC 9110 §15, verbatim:

   The first digit of the status code defines the class of response.
   The last two digits do not have any categorization role.  There are
   five values for the first digit:

   *  1xx (Informational): The request was received, continuing process

   *  2xx (Successful): The request was successfully received,
      understood, and accepted

   *  3xx (Redirection): Further action needs to be taken in order to
      complete the request

   *  4xx (Client Error): The request contains bad syntax or cannot be
      fulfilled

   *  5xx (Server Error): The server failed to fulfill an apparently
      valid request
-/

def isErrorStatus (c : Nat) : Bool := 400 ≤ c && c ≤ 599

/- RFC 9110 §15, verbatim:

   HTTP status codes are extensible.  A client is not required to
   understand the meaning of all registered status codes, though such
   understanding is obviously desirable.  However, a client MUST
   understand the class of any status code, as indicated by the first
   digit, and treat an unrecognized status code as being equivalent to
   the x00 status code of that class.
-/

/-- How a client treats a received status code `c`, as the code `t` it
processes the response as. A client "MUST understand the class of any status
code ... and treat an unrecognized status code as being equivalent to the x00
status code of that class" (RFC 9110 15). `known` is the set of codes the client
recognizes. An invalid code (outside 100..599) has no MUST-level treatment; the
SHOULD is `StatusTreatmentRecommended`. -/
def StatusTreatment (known : Nat → Bool) (c t : Nat) : Prop :=
  statusValid c = true → t = (if known c then c else c / 100 * 100)

/- RFC 9110 §15, verbatim:

   Values outside the range 100..599 are invalid.  Implementations often
   use three-digit integer values outside of that range (i.e., 600..999)
   for internal communication of non-HTTP status (e.g., library errors).
   A client that receives a response with an invalid status code SHOULD
   process the response as if it had a 5xx (Server Error) status code.
-/

/-- "A client that receives a response with an invalid status code SHOULD
process the response as if it had a 5xx (Server Error) status code" (RFC 9110
15). -/
def StatusTreatmentRecommended (known : Nat → Bool) (c t : Nat) : Prop :=
  StatusTreatment known c t ∧ (statusValid c = false → 500 ≤ t ∧ t ≤ 599)

/- RFC 9110 §15.2, verbatim:

   The 1xx (Informational) class of status code indicates an interim
   response for communicating connection status or request progress
   prior to completing the requested action and sending a final
   response.  Since HTTP/1.0 did not define any 1xx status codes, a
   server MUST NOT send a 1xx response to an HTTP/1.0 client.
-/

/- RFC 9110 §15.6, verbatim:

   The 5xx (Server Error) class of status code indicates that the server
   is aware that it has erred or is incapable of performing the
   requested method.  Except when responding to a HEAD request, the
   server SHOULD send a representation containing an explanation of the
   error situation, and whether it is a temporary or permanent
   condition.  A user agent SHOULD display any included representation
   to the user.  These status codes are applicable to any request
   method.
-/

/-- The status codes RFC 9110 defines (RFC 9110 15.2 to 15.6; 16.2.1 lists them
in the registry). A client that implements RFC 9110 recognizes these. -/
def statusDefined9110 (c : Nat) : Bool :=
  [100, 101, 200, 201, 202, 203, 204, 205, 206, 300, 301, 302, 303,
    304, 305, 306, 307, 308, 400, 401, 402, 403, 404, 405, 406, 407,
    408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 421, 422,
    426, 500, 501, 502, 503, 504, 505].contains c

/- RFC 9110 §15, verbatim:

   HTTP status codes are extensible.  A client is not required to
   understand the meaning of all registered status codes, though such
   understanding is obviously desirable.  However, a client MUST
   understand the class of any status code, as indicated by the first
   digit, and treat an unrecognized status code as being equivalent to
   the x00 status code of that class.
-/

/-- The code a client processes a response with status `c` as, when it
recognizes the codes RFC 9110 defines and the extension codes `extensionKnown`
(RFC 9110 15):

    However, a client MUST
    understand the class of any status code, as indicated by the first
    digit, and treat an unrecognized status code as being equivalent to
    the x00 status code of that class.

    A client that receives a response with an invalid status code SHOULD
    process the response as if it had a 5xx (Server Error) status code.

An invalid code is processed as 500. -/
def statusTreatedAs (extensionKnown : Nat → Bool) (c : Nat) : Nat :=
  if c < 100 || 599 < c then 500
  else if statusDefined9110 c || extensionKnown c then c
  else c / 100 * 100

/-- `statusTreatedAs` is a treatment `StatusTreatmentRecommended` allows. -/
theorem statusTreatedAs_recommended (extensionKnown : Nat → Bool) (c : Nat) :
    StatusTreatmentRecommended (fun x => statusDefined9110 x || extensionKnown x) c
      (statusTreatedAs extensionKnown c) := by
  unfold StatusTreatmentRecommended StatusTreatment statusTreatedAs statusValid
  by_cases hlo : c < 100
  · simp [hlo]
    intro h _
    omega
  · by_cases hhi : 599 < c
    · simp [hlo, hhi]
      intro _ h
      omega
    · have h1 : 100 ≤ c := by omega
      have h2 : c ≤ 599 := by omega
      simp [hlo, hhi, h1, h2]

/-! ## RFC 9112 Section 5: field lines -/

/- RFC 9112 §5, verbatim:

     field-line   = field-name ":" OWS field-value OWS
-/

/-- field-line = field-name ":" OWS field-value OWS (RFC 9112 5). The value
excludes the leading and trailing OWS (5.1). -/
def FieldLine (s : Bytes) (f : Field) : Prop :=
  ∃ w1 w2, s = f.name ++ [bColon] ++ w1 ++ f.value ++ w2 ∧ fieldName f.name ∧ OWS w1 ∧
    fieldValue f.value ∧ OWS w2

/-! ## RFC 9112 Section 7.1: chunked transfer coding -/

/- RFC 9112 §7.1.1, verbatim:

     chunk-ext      = *( BWS ";" BWS chunk-ext-name
                         [ BWS "=" BWS chunk-ext-val ] )
-/

structure ChunkExt where
  name : Bytes
  /-- The value, unquoted, if present. -/
  value : Option Bytes
deriving DecidableEq, Repr

/- RFC 9112 §7.1.1, verbatim:

     chunk-ext      = *( BWS ";" BWS chunk-ext-name
                         [ BWS "=" BWS chunk-ext-val ] )

     chunk-ext-name = token
     chunk-ext-val  = token / quoted-string
-/

/- RFC 9110 §5.6.3, verbatim:

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.
-/

/-- One `BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ]` with
chunk-ext-name = token and chunk-ext-val = token / quoted-string (7.1.1).
`bws` is the language allowed where the grammar has BWS: `BWS` for a recipient,
`lit []` for a sender (RFC 9110 5.6.3: a sender MUST NOT generate BWS). -/
def ChunkExtItem (bws : Lang) (s : Bytes) (e : ChunkExt) : Prop :=
  ∃ w1 w2 vpart, s = w1 ++ [bSemi] ++ w2 ++ e.name ++ vpart ∧ bws w1 ∧ bws w2 ∧ token e.name ∧
    ((vpart = [] ∧ e.value = none) ∨
     (∃ w3 w4 raw v, vpart = w3 ++ [bEq] ++ w4 ++ raw ∧ bws w3 ∧ bws w4 ∧ TokenOrQuoted raw v ∧
        e.value = some v))

/- RFC 9112 §7.1.1, verbatim:

     chunk-ext      = *( BWS ";" BWS chunk-ext-name
                         [ BWS "=" BWS chunk-ext-val ] )
-/

/-- chunk-ext = *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ] ) -/
def ChunkExts (bws : Lang) (s : Bytes) (es : List ChunkExt) : Prop :=
  ∃ parts, s = concat parts ∧ Each2 (ChunkExtItem bws) parts es

/- RFC 9112 §7.1, verbatim:

     chunk          = chunk-size [ chunk-ext ] CRLF
                      chunk-data CRLF
     chunk-size     = 1*HEXDIG
     last-chunk     = 1*("0") [ chunk-ext ] CRLF
-/

structure Chunk where
  exts : List ChunkExt
  data : Bytes
deriving DecidableEq, Repr

/- RFC 9112 §7.1, verbatim:

     chunk          = chunk-size [ chunk-ext ] CRLF
                      chunk-data CRLF
     chunk-size     = 1*HEXDIG
     last-chunk     = 1*("0") [ chunk-ext ] CRLF
-/

/-- chunk-size [ chunk-ext ], the line before CRLF of a chunk: chunk-size = 1*HEXDIG
gives the size of chunk-data in octets (7.1). -/
def ChunkSizeLine (bws : Lang) (line : Bytes) (size : Nat) (exts : List ChunkExt) : Prop :=
  ∃ sz ext, line = sz ++ ext ∧ repMin 1 HEXDIG sz ∧ hexValue sz = size ∧ ChunkExts bws ext exts

/- RFC 9112 §7.1, verbatim:

     chunk          = chunk-size [ chunk-ext ] CRLF
                      chunk-data CRLF
     chunk-size     = 1*HEXDIG
     last-chunk     = 1*("0") [ chunk-ext ] CRLF
-/

/-- last-chunk = 1*("0") [ chunk-ext ] CRLF, without the CRLF. -/
def LastChunkLine (bws : Lang) (line : Bytes) (exts : List ChunkExt) : Prop :=
  ∃ zs ext, line = zs ++ ext ∧ zs ≠ [] ∧ zs.all (· == bZero) = true ∧ ChunkExts bws ext exts

/- RFC 9112 §7.1, verbatim:

     chunk-data     = 1*OCTET ; a sequence of chunk-size octets
-/

/-- The decoded chunked body: chunks (each with at least one octet: chunk-data =
1*OCTET), the last-chunk's extensions, and the trailer fields (7.1, 7.1.2). -/
structure ChunkedBody where
  chunks : List Chunk
  lastExts : List ChunkExt
  trailers : List Field
deriving DecidableEq, Repr

/-- The content carried: chunk-data concatenated (7.1.3). -/
def ChunkedBody.content (cb : ChunkedBody) : Bytes := concat (cb.chunks.map (·.data))

/- RFC 9112 §7.1, verbatim:

     chunk          = chunk-size [ chunk-ext ] CRLF
                      chunk-data CRLF
     chunk-size     = 1*HEXDIG
     last-chunk     = 1*("0") [ chunk-ext ] CRLF
-/

/-- chunk = chunk-size [ chunk-ext ] CRLF chunk-data CRLF, with a size line `line`
that has been through the recipient's bare-CR handling. -/
def ChunkStrict (bws : Lang) (s : Bytes) (c : Chunk) : Prop :=
  ∃ line, s = line ++ CRLF ++ c.data ++ CRLF ∧ ChunkSizeLine bws line c.data.length c.exts ∧
    c.data ≠ []

/- RFC 9112 §7.1, verbatim:

     chunked-body   = *chunk
                      last-chunk
                      trailer-section
                      CRLF
-/

/- RFC 9112 §7.1.2, verbatim:

     trailer-section   = *( field-line CRLF )
-/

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

/- RFC 9112 §2.2, verbatim:

   A recipient MUST parse an HTTP message as a sequence of octets in an
   encoding that is a superset of US-ASCII [USASCII].  Parsing an HTTP
   message as a stream of Unicode characters, without regard for the
   specific encoding, creates security vulnerabilities due to the
   varying ways that string processing libraries handle invalid
   multibyte character sequences that contain the octet LF (%x0A).
   String-based parsers can only be safely used within protocol elements
   after the element has been extracted from the message, such as within
   a header field line value after message parsing has delineated the
   individual field lines.

   A sender MUST NOT generate a bare CR (a CR character not immediately
   followed by LF) within any protocol elements other than the content.
   A recipient of such a bare CR MUST consider that element to be
   invalid or replace each bare CR with SP before processing the element
   or forwarding the message.
-/

inductive BareCR where
  /-- consider the element invalid (RFC 9112 2.2) -/
  | reject
  /-- replace each bare CR with SP before processing (RFC 9112 2.2) -/
  | replaceWithSP
deriving DecidableEq, Repr

/- RFC 9112 §2.2, verbatim:

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.
-/

inductive WsAfterStartLine where
  /-- reject the message as invalid (RFC 9112 2.2) -/
  | reject
  /-- ignore each whitespace-preceded line until a proper field line or the end
  of the header section (RFC 9112 2.2) -/
  | ignore
deriving DecidableEq, Repr

/- RFC 9112 §5.2, verbatim:

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.

   A proxy or gateway that receives an obs-fold in a response message
   that is not within a "message/http" container MUST either discard the
   message and replace it with a 502 (Bad Gateway) response, preferably
   with a representation explaining that unacceptable line folding was
   received, or replace each received obs-fold with one or more SP
   octets prior to interpreting the field value or forwarding the
   message downstream.

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

inductive ObsFoldChoice where
  /-- server only: reject with 400 (RFC 9112 5.2) -/
  | reject
  /-- replace each obs-fold with one or more SP (RFC 9112 5.2) -/
  | replaceWithSP
deriving DecidableEq, Repr

/- RFC 9110 §5.5, verbatim:

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).
-/

inductive NulChoice where
  /-- reject the message (RFC 9110 5.5) -/
  | reject
  /-- replace each NUL with SP (RFC 9110 5.5) -/
  | replaceWithSP
deriving DecidableEq, Repr

/- RFC 9110 §5.5, verbatim:

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).
-/

inductive CtlChoice where
  /-- treat the field value as invalid (RFC 9110 5.5) -/
  | reject
  /-- retain the octet (RFC 9110 5.5 MAY) -/
  | retain
deriving DecidableEq, Repr

/- RFC 9112 §6.1, verbatim:

   A client MUST NOT send a request containing Transfer-Encoding unless
   it knows the server will handle HTTP/1.1 requests (or later minor
   revisions); such knowledge might be in the form of specific user
   configuration or by remembering the version of a prior received
   response.  A server MUST NOT send a response containing Transfer-
   Encoding unless the corresponding request indicates HTTP/1.1 (or
   later minor revisions).

   A server MAY reject a request that contains both Content-Length and
   Transfer-Encoding or process such a request in accordance with the
   Transfer-Encoding alone.  Regardless, the server MUST close the
   connection after responding to such a request to avoid the potential
   attacks.
-/

/- RFC 9112 §6.3, verbatim:

   3.  If a message is received with both a Transfer-Encoding and a
       Content-Length header field, the Transfer-Encoding overrides the
       Content-Length.  Such a message might indicate an attempt to
       perform request smuggling (Section 11.2) or response splitting
       (Section 11.1) and ought to be handled as an error.  An
       intermediary that chooses to forward the message MUST first
       remove the received Content-Length field and process the
       Transfer-Encoding (as described below) prior to forwarding the
       message downstream.
-/

inductive ClTeChoice where
  /-- handle as an error: server rejects (RFC 9112 6.1 MAY), client discards
  (RFC 9112 6.3 item 3 "ought to be handled as an error") -/
  | reject
  /-- frame by Transfer-Encoding alone (RFC 9112 6.1, 6.3 item 3) -/
  | useTransferEncoding
deriving DecidableEq, Repr

/- RFC 9112 §6.3, verbatim:

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.
-/

/- RFC 9110 §8.6, verbatim:

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

inductive RepeatedClChoice where
  /-- reject the message as invalid (RFC 9110 8.6): the unrecoverable error of
  RFC 9112 6.3 item 5 -/
  | reject
  /-- use the single decimal value (RFC 9112 6.3 item 5, RFC 9110 8.6) -/
  | accept
deriving DecidableEq, Repr

/- RFC 9112 §2.2, verbatim:

   A recipient MUST parse an HTTP message as a sequence of octets in an
   encoding that is a superset of US-ASCII [USASCII].  Parsing an HTTP
   message as a stream of Unicode characters, without regard for the
   specific encoding, creates security vulnerabilities due to the
   varying ways that string processing libraries handle invalid
   multibyte character sequences that contain the octet LF (%x0A).
   String-based parsers can only be safely used within protocol elements
   after the element has been extracted from the message, such as within
   a header field line value after message parsing has delineated the
   individual field lines.

   Although the line terminator for the start-line and fields is the
   sequence CRLF, a recipient MAY recognize a single LF as a line
   terminator and ignore any preceding CR.

   A sender MUST NOT generate a bare CR (a CR character not immediately
   followed by LF) within any protocol elements other than the content.
   A recipient of such a bare CR MUST consider that element to be
   invalid or replace each bare CR with SP before processing the element
   or forwarding the message.

   In the interest of robustness, a server that is expecting to receive
   and parse a request-line SHOULD ignore at least one empty line (CRLF)
   received prior to the request-line.

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.
-/

/- RFC 9112 §3, verbatim:

   Although the request-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the CRLF terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in request
   smuggling security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.2).
-/

/- RFC 9112 §4, verbatim:

   Although the status-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the line terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in response
   splitting security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.1).
-/

/- RFC 9112 §5.2, verbatim:

   Historically, HTTP/1.x field values could be extended over multiple
   lines by preceding each extra line with at least one space or
   horizontal tab (obs-fold).  This specification deprecates such line
   folding except within the "message/http" media type (Section 10.1).

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.

   A proxy or gateway that receives an obs-fold in a response message
   that is not within a "message/http" container MUST either discard the
   message and replace it with a 502 (Bad Gateway) response, preferably
   with a representation explaining that unacceptable line folding was
   received, or replace each received obs-fold with one or more SP
   octets prior to interpreting the field value or forwarding the
   message downstream.

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

/- RFC 9112 §6.3, verbatim:

   4.  If a Transfer-Encoding header field is present and the chunked
       transfer coding (Section 7.1) is the final encoding, the message
       body length is determined by reading and decoding the chunked
       data until the transfer coding indicates the data is complete.

       If a Transfer-Encoding header field is present in a response and
       the chunked transfer coding is not the final encoding, the
       message body length is determined by reading the connection until
       it is closed by the server.

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.
-/

/- RFC 9112 §9.2, verbatim:

   If a client receives data on a connection that doesn't have
   outstanding requests, the client MUST NOT consider that data to be a
   valid response; the client SHOULD close the connection, since message
   delimitation is now ambiguous, unless the data consists only of one
   or more CRLF (which can be discarded per Section 2.2).
-/

/- RFC 9112 §9.3, verbatim:

   A recipient determines whether a connection is persistent or not
   based on the protocol version and Connection header field
   (Section 7.6.1 of [HTTP]) in the most recently received message, if
   any:

   *  If the "close" connection option is present (Section 9.6), the
      connection will not persist after the current response; else,

   *  If the received protocol is HTTP/1.1 (or later), the connection
      will persist after the current response; else,

   *  If the received protocol is HTTP/1.0, the "keep-alive" connection
      option is present, either the recipient is not a proxy or the
      message is a response, and the recipient wishes to honor the
      HTTP/1.0 "keep-alive" mechanism, the connection will persist after
      the current response; otherwise,

   *  The connection will close after the current response.
-/

/- RFC 9112 §9.5, verbatim:

   A client sending a message body SHOULD monitor the network connection
   for an error response while it is transmitting the request.  If the
   client sees a response that indicates the server does not wish to
   receive the message body and is closing the connection, the client
   SHOULD immediately cease transmitting the body and close its side of
   the connection.
-/

/- RFC 9110 §15.5.14, verbatim:

   The 413 (Content Too Large) status code indicates that the server is
   refusing to process a request because the request content is larger
   than the server is willing or able to process.  The server MAY
   terminate the request, if the protocol version in use allows it;
   otherwise, the server MAY close the connection.

   If the condition is temporary, the server SHOULD generate a
   Retry-After header field to indicate that it is temporary and after
   what time the client MAY try again.
-/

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

/- RFC 9112 §2.1, verbatim:

   An HTTP/1.1 message consists of a start-line followed by a CRLF and a
   sequence of octets in a format similar to the Internet Message Format
   [RFC5322]: zero or more header field lines (collectively referred to
   as the "headers" or the "header section"), an empty line indicating
   the end of the header section, and an optional message body.
-/

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   Older HTTP/1.0 user agent implementations might send an extra CRLF
   after a POST request as a workaround for some early server
   applications that failed to read message body content that was not
   terminated by a line-ending.  An HTTP/1.1 user agent MUST NOT preface
   or follow a request with an extra CRLF.  If terminating the request
   message body with a line-ending is desired, then the user agent MUST
   count the terminating CRLF octets as part of the message body length.

   In the interest of robustness, a server that is expecting to receive
   and parse a request-line SHOULD ignore at least one empty line (CRLF)
   received prior to the request-line.
-/

/- RFC 9112 §3, verbatim:

   A request-line begins with a method token, followed by a single space
   (SP), the request-target, and another single space (SP), and ends
   with the protocol version.

     request-line   = method SP request-target SP HTTP-version

   Although the request-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the CRLF terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in request
   smuggling security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.2).

   HTTP does not place a predefined limit on the length of a request-
   line, as described in Section 2.3 of [HTTP].  A server that receives
   a method longer than any that it implements SHOULD respond with a 501
   (Not Implemented) status code.  A server that receives a request-
   target longer than any URI it wishes to parse MUST respond with a 414
   (URI Too Long) status code (see Section 15.5.15 of [HTTP]).

   Various ad hoc limitations on request-line length are found in
   practice.  It is RECOMMENDED that all HTTP senders and recipients
   support, at a minimum, request-line lengths of 8000 octets.
-/

/- RFC 9112 §5.2, verbatim:

   Historically, HTTP/1.x field values could be extended over multiple
   lines by preceding each extra line with at least one space or
   horizontal tab (obs-fold).  This specification deprecates such line
   folding except within the "message/http" media type (Section 10.1).

     obs-fold     = OWS CRLF RWS
                  ; obsolete line folding

   A sender MUST NOT generate a message that includes line folding
   (i.e., that has any field line value that contains a match to the
   obs-fold rule) unless the message is intended for packaging within
   the "message/http" media type.

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.

   A proxy or gateway that receives an obs-fold in a response message
   that is not within a "message/http" container MUST either discard the
   message and replace it with a 502 (Bad Gateway) response, preferably
   with a representation explaining that unacceptable line folding was
   received, or replace each received obs-fold with one or more SP
   octets prior to interpreting the field value or forwarding the
   message downstream.

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

/- RFC 9112 §7.1.1, verbatim:

   The chunked coding allows each chunk to include zero or more chunk
   extensions, immediately following the chunk-size, for the sake of
   supplying per-chunk metadata (such as a signature or hash), mid-
   message control information, or randomization of message body size.

   The chunked coding is specific to each connection and is likely to be
   removed or recoded by each recipient (including intermediaries)
   before any higher-level application would have a chance to inspect
   the extensions.  Hence, the use of chunk extensions is generally
   limited to specialized HTTP services such as "long polling" (where
   client and server can have shared expectations regarding the use of
   chunk extensions) or for padding within an end-to-end secured
   connection.

   A recipient MUST ignore unrecognized chunk extensions.  A server
   ought to limit the total length of chunk extensions received in a
   request to an amount reasonable for the services provided, in the
   same way that it applies length limitations and timeouts for other
   parts of a message, and generate an appropriate 4xx (Client Error)
   response if that amount is exceeded.
-/

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

/- RFC 9110 §5.5, verbatim:

   HTTP field values consist of a sequence of characters in a format
   defined by the field's grammar.  Each field's grammar is usually
   defined using ABNF ([RFC5234]).

     field-value    = *field-content
     field-content  = field-vchar
                      [ 1*( SP / HTAB / field-vchar ) field-vchar ]
     field-vchar    = VCHAR / obs-text
     obs-text       = %x80-FF

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.

   Field values are usually constrained to the range of US-ASCII
   characters [USASCII].  Fields needing a greater range of characters
   can use an encoding, such as the one defined in [RFC8187].
   Historically, HTTP allowed field content with text in the ISO-8859-1
   charset [ISO-8859-1], supporting other charsets only through use of
   [RFC2047] encoding.  Specifications for newly defined fields SHOULD
   limit their values to visible US-ASCII octets (VCHAR), SP, and HTAB.
   A recipient SHOULD treat other allowed octets in field content (i.e.,
   obs-text) as opaque data.

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).

   Fields that only anticipate a single member as the field value are
   referred to as "singleton fields".

   Fields that allow multiple members as the field value are referred to
   as "list-based fields".  The list operator extension of Section 5.6.1
   is used as a common notation for defining field values that can
   contain multiple members.

   Because commas (",") are used as the delimiter between members, they
   need to be treated with care if they are allowed as data within a
   member.  This is true for both list-based and singleton fields, since
   a singleton field might be erroneously sent with multiple members and
   detecting such errors improves interoperability.  Fields that expect
   to contain a comma within a member, such as within an HTTP-date or
   URI-reference element, ought to be defined with delimiters around
   that element to distinguish any comma within that data from potential
   list separators.

   For example, a textual date and a URI (either of which might contain
   a comma) could be safely carried in list-based field values like
   these:

   Example-URIs: "http://example.com/a.html,foo",
                 "http://without-a-comma.example.com/"
   Example-Dates: "Sat, 04 May 1996", "Wed, 14 Sep 2005"

   Note that double-quote delimiters are almost always used with the
   quoted-string production (Section 5.6.4); using a different syntax
   inside double-quotes will likely cause unnecessary confusion.

   Many fields (such as Content-Type, defined in Section 8.3) use a
   common syntax for parameters that allows both unquoted (token) and
   quoted (quoted-string) syntax for a parameter value (Section 5.6.6).
   Use of common syntax allows recipients to reuse existing parser
   components.  When allowing both forms, the meaning of a parameter
   value ought to be the same whether it was received as a token or a
   quoted string.

      |  *Note:* For defining field value syntax, this specification
      |  uses an ABNF rule named after the field name to define the
      |  allowed grammar for that field's value (after said value has
      |  been extracted from the underlying messaging syntax and
      |  multiple instances combined into a list).
-/

/- RFC 9110 §2.3, verbatim:

   A recipient SHOULD parse a received protocol element defensively,
   with only marginal expectations that the element will conform to its
   ABNF grammar and fit within a reasonable buffer size.

   HTTP does not have specific length limitations for many of its
   protocol elements because the lengths that might be appropriate will
   vary widely, depending on the deployment context and purpose of the
   implementation.  Hence, interoperability between senders and
   recipients depends on shared expectations regarding what is a
   reasonable length for each protocol element.  Furthermore, what is
   commonly understood to be a reasonable length for some protocol
   elements has changed over the course of the past three decades of
   HTTP use and is expected to continue changing in the future.

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.
-/

/-- Size limits a recipient is configured with (fixed for the endpoint, not per
message). A server holds all of them; a client's are the header section, trailer
section and field line limits it generates its requests within (RFC 9110 2.3,
`ClientSendCtx.ownLimits`, `ResponseWithin`), and the status-line length it
reads (`maxStatusLine`). -/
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
  /-- Longest status-line, without its CRLF, a client parses and processes. RFC
  9110 2.3 lets a recipient expect an element to "fit within a reasonable buffer
  size", as for the request-line (`maxMethod`, `maxTarget`); its MUST is for
  "lengths that are at least as long as the values that it generates for those
  same protocol elements in other messages", and a client generates no
  status-line. -/
  maxStatusLine : Nat
deriving DecidableEq, Repr

/-! ## Recipient line handling (RFC 9112 2.2, 5.2; RFC 9110 5.5) -/

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   A recipient MUST parse an HTTP message as a sequence of octets in an
   encoding that is a superset of US-ASCII [USASCII].  Parsing an HTTP
   message as a stream of Unicode characters, without regard for the
   specific encoding, creates security vulnerabilities due to the
   varying ways that string processing libraries handle invalid
   multibyte character sequences that contain the octet LF (%x0A).
   String-based parsers can only be safely used within protocol elements
   after the element has been extracted from the message, such as within
   a header field line value after message parsing has delineated the
   individual field lines.

   Although the line terminator for the start-line and fields is the
   sequence CRLF, a recipient MAY recognize a single LF as a line
   terminator and ignore any preceding CR.

   A sender MUST NOT generate a bare CR (a CR character not immediately
   followed by LF) within any protocol elements other than the content.
   A recipient of such a bare CR MUST consider that element to be
   invalid or replace each bare CR with SP before processing the element
   or forwarding the message.

   Older HTTP/1.0 user agent implementations might send an extra CRLF
   after a POST request as a workaround for some early server
   applications that failed to read message body content that was not
   terminated by a line-ending.  An HTTP/1.1 user agent MUST NOT preface
   or follow a request with an extra CRLF.  If terminating the request
   message body with a line-ending is desired, then the user agent MUST
   count the terminating CRLF octets as part of the message body length.

   In the interest of robustness, a server that is expecting to receive
   and parse a request-line SHOULD ignore at least one empty line (CRLF)
   received prior to the request-line.

   A sender MUST NOT send whitespace between the start-line and the
   first header field.

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.

   When a server listening only for HTTP request messages, or processing
   what appears from the start-line to be an HTTP request message,
   receives a sequence of octets that does not match the HTTP-message
   grammar aside from the robustness exceptions listed above, the server
   SHOULD respond with a 400 (Bad Request) response and close the
   connection.
-/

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

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   A recipient MUST parse an HTTP message as a sequence of octets in an
   encoding that is a superset of US-ASCII [USASCII].  Parsing an HTTP
   message as a stream of Unicode characters, without regard for the
   specific encoding, creates security vulnerabilities due to the
   varying ways that string processing libraries handle invalid
   multibyte character sequences that contain the octet LF (%x0A).
   String-based parsers can only be safely used within protocol elements
   after the element has been extracted from the message, such as within
   a header field line value after message parsing has delineated the
   individual field lines.

   Although the line terminator for the start-line and fields is the
   sequence CRLF, a recipient MAY recognize a single LF as a line
   terminator and ignore any preceding CR.

   A sender MUST NOT generate a bare CR (a CR character not immediately
   followed by LF) within any protocol elements other than the content.
   A recipient of such a bare CR MUST consider that element to be
   invalid or replace each bare CR with SP before processing the element
   or forwarding the message.

   Older HTTP/1.0 user agent implementations might send an extra CRLF
   after a POST request as a workaround for some early server
   applications that failed to read message body content that was not
   terminated by a line-ending.  An HTTP/1.1 user agent MUST NOT preface
   or follow a request with an extra CRLF.  If terminating the request
   message body with a line-ending is desired, then the user agent MUST
   count the terminating CRLF octets as part of the message body length.

   In the interest of robustness, a server that is expecting to receive
   and parse a request-line SHOULD ignore at least one empty line (CRLF)
   received prior to the request-line.

   A sender MUST NOT send whitespace between the start-line and the
   first header field.

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.

   When a server listening only for HTTP request messages, or processing
   what appears from the start-line to be an HTTP request message,
   receives a sequence of octets that does not match the HTTP-message
   grammar aside from the robustness exceptions listed above, the server
   SHOULD respond with a 400 (Bad Request) response and close the
   connection.
-/

/-- Bare-CR handling of one line (RFC 9112 2.2): with `reject` the line must hold
no CR; with `replaceWithSP` each CR becomes SP. -/
def NormCR (ch : Choices) (raw norm : Bytes) : Prop :=
  match ch.bareCR with
  | .reject => bCR ∉ raw ∧ norm = raw
  | .replaceWithSP => norm = raw.map (fun x => if x == bCR then bSP else x)

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   In the interest of robustness, a server that is expecting to receive
   and parse a request-line SHOULD ignore at least one empty line (CRLF)
   received prior to the request-line.

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.
-/

/- RFC 9112 §9.2, verbatim:

   HTTP/1.1 does not include a request identifier for associating a
   given request message with its corresponding one or more response
   messages.  Hence, it relies on the order of response arrival to
   correspond exactly to the order in which requests are made on the
   same connection.  More than one response message per request only
   occurs when one or more informational responses (1xx; see
   Section 15.2 of [HTTP]) precede a final response to the same request.

   A client that has more than one outstanding request on a connection
   MUST maintain a list of outstanding requests in the order sent and
   MUST associate each received response message on that connection to
   the first outstanding request that has not yet received a final (non-
   1xx) response.

   If a client receives data on a connection that doesn't have
   outstanding requests, the client MUST NOT consider that data to be a
   valid response; the client SHOULD close the connection, since message
   delimitation is now ambiguous, unless the data consists only of one
   or more CRLF (which can be discarded per Section 2.2).
-/

/-- How many empty lines the recipient ignores before a start-line: a server before
a request-line (RFC 9112 2.2), a client before a status-line (RFC 9112 9.2). -/
def Choices.emptyLinesBefore (ch : Choices) (isServer : Bool) : Nat :=
  if isServer then ch.emptyLinesBeforeRequest else ch.emptyLinesBeforeResponse

/- RFC 9112 §2.1, verbatim:

   An HTTP/1.1 message consists of a start-line followed by a CRLF and a
   sequence of octets in a format similar to the Internet Message Format
   [RFC5322]: zero or more header field lines (collectively referred to
   as the "headers" or the "header section"), an empty line indicating
   the end of the header section, and an optional message body.
-/

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.
-/

/- RFC 9112 §9.2, verbatim:

   HTTP/1.1 does not include a request identifier for associating a
   given request message with its corresponding one or more response
   messages.  Hence, it relies on the order of response arrival to
   correspond exactly to the order in which requests are made on the
   same connection.  More than one response message per request only
   occurs when one or more informational responses (1xx; see
   Section 15.2 of [HTTP]) precede a final response to the same request.

   A client that has more than one outstanding request on a connection
   MUST maintain a list of outstanding requests in the order sent and
   MUST associate each received response message on that connection to
   the first outstanding request that has not yet received a final (non-
   1xx) response.

   If a client receives data on a connection that doesn't have
   outstanding requests, the client MUST NOT consider that data to be a
   valid response; the client SHOULD close the connection, since message
   delimitation is now ambiguous, unless the data consists only of one
   or more CRLF (which can be discarded per Section 2.2).
-/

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

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   A recipient MUST parse an HTTP message as a sequence of octets in an
   encoding that is a superset of US-ASCII [USASCII].  Parsing an HTTP
   message as a stream of Unicode characters, without regard for the
   specific encoding, creates security vulnerabilities due to the
   varying ways that string processing libraries handle invalid
   multibyte character sequences that contain the octet LF (%x0A).
   String-based parsers can only be safely used within protocol elements
   after the element has been extracted from the message, such as within
   a header field line value after message parsing has delineated the
   individual field lines.

   Although the line terminator for the start-line and fields is the
   sequence CRLF, a recipient MAY recognize a single LF as a line
   terminator and ignore any preceding CR.

   A sender MUST NOT generate a bare CR (a CR character not immediately
   followed by LF) within any protocol elements other than the content.
   A recipient of such a bare CR MUST consider that element to be
   invalid or replace each bare CR with SP before processing the element
   or forwarding the message.

   Older HTTP/1.0 user agent implementations might send an extra CRLF
   after a POST request as a workaround for some early server
   applications that failed to read message body content that was not
   terminated by a line-ending.  An HTTP/1.1 user agent MUST NOT preface
   or follow a request with an extra CRLF.  If terminating the request
   message body with a line-ending is desired, then the user agent MUST
   count the terminating CRLF octets as part of the message body length.

   In the interest of robustness, a server that is expecting to receive
   and parse a request-line SHOULD ignore at least one empty line (CRLF)
   received prior to the request-line.

   A sender MUST NOT send whitespace between the start-line and the
   first header field.

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.

   When a server listening only for HTTP request messages, or processing
   what appears from the start-line to be an HTTP request message,
   receives a sequence of octets that does not match the HTTP-message
   grammar aside from the robustness exceptions listed above, the server
   SHOULD respond with a 400 (Bad Request) response and close the
   connection.
-/

/-- Leading empty request lines ignored under RFC 9112 2.2. -/
def dropEmptyLines (ch : Choices) : Nat → Bytes → Bytes
  | 0, s => s
  | n + 1, s =>
    if s.take 2 == CRLF then dropEmptyLines ch n (s.drop 2)
    else if ch.lfAlone && s.head? == some bLF then dropEmptyLines ch n (s.drop 1)
    else s

/- RFC 9112 §2.1, verbatim:

   An HTTP/1.1 message consists of a start-line followed by a CRLF and a
   sequence of octets in a format similar to the Internet Message Format
   [RFC5322]: zero or more header field lines (collectively referred to
   as the "headers" or the "header section"), an empty line indicating
   the end of the header section, and an optional message body.

     HTTP-message   = start-line CRLF
                      *( field-line CRLF )
                      CRLF
                      [ message-body ]

   A message can be either a request from client to server or a response
   from server to client.  Syntactically, the two types of messages
   differ only in the start-line, which is either a request-line (for
   requests) or a status-line (for responses), and in the algorithm for
   determining the length of the message body (Section 6).

     start-line     = request-line / status-line

   In theory, a client could receive requests and a server could receive
   responses, distinguishing them by their different start-line formats.
   In practice, servers are implemented to only expect a request (a
   response is interpreted as an unknown or invalid request method), and
   clients are implemented to only expect a response.

   HTTP makes use of some protocol elements similar to the Multipurpose
   Internet Mail Extensions (MIME) [RFC2045].  See Appendix B for the
   differences between HTTP and MIME messages.
-/

/-- RFC 9112 2.1: the field section begins after the request-line terminator.
An unfinished request-line has supplied no field-section octets yet. -/
def headFieldBytes (ch : Choices) (s : Bytes) : Bytes :=
  ((dropEmptyLines ch ch.emptyLinesBeforeRequest s).dropWhile (· != bLF)).drop 1

/- RFC 9112 §3, verbatim:

   A request-line begins with a method token, followed by a single space
   (SP), the request-target, and another single space (SP), and ends
   with the protocol version.

     request-line   = method SP request-target SP HTTP-version

   Although the request-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the CRLF terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in request
   smuggling security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.2).

   HTTP does not place a predefined limit on the length of a request-
   line, as described in Section 2.3 of [HTTP].  A server that receives
   a method longer than any that it implements SHOULD respond with a 501
   (Not Implemented) status code.  A server that receives a request-
   target longer than any URI it wishes to parse MUST respond with a 414
   (URI Too Long) status code (see Section 15.5.15 of [HTTP]).

   Various ad hoc limitations on request-line length are found in
   practice.  It is RECOMMENDED that all HTTP senders and recipients
   support, at a minimum, request-line lengths of 8000 octets.
-/

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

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

/- RFC 9112 §5.2, verbatim:

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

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

/- RFC 9112 §5.2, verbatim:

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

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

/- RFC 9112 §2.2, verbatim:

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.
-/

/-- Whitespace-preceded lines right after the start-line (RFC 9112 2.2): with
`reject` there may be none; with `ignore` they are dropped. -/
def DropLeadingWs (ch : Choices) (ls kept : List Bytes) : Prop :=
  ∃ pre, ls = pre ++ kept ∧ pre.all startsWs = true ∧
    (∀ r, kept.head? = some r → startsWs r = false) ∧
    (ch.wsAfterStartLine = .ignore ∨ pre = [])

/- RFC 9110 §5.5, verbatim:

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.
-/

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

/- RFC 9112 §5, verbatim:

   Each field line consists of a case-insensitive field name followed by
   a colon (":"), optional leading whitespace, the field line value, and
   optional trailing whitespace.

     field-line   = field-name ":" OWS field-value OWS

   Rules for parsing within field values are defined in Section 5.5 of
   [HTTP].  This section covers the generic syntax for header field
   inclusion within, and extraction from, HTTP/1.1 messages.
-/

/-- A logical field line as a recipient parses it: field-line with the value
taken by `RecvFieldValue` (RFC 9112 5, 5.1). -/
def RecvFieldLine (ch : Choices) (s : Bytes) (f : Field) : Prop :=
  ∃ w1 raw w2, s = f.name ++ [bColon] ++ w1 ++ raw ++ w2 ∧ fieldName f.name ∧ OWS w1 ∧ OWS w2 ∧
    (raw = [] ∨ (startsWs raw = false ∧ startsWs raw.reverse = false)) ∧
    RecvFieldValue ch raw f.value

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   A recipient MUST parse an HTTP message as a sequence of octets in an
   encoding that is a superset of US-ASCII [USASCII].  Parsing an HTTP
   message as a stream of Unicode characters, without regard for the
   specific encoding, creates security vulnerabilities due to the
   varying ways that string processing libraries handle invalid
   multibyte character sequences that contain the octet LF (%x0A).
   String-based parsers can only be safely used within protocol elements
   after the element has been extracted from the message, such as within
   a header field line value after message parsing has delineated the
   individual field lines.

   Although the line terminator for the start-line and fields is the
   sequence CRLF, a recipient MAY recognize a single LF as a line
   terminator and ignore any preceding CR.

   A sender MUST NOT generate a bare CR (a CR character not immediately
   followed by LF) within any protocol elements other than the content.
   A recipient of such a bare CR MUST consider that element to be
   invalid or replace each bare CR with SP before processing the element
   or forwarding the message.

   Older HTTP/1.0 user agent implementations might send an extra CRLF
   after a POST request as a workaround for some early server
   applications that failed to read message body content that was not
   terminated by a line-ending.  An HTTP/1.1 user agent MUST NOT preface
   or follow a request with an extra CRLF.  If terminating the request
   message body with a line-ending is desired, then the user agent MUST
   count the terminating CRLF octets as part of the message body length.

   In the interest of robustness, a server that is expecting to receive
   and parse a request-line SHOULD ignore at least one empty line (CRLF)
   received prior to the request-line.

   A sender MUST NOT send whitespace between the start-line and the
   first header field.

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.

   When a server listening only for HTTP request messages, or processing
   what appears from the start-line to be an HTTP request message,
   receives a sequence of octets that does not match the HTTP-message
   grammar aside from the robustness exceptions listed above, the server
   SHOULD respond with a 400 (Bad Request) response and close the
   connection.
-/

/- RFC 9112 §5, verbatim:

     field-line   = field-name ":" OWS field-value OWS
-/

/-- A field section (header or trailer) from its raw lines, under the choices:
bare CR, whitespace-preceded lines after the start-line (header only), obs-fold
(`allowFold`), then each logical line parsed. -/
def RecvFieldSection (ch : Choices) (afterStart : Bool) (allowFold : Bool)
    (raws : List Bytes) (fs : List Field) : Prop :=
  ∃ norms kept logical, Each2 (NormCR ch) raws norms ∧
    (if afterStart then DropLeadingWs ch norms kept else kept = norms) ∧
    Unfold allowFold kept logical ∧ Each2 (RecvFieldLine ch) logical fs

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

/-- `RecvFieldSection` with the physical lines that belong to field lines
(`kept`, after bare-CR handling and dropping whitespace-preceded lines after the
start-line) and the logical field lines after obs-fold replacement (`logical`)
exposed, for the size limits of RFC 9110 5.4. -/
def RecvFieldSectionL (ch : Choices) (afterStart : Bool) (allowFold : Bool)
    (raws : List Bytes) (kept logical : List Bytes) (fs : List Field) : Prop :=
  ∃ norms, Each2 (NormCR ch) raws norms ∧
    (if afterStart then DropLeadingWs ch norms kept else kept = norms) ∧
    Unfold allowFold kept logical ∧ Each2 (RecvFieldLine ch) logical fs

/- RFC 9110 §5.4, verbatim:

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).
-/

/-- RFC 9110 5.4: "A server that receives a request header field line, field
value, or set of fields larger than it wishes to process MUST respond with an
appropriate 4xx (Client Error) status code." Every field line as the server
processes it, the logical line after any obs-fold is replaced, is within the
limit, and so is each physical line that is part of a received field line. A
field value is part of its field line, so the line limit bounds it too. -/
def FieldLinesWithin (max : Nat) (kept logical : List Bytes) : Prop :=
  ∀ l ∈ kept ++ logical, l.length ≤ max

/- RFC 9112 §2.2, verbatim:

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.
-/

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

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

/- RFC 9112 §3, verbatim:

   Although the request-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the CRLF terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in request
   smuggling security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.2).
-/

/- RFC 9112 §4, verbatim:

   Although the status-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the line terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in response
   splitting security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.1).
-/

/-- Whitespace for lenient start-line parsing: SP, HTAB, VT, FF, or bare CR
(RFC 9112 3, 4). -/
def isLenientWs (x : Byte) : Bool := x == bSP || x == bHTAB || x == bVT || x == bFF || x == bCR

/- RFC 9112 §3, verbatim:

   Although the request-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the CRLF terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in request
   smuggling security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.2).
-/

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

/- RFC 9112 §3, verbatim:

   HTTP does not place a predefined limit on the length of a request-
   line, as described in Section 2.3 of [HTTP].  A server that receives
   a method longer than any that it implements SHOULD respond with a 501
   (Not Implemented) status code.  A server that receives a request-
   target longer than any URI it wishes to parse MUST respond with a 414
   (URI Too Long) status code (see Section 15.5.15 of [HTTP]).
-/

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

/- RFC 9112 §4, verbatim:

   The first line of a response message is the status-line, consisting
   of the protocol version, a space (SP), the status code, and another
   space and ending with an OPTIONAL textual phrase describing the
   status code.

     status-line = HTTP-version SP status-code SP [ reason-phrase ]

   Although the status-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the line terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in response
   splitting security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.1).

   The status-code element is a 3-digit integer code describing the
   result of the server's attempt to understand and satisfy the client's
   corresponding request.  A recipient parses and interprets the
   remainder of the response message in light of the semantics defined
   for that status code, if the status code is recognized by that
   recipient, or in accordance with the class of that status code when
   the specific code is unrecognized.

     status-code    = 3DIGIT

   HTTP's core status codes are defined in Section 15 of [HTTP], along
   with the classes of status codes, considerations for the definition
   of new status codes, and the IANA registry for collecting such
   definitions.

   The reason-phrase element exists for the sole purpose of providing a
   textual description associated with the numeric status code, mostly
   out of deference to earlier Internet application protocols that were
   more frequently used with interactive text clients.

     reason-phrase  = 1*( HTAB / SP / VCHAR / obs-text )

   A client SHOULD ignore the reason-phrase content because it is not a
   reliable channel for information (it might be translated for a given
   locale, overwritten by intermediaries, or discarded when the message
   is forwarded via other versions of HTTP).  A server MUST send the
   space that separates the status-code from the reason-phrase even when
   the reason-phrase is absent (i.e., the status-line would end with the
   space).
-/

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

/- RFC 9112 §6.3, verbatim:

   4.  If a Transfer-Encoding header field is present and the chunked
       transfer coding (Section 7.1) is the final encoding, the message
       body length is determined by reading and decoding the chunked
       data until the transfer coding indicates the data is complete.

       If a Transfer-Encoding header field is present in a response and
       the chunked transfer coding is not the final encoding, the
       message body length is determined by reading the connection until
       it is closed by the server.

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.

   Unless a transfer coding other than chunked has been applied, a
   client that sends a request containing a message body SHOULD use a
   valid Content-Length header field if the message body length is known
   in advance, rather than the chunked transfer coding, since some
   existing services respond to chunked with a 411 (Length Required)
   status code even though they understand the chunked transfer coding.
   This is typically because such services are implemented via a gateway
   that requires a content length in advance of being called, and the
   server is unable or unwilling to buffer the entire request before
   processing.
-/

/- RFC 9110 §7.8, verbatim:

   A client MAY send a list of protocol names in the Upgrade header
   field of a request to invite the server to switch to one or more of
   the named protocols, in order of descending preference, before
   sending the final response.  A server MAY ignore a received Upgrade
   header field if it wishes to continue using the current protocol on
   that connection.  Upgrade cannot be used to insist on a protocol
   change.

   Although protocol names are registered with a preferred case,
   recipients SHOULD use case-insensitive comparison when matching each
   protocol-name to supported protocols.

   The capabilities and nature of the application-level communication
   after the protocol change is entirely dependent upon the new
   protocol(s) chosen.  However, immediately after sending the 101
   (Switching Protocols) response, the server is expected to continue
   responding to the original request as if it had received its
   equivalent within the new protocol (i.e., the server still has an
   outstanding request to satisfy after the protocol has been changed,
   and is expected to do so without requiring the request to be
   repeated).

   [... data stream switches to websocket with an appropriate response
   (as defined by new protocol) to the "GET /hello" request ...]

   A client cannot begin using an upgraded protocol on the connection
   until it has completely sent the request message (i.e., the client
   can't change the protocol it is sending in the middle of a message).
   If a server receives both an Upgrade and an Expect header field with
   the "100-continue" expectation (Section 10.1.1), the server MUST send
   a 100 (Continue) response before sending a 101 (Switching Protocols)
   response.

   The Upgrade header field only applies to switching protocols on top
   of the existing connection; it cannot be used to switch the
   underlying connection (transport) protocol, nor to switch the
   existing communication to a different connection.  For those
   purposes, it is more appropriate to use a 3xx (Redirection) response
   (Section 15.4).

   This specification only defines the protocol name "HTTP" for use by
   the family of Hypertext Transfer Protocols, as defined by the HTTP
   version rules of Section 2.5 and future updates to this
   specification.  Additional protocol names ought to be registered
   using the registration procedure defined in Section 16.7.
-/

/- RFC 9110 §15.2.2, verbatim:

   The 101 (Switching Protocols) status code indicates that the server
   understands and is willing to comply with the client's request, via
   the Upgrade header field (Section 7.8), for a change in the
   application protocol being used on this connection.  The server MUST
   generate an Upgrade header field in the response that indicates which
   protocol(s) will be in effect after this response.

   It is assumed that the server will only agree to switch protocols
   when it is advantageous to do so.  For example, switching to a newer
   version of HTTP might be advantageous over older versions, and
   switching to a real-time, synchronous protocol might be advantageous
   when delivering resources that use such features.
-/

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

/- RFC 9112 §6.3, verbatim:

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.
-/

/- RFC 9112 §9.5, verbatim:

   A client or server that wishes to time out SHOULD issue a graceful
   close on the connection.  Implementations SHOULD constantly monitor
   open connections for a received closure signal and respond to it as
   appropriate, since prompt closure of both sides of a connection
   enables allocated system resources to be reclaimed.

   A client sending a message body SHOULD monitor the network connection
   for an error response while it is transmitting the request.  If the
   client sees a response that indicates the server does not wish to
   receive the message body and is closing the connection, the client
   SHOULD immediately cease transmitting the body and close its side of
   the connection.
-/

/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   Any Content-Length field value greater than or equal to zero is
   valid.  Since there is no predefined limit to the length of content,
   a recipient MUST anticipate potentially large decimal numerals and
   prevent parsing errors due to integer conversion overflows or
   precision loss due to integer conversion (Section 17.5).

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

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

/- RFC 9110 §8.6, verbatim:

     Content-Length = 1*DIGIT
-/

/-- Content-Length = 1*DIGIT (RFC 9110 8.6). -/
def contentLengthValue : Lang := repMin 1 DIGIT

/- RFC 9112 §6.3, verbatim:

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.
-/

/- RFC 9110 §8.6, verbatim:

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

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

/- RFC 9112 §6.3, verbatim:

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.
-/

/- RFC 9110 §8.6, verbatim:

     Content-Length = 1*DIGIT
-/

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

/- RFC 9112 §6.3, verbatim:

   2.  Any 2xx (Successful) response to a CONNECT request implies that
       the connection will become a tunnel immediately after the empty
       line that concludes the header fields.  A client MUST ignore any
       Content-Length or Transfer-Encoding header fields received in
       such a message.

   3.  If a message is received with both a Transfer-Encoding and a
       Content-Length header field, the Transfer-Encoding overrides the
       Content-Length.  Such a message might indicate an attempt to
       perform request smuggling (Section 11.2) or response splitting
       (Section 11.1) and ought to be handled as an error.  An
       intermediary that chooses to forward the message MUST first
       remove the received Content-Length field and process the
       Transfer-Encoding (as described below) prior to forwarding the
       message downstream.

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.

   6.  If a valid Content-Length header field is present without
       Transfer-Encoding, its decimal value defines the expected message
       body length in octets.  If the sender closes the connection or
       the recipient times out before the indicated number of octets are
       received, the recipient MUST consider the message to be
       incomplete and close the connection.

   A server MAY reject a request that contains a message body but not a
   Content-Length by responding with 411 (Length Required).

   Unless a transfer coding other than chunked has been applied, a
   client that sends a request containing a message body SHOULD use a
   valid Content-Length header field if the message body length is known
   in advance, rather than the chunked transfer coding, since some
   existing services respond to chunked with a 411 (Length Required)
   status code even though they understand the chunked transfer coding.
   This is typically because such services are implemented via a gateway
   that requires a content length in advance of being called, and the
   server is unable or unwilling to buffer the entire request before
   processing.
-/

/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MAY send a Content-Length header field in a response to a
   HEAD request (Section 9.3.2); a server MUST NOT send Content-Length
   in such a response unless its field value equals the decimal number
   of octets that would have been sent in the content of a response if
   the same request had used the GET method.

   A server MAY send a Content-Length header field in a 304 (Not
   Modified) response to a conditional GET request (Section 15.4.5); a
   server MUST NOT send Content-Length in such a response unless its
   field value equals the decimal number of octets that would have been
   sent in the content of a 200 (OK) response to the same request.

   A server MUST NOT send a Content-Length header field in any response
   with a status code of 1xx (Informational) or 204 (No Content).  A
   server MUST NOT send a Content-Length header field in any 2xx
   (Successful) response to a CONNECT request (Section 9.3.6).

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Any Content-Length field value greater than or equal to zero is
   valid.  Since there is no predefined limit to the length of content,
   a recipient MUST anticipate potentially large decimal numerals and
   prevent parsing errors due to integer conversion overflows or
   precision loss due to integer conversion (Section 17.5).

   Because Content-Length is used for message delimitation in HTTP/1.1,
   its field value can impact how the message is parsed by downstream
   recipients even when the immediate connection is not using HTTP/1.1.
   If the message is forwarded by a downstream intermediary, a Content-
   Length field value that is inconsistent with the received message
   framing might cause a security failure due to request smuggling or
   response splitting.

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/-- RFC 9110 8.6; RFC 9112 6.3: accepting repeated Content-Length values uses
one decimal field value, not the invalid list. No normalization is required
when framing ignores Content-Length (Transfer-Encoding, HEAD, 1xx, 204, 304,
or a successful CONNECT response). -/
def NeedsClNormalization (active : Prop) (fs : List Field) (n : Nat) : Prop :=
  active ∧ combinedValue fs (str "Transfer-Encoding") = none ∧
  ∃ v es, combinedValue fs (str "Content-Length") = some v ∧
    ¬ contentLengthValue v ∧ RecipientList contentLengthValue v es ∧ es ≠ [] ∧
    ∀ e ∈ es, decValue e = n

/- RFC 9110 §8.6, verbatim:

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Because Content-Length is used for message delimitation in HTTP/1.1,
   its field value can impact how the message is parsed by downstream
   recipients even when the immediate connection is not using HTTP/1.1.
   If the message is forwarded by a downstream intermediary, a Content-
   Length field value that is inconsistent with the received message
   framing might cause a security failure due to request smuggling or
   response splitting.

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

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

/- RFC 9112 §6.3, verbatim:

   The length of a message body is determined by one of the following
   (in order of precedence):

   2.  Any 2xx (Successful) response to a CONNECT request implies that
       the connection will become a tunnel immediately after the empty
       line that concludes the header fields.  A client MUST ignore any
       Content-Length or Transfer-Encoding header fields received in
       such a message.

   4.  If a Transfer-Encoding header field is present and the chunked
       transfer coding (Section 7.1) is the final encoding, the message
       body length is determined by reading and decoding the chunked
       data until the transfer coding indicates the data is complete.

       If a Transfer-Encoding header field is present in a response and
       the chunked transfer coding is not the final encoding, the
       message body length is determined by reading the connection until
       it is closed by the server.

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.

   6.  If a valid Content-Length header field is present without
       Transfer-Encoding, its decimal value defines the expected message
       body length in octets.  If the sender closes the connection or
       the recipient times out before the indicated number of octets are
       received, the recipient MUST consider the message to be
       incomplete and close the connection.
-/

/- RFC 9110 §9.3.6, verbatim:

   The CONNECT method requests that the recipient establish a tunnel to
   the destination origin server identified by the request target and,
   if successful, thereafter restrict its behavior to blind forwarding
   of data, in both directions, until the tunnel is closed.  Tunnels are
   commonly used to create an end-to-end virtual connection, through one
   or more proxies, which can then be secured using TLS (Transport Layer
   Security, [TLS13]).

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,

   CONNECT is intended for use in requests to a proxy.  The recipient
   can establish a tunnel either by directly connecting to the server
   identified by the request target or, if configured to use another
   proxy, by forwarding the CONNECT request to the next inbound proxy.
   An origin server MAY accept a CONNECT request, but most origin
   servers do not implement CONNECT.

   Any 2xx (Successful) response indicates that the sender (and all
   inbound proxies) will switch to tunnel mode immediately after the
   response header section; data received after that header section is
   from the server identified by the request target.  Any response other
   than a successful response indicates that the tunnel has not yet been
   formed.

   There are significant risks in establishing a tunnel to arbitrary
   servers, particularly when the destination is a well-known or
   reserved TCP port that is not intended for Web traffic.  For example,
   a CONNECT to "example.com:25" would suggest that the proxy connect to
   the reserved port for SMTP traffic; if allowed, that could trick the
   proxy into relaying spam email.  Proxies that support CONNECT SHOULD
   restrict its use to a limited set of known ports or a configurable
   list of safe request targets.

   A server MUST NOT send any Transfer-Encoding or Content-Length header
   fields in a 2xx (Successful) response to CONNECT.  A client MUST
   ignore any Content-Length or Transfer-Encoding header fields received
   in a successful response to CONNECT.
-/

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

/- RFC 9112 §7.1, verbatim:

   The chunked coding does not define any parameters.  Their presence
   SHOULD be treated as an error.
-/

/-- The chunked transfer coding does not define parameters; their presence SHOULD
be treated as an error (RFC 9112 7.1). -/
def chunkedHasParams (fields : List Field) : Prop :=
  ∃ tv tcs, combinedValue fields (str "Transfer-Encoding") = some tv ∧
    TransferEncodingValue tv tcs ∧ ∃ tc ∈ tcs, isChunked tc = true ∧ tc.params ≠ []

/- RFC 9112 §7.2, verbatim:

   compress (and x-compress)
      See Section 8.4.1.1 of [HTTP].

   The compression codings do not define any parameters.  The presence
   of parameters with any of these compression codings SHOULD be treated
   as an error.
-/

/-- The compression codings: "compress" (and "x-compress"), "deflate", "gzip"
(and "x-gzip") (RFC 9112 7.2). -/
def isCompressionCoding (tc : TransferCoding) : Bool :=
  ciEq tc.name (str "compress") || ciEq tc.name (str "x-compress") ||
    ciEq tc.name (str "deflate") || ciEq tc.name (str "gzip") || ciEq tc.name (str "x-gzip")

/- RFC 9112 §7.2, verbatim:

   The compression codings do not define any parameters.  The presence
   of parameters with any of these compression codings SHOULD be treated
   as an error.
-/

/-- "The compression codings do not define any parameters. The presence of
parameters with any of these compression codings SHOULD be treated as an error."
(RFC 9112 7.2) -/
def compressionHasParams (fields : List Field) : Prop :=
  ∃ tv tcs, combinedValue fields (str "Transfer-Encoding") = some tv ∧
    TransferEncodingValue tv tcs ∧ ∃ tc ∈ tcs, isCompressionCoding tc = true ∧ tc.params ≠ []

/-! ### The message body as a recipient reads it -/

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   A recipient MUST parse an HTTP message as a sequence of octets in an
   encoding that is a superset of US-ASCII [USASCII].  Parsing an HTTP
   message as a stream of Unicode characters, without regard for the
   specific encoding, creates security vulnerabilities due to the
   varying ways that string processing libraries handle invalid
   multibyte character sequences that contain the octet LF (%x0A).
   String-based parsers can only be safely used within protocol elements
   after the element has been extracted from the message, such as within
   a header field line value after message parsing has delineated the
   individual field lines.

   Although the line terminator for the start-line and fields is the
   sequence CRLF, a recipient MAY recognize a single LF as a line
   terminator and ignore any preceding CR.

   A sender MUST NOT generate a bare CR (a CR character not immediately
   followed by LF) within any protocol elements other than the content.
   A recipient of such a bare CR MUST consider that element to be
   invalid or replace each bare CR with SP before processing the element
   or forwarding the message.

   Older HTTP/1.0 user agent implementations might send an extra CRLF
   after a POST request as a workaround for some early server
   applications that failed to read message body content that was not
   terminated by a line-ending.  An HTTP/1.1 user agent MUST NOT preface
   or follow a request with an extra CRLF.  If terminating the request
   message body with a line-ending is desired, then the user agent MUST
   count the terminating CRLF octets as part of the message body length.

   In the interest of robustness, a server that is expecting to receive
   and parse a request-line SHOULD ignore at least one empty line (CRLF)
   received prior to the request-line.

   A sender MUST NOT send whitespace between the start-line and the
   first header field.

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.

   When a server listening only for HTTP request messages, or processing
   what appears from the start-line to be an HTTP request message,
   receives a sequence of octets that does not match the HTTP-message
   grammar aside from the robustness exceptions listed above, the server
   SHOULD respond with a 400 (Bad Request) response and close the
   connection.
-/

/- RFC 9112 §7.1, verbatim:

   The chunked transfer coding wraps content in order to transfer it as
   a series of chunks, each with its own size indicator, followed by an
   OPTIONAL trailer section containing trailer fields.  Chunked enables
   content streams of unknown size to be transferred as a sequence of
   length-delimited buffers, which enables the sender to retain
   connection persistence and the recipient to know when it has received
   the entire message.

     chunked-body   = *chunk
                      last-chunk
                      trailer-section
                      CRLF

     chunk          = chunk-size [ chunk-ext ] CRLF
                      chunk-data CRLF
     chunk-size     = 1*HEXDIG
     last-chunk     = 1*("0") [ chunk-ext ] CRLF

     chunk-data     = 1*OCTET ; a sequence of chunk-size octets

   The chunk-size field is a string of hex digits indicating the size of
   the chunk-data in octets.  The chunked transfer coding is complete
   when a chunk with a chunk-size of zero is received, possibly followed
   by a trailer section, and finally terminated by an empty line.

   A recipient MUST be able to parse and decode the chunked transfer
   coding.

   HTTP/1.1 does not define any means to limit the size of a chunked
   response such that an intermediary can be assured of buffering the
   entire response.  Additionally, very large chunk sizes may cause
   overflows or loss of precision if their values are not represented
   accurately in a receiving implementation.  Therefore, recipients MUST
   anticipate potentially large hexadecimal numerals and prevent parsing
   errors due to integer conversion overflows or precision loss due to
   integer representation.

   The chunked coding does not define any parameters.  Their presence
   SHOULD be treated as an error.
-/

/-- One chunk as a recipient reads it: the size line through bare-CR handling,
BWS allowed (RFC 9112 2.2, 7.1, 7.1.1). -/
def RecvChunk (ch : Choices) (s : Bytes) (c : Chunk) : Prop :=
  ∃ raw line, s = raw ++ CRLF ++ c.data ++ CRLF ∧ bLF ∉ raw ∧ NormCR ch raw line ∧
    ChunkSizeLine BWS line c.data.length c.exts ∧ c.data ≠ []

/- RFC 9112 §7.1, verbatim:

   The chunked transfer coding wraps content in order to transfer it as
   a series of chunks, each with its own size indicator, followed by an
   OPTIONAL trailer section containing trailer fields.  Chunked enables
   content streams of unknown size to be transferred as a sequence of
   length-delimited buffers, which enables the sender to retain
   connection persistence and the recipient to know when it has received
   the entire message.

   The chunk-size field is a string of hex digits indicating the size of
   the chunk-data in octets.  The chunked transfer coding is complete
   when a chunk with a chunk-size of zero is received, possibly followed
   by a trailer section, and finally terminated by an empty line.
-/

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

/- RFC 9112 §7.1, verbatim:

   The chunked transfer coding wraps content in order to transfer it as
   a series of chunks, each with its own size indicator, followed by an
   OPTIONAL trailer section containing trailer fields.  Chunked enables
   content streams of unknown size to be transferred as a sequence of
   length-delimited buffers, which enables the sender to retain
   connection persistence and the recipient to know when it has received
   the entire message.

   The chunk-size field is a string of hex digits indicating the size of
   the chunk-data in octets.  The chunked transfer coding is complete
   when a chunk with a chunk-size of zero is received, possibly followed
   by a trailer section, and finally terminated by an empty line.
-/

/-- The raw trailer lines of a chunked body at the start of `s` (RFC 9112 7.1,
7.1.2), before obs-fold handling. -/
def ChunkedTrailerLines (ch : Choices) (s : Bytes) (tlines : List Bytes) : Prop :=
  ∃ parts chunks lastRaw lastLine exts tsect endT rest,
    s = concat parts ++ lastRaw ++ CRLF ++ tsect ++ endT ++ rest ∧
    Each2 (RecvChunk ch) parts chunks ∧
    bLF ∉ lastRaw ∧ NormCR ch lastRaw lastLine ∧ LastChunkLine BWS lastLine exts ∧
    Lines ch tsect tlines ∧ LineEnd ch [] endT

/- RFC 9112 §7.1.2, verbatim:

   A trailer section allows the sender to include additional fields at
   the end of a chunked message in order to supply metadata that might
   be dynamically generated while the content is sent, such as a message
   integrity check, digital signature, or post-processing status.  The
   proper use and limitations of trailer fields are defined in
   Section 6.5 of [HTTP].

     trailer-section   = *( field-line CRLF )

   A recipient that removes the chunked coding from a message MAY
   selectively retain or discard the received trailer fields.  A
   recipient that retains a received trailer field MUST either store/
   forward the trailer field separately from the received header fields
   or merge the received trailer field into the header section.  A
   recipient MUST NOT merge a received trailer field into the header
   section unless its corresponding header field definition explicitly
   permits and instructs how the trailer field value can be safely
   merged.
-/

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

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

/- RFC 9112 §7.1, verbatim:

   The chunked transfer coding wraps content in order to transfer it as
   a series of chunks, each with its own size indicator, followed by an
   OPTIONAL trailer section containing trailer fields.  Chunked enables
   content streams of unknown size to be transferred as a sequence of
   length-delimited buffers, which enables the sender to retain
   connection persistence and the recipient to know when it has received
   the entire message.

   The chunk-size field is a string of hex digits indicating the size of
   the chunk-data in octets.  The chunked transfer coding is complete
   when a chunk with a chunk-size of zero is received, possibly followed
   by a trailer section, and finally terminated by an empty line.

   A recipient MUST be able to parse and decode the chunked transfer
   coding.

   The chunked coding does not define any parameters.  Their presence
   SHOULD be treated as an error.
-/

/- RFC 9112 §8, verbatim:

   A client that receives an incomplete response message, which can
   occur when a connection is closed prematurely or when decoding a
   supposedly chunked transfer coding fails, MUST record the message as
   incomplete.  Cache requirements for incomplete responses are defined
   in Section 3.3 of [CACHING].
-/

/-- The chunked body is malformed: no extension of the bytes received starts with a
chunked body (RFC 9112 7.1; for a client this is "decoding a supposedly chunked
transfer coding fails", RFC 9112 8). -/
def ChunkedBroken (ch : Choices) (allowFold : Bool) (s : Bytes) : Prop :=
  ¬ ∃ ext cb rest tlen, RecvChunked ch allowFold (s ++ ext) cb rest tlen

/- RFC 9112 §8, verbatim:

   A message body that uses the chunked transfer coding is incomplete if
   the zero-sized chunk that terminates the encoding has not been
   received.  A message that uses a valid Content-Length is incomplete
   if the size of the message body received (in octets) is less than the
   value given by Content-Length.  A response that has neither chunked
   transfer coding nor Content-Length is terminated by closure of the
   connection and, if the header section was received intact, is
   considered complete unless an error was indicated by the underlying
   connection (e.g., an "incomplete close" in TLS would leave the
   response incomplete, as described in Section 9.8).
-/

/- RFC 9112 §9.8, verbatim:

   TLS uses an exchange of closure alerts prior to (non-error)
   connection closure to provide secure connection closure; see
   Section 6.1 of [TLS13].  When a valid closure alert is received, an
   implementation can be assured that no further data will be received
   on that connection.

   When an implementation knows that it has sent or received all the
   message data that it cares about, typically by detecting HTTP message
   boundaries, it might generate an "incomplete close" by sending a
   closure alert and then closing the connection without waiting to
   receive the corresponding closure alert from its peer.

   An incomplete close does not call into question the security of the
   data already received, but it could indicate that subsequent data
   might have been truncated.  As TLS is not directly aware of HTTP
   message framing, it is necessary to examine the HTTP data itself to
   determine whether messages are complete.  Handling of incomplete
   messages is defined in Section 8.

   When encountering an incomplete close, a client SHOULD treat as
   completed all requests for which it has received either

   A response that has neither chunked transfer coding nor Content-
   Length is complete only if a valid closure alert has been received.
   Treating an incomplete message as complete could expose
   implementations to attack.

   Clients MUST send a closure alert before closing the connection.
   Clients that do not expect to receive any more data MAY choose not to
   wait for the server's closure alert and simply close the connection,
   thus generating an incomplete close on the server side.

   Servers MUST attempt to initiate an exchange of closure alerts with
   the client before closing the connection.  Servers MAY close the
   connection after sending the closure alert, thus generating an
   incomplete close on the client side.
-/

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

/- RFC 9112 §8, verbatim:

   A message body that uses the chunked transfer coding is incomplete if
   the zero-sized chunk that terminates the encoding has not been
   received.  A message that uses a valid Content-Length is incomplete
   if the size of the message body received (in octets) is less than the
   value given by Content-Length.  A response that has neither chunked
   transfer coding nor Content-Length is terminated by closure of the
   connection and, if the header section was received intact, is
   considered complete unless an error was indicated by the underlying
   connection (e.g., an "incomplete close" in TLS would leave the
   response incomplete, as described in Section 9.8).
-/

/- RFC 9112 §9.8, verbatim:

   A response that has neither chunked transfer coding nor Content-
   Length is complete only if a valid closure alert has been received.
   Treating an incomplete message as complete could expose
   implementations to attack.
-/

/-- Reading a body of the given kind from the bytes after the header section:
`content` is the body after removing the chunked coding, `trailers` the trailer
fields, `after` what the connection carries next (`none`: the body ran until the
close), `tlen` the size of the trailer section. `conn` says whether and how the
connection ended after these bytes. A body delimited by the close is complete
only after a close with no error from the layer below: RFC 9112 8, "if the
header section was received intact, is considered complete unless an error was
indicated by the underlying connection", and RFC 9112 9.8, "A response that has
neither chunked transfer coding nor Content-Length is complete only if a valid
closure alert has been received." A body framed by Content-Length or chunked is complete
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

/- RFC 9112 §3.2.2, verbatim:

   When a proxy receives a request with an absolute-form of request-
   target, the proxy MUST ignore the received Host header field (if any)
   and instead replace it with the host information of the request-
   target.  A proxy that forwards such a request MUST generate a new
   Host field value based on the received request-target rather than
   forward the received Host field value.

   When an origin server receives a request with an absolute-form of
   request-target, the origin server MUST ignore the received Host
   header field (if any) and instead use the host information of the
   request-target.  Note that if the request-target does not have an
   authority component, an empty Host header field will be sent in this
   case.
-/

/- RFC 9112 §6.1, verbatim:

   The Transfer-Encoding header field lists the transfer coding names
   corresponding to the sequence of transfer codings that have been (or
   will be) applied to the content in order to form the message body.
   Transfer codings are defined in Section 7.

   A recipient MUST be able to parse the chunked transfer coding
   (Section 7.1) because it plays a crucial role in framing messages
   when the content size is not known in advance.  A sender MUST NOT
   apply the chunked transfer coding more than once to a message body
   (i.e., chunking an already chunked message is not allowed).  If any
   transfer coding other than chunked is applied to a request's content,
   the sender MUST apply chunked as the final transfer coding to ensure
   that the message is properly framed.  If any transfer coding other
   than chunked is applied to a response's content, the sender MUST
   either apply chunked as the final transfer coding or terminate the
   message by closing the connection.

   indicates that the content has been compressed using the gzip coding
   and then chunked using the chunked coding while forming the message
   body.

   Unlike Content-Encoding (Section 8.4.1 of [HTTP]), Transfer-Encoding
   is a property of the message, not of the representation.  Any
   recipient along the request/response chain MAY decode the received
   transfer coding(s) or apply additional transfer coding(s) to the
   message body, assuming that corresponding changes are made to the
   Transfer-Encoding field value.  Additional information about the
   encoding parameters can be provided by other header fields not
   defined by this specification.

   Transfer-Encoding MAY be sent in a response to a HEAD request or in a
   304 (Not Modified) response (Section 15.4.5 of [HTTP]) to a GET
   request, neither of which includes a message body, to indicate that
   the origin server would have applied a transfer coding to the message
   body if the request had been an unconditional GET.  This indication
   is not required, however, because any recipient on the response chain
   (including the origin server) can remove transfer codings when they
   are not needed.

   Transfer-Encoding was added in HTTP/1.1.  It is generally assumed
   that implementations advertising only HTTP/1.0 support will not
   understand how to process transfer-encoded content, and that an
   HTTP/1.0 message received with a Transfer-Encoding is likely to have
   been forwarded without proper handling of the chunked transfer coding
   in transit.
-/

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

/- RFC 9110 §7.6.1, verbatim:

   Connection options are case-insensitive.
-/

/-- Connection options of a message, from its combined Connection field value
(RFC 9110 7.6.1; options are case-insensitive). -/
def hasConnectionOption (fields : List Field) (opt : Bytes) : Prop :=
  ∃ v opts, combinedValue fields (str "Connection") = some v ∧ ConnectionValue v opts ∧
    ∃ o ∈ opts, ciEq o opt = true

/- RFC 9110 §7.2, verbatim:

     Host = uri-host [ ":" port ] ; Section 4
-/

/-- Host = uri-host [ ":" port ] (RFC 9110 7.2). -/
def hostValue : Lang := cat host (opt (cat (lit [bColon]) port))

/- RFC 9112 §3.2, verbatim:

   The request-target identifies the target resource upon which to apply
   the request.  The client derives a request-target from its desired
   target URI.  There are four distinct formats for the request-target,
   depending on both the method being requested and whether the request
   is to a proxy.

     request-target = origin-form
                    / absolute-form
                    / authority-form
                    / asterisk-form

   No whitespace is allowed in the request-target.  Unfortunately, some
   user agents fail to properly encode or exclude whitespace found in
   hypertext references, resulting in those disallowed characters being
   sent as the request-target in a malformed request-line.

   Recipients of an invalid request-line SHOULD respond with either a
   400 (Bad Request) error or a 301 (Moved Permanently) redirect with
   the request-target properly encoded.  A recipient SHOULD NOT attempt
   to autocorrect and then process the request without a redirect, since
   the invalid request-line might be deliberately crafted to bypass
   security filters along the request chain.

   A client MUST send a Host header field (Section 7.2 of [HTTP]) in all
   HTTP/1.1 request messages.  If the target URI includes an authority
   component, then a client MUST send a field value for Host that is
   identical to that authority component, excluding any userinfo
   subcomponent and its "@" delimiter (Section 4.2 of [HTTP]).  If the
   authority component is missing or undefined for the target URI, then
   a client MUST send a Host header field with an empty field value.

   A server MUST respond with a 400 (Bad Request) status code to any
   HTTP/1.1 request message that lacks a Host header field and to any
   request message that contains more than one Host header field line or
   a Host header field with an invalid field value.
-/

/-- The Host rules a server enforces (RFC 9112 3.2): an HTTP/1.1 request has a
Host field; no request has more than one Host field line; the Host value is
valid. -/
def HostOk (version : Version) (fields : List Field) : Prop :=
  (version.atLeast11 = true → countOf fields (str "Host") ≥ 1) ∧
  countOf fields (str "Host") ≤ 1 ∧
  (∀ v ∈ valuesOf fields (str "Host"), hostValue v)

/- RFC 9112 §3.2, verbatim:

   A client MUST send a Host header field (Section 7.2 of [HTTP]) in all
   HTTP/1.1 request messages.  If the target URI includes an authority
   component, then a client MUST send a field value for Host that is
   identical to that authority component, excluding any userinfo
   subcomponent and its "@" delimiter (Section 4.2 of [HTTP]).  If the
   authority component is missing or undefined for the target URI, then
   a client MUST send a Host header field with an empty field value.
-/

/-- An authority without its userinfo and "@" (RFC 9112 3.2, 3.2.2). -/
def Authority.withoutUserinfo (a : Authority) : Bytes := ({ a with userinfo := none } : Authority).render

/- RFC 9112 §3.2, verbatim:

   A client MUST send a Host header field (Section 7.2 of [HTTP]) in all
   HTTP/1.1 request messages.  If the target URI includes an authority
   component, then a client MUST send a field value for Host that is
   identical to that authority component, excluding any userinfo
   subcomponent and its "@" delimiter (Section 4.2 of [HTTP]).  If the
   authority component is missing or undefined for the target URI, then
   a client MUST send a Host header field with an empty field value.
-/

/-- The host information of a URI: its authority without userinfo, or empty when
it has no authority (RFC 9112 3.2, 3.2.2). -/
def AbsUri.hostInfo (u : AbsUri) : Bytes := (u.authority.map Authority.withoutUserinfo).getD []

/- RFC 9112 §3.2.2, verbatim:

   When an origin server receives a request with an absolute-form of
   request-target, the origin server MUST ignore the received Host
   header field (if any) and instead use the host information of the
   request-target.  Note that if the request-target does not have an
   authority component, an empty Host header field will be sent in this
   case.
-/

/-- The host information an origin server uses for a request (RFC 9112 3.2.2):
"When an origin server receives a request with an absolute-form of
request-target, the origin server MUST ignore the received Host header field
(if any) and instead use the host information of the request-target."
Otherwise the Host field. -/
def hostInfoOf : Target → List Field → Option Bytes
  | .absolute u, _ => some u.hostInfo
  | _, fs => (valuesOf fs (str "Host")).head?

/- RFC 9112 §3.3, verbatim:

   Otherwise, the server reconstructs the target URI from the connection
   context and various parts of the request message in order to identify
   the target resource (Section 7.1 of [HTTP]):

   *  If the server's configuration provides for a fixed URI scheme, or
      a scheme is provided by a trusted outbound gateway, that scheme is
      used for the target URI.  This is common in large-scale
      deployments because a gateway server will receive the client's
      connection context and replace that with their own connection to
      the inbound server.  Otherwise, if the request is received over a
      secured connection, the target URI's scheme is "https"; if not,
      the scheme is "http".

   *  If the request-target is in authority-form, the target URI's
      authority component is the request-target.  Otherwise, the target
      URI's authority component is the field value of the Host header
      field.  If there is no Host header field or if its field value is
      empty or invalid, the target URI's authority component is empty.

   *  If the request-target is in authority-form or asterisk-form, the
      target URI's combined path and query component is empty.
      Otherwise, the target URI's combined path and query component is
      the request-target.

   *  The components of a reconstructed target URI, once determined as
      above, can be recombined into absolute-URI form by concatenating
      the scheme, "://", authority, and combined path and query
      component.
-/

/- RFC 9110 §4.2.2, verbatim:

   The "https" URI scheme is hereby defined for minting identifiers
   within the hierarchical namespace governed by a potential origin
   server listening for TCP connections on a given port and capable of
   establishing a TLS ([TLS13]) connection that has been secured for
   HTTP communication.  In this context, "secured" specifically means
   that the server has been authenticated as acting on behalf of the
   identified authority and all HTTP communication with that server has
   confidentiality and integrity protection that is acceptable to both
   client and server.

   The origin server for an "https" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 443 (the reserved port
   for HTTP over TLS) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.3.

   The hierarchical path component and optional query component identify
   the target resource within that origin server's namespace.

   Resources made available via the "https" scheme have no shared
   identity with the "http" scheme.  They are distinct origins with
   separate namespaces.  However, extensions to HTTP that are defined as
   applying to all origins with the same host, such as the Cookie
   protocol [COOKIE], allow information set by one service to impact
   communication with other services within a matching group of host
   domains.  Such extensions ought to be designed with great care to
   prevent information obtained from a secured connection being
   inadvertently exchanged within an unsecured context.
-/

/- RFC 9110 §7.4, verbatim:

   Unless the connection is from a trusted gateway, an origin server
   MUST reject a request if any scheme-specific requirements for the
   target URI are not met.  In particular, a request for an "https"
   resource MUST be rejected unless it has been received over a
   connection that has been secured via a certificate valid for that
   target URI's origin, as defined by Section 4.2.2.
-/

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

/- RFC 9112 §3.3, verbatim:

   Otherwise, the server reconstructs the target URI from the connection
   context and various parts of the request message in order to identify
   the target resource (Section 7.1 of [HTTP]):

   *  If the server's configuration provides for a fixed URI scheme, or
      a scheme is provided by a trusted outbound gateway, that scheme is
      used for the target URI.  This is common in large-scale
      deployments because a gateway server will receive the client's
      connection context and replace that with their own connection to
      the inbound server.  Otherwise, if the request is received over a
      secured connection, the target URI's scheme is "https"; if not,
      the scheme is "http".

   *  If the request-target is in authority-form, the target URI's
      authority component is the request-target.  Otherwise, the target
      URI's authority component is the field value of the Host header
      field.  If there is no Host header field or if its field value is
      empty or invalid, the target URI's authority component is empty.

   *  If the request-target is in authority-form or asterisk-form, the
      target URI's combined path and query component is empty.
      Otherwise, the target URI's combined path and query component is
      the request-target.

   *  The components of a reconstructed target URI, once determined as
      above, can be recombined into absolute-URI form by concatenating
      the scheme, "://", authority, and combined path and query
      component.

   If the target URI's authority component is empty and its URI scheme
   requires a non-empty authority (as is the case for "http" and
   "https"), the server can reject the request or determine whether a
   configured default applies that is consistent with the incoming
   connection's context.  Context might include connection details like
   address and port, what security has been applied, and locally defined
   information specific to that server's configuration.  An empty
   authority is replaced with the configured default before further
   processing of the request.
-/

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

/- RFC 9112 §9.3, verbatim:

   A recipient determines whether a connection is persistent or not
   based on the protocol version and Connection header field
   (Section 7.6.1 of [HTTP]) in the most recently received message, if
   any:

   *  If the "close" connection option is present (Section 9.6), the
      connection will not persist after the current response; else,

   *  If the received protocol is HTTP/1.1 (or later), the connection
      will persist after the current response; else,

   *  If the received protocol is HTTP/1.0, the "keep-alive" connection
      option is present, either the recipient is not a proxy or the
      message is a response, and the recipient wishes to honor the
      HTTP/1.0 "keep-alive" mechanism, the connection will persist after
      the current response; otherwise,

   *  The connection will close after the current response.

   A client MAY send additional requests on a persistent connection
   until it sends or receives a "close" connection option or receives an
   HTTP/1.0 response without a "keep-alive" connection option.

   A proxy server MUST NOT maintain a persistent connection with an
   HTTP/1.0 client (see Appendix C.2.2 for information and discussion of
   the problems with the Keep-Alive header field implemented by many
   HTTP/1.0 clients).
-/

/-- The connection persists after this message (RFC 9112 9.3), from the recipient's
point of view, for a recipient that is not a proxy. -/
def persists (ch : Choices) (version : Version) (fields : List Field) : Prop :=
  ¬ hasConnectionOption fields (str "close") ∧
  (version.atLeast11 = true ∨
   (version = http10 ∧ hasConnectionOption fields (str "keep-alive") ∧ ch.honorKeepAlive = true))

/- RFC 9112 §6.1, verbatim:

   A server MAY reject a request that contains both Content-Length and
   Transfer-Encoding or process such a request in accordance with the
   Transfer-Encoding alone.  Regardless, the server MUST close the
   connection after responding to such a request to avoid the potential
   attacks.
-/

/-- RFC 9112 6.1, the two framing rules that end the connection after a message
(`request`: the message is a request):

    A server MAY reject a request that contains both Content-Length and
    Transfer-Encoding or process such a request in accordance with the
    Transfer-Encoding alone.  Regardless, the server MUST close the
    connection after responding to such a request to avoid the potential
    attacks.

    A server or client that receives an HTTP/1.0 message containing a
    Transfer-Encoding header field MUST treat the message as if the
    framing is faulty, even if a Content-Length is present, and close the
    connection after processing the message.

The first applies to requests only; the second to requests and responses. -/
def framingForbidsReuse (request : Bool) (version : Version) (fields : List Field) : Prop :=
  (request = true ∧ countOf fields (str "Content-Length") > 0 ∧
    countOf fields (str "Transfer-Encoding") > 0) ∨
  (version = http10 ∧ countOf fields (str "Transfer-Encoding") > 0)

instance (request : Bool) (version : Version) (fields : List Field) :
    Decidable (framingForbidsReuse request version fields) := by
  unfold framingForbidsReuse; infer_instance

/- RFC 9112 §6.1, verbatim:

   A client MUST NOT send a request containing Transfer-Encoding unless
   it knows the server will handle HTTP/1.1 requests (or later minor
   revisions); such knowledge might be in the form of specific user
   configuration or by remembering the version of a prior received
   response.  A server MUST NOT send a response containing Transfer-
   Encoding unless the corresponding request indicates HTTP/1.1 (or
   later minor revisions).

   Early implementations of Transfer-Encoding would occasionally send
   both a chunked transfer coding for message framing and an estimated
   Content-Length header field for use by progress bars.  This is why
   Transfer-Encoding is defined as overriding Content-Length, as opposed
   to them being mutually incompatible.  Unfortunately, forwarding such
   a message can lead to vulnerabilities regarding request smuggling
   (Section 11.2) or response splitting (Section 11.1) attacks if any
   downstream recipient fails to parse the message according to this
   specification, particularly when a downstream recipient only
   implements HTTP/1.0.

   A server MAY reject a request that contains both Content-Length and
   Transfer-Encoding or process such a request in accordance with the
   Transfer-Encoding alone.  Regardless, the server MUST close the
   connection after responding to such a request to avoid the potential
   attacks.

   A server or client that receives an HTTP/1.0 message containing a
   Transfer-Encoding header field MUST treat the message as if the
   framing is faulty, even if a Content-Length is present, and close the
   connection after processing the message.  The message sender might
   have retained a portion of the message, in buffer, that could be
   misinterpreted by further use of the connection.
-/

/- RFC 9112 §9.3, verbatim:

   A recipient determines whether a connection is persistent or not
   based on the protocol version and Connection header field
   (Section 7.6.1 of [HTTP]) in the most recently received message, if
   any:

   *  If the "close" connection option is present (Section 9.6), the
      connection will not persist after the current response; else,

   *  If the received protocol is HTTP/1.1 (or later), the connection
      will persist after the current response; else,

   *  If the received protocol is HTTP/1.0, the "keep-alive" connection
      option is present, either the recipient is not a proxy or the
      message is a response, and the recipient wishes to honor the
      HTTP/1.0 "keep-alive" mechanism, the connection will persist after
      the current response; otherwise,

   *  The connection will close after the current response.
-/

/- RFC 9112 §9.6, verbatim:

   The "close" connection option is defined as a signal that the sender
   will close this connection after completion of the response.  A
   sender SHOULD send a Connection header field (Section 7.6.1 of
   [HTTP]) containing the "close" connection option when it intends to
   close a connection.  For example,

   Connection: close

   as a request header field indicates that this is the last request
   that the client will send on this connection, while in a response,
   the same field indicates that the server is going to close this
   connection after the response message is complete.

   Note that the field name "Close" is reserved, since using that name
   as a header field might conflict with the "close" connection option.

   A client that sends a "close" connection option MUST NOT send further
   requests on that connection (after the one containing the "close")
   and MUST close the connection after reading the final response
   message corresponding to this request.

   A server that receives a "close" connection option MUST initiate
   closure of the connection (see below) after it sends the final
   response to the request that contained the "close" connection option.
   The server SHOULD send a "close" connection option in its final
   response on that connection.  The server MUST NOT process any further
   requests received on that connection.

   A server that sends a "close" connection option MUST initiate closure
   of the connection (see below) after it sends the response containing
   the "close" connection option.  The server MUST NOT process any
   further requests received on that connection.

   A client that receives a "close" connection option MUST cease sending
   requests on that connection and close the connection after reading
   the response message containing the "close" connection option; if
   additional pipelined requests had been sent on the connection, the
   client SHOULD NOT assume that they will be processed by the server.

   If a server performs an immediate close of a TCP connection, there is
   a significant risk that the client will not be able to read the last
   HTTP response.  If the server receives additional data from the
   client on a fully closed connection, such as another request sent by
   the client before receiving the server's response, the server's TCP
   stack will send a reset packet to the client; unfortunately, the
   reset packet might erase the client's unacknowledged input buffers
   before they can be read and interpreted by the client's HTTP parser.

   To avoid the TCP reset problem, servers typically close a connection
   in stages.  First, the server performs a half-close by closing only
   the write side of the read/write connection.  The server then
   continues to read from the connection until it receives a
   corresponding close by the client, or until the server is reasonably
   certain that its own TCP stack has received the client's
   acknowledgement of the packet(s) containing the server's last
   response.  Finally, the server fully closes the connection.

   It is unknown whether the reset problem is exclusive to TCP or might
   also be found in other transport connection protocols.

   Note that a TCP connection that is half-closed by the client does not
   delimit a request message, nor does it imply that the client is no
   longer interested in a response.  In general, transport signals
   cannot be relied upon to signal edge cases, since HTTP/1.1 is
   independent of transport.
-/

/-- The server must close the connection after responding to a request with this
version and these fields. -/
def closeRequired (ch : Choices) (version : Version) (fields : List Field) : Prop :=
  -- RFC 9112 6.1: both Content-Length and Transfer-Encoding, or an HTTP/1.0
  -- message with Transfer-Encoding
  framingForbidsReuse true version fields ∨
  -- RFC 9112 9.3, 9.6: "close", or a connection that does not persist
  ¬ persists ch version fields

/- RFC 9112 §3, verbatim:

   A request-line begins with a method token, followed by a single space
   (SP), the request-target, and another single space (SP), and ends
   with the protocol version.

     request-line   = method SP request-target SP HTTP-version

   HTTP does not place a predefined limit on the length of a request-
   line, as described in Section 2.3 of [HTTP].  A server that receives
   a method longer than any that it implements SHOULD respond with a 501
   (Not Implemented) status code.  A server that receives a request-
   target longer than any URI it wishes to parse MUST respond with a 414
   (URI Too Long) status code (see Section 15.5.15 of [HTTP]).
-/

/- RFC 9112 §6.3, verbatim:

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.
-/

/- RFC 9110 §4.2.1, verbatim:

   The "http" URI scheme is hereby defined for minting identifiers
   within the hierarchical namespace governed by a potential HTTP origin
   server listening for TCP ([TCP]) connections on a given port.

     http-URI = "http" "://" authority path-abempty [ "?" query ]

   The origin server for an "http" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 80 (the reserved port
   for WWW services) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.2.

   A sender MUST NOT generate an "http" URI with an empty host
   identifier.  A recipient that processes such a URI reference MUST
   reject it as invalid.

   The hierarchical path component and optional query component identify
   the target resource within that origin server's namespace.
-/

/- RFC 9110 §4.2.2, verbatim:

   The "https" URI scheme is hereby defined for minting identifiers
   within the hierarchical namespace governed by a potential origin
   server listening for TCP connections on a given port and capable of
   establishing a TLS ([TLS13]) connection that has been secured for
   HTTP communication.  In this context, "secured" specifically means
   that the server has been authenticated as acting on behalf of the
   identified authority and all HTTP communication with that server has
   confidentiality and integrity protection that is acceptable to both
   client and server.

     https-URI = "https" "://" authority path-abempty [ "?" query ]

   The origin server for an "https" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 443 (the reserved port
   for HTTP over TLS) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.3.

   A sender MUST NOT generate an "https" URI with an empty host
   identifier.  A recipient that processes such a URI reference MUST
   reject it as invalid.

   The hierarchical path component and optional query component identify
   the target resource within that origin server's namespace.

   A client MUST ensure that its HTTP requests for an "https" resource
   are secured, prior to being communicated, and that it only accepts
   secured responses to those requests.  Note that the definition of
   what cryptographic mechanisms are acceptable to client and server are
   usually negotiated and can change over time.

   Resources made available via the "https" scheme have no shared
   identity with the "http" scheme.  They are distinct origins with
   separate namespaces.  However, extensions to HTTP that are defined as
   applying to all origins with the same host, such as the Cookie
   protocol [COOKIE], allow information set by one service to impact
   communication with other services within a matching group of host
   domains.  Such extensions ought to be designed with great care to
   prevent information obtained from a secured connection being
   inadvertently exchanged within an unsecured context.
-/

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

/- RFC 9110 §7.8, verbatim:

   For example, if the Upgrade header field is received in a GET request
   and the server decides to switch protocols, it first responds with a
   101 (Switching Protocols) message in HTTP/1.1 and then immediately
   follows that with the new protocol's equivalent of a response to a
   GET on the target resource.  This allows a connection to be upgraded
   to protocols with the same semantics as HTTP without the latency cost
   of an additional round trip.  A server MUST NOT switch protocols
   unless the received message semantics can be honored by the new
   protocol; an OPTIONS request can be honored by any protocol.

   This specification only defines the protocol name "HTTP" for use by
   the family of Hypertext Transfer Protocols, as defined by the HTTP
   version rules of Section 2.5 and future updates to this
   specification.  Additional protocol names ought to be registered
   using the registration procedure defined in Section 16.7.
-/

/- RFC 9110 §9.3.6, verbatim:

   The CONNECT method requests that the recipient establish a tunnel to
   the destination origin server identified by the request target and,
   if successful, thereafter restrict its behavior to blind forwarding
   of data, in both directions, until the tunnel is closed.  Tunnels are
   commonly used to create an end-to-end virtual connection, through one
   or more proxies, which can then be secured using TLS (Transport Layer
   Security, [TLS13]).

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,

   Because CONNECT changes the request/response nature of an HTTP
   connection, specific HTTP versions might have different ways of
   mapping its semantics into the protocol's wire format.

   CONNECT is intended for use in requests to a proxy.  The recipient
   can establish a tunnel either by directly connecting to the server
   identified by the request target or, if configured to use another
   proxy, by forwarding the CONNECT request to the next inbound proxy.
   An origin server MAY accept a CONNECT request, but most origin
   servers do not implement CONNECT.

   Any 2xx (Successful) response indicates that the sender (and all
   inbound proxies) will switch to tunnel mode immediately after the
   response header section; data received after that header section is
   from the server identified by the request target.  Any response other
   than a successful response indicates that the tunnel has not yet been
   formed.

   A tunnel is closed when a tunnel intermediary detects that either
   side has closed its connection: the intermediary MUST attempt to send
   any outstanding data that came from the closed side to the other
   side, close both connections, and then discard any remaining data
   left undelivered.

   There are significant risks in establishing a tunnel to arbitrary
   servers, particularly when the destination is a well-known or
   reserved TCP port that is not intended for Web traffic.  For example,
   a CONNECT to "example.com:25" would suggest that the proxy connect to
   the reserved port for SMTP traffic; if allowed, that could trick the
   proxy into relaying spam email.  Proxies that support CONNECT SHOULD
   restrict its use to a limited set of known ports or a configurable
   list of safe request targets.

   Responses to the CONNECT method are not cacheable.
-/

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

/- RFC 9112 §7.1.2, verbatim:

   A recipient that removes the chunked coding from a message MAY
   selectively retain or discard the received trailer fields.  A
   recipient that retains a received trailer field MUST either store/
   forward the trailer field separately from the received header fields
   or merge the received trailer field into the header section.  A
   recipient MUST NOT merge a received trailer field into the header
   section unless its corresponding header field definition explicitly
   permits and instructs how the trailer field value can be safely
   merged.
-/

/- RFC 9110 §5.3, verbatim:

   This means that, aside from the well-known exception noted below, a
   sender MUST NOT generate multiple field lines with the same name in a
   message (whether in the headers or trailers) or append a field line
   when a field line of the same name already exists in the message,
   unless that field's definition allows multiple field line values to
   be recombined as a comma-separated list (i.e., at least one
   alternative of the field's definition allows a comma-separated list,
   such as an ABNF rule of #(values) defined in Section 5.6.1).
-/

/- RFC 9110 §5.5, verbatim:

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).

   Many fields (such as Content-Type, defined in Section 8.3) use a
   common syntax for parameters that allows both unquoted (token) and
   quoted (quoted-string) syntax for a parameter value (Section 5.6.6).
   Use of common syntax allows recipients to reuse existing parser
   components.  When allowing both forms, the meaning of a parameter
   value ought to be the same whether it was received as a token or a
   quoted string.
-/

/- RFC 9110 §6.5.1, verbatim:

   Many fields cannot be processed outside the header section because
   their evaluation is necessary prior to receiving the content, such as
   those that describe message framing, routing, authentication, request
   modifiers, response controls, or content format.  A sender MUST NOT
   generate a trailer field unless the sender knows the corresponding
   header field name's definition permits the field to be sent in
   trailers.

   Trailer fields can be difficult to process by intermediaries that
   forward messages from one protocol version to another.  If the entire
   message can be buffered in transit, some intermediaries could merge
   trailer fields into the header section (as appropriate) before it is
   forwarded.  However, in most cases, the trailers are simply
   discarded.  A recipient MUST NOT merge a trailer field into a header
   section unless the recipient understands the corresponding header
   field definition and that definition explicitly permits and defines
   how trailer field values can be safely merged.
-/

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

/- RFC 9112 §9.6, verbatim:

   Note that the field name "Close" is reserved, since using that name
   as a header field might conflict with the "close" connection option.

   A client that sends a "close" connection option MUST NOT send further
   requests on that connection (after the one containing the "close")
   and MUST close the connection after reading the final response
   message corresponding to this request.

   To avoid the TCP reset problem, servers typically close a connection
   in stages.  First, the server performs a half-close by closing only
   the write side of the read/write connection.  The server then
   continues to read from the connection until it receives a
   corresponding close by the client, or until the server is reasonably
   certain that its own TCP stack has received the client's
   acknowledgement of the packet(s) containing the server's last
   response.  Finally, the server fully closes the connection.
-/

/- RFC 9110 §6.5.1, verbatim:

   Many fields cannot be processed outside the header section because
   their evaluation is necessary prior to receiving the content, such as
   those that describe message framing, routing, authentication, request
   modifiers, response controls, or content format.  A sender MUST NOT
   generate a trailer field unless the sender knows the corresponding
   header field name's definition permits the field to be sent in
   trailers.

   Trailer fields can be difficult to process by intermediaries that
   forward messages from one protocol version to another.  If the entire
   message can be buffered in transit, some intermediaries could merge
   trailer fields into the header section (as appropriate) before it is
   forwarded.  However, in most cases, the trailers are simply
   discarded.  A recipient MUST NOT merge a trailer field into a header
   section unless the recipient understands the corresponding header
   field definition and that definition explicitly permits and defines
   how trailer field values can be safely merged.
-/

/- RFC 9110 §6.6.1, verbatim:

   The "Date" header field represents the date and time at which the
   message was originated, having the same semantics as the Origination
   Date Field (orig-date) defined in Section 3.6.1 of [RFC5322].  The
   field value is an HTTP-date, as defined in Section 5.6.7.

     Date = HTTP-date

   An example is

   Date: Tue, 15 Nov 1994 08:12:31 GMT

   A sender that generates a Date header field SHOULD generate its field
   value as the best available approximation of the date and time of
   message generation.  In theory, the date ought to represent the
   moment just before generating the message content.  In practice, a
   sender can generate the date value at any time during message
   origination.

   An origin server with a clock (as defined in Section 5.6.7) MUST
   generate a Date header field in all 2xx (Successful), 3xx
   (Redirection), and 4xx (Client Error) responses, and MAY generate a
   Date header field in 1xx (Informational) and 5xx (Server Error)
   responses.

   An origin server without a clock MUST NOT generate a Date header
   field.

   A recipient with a clock that receives a response message without a
   Date header field MUST record the time it was received and append a
   corresponding Date header field to the message's header section if it
   is cached or forwarded downstream.

   A recipient with a clock that receives a response with an invalid
   Date header field value MAY replace that value with the time that
   response was received.

   A user agent MAY send a Date header field in a request, though
   generally will not do so unless it is believed to convey useful
   information to the server.  For example, custom applications of HTTP
   might convey a Date if the server is expected to adjust its
   interpretation of the user's request based on differences between the
   user agent and server clocks.
-/

/- RFC 9110 §6.6.2, verbatim:

   The "Trailer" header field provides a list of field names that the
   sender anticipates sending as trailer fields within that message.
   This allows a recipient to prepare for receipt of the indicated
   metadata before it starts processing the content.

   For example, a sender might indicate that a signature will be
   computed as the content is being streamed and provide the final
   signature as a trailer field.  This allows a recipient to perform the
   same check on the fly as it receives the content.

   A sender that intends to generate one or more trailer fields in a
   message SHOULD generate a Trailer header field in the header section
   of that message to indicate which fields might be present in the
   trailers.
-/

/- RFC 9110 §7.2, verbatim:

   The target URI's authority information is critical for handling a
   request.  A user agent MUST generate a Host header field in a request
   unless it sends that information as an ":authority" pseudo-header
   field.  A user agent that sends Host SHOULD send it as the first
   field in the header section of a request.
-/

/- RFC 9110 §7.6.1, verbatim:

   When a field aside from Connection is used to supply control
   information for or about the current connection, the sender MUST list
   the corresponding field name within the Connection header field.
   Note that some versions of HTTP prohibit the use of fields for such
   information, and therefore do not allow the Connection field.

   Furthermore, intermediaries SHOULD remove or replace fields that are
   known to require removal before forwarding, whether or not they
   appear as a connection-option, after applying those fields'
   semantics.  This includes but is not limited to:

   *  Proxy-Connection (Appendix C.2.2 of [HTTP/1.1])

   *  Keep-Alive (Section 19.7.1 of [RFC2068])

   *  TE (Section 10.1.4)

   *  Transfer-Encoding (Section 6.1 of [HTTP/1.1])

   *  Upgrade (Section 7.8)

   A sender MUST NOT send a connection option corresponding to a field
   that is intended for all recipients of the content.  For example,
   Cache-Control is never appropriate as a connection option
   (Section 5.2 of [CACHING]).

   When defining a new connection option that does not correspond to a
   field, specification authors ought to reserve the corresponding field
   name anyway in order to avoid later collisions.  Such reserved field
   names are registered in the "Hypertext Transfer Protocol (HTTP) Field
   Name Registry" (Section 16.3.1).
-/

/- RFC 9110 §7.6.2, verbatim:

   Each intermediary that receives a TRACE or OPTIONS request containing
   a Max-Forwards header field MUST check and update its value prior to
   forwarding the request.  If the received value is zero (0), the
   intermediary MUST NOT forward the request; instead, the intermediary
   MUST respond as the final recipient.  If the received Max-Forwards
   value is greater than zero, the intermediary MUST generate an updated
   Max-Forwards field in the forwarded message with a field value that
   is the lesser of a) the received value decremented by one (1) or b)
   the recipient's maximum supported value for Max-Forwards.
-/

/- RFC 9110 §7.6.3, verbatim:

   A sender MAY generate comments to identify the software of each
   recipient, analogous to the User-Agent and Server header fields.
   However, comments in Via are optional, and a recipient MAY remove
   them prior to forwarding the message.

   An intermediary used as a portal through a network firewall SHOULD
   NOT forward the names and ports of hosts within the firewall region
   unless it is explicitly enabled to do so.  If not enabled, such an
   intermediary SHOULD replace each received-by host of any host behind
   the firewall by an appropriate pseudonym for that host.
-/

/- RFC 9110 §7.8, verbatim:

   A client MAY send a list of protocol names in the Upgrade header
   field of a request to invite the server to switch to one or more of
   the named protocols, in order of descending preference, before
   sending the final response.  A server MAY ignore a received Upgrade
   header field if it wishes to continue using the current protocol on
   that connection.  Upgrade cannot be used to insist on a protocol
   change.

   A server that sends a 101 (Switching Protocols) response MUST send an
   Upgrade header field to indicate the new protocol(s) to which the
   connection is being switched; if multiple protocol layers are being
   switched, the sender MUST list the protocols in layer-ascending
   order.  A server MUST NOT switch to a protocol that was not indicated
   by the client in the corresponding request's Upgrade header field.  A
   server MAY choose to ignore the order of preference indicated by the
   client and select the new protocol(s) based on other factors, such as
   the nature of the request or the current load on the server.

   For example, if the Upgrade header field is received in a GET request
   and the server decides to switch protocols, it first responds with a
   101 (Switching Protocols) message in HTTP/1.1 and then immediately
   follows that with the new protocol's equivalent of a response to a
   GET on the target resource.  This allows a connection to be upgraded
   to protocols with the same semantics as HTTP without the latency cost
   of an additional round trip.  A server MUST NOT switch protocols
   unless the received message semantics can be honored by the new
   protocol; an OPTIONS request can be honored by any protocol.

   A client cannot begin using an upgraded protocol on the connection
   until it has completely sent the request message (i.e., the client
   can't change the protocol it is sending in the middle of a message).
   If a server receives both an Upgrade and an Expect header field with
   the "100-continue" expectation (Section 10.1.1), the server MUST send
   a 100 (Continue) response before sending a 101 (Switching Protocols)
   response.

   The Upgrade header field only applies to switching protocols on top
   of the existing connection; it cannot be used to switch the
   underlying connection (transport) protocol, nor to switch the
   existing communication to a different connection.  For those
   purposes, it is more appropriate to use a 3xx (Redirection) response
   (Section 15.4).
-/

/- RFC 9110 §8.3, verbatim:

   The "Content-Type" header field indicates the media type of the
   associated representation: either the representation enclosed in the
   message content or the selected representation, as determined by the
   message semantics.  The indicated media type defines both the data
   format and how that data is intended to be processed by a recipient,
   within the scope of the received message semantics, after any content
   codings indicated by Content-Encoding are decoded.

   A sender that generates a message containing content SHOULD generate
   a Content-Type header field in that message unless the intended media
   type of the enclosed representation is unknown to the sender.  If a
   Content-Type header field is not present, the recipient MAY either
   assume a media type of "application/octet-stream" ([RFC2046],
   Section 4.5.1) or examine the data to determine its type.

   In practice, resource owners do not always properly configure their
   origin server to provide the correct Content-Type for a given
   representation.  Some user agents examine the content and, in certain
   cases, override the received type (for example, see [Sniffing]).
   This "MIME sniffing" risks drawing incorrect conclusions about the
   data, which might expose the user to additional security risks (e.g.,
   "privilege escalation").  Furthermore, distinct media types often
   share a common data format, differing only in how the data is
   intended to be processed, which is impossible to distinguish by
   inspecting the data alone.  When sniffing is implemented,
   implementers are encouraged to provide a means for the user to
   disable it.
-/

/- RFC 9110 §8.4, verbatim:

   The "Content-Encoding" header field indicates what content codings
   have been applied to the representation, beyond those inherent in the
   media type, and thus what decoding mechanisms have to be applied in
   order to obtain data in the media type referenced by the Content-Type
   header field.  Content-Encoding is primarily used to allow a
   representation's data to be compressed without losing the identity of
   its underlying media type.

   If one or more encodings have been applied to a representation, the
   sender that applied the encodings MUST generate a Content-Encoding
   header field that lists the content codings in the order in which
   they were applied.  Note that the coding named "identity" is reserved
   for its special role in Accept-Encoding and thus SHOULD NOT be
   included.

   Unlike Transfer-Encoding (Section 6.1 of [HTTP/1.1]), the codings
   listed in Content-Encoding are a characteristic of the
   representation; the representation is defined in terms of the coded
   form, and all other metadata about the representation is about the
   coded form unless otherwise noted in the metadata definition.
   Typically, the representation is only decoded just prior to rendering
   or analogous usage.

   If the media type includes an inherent encoding, such as a data
   format that is always compressed, then that encoding would not be
   restated in Content-Encoding even if it happens to be the same
   algorithm as one of the content codings.  Such a content coding would
   only be listed if, for some bizarre reason, it is applied a second
   time to form the representation.  Likewise, an origin server might
   choose to publish the same data as multiple representations that
   differ only in whether the coding is defined as part of Content-Type
   or Content-Encoding, since some user agents will behave differently
   in their handling of each response (e.g., open a "Save as ..." dialog
   instead of automatic decompression and rendering of content).
-/

/- RFC 9110 §8.5, verbatim:

   Language tags are defined in Section 8.5.1.  The primary purpose of
   Content-Language is to allow a user to identify and differentiate
   representations according to the users' own preferred language.
   Thus, if the content is intended only for a Danish-literate audience,
   the appropriate field is
-/

/- RFC 9110 §8.6, verbatim:

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MAY send a Content-Length header field in a response to a
   HEAD request (Section 9.3.2); a server MUST NOT send Content-Length
   in such a response unless its field value equals the decimal number
   of octets that would have been sent in the content of a response if
   the same request had used the GET method.

   A server MAY send a Content-Length header field in a 304 (Not
   Modified) response to a conditional GET request (Section 15.4.5); a
   server MUST NOT send Content-Length in such a response unless its
   field value equals the decimal number of octets that would have been
   sent in the content of a 200 (OK) response to the same request.

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.
-/

/- RFC 9110 §8.7, verbatim:

   The "Content-Location" header field references a URI that can be used
   as an identifier for a specific resource corresponding to the
   representation in this message's content.  In other words, if one
   were to perform a GET request on this URI at the time of this
   message's generation, then a 200 (OK) response would contain the same
   representation that is enclosed as content in this message.

   If Content-Location is included in a 2xx (Successful) response
   message and its value refers (after conversion to absolute form) to a
   URI that is the same as the target URI, then the recipient MAY
   consider the content to be a current representation of that resource
   at the time indicated by the message origination date.  For a GET
   (Section 9.3.1) or HEAD (Section 9.3.2) request, this is the same as
   the default semantics when no Content-Location is provided by the
   server.  For a state-changing request like PUT (Section 9.3.4) or
   POST (Section 9.3.3), it implies that the server's response contains
   the new representation of that resource, thereby distinguishing it
   from representations that might only report about the action (e.g.,
   "It worked!").  This allows authoring applications to update their
   local copies without the need for a subsequent GET request.

   If Content-Location is included in a 2xx (Successful) response
   message and its field value refers to a URI that differs from the
   target URI, then the origin server claims that the URI is an
   identifier for a different resource corresponding to the enclosed
   representation.  Such a claim can only be trusted if both identifiers
   share the same resource owner, which cannot be programmatically
   determined via HTTP.

   *  For a response to a GET or HEAD request, this is an indication
      that the target URI refers to a resource that is subject to
      content negotiation and the Content-Location field value is a more
      specific identifier for the selected representation.

   *  For a 201 (Created) response to a state-changing method, a
      Content-Location field value that is identical to the Location
      field value indicates that this content is a current
      representation of the newly created resource.

   *  Otherwise, such a Content-Location indicates that this content is
      a representation reporting on the requested action's status and
      that the same report is available (for future access with GET) at
      the given URI.  For example, a purchase transaction made via a
      POST request might include a receipt document as the content of
      the 200 (OK) response; the Content-Location field value provides
      an identifier for retrieving a copy of that same receipt in the
      future.

   For example, if a client makes a PUT request on a negotiated resource
   and the origin server accepts that PUT (without redirection), then
   the new state of that resource is expected to be consistent with the
   one representation supplied in that PUT; the Content-Location cannot
   be used as a form of reverse content selection identifier to update
   only one of the negotiated representations.  If the user agent had
   wanted the latter semantics, it would have applied the PUT directly
   to the Content-Location URI.
-/

/- RFC 9110 §8.8.2, verbatim:

   The "Last-Modified" header field in a response provides a timestamp
   indicating the date and time at which the origin server believes the
   selected representation was last modified, as determined at the
   conclusion of handling the request.

     Last-Modified = HTTP-date

   An example of its use is

   Last-Modified: Tue, 15 Nov 1994 12:45:26 GMT
-/

/- RFC 9110 §8.8.3, verbatim:

   A sender MAY send the ETag field in a trailer section (see
   Section 6.5).  However, since trailers are often ignored, it is
   preferable to send ETag as a header field unless the entity tag is
   generated while sending the content.
-/

/- RFC 9110 §10.1.1, verbatim:

   A server that receives an Expect field value containing a member
   other than 100-continue MAY respond with a 417 (Expectation Failed)
   status code to indicate that the unexpected expectation cannot be
   met.

   A "100-continue" expectation informs recipients that the client is
   about to send (presumably large) content in this request and wishes
   to receive a 100 (Continue) interim response if the method, target
   URI, and header fields are not sufficient to cause an immediate
   success, redirect, or error response.  This allows the client to wait
   for an indication that it is worthwhile to send the content before
   actually doing so, which can improve efficiency when the data is huge
   or when the client anticipates that an error is likely (e.g., when
   sending a state-changing method, for the first time, without
   previously verified authentication credentials).

   PUT /somewhere/fun HTTP/1.1
   Host: origin.example.com
   Content-Type: video/h264
   Content-Length: 1234567890987
   Expect: 100-continue

   Requirements for clients:

   *  A client MUST NOT generate a 100-continue expectation in a request
      that does not include content.

   *  A client that will wait for a 100 (Continue) response before
      sending the request content MUST send an Expect header field
      containing a 100-continue expectation.

   *  A client that sends a 100-continue expectation is not required to
      wait for any specific length of time; such a client MAY proceed to
      send the content even if it has not yet received a response.
      Furthermore, since 100 (Continue) responses cannot be sent through
      an HTTP/1.0 intermediary, such a client SHOULD NOT wait for an
      indefinite period before sending the content.

   *  A client that receives a 417 (Expectation Failed) status code in
      response to a request containing a 100-continue expectation SHOULD
      repeat that request without a 100-continue expectation, since the
      417 response merely indicates that the response chain does not
      support expectations (e.g., it passes through an HTTP/1.0 server).

   Requirements for servers:

   *  A server that receives a 100-continue expectation in an HTTP/1.0
      request MUST ignore that expectation.

   *  A server MAY omit sending a 100 (Continue) response if it has
      already received some or all of the content for the corresponding
      request, or if the framing indicates that there is no content.

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.

   *  A server that responds with a final status code before reading the
      entire request content SHOULD indicate whether it intends to close
      the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue
      reading the request content.
-/

/- RFC 9110 §10.1.2, verbatim:

   The "From" header field contains an Internet email address for a
   human user who controls the requesting user agent.  The address ought
   to be machine-usable, as defined by "mailbox" in Section 3.4 of
   [RFC5322]:

     From    = mailbox

     mailbox = <mailbox, see [RFC5322], Section 3.4>

   An example is:

   From: spider-admin@example.org

   The From header field is rarely sent by non-robotic user agents.  A
   user agent SHOULD NOT send a From header field without explicit
   configuration by the user, since that might conflict with the user's
   privacy interests or their site's security policy.

   A robotic user agent SHOULD send a valid From header field so that
   the person responsible for running the robot can be contacted if
   problems occur on servers, such as if the robot is sending excessive,
   unwanted, or invalid requests.

   A server SHOULD NOT use the From header field for access control or
   authentication, since its value is expected to be visible to anyone
   receiving or observing the request and is often recorded within
   logfiles and error reports without any expectation of privacy.
-/

/- RFC 9110 §10.1.3, verbatim:

   The "Referer" [sic] header field allows the user agent to specify a
   URI reference for the resource from which the target URI was obtained
   (i.e., the "referrer", though the field name is misspelled).  A user
   agent MUST NOT include the fragment and userinfo components of the
   URI reference [URI], if any, when generating the Referer field value.

   The Referer header field allows servers to generate back-links to
   other resources for simple analytics, logging, optimized caching,
   etc.  It also allows obsolete or mistyped links to be found for
   maintenance.  Some servers use the Referer header field as a means of
   denying links from other sites (so-called "deep linking") or
   restricting cross-site request forgery (CSRF), but not all requests
   contain it.

   The Referer header field has the potential to reveal information
   about the request context or browsing history of the user, which is a
   privacy concern if the referring resource's identifier reveals
   personal information (such as an account name) or a resource that is
   supposed to be confidential (such as behind a firewall or internal to
   a secured service).  Most general-purpose user agents do not send the
   Referer header field when the referring resource is a local "file" or
   "data" URI.  A user agent SHOULD NOT send a Referer header field if
   the referring resource was accessed with a secure protocol and the
   request target has an origin differing from that of the referring
   resource, unless the referring resource explicitly allows Referer to
   be sent.  A user agent MUST NOT send a Referer header field in an
   unsecured HTTP request if the referring resource was accessed with a
   secure protocol.  See Section 17.9 for additional security
   considerations.

   Some intermediaries have been known to indiscriminately remove
   Referer header fields from outgoing requests.  This has the
   unfortunate side effect of interfering with protection against CSRF
   attacks, which can be far more harmful to their users.
   Intermediaries and user agent extensions that wish to limit
   information disclosure in Referer ought to restrict their changes to
   specific edits, such as replacing internal domain names with
   pseudonyms or truncating the query and/or path components.  An
   intermediary SHOULD NOT modify or delete the Referer header field
   when the field value shares the same scheme and host as the target
   URI.
-/

/- RFC 9110 §10.1.4, verbatim:

   As described in Section 6.5, a TE field with a "trailers" member sent
   in a request indicates that the client will not discard trailer
   fields.
-/

/- RFC 9110 §10.1.5, verbatim:

   The "User-Agent" header field contains information about the user
   agent originating the request, which is often used by servers to help
   identify the scope of reported interoperability problems, to work
   around or tailor responses to avoid particular user agent
   limitations, and for analytics regarding browser or operating system
   use.  A user agent SHOULD send a User-Agent header field in each
   request unless specifically configured not to do so.

   A user agent SHOULD NOT generate a User-Agent header field containing
   needlessly fine-grained detail and SHOULD limit the addition of
   subproducts by third parties.  Overly long and detailed User-Agent
   field values increase request latency and the risk of a user being
   identified against their wishes ("fingerprinting").
-/

/- RFC 9110 §10.2.1, verbatim:

   The actual set of allowed methods is defined by the origin server at
   the time of each request.  An origin server MUST generate an Allow
   header field in a 405 (Method Not Allowed) response and MAY do so in
   any other response.  An empty Allow field value indicates that the
   resource allows no methods, which might occur in a 405 response if
   the resource has been temporarily disabled by configuration.
-/

/- RFC 9110 §10.2.2, verbatim:

   If the Location value provided in a 3xx (Redirection) response does
   not have a fragment component, a user agent MUST process the
   redirection as if the value inherits the fragment component of the
   URI reference used to generate the target URI (i.e., the redirection
   inherits the original reference's fragment, if any).

      |  *Note:* Some recipients attempt to recover from Location header
      |  fields that are not valid URI references.  This specification
      |  does not mandate or define such processing, but does allow it
      |  for the sake of robustness.  A Location field value cannot
      |  allow a list of members because the comma list separator is a
      |  valid data character within a URI-reference.  If an invalid
      |  message is sent with multiple Location field lines, a recipient
      |  along the path might combine those field lines into one value.
      |  Recovery of a valid Location field value from that situation is
      |  difficult and not interoperable across implementations.

      |  *Note:* The Content-Location header field (Section 8.7) differs
      |  from Location in that the Content-Location refers to the most
      |  specific resource corresponding to the enclosed representation.
      |  It is therefore possible for a response to contain both the
      |  Location and Content-Location header fields.
-/

/- RFC 9110 §10.2.3, verbatim:

   Servers send the "Retry-After" header field to indicate how long the
   user agent ought to wait before making a follow-up request.  When
   sent with a 503 (Service Unavailable) response, Retry-After indicates
   how long the service is expected to be unavailable to the client.
   When sent with any 3xx (Redirection) response, Retry-After indicates
   the minimum time that the user agent is asked to wait before issuing
   the redirected request.

   The Retry-After field value can be either an HTTP-date or a number of
   seconds to delay after receiving the response.

     Retry-After = HTTP-date / delay-seconds

   A delay-seconds value is a non-negative decimal integer, representing
   time in seconds.

     delay-seconds  = 1*DIGIT

   Two examples of its use are

   Retry-After: Fri, 31 Dec 1999 23:59:59 GMT
   Retry-After: 120

   In the latter example, the delay is 2 minutes.
-/

/- RFC 9110 §10.2.4, verbatim:

   The "Server" header field contains information about the software
   used by the origin server to handle the request, which is often used
   by clients to help identify the scope of reported interoperability
   problems, to work around or tailor requests to avoid particular
   server limitations, and for analytics regarding server or operating
   system use.  An origin server MAY generate a Server header field in
   its responses.

     Server = product *( RWS ( product / comment ) )

   The Server header field value consists of one or more product
   identifiers, each followed by zero or more comments (Section 5.6.5),
   which together identify the origin server software and its
   significant subproducts.  By convention, the product identifiers are
   listed in decreasing order of their significance for identifying the
   origin server software.  Each product identifier consists of a name
   and optional version, as defined in Section 10.1.5.

   Example:

   Server: CERN/3.0 libwww/2.17

   An origin server SHOULD NOT generate a Server header field containing
   needlessly fine-grained detail and SHOULD limit the addition of
   subproducts by third parties.  Overly long and detailed Server field
   values increase response latency and potentially reveal internal
   implementation details that might make it (slightly) easier for
   attackers to find and exploit known security holes.
-/

/- RFC 9110 §11.6.1, verbatim:

   The "WWW-Authenticate" response header field indicates the
   authentication scheme(s) and parameters applicable to the target
   resource.

   A server generating a 401 (Unauthorized) response MUST send a WWW-
   Authenticate header field containing at least one challenge.  A
   server MAY generate a WWW-Authenticate header field in other response
   messages to indicate that supplying credentials (or different
   credentials) might affect the response.
-/

/- RFC 9110 §11.6.2, verbatim:

   The "Authorization" header field allows a user agent to authenticate
   itself with an origin server -- usually, but not necessarily, after
   receiving a 401 (Unauthorized) response.  Its value consists of
   credentials containing the authentication information of the user
   agent for the realm of the resource being requested.

   If a request is authenticated and a realm specified, the same
   credentials are presumed to be valid for all other requests within
   this realm (assuming that the authentication scheme itself does not
   require otherwise, such as credentials that vary according to a
   challenge value or using synchronized clocks).
-/

/- RFC 9110 §11.7.1, verbatim:

   The "Proxy-Authenticate" header field consists of at least one
   challenge that indicates the authentication scheme(s) and parameters
   applicable to the proxy for this request.  A proxy MUST send at least
   one Proxy-Authenticate header field in each 407 (Proxy Authentication
   Required) response that it generates.

   Unlike WWW-Authenticate, the Proxy-Authenticate header field applies
   only to the next outbound client on the response chain.  This is
   because only the client that chose a given proxy is likely to have
   the credentials necessary for authentication.  However, when multiple
   proxies are used within the same administrative domain, such as
   office and regional caching proxies within a large corporate network,
   it is common for credentials to be generated by the user agent and
   passed through the hierarchy until consumed.  Hence, in such a
   configuration, it will appear as if Proxy-Authenticate is being
   forwarded because each proxy will send the same challenge set.
-/

/- RFC 9110 §11.7.2, verbatim:

   The "Proxy-Authorization" header field allows the client to identify
   itself (or its user) to a proxy that requires authentication.  Its
   value consists of credentials containing the authentication
   information of the client for the proxy and/or realm of the resource
   being requested.

     Proxy-Authorization = credentials

   Unlike Authorization, the Proxy-Authorization header field applies
   only to the next inbound proxy that demanded authentication using the
   Proxy-Authenticate header field.  When multiple proxies are used in a
   chain, the Proxy-Authorization header field is consumed by the first
   inbound proxy that was expecting to receive credentials.  A proxy MAY
   relay the credentials from the client request to the next proxy if
   that is the mechanism by which the proxies cooperatively authenticate
   a given request.
-/

/- RFC 9110 §12.5.1, verbatim:

   Previous specifications allowed additional extension parameters to
   appear after the weight parameter.  The accept extension grammar
   (accept-params, accept-ext) has been removed because it had a
   complicated definition, was not being used in practice, and is more
   easily deployed through new header fields.  Senders using weights
   SHOULD send "q" last (after all media-range parameters).  Recipients
   SHOULD process any parameter named "q" as weight, regardless of
   parameter ordering.

      |  *Note:* A user agent might be provided with a default set of
      |  quality values for certain media ranges.  However, unless the
      |  user agent is a closed system that cannot interact with other
      |  rendering agents, this default set ought to be configurable by
      |  the user.
-/

/- RFC 9110 §12.5.2, verbatim:

   The "Accept-Charset" header field can be sent by a user agent to
   indicate its preferences for charsets in textual response content.
   For example, this field allows user agents capable of understanding
   more comprehensive or special-purpose charsets to signal that
   capability to an origin server that is capable of representing
   information in those charsets.

      |  *Note:* Accept-Charset is deprecated because UTF-8 has become
      |  nearly ubiquitous and sending a detailed list of user-preferred
      |  charsets wastes bandwidth, increases latency, and makes passive
      |  fingerprinting far too easy (Section 17.13).  Most general-
      |  purpose user agents do not send Accept-Charset unless
      |  specifically configured to do so.
-/

/- RFC 9110 §12.5.3, verbatim:

   Each codings value MAY be given an associated quality value (weight)
   representing the preference for that encoding, as defined in
   Section 12.4.2.  The asterisk "*" symbol in an Accept-Encoding field
   matches any available content coding not explicitly listed in the
   field.

   2.  If the representation has no content coding, then it is
       acceptable by default unless specifically excluded by the Accept-
       Encoding header field stating either "identity;q=0" or "*;q=0"
       without a more specific entry for "identity".

   3.  If the representation's content coding is one of the content
       codings listed in the Accept-Encoding field value, then it is
       acceptable unless it is accompanied by a qvalue of 0.  (As
       defined in Section 12.4.2, a qvalue of 0 means "not acceptable".)

   An Accept-Encoding header field with a field value that is empty
   implies that the user agent does not want any content coding in
   response.  If a non-empty Accept-Encoding header field is present in
   a request and none of the available representations for the response
   have a content coding that is listed as acceptable, the origin server
   SHOULD send a response without any content coding unless the identity
   coding is indicated as unacceptable.

   When the Accept-Encoding header field is present in a response, it
   indicates what content codings the resource was willing to accept in
   the associated request.  The field value is evaluated the same way as
   in a request.
-/

/- RFC 9110 §12.5.4, verbatim:

   For matching, Section 3 of [RFC4647] defines several matching
   schemes.  Implementations can offer the most appropriate matching
   scheme for their requirements.  The "Basic Filtering" scheme
   ([RFC4647], Section 3.3.1) is identical to the matching scheme that
   was previously defined for HTTP in Section 14.4 of [RFC2616].

   Since intelligibility is highly dependent on the individual user,
   user agents need to allow user control over the linguistic preference
   (either through configuration of the user agent itself or by
   defaulting to a user controllable system setting).  A user agent that
   does not provide such control to the user MUST NOT send an Accept-
   Language header field.
-/

/- RFC 9110 §12.5.5, verbatim:

   Vary: accept-encoding, accept-language

   indicates that the origin server might have used the request's
   Accept-Encoding and Accept-Language header fields (or lack thereof)
   as determining factors while choosing the content for this response.

   An origin server SHOULD generate a Vary header field on a cacheable
   response when it wishes that response to be selectively reused for
   subsequent requests.  Generally, that is the case when the response
   content has been tailored to better fit the preferences expressed by
   those selecting header fields, such as when an origin server has
   selected the response's language based on the request's
   Accept-Language header field.

   There is no need to send the Authorization field name in Vary because
   reuse of that response for a different user is prohibited by the
   field definition (Section 11.6.2).  Likewise, if the response content
   has been selected or influenced by network region, but the origin
   server wants the cached response to be reused even if recipients move
   from one region to another, then there is no need for the origin
   server to indicate such variance in Vary.
-/

/- RFC 9110 §13.1.1, verbatim:

   A client MAY send an If-Match header field in a GET request to
   indicate that it would prefer a 412 (Precondition Failed) response if
   the selected representation does not match.  However, this is only
   useful in range requests (Section 14) for completing a previously
   received partial representation when there is no desire for a new
   representation.  If-Range (Section 13.1.5) is better suited for range
   requests when the client prefers to receive a new representation.
-/

/- RFC 9110 §13.1.2, verbatim:

   If-None-Match is primarily used in conditional GET requests to enable
   efficient updates of cached information with a minimum amount of
   transaction overhead.  When a client desires to update one or more
   stored responses that have entity tags, the client SHOULD generate an
   If-None-Match header field containing a list of those entity tags
   when making a GET request; this allows recipient servers to send a
   304 (Not Modified) response to indicate when one of those stored
   responses matches the selected representation.
-/

/- RFC 9110 §13.1.3, verbatim:

   A recipient MUST ignore If-Modified-Since if the request contains an
   If-None-Match header field; the condition in If-None-Match is
   considered to be a more accurate replacement for the condition in If-
   Modified-Since, and the two are only combined for the sake of
   interoperating with older intermediaries that might not implement
   If-None-Match.

   If-Modified-Since is typically used for two distinct purposes: 1) to
   allow efficient updates of a cached representation that does not have
   an entity tag and 2) to limit the scope of a web traversal to
   resources that have recently changed.

   When used for cache updates, a cache will typically use the value of
   the cached message's Last-Modified header field to generate the field
   value of If-Modified-Since.  This behavior is most interoperable for
   cases where clocks are poorly synchronized or when the server has
   chosen to only honor exact timestamp matches (due to a problem with
   Last-Modified dates that appear to go "back in time" when the origin
   server's clock is corrected or a representation is restored from an
   archived backup).  However, caches occasionally generate the field
   value based on other data, such as the Date header field of the
   cached message or the clock time at which the message was received,
   particularly when the cached message does not contain a Last-Modified
   header field.

   When used for limiting the scope of retrieval to a recent time
   window, a user agent will generate an If-Modified-Since field value
   based on either its own clock or a Date header field received from
   the server in a prior response.  Origin servers that choose an exact
   timestamp match based on the selected representation's Last-Modified
   header field will not be able to help the user agent limit its data
   transfers to only those changed during the specified window.

   When an origin server receives a request that selects a
   representation and that request includes an If-Modified-Since header
   field without an If-None-Match header field, the origin server SHOULD
   evaluate the If-Modified-Since condition per Section 13.2 prior to
   performing the method.

   An origin server that evaluates an If-Modified-Since condition SHOULD
   NOT perform the requested method if the condition evaluates to false;
   instead, the origin server SHOULD generate a 304 (Not Modified)
   response, including only those metadata that are useful for
   identifying or updating a previously cached response.
-/

/- RFC 9110 §13.1.4, verbatim:

   The "If-Unmodified-Since" header field makes the request method
   conditional on the selected representation's last modification date
   being earlier than or equal to the date provided in the field value.
   This field accomplishes the same purpose as If-Match for cases where
   the user agent does not have an entity tag for the representation.

   A recipient MUST ignore If-Unmodified-Since if the request contains
   an If-Match header field; the condition in If-Match is considered to
   be a more accurate replacement for the condition in If-Unmodified-
   Since, and the two are only combined for the sake of interoperating
   with older intermediaries that might not implement If-Match.

   When an origin server receives a request that selects a
   representation and that request includes an If-Unmodified-Since
   header field without an If-Match header field, the origin server MUST
   evaluate the If-Unmodified-Since condition per Section 13.2 prior to
   performing the method.

   A client MAY send an If-Unmodified-Since header field in a GET
   request to indicate that it would prefer a 412 (Precondition Failed)
   response if the selected representation has been modified.  However,
   this is only useful in range requests (Section 14) for completing a
   previously received partial representation when there is no desire
   for a new representation.  If-Range (Section 13.1.5) is better suited
   for range requests when the client prefers to receive a new
   representation.
-/

/- RFC 9110 §13.1.5, verbatim:

   The "If-Range" header field provides a special conditional request
   mechanism that is similar to the If-Match and If-Unmodified-Since
   header fields but that instructs the recipient to ignore the Range
   header field if the validator doesn't match, resulting in transfer of
   the new selected representation instead of a 412 (Precondition
   Failed) response.

   If a client has a partial copy of a representation and wishes to have
   an up-to-date copy of the entire representation, it could use the
   Range header field with a conditional GET (using either or both of
   If-Unmodified-Since and If-Match.)  However, if the precondition
   fails because the representation has been modified, the client would
   then have to make a second request to obtain the entire current
   representation.

   The "If-Range" header field allows a client to "short-circuit" the
   second request.  Informally, its meaning is as follows: if the
   representation is unchanged, send me the part(s) that I am requesting
   in Range; otherwise, send me the entire representation.

   A client MUST NOT generate an If-Range header field in a request that
   does not contain a Range header field.  A server MUST ignore an If-
   Range header field received in a request that does not contain a
   Range header field.  An origin server MUST ignore an If-Range header
   field received in a request for a target resource that does not
   support Range requests.

   A client MUST NOT generate an If-Range header field containing an
   entity tag that is marked as weak.  A client MUST NOT generate an If-
   Range header field containing an HTTP-date unless the client has no
   entity tag for the corresponding representation and the date is a
   strong validator in the sense defined by Section 8.8.2.2.

   A server that receives an If-Range header field on a Range request
   MUST evaluate the condition per Section 13.2 prior to performing the
   method.

   A recipient of an If-Range header field MUST ignore the Range header
   field if the If-Range condition evaluates to false.  Otherwise, the
   recipient SHOULD process the Range header field as requested.

   Note that the If-Range comparison is by exact match, including when
   the validator is an HTTP-date, and so it differs from the "earlier
   than or equal to" comparison used when evaluating an
   If-Unmodified-Since conditional.
-/

/- RFC 9110 §14.2, verbatim:

   The If-Range header field (Section 13.1.5) can be used as a
   precondition to applying the Range header field.
-/

/- RFC 9110 §14.4, verbatim:

   The "Content-Range" header field is sent in a single part 206
   (Partial Content) response to indicate the partial range of the
   selected representation enclosed as the message content, sent in each
   part of a multipart 206 response to indicate the range enclosed
   within each body part (Section 14.6), and sent in 416 (Range Not
   Satisfiable) responses to provide information about the selected
   representation.

   If a 206 (Partial Content) response contains a Content-Range header
   field with a range unit (Section 14.1) that the recipient does not
   understand, the recipient MUST NOT attempt to recombine it with a
   stored representation.  A proxy that receives such a message SHOULD
   forward it downstream.

   For byte ranges, a sender SHOULD indicate the complete length of the
   representation from which the range has been extracted, unless the
   complete length is unknown or difficult to determine.  An asterisk
   character ("*") in place of the complete-length indicates that the
   representation length was unknown when the header field was
   generated.

   A server generating a 416 (Range Not Satisfiable) response to a byte-
   range request SHOULD send a Content-Range header field with an
   unsatisfied-range value, as in the following example:

   The Content-Range header field has no meaning for status codes that
   do not explicitly describe its semantic.  For this specification,
   only the 206 (Partial Content) and 416 (Range Not Satisfiable) status
   codes describe a meaning for Content-Range.
-/

/- RFC 9111 §5.1, verbatim:

   The "Age" response header field conveys the sender's estimate of the
   time since the response was generated or successfully validated at
   the origin server.  Age values are calculated as specified in
   Section 4.2.3.

     Age = delta-seconds

   The Age field value is a non-negative integer, representing time in
   seconds (see Section 1.2.2).

   Although it is defined as a singleton header field, a cache
   encountering a message with a list-based Age field value SHOULD use
   the first member of the field value, discarding subsequent ones.

   If the field value (after discarding additional members, as per
   above) is invalid (e.g., it contains something other than a non-
   negative integer), a cache SHOULD ignore the field.

   The presence of an Age header field implies that the response was not
   generated or validated by the origin server for this request.
   However, lack of an Age header field does not imply the origin was
   contacted.
-/

/- RFC 9111 §5.2, verbatim:

   Cache directives are identified by a token, to be compared case-
   insensitively, and have an optional argument that can use both token
   and quoted-string syntax.  For the directives defined below that
   define arguments, recipients ought to accept both forms, even if a
   specific form is required for generation.
-/

/- RFC 9111 §5.3, verbatim:

   If a response includes a Cache-Control header field with the max-age
   directive (Section 5.2.2.1), a recipient MUST ignore the Expires
   header field.  Likewise, if a response includes the s-maxage
   directive (Section 5.2.2.10), a shared cache recipient MUST ignore
   the Expires header field.  In both these cases, the value in Expires
   is only intended for recipients that have not yet implemented the
   Cache-Control header field.

   An origin server without a clock (Section 5.6.7 of [HTTP]) MUST NOT
   generate an Expires header field unless its value represents a fixed
   time in the past (always expired) or its value has been associated
   with the resource by a system with a clock.
-/

/- RFC 9111 §5.4, verbatim:

   The "Pragma" request header field was defined for HTTP/1.0 caches, so
   that clients could specify a "no-cache" request (as Cache-Control was
   not defined until HTTP/1.1).

   However, support for Cache-Control is now widespread.  As a result,
   this specification deprecates Pragma.

      |  *Note:* Because the meaning of "Pragma: no-cache" in responses
      |  was never specified, it does not provide a reliable replacement
      |  for "Cache-Control: no-cache" in them.
-/

/- RFC 9111 §5.5, verbatim:

   The "Warning" header field was used to carry additional information
   about the status or transformation of a message that might not be
   reflected in the status code.  This specification obsoletes it, as it
   is not widely generated or surfaced to users.  The information it
   carried can be gleaned from examining other header fields, such as
   Age.
-/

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

/- RFC 9110 §5.1, verbatim:

   A field name labels the corresponding field value as having the
   semantics defined by that name.  For example, the Date header field
   is defined in Section 6.6.1 as containing the origination timestamp
   for the message in which it appears.

     field-name     = token

   Field names are case-insensitive and ought to be registered within
   the "Hypertext Transfer Protocol (HTTP) Field Name Registry"; see
   Section 16.3.1.

   The interpretation of a field does not change between minor versions
   of the same major HTTP version, though the default behavior of a
   recipient in the absence of such a field can change.  Unless
   specified otherwise, fields are defined for all versions of HTTP.  In
   particular, the Host and Connection fields ought to be recognized by
   all HTTP implementations whether or not they advertise conformance
   with HTTP/1.1.

   New fields can be introduced without changing the protocol version if
   their defined semantics allow them to be safely ignored by recipients
   that do not recognize them; see Section 16.3.

   A proxy MUST forward unrecognized header fields unless the field name
   is listed in the Connection header field (Section 7.6.1) or the proxy
   is specifically configured to block, or otherwise transform, such
   fields.  Other recipients SHOULD ignore unrecognized header and
   trailer fields.  Adhering to these requirements allows HTTP's
   functionality to be extended without updating or removing deployed
   intermediaries.
-/

/-- A field the specifications define only for the header section
(`headerOnlyNames`); names compare without regard to case (RFC 9110 5.1). -/
def headerOnlyField (n : Bytes) : Bool := headerOnlyNames.any (fun c => ciEq n c)

/- RFC 9110 §5.5, verbatim:

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).
-/

/-- RFC 9110 5.5: retained CTLs require a safe application-specific context.
CR, LF and NUL are never retained, even in such a context. -/
def FieldsSafe (defs : FieldDefs) (fs : List Field) : Prop :=
  ∀ f ∈ fs, bCR ∉ f.value ∧ bLF ∉ f.value ∧ bNUL ∉ f.value ∧
    (f.value.all (fun x => !isCtl x || x == bHTAB) = true ∨
      (headerOnlyField f.name = false ∧ defs.safeCtlContext f = true))

/- RFC 9112 §7.1.2, verbatim:

   A trailer section allows the sender to include additional fields at
   the end of a chunked message in order to supply metadata that might
   be dynamically generated while the content is sent, such as a message
   integrity check, digital signature, or post-processing status.  The
   proper use and limitations of trailer fields are defined in
   Section 6.5 of [HTTP].

     trailer-section   = *( field-line CRLF )

   A recipient that removes the chunked coding from a message MAY
   selectively retain or discard the received trailer fields.  A
   recipient that retains a received trailer field MUST either store/
   forward the trailer field separately from the received header fields
   or merge the received trailer field into the header section.  A
   recipient MUST NOT merge a received trailer field into the header
   section unless its corresponding header field definition explicitly
   permits and instructs how the trailer field value can be safely
   merged.
-/

/- RFC 9110 §6.5.1, verbatim:

   Many fields cannot be processed outside the header section because
   their evaluation is necessary prior to receiving the content, such as
   those that describe message framing, routing, authentication, request
   modifiers, response controls, or content format.  A sender MUST NOT
   generate a trailer field unless the sender knows the corresponding
   header field name's definition permits the field to be sent in
   trailers.

   Trailer fields can be difficult to process by intermediaries that
   forward messages from one protocol version to another.  If the entire
   message can be buffered in transit, some intermediaries could merge
   trailer fields into the header section (as appropriate) before it is
   forwarded.  However, in most cases, the trailers are simply
   discarded.  A recipient MUST NOT merge a trailer field into a header
   section unless the recipient understands the corresponding header
   field definition and that definition explicitly permits and defines
   how trailer field values can be safely merged.

   The presence of the keyword "trailers" in the TE header field
   (Section 10.1.4) of a request indicates that the client is willing to
   accept trailer fields, on behalf of itself and any downstream
   clients.  For requests from an intermediary, this implies that all
   downstream clients are willing to accept trailer fields in the
   forwarded response.  Note that the presence of "trailers" does not
   mean that the client(s) will process any particular trailer field in
   the response; only that the trailer section(s) will not be dropped by
   any of the clients.
-/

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

/- RFC 9112 §7.1.2, verbatim:

   A trailer section allows the sender to include additional fields at
   the end of a chunked message in order to supply metadata that might
   be dynamically generated while the content is sent, such as a message
   integrity check, digital signature, or post-processing status.  The
   proper use and limitations of trailer fields are defined in
   Section 6.5 of [HTTP].

     trailer-section   = *( field-line CRLF )

   A recipient that removes the chunked coding from a message MAY
   selectively retain or discard the received trailer fields.  A
   recipient that retains a received trailer field MUST either store/
   forward the trailer field separately from the received header fields
   or merge the received trailer field into the header section.  A
   recipient MUST NOT merge a received trailer field into the header
   section unless its corresponding header field definition explicitly
   permits and instructs how the trailer field value can be safely
   merged.
-/

/- RFC 9110 §5.3, verbatim:

   The order in which field lines with the same name are received is
   therefore significant to the interpretation of the field value; a
   proxy MUST NOT change the order of these field line values when
   forwarding a message.

   This means that, aside from the well-known exception noted below, a
   sender MUST NOT generate multiple field lines with the same name in a
   message (whether in the headers or trailers) or append a field line
   when a field line of the same name already exists in the message,
   unless that field's definition allows multiple field line values to
   be recombined as a comma-separated list (i.e., at least one
   alternative of the field's definition allows a comma-separated list,
   such as an ABNF rule of #(values) defined in Section 5.6.1).

      |  *Note:* In practice, the "Set-Cookie" header field ([COOKIE])
      |  often appears in a response message across multiple field lines
      |  and does not use the list syntax, violating the above
      |  requirements on multiple field lines with the same field name.
      |  Since it cannot be combined into a single field value,
      |  recipients ought to handle "Set-Cookie" as a special case while
      |  processing fields.  (See Appendix A.2.3 of [Kri2001] for
      |  details.)

   The order in which field lines with differing field names are
   received in a section is not significant.  However, it is good
   practice to send header fields that contain additional control data
   first, such as Host on requests and Date on responses, so that
   implementations can decide when not to handle a message as early as
   possible.
-/

/-- The header and trailer fields a recipient delivers (`dh`, `dt`) for the
received ones (`rh`, `rt`). Header lines follow RFC 9110 5.3 (`FieldsEquiv`:
lines combined only for list-based fields). Trailer fields (RFC 9112 7.1.2): "A
recipient that removes the chunked coding from a message MAY selectively retain
or discard the received trailer fields. A recipient that retains a received
trailer field MUST either store/
forward the trailer field separately from the received header fields or merge
the received trailer field into the header section. A recipient MUST NOT merge
a received trailer field into the header section unless its corresponding
header field definition explicitly permits and instructs how the trailer field
value can be safely merged." So each retained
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

/- RFC 9112 §3.2.2, verbatim:

   When making a request to a proxy, other than a CONNECT or server-wide
   OPTIONS request (as detailed below), a client MUST send the target
   URI in "absolute-form" as the request-target.

   A client MUST send a Host header field in an HTTP/1.1 request even if
   the request-target is in the absolute-form, since this allows the
   Host information to be forwarded through ancient HTTP/1.0 proxies
   that might not have implemented Host.

   When a proxy receives a request with an absolute-form of request-
   target, the proxy MUST ignore the received Host header field (if any)
   and instead replace it with the host information of the request-
   target.  A proxy that forwards such a request MUST generate a new
   Host field value based on the received request-target rather than
   forward the received Host field value.

   When an origin server receives a request with an absolute-form of
   request-target, the origin server MUST ignore the received Host
   header field (if any) and instead use the host information of the
   request-target.  Note that if the request-target does not have an
   authority component, an empty Host header field will be sent in this
   case.
-/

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

/- RFC 9112 §9.3, verbatim:

   In order to remain persistent, all messages on a connection need to
   have a self-defined message length (i.e., one not defined by closure
   of the connection), as described in Section 6.  A server MUST read
   the entire request message body or close the connection after sending
   its response; otherwise, the remaining data on a persistent
   connection would be misinterpreted as the next request.  Likewise, a
   client MUST read the entire response message body if it intends to
   reuse the same connection for a subsequent request.
-/

/- RFC 9112 §9.5, verbatim:

   A client or server that wishes to time out SHOULD issue a graceful
   close on the connection.  Implementations SHOULD constantly monitor
   open connections for a received closure signal and respond to it as
   appropriate, since prompt closure of both sides of a connection
   enables allocated system resources to be reclaimed.

   A client, server, or proxy MAY close the transport connection at any
   time.  For example, a client might have started to send a new request
   at the same time that the server has decided to close the "idle"
   connection.  From the server's point of view, the connection is being
   closed while it was idle, but from the client's point of view, a
   request is in progress.

   A client sending a message body SHOULD monitor the network connection
   for an error response while it is transmitting the request.  If the
   client sees a response that indicates the server does not wish to
   receive the message body and is closing the connection, the client
   SHOULD immediately cease transmitting the body and close its side of
   the connection.
-/

/- RFC 9110 §7.8, verbatim:

   A client MAY send a list of protocol names in the Upgrade header
   field of a request to invite the server to switch to one or more of
   the named protocols, in order of descending preference, before
   sending the final response.  A server MAY ignore a received Upgrade
   header field if it wishes to continue using the current protocol on
   that connection.  Upgrade cannot be used to insist on a protocol
   change.

   The capabilities and nature of the application-level communication
   after the protocol change is entirely dependent upon the new
   protocol(s) chosen.  However, immediately after sending the 101
   (Switching Protocols) response, the server is expected to continue
   responding to the original request as if it had received its
   equivalent within the new protocol (i.e., the server still has an
   outstanding request to satisfy after the protocol has been changed,
   and is expected to do so without requiring the request to be
   repeated).

   For example, if the Upgrade header field is received in a GET request
   and the server decides to switch protocols, it first responds with a
   101 (Switching Protocols) message in HTTP/1.1 and then immediately
   follows that with the new protocol's equivalent of a response to a
   GET on the target resource.  This allows a connection to be upgraded
   to protocols with the same semantics as HTTP without the latency cost
   of an additional round trip.  A server MUST NOT switch protocols
   unless the received message semantics can be honored by the new
   protocol; an OPTIONS request can be honored by any protocol.

   A client cannot begin using an upgraded protocol on the connection
   until it has completely sent the request message (i.e., the client
   can't change the protocol it is sending in the middle of a message).
   If a server receives both an Upgrade and an Expect header field with
   the "100-continue" expectation (Section 10.1.1), the server MUST send
   a 100 (Continue) response before sending a 101 (Switching Protocols)
   response.
-/

/- RFC 9110 §9.3.6, verbatim:

   The CONNECT method requests that the recipient establish a tunnel to
   the destination origin server identified by the request target and,
   if successful, thereafter restrict its behavior to blind forwarding
   of data, in both directions, until the tunnel is closed.  Tunnels are
   commonly used to create an end-to-end virtual connection, through one
   or more proxies, which can then be secured using TLS (Transport Layer
   Security, [TLS13]).

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,

   A server MUST reject a CONNECT request that targets an empty or
   invalid port number, typically by responding with a 400 (Bad Request)
   status code.

   Because CONNECT changes the request/response nature of an HTTP
   connection, specific HTTP versions might have different ways of
   mapping its semantics into the protocol's wire format.

   CONNECT is intended for use in requests to a proxy.  The recipient
   can establish a tunnel either by directly connecting to the server
   identified by the request target or, if configured to use another
   proxy, by forwarding the CONNECT request to the next inbound proxy.
   An origin server MAY accept a CONNECT request, but most origin
   servers do not implement CONNECT.

   Any 2xx (Successful) response indicates that the sender (and all
   inbound proxies) will switch to tunnel mode immediately after the
   response header section; data received after that header section is
   from the server identified by the request target.  Any response other
   than a successful response indicates that the tunnel has not yet been
   formed.

   A tunnel is closed when a tunnel intermediary detects that either
   side has closed its connection: the intermediary MUST attempt to send
   any outstanding data that came from the closed side to the other
   side, close both connections, and then discard any remaining data
   left undelivered.

   There are significant risks in establishing a tunnel to arbitrary
   servers, particularly when the destination is a well-known or
   reserved TCP port that is not intended for Web traffic.  For example,
   a CONNECT to "example.com:25" would suggest that the proxy connect to
   the reserved port for SMTP traffic; if allowed, that could trick the
   proxy into relaying spam email.  Proxies that support CONNECT SHOULD
   restrict its use to a limited set of known ports or a configurable
   list of safe request targets.

   A server MUST NOT send any Transfer-Encoding or Content-Length header
   fields in a 2xx (Successful) response to CONNECT.  A client MUST
   ignore any Content-Length or Transfer-Encoding header fields received
   in a successful response to CONNECT.

   A CONNECT request message does not have content.  The interpretation
   of data sent after the header section of the CONNECT request message
   is specific to the version of HTTP in use.

   Responses to the CONNECT method are not cacheable.
-/

/- RFC 9110 §10.1.1, verbatim:

   Upon receiving an HTTP/1.1 (or later) request that has a method,
   target URI, and complete header section that contains a 100-continue
   expectation and an indication that request content will follow, an
   origin server MUST send either:

   *  an immediate response with a final status code, if that status can
      be determined by examining just the method, target URI, and header
      fields, or

   *  an immediate 100 (Continue) response to encourage the client to
      send the request content.
-/

/- RFC 9110 §15.2.1, verbatim:

   The 100 (Continue) status code indicates that the initial part of a
   request has been received and has not yet been rejected by the
   server.  The server intends to send a final response after the
   request has been fully received and acted upon.

   When the request contains an Expect header field that includes a
   100-continue expectation, the 100 response indicates that the server
   wishes to receive the request content, as described in
   Section 10.1.1.  The client ought to continue sending the request and
   discard the 100 response.

   If the request did not contain an Expect header field containing the
   100-continue expectation, the client can simply discard this interim
   response.
-/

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
  examining just the method, target URI, and header fields". RFC 9112 9.3: the
  server then reads the entire body or closes.) `head` is the request head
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
  /-- nothing yet, and every earlier request on the connection has its final
  response -/
  | fresh
  /-- nothing yet, and an earlier request on the connection still awaits its final
  response. RFC 9112 9.3.2: a server "MUST send the corresponding responses in the
  same order that the requests were received", so no response to this request,
  100 (Continue) included, can go before that one; the "immediate" response of
  RFC 9110 10.1.1 is due once the earlier requests are answered (`fresh`). A
  decision made now (`ServerOutcome.continue100`, `respondEarly`, `reject`) is
  sent in that order (`ServerTraceOk`). -/
  | behind
  /-- an interim 100 (Continue) response -/
  | sent100
  /-- a final response (`ServerOutcome.respondEarly`), keeping the connection open -/
  | answered
deriving DecidableEq, Repr

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.

   When a server listening only for HTTP request messages, or processing
   what appears from the start-line to be an HTTP request message,
   receives a sequence of octets that does not match the HTTP-message
   grammar aside from the robustness exceptions listed above, the server
   SHOULD respond with a 400 (Bad Request) response and close the
   connection.
-/

/- RFC 9112 §3.2, verbatim:

   Recipients of an invalid request-line SHOULD respond with either a
   400 (Bad Request) error or a 301 (Moved Permanently) redirect with
   the request-target properly encoded.  A recipient SHOULD NOT attempt
   to autocorrect and then process the request without a redirect, since
   the invalid request-line might be deliberately crafted to bypass
   security filters along the request chain.
-/

/- RFC 9112 §5.1, verbatim:

   Messages are parsed using a generic algorithm, independent of the
   individual field names.  The contents within a given field line value
   are not parsed until a later stage of message interpretation (usually
   after the message's entire field section has been processed).

   No whitespace is allowed between the field name and colon.  In the
   past, differences in the handling of such whitespace have led to
   security vulnerabilities in request routing and response handling.  A
   server MUST reject, with a response status code of 400 (Bad Request),
   any received request message that contains whitespace between a
   header field name and colon.  A proxy MUST remove any such whitespace
   from a response message before forwarding the message downstream.

   A field line value might be preceded and/or followed by optional
   whitespace (OWS); a single SP preceding the field line value is
   preferred for consistent readability by humans.  The field line value
   does not include that leading or trailing whitespace: OWS occurring
   before the first non-whitespace octet of the field line value, or
   after the last non-whitespace octet of the field line value, is
   excluded by parsers when extracting the field line value from a field
   line.
-/

/- RFC 9112 §5.2, verbatim:

   A sender MUST NOT generate a message that includes line folding
   (i.e., that has any field line value that contains a match to the
   obs-fold rule) unless the message is intended for packaging within
   the "message/http" media type.

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.

   A proxy or gateway that receives an obs-fold in a response message
   that is not within a "message/http" container MUST either discard the
   message and replace it with a 502 (Bad Gateway) response, preferably
   with a representation explaining that unacceptable line folding was
   received, or replace each received obs-fold with one or more SP
   octets prior to interpreting the field value or forwarding the
   message downstream.

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

/- RFC 9112 §6.1, verbatim:

   A recipient MUST be able to parse the chunked transfer coding
   (Section 7.1) because it plays a crucial role in framing messages
   when the content size is not known in advance.  A sender MUST NOT
   apply the chunked transfer coding more than once to a message body
   (i.e., chunking an already chunked message is not allowed).  If any
   transfer coding other than chunked is applied to a request's content,
   the sender MUST apply chunked as the final transfer coding to ensure
   that the message is properly framed.  If any transfer coding other
   than chunked is applied to a response's content, the sender MUST
   either apply chunked as the final transfer coding or terminate the
   message by closing the connection.

   Transfer-Encoding was added in HTTP/1.1.  It is generally assumed
   that implementations advertising only HTTP/1.0 support will not
   understand how to process transfer-encoded content, and that an
   HTTP/1.0 message received with a Transfer-Encoding is likely to have
   been forwarded without proper handling of the chunked transfer coding
   in transit.

   Early implementations of Transfer-Encoding would occasionally send
   both a chunked transfer coding for message framing and an estimated
   Content-Length header field for use by progress bars.  This is why
   Transfer-Encoding is defined as overriding Content-Length, as opposed
   to them being mutually incompatible.  Unfortunately, forwarding such
   a message can lead to vulnerabilities regarding request smuggling
   (Section 11.2) or response splitting (Section 11.1) attacks if any
   downstream recipient fails to parse the message according to this
   specification, particularly when a downstream recipient only
   implements HTTP/1.0.
-/

/- RFC 9112 §6.3, verbatim:

   Unless a transfer coding other than chunked has been applied, a
   client that sends a request containing a message body SHOULD use a
   valid Content-Length header field if the message body length is known
   in advance, rather than the chunked transfer coding, since some
   existing services respond to chunked with a 411 (Length Required)
   status code even though they understand the chunked transfer coding.
   This is typically because such services are implemented via a gateway
   that requires a content length in advance of being called, and the
   server is unable or unwilling to buffer the entire request before
   processing.
-/

/- RFC 9112 §7.1.1, verbatim:

   A recipient MUST ignore unrecognized chunk extensions.  A server
   ought to limit the total length of chunk extensions received in a
   request to an amount reasonable for the services provided, in the
   same way that it applies length limitations and timeouts for other
   parts of a message, and generate an appropriate 4xx (Client Error)
   response if that amount is exceeded.
-/

/- RFC 9112 §7.2, verbatim:

   The following transfer coding names for compression are defined by
   the same algorithm as their corresponding content coding:

   The compression codings do not define any parameters.  The presence
   of parameters with any of these compression codings SHOULD be treated
   as an error.
-/

/- RFC 9110 §4.2.1, verbatim:

   The origin server for an "http" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 80 (the reserved port
   for WWW services) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.2.

   A sender MUST NOT generate an "http" URI with an empty host
   identifier.  A recipient that processes such a URI reference MUST
   reject it as invalid.
-/

/- RFC 9110 §4.2.2, verbatim:

   The origin server for an "https" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 443 (the reserved port
   for HTTP over TLS) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.3.

   A sender MUST NOT generate an "https" URI with an empty host
   identifier.  A recipient that processes such a URI reference MUST
   reject it as invalid.

   Resources made available via the "https" scheme have no shared
   identity with the "http" scheme.  They are distinct origins with
   separate namespaces.  However, extensions to HTTP that are defined as
   applying to all origins with the same host, such as the Cookie
   protocol [COOKIE], allow information set by one service to impact
   communication with other services within a matching group of host
   domains.  Such extensions ought to be designed with great care to
   prevent information obtained from a secured connection being
   inadvertently exchanged within an unsecured context.
-/

/- RFC 9110 §4.2.4, verbatim:

   Before making use of an "http" or "https" URI reference received from
   an untrusted source, a recipient SHOULD parse for userinfo and treat
   its presence as an error; it is likely being used to obscure the
   authority for the sake of phishing attacks.
-/

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

/- RFC 9110 §7.4, verbatim:

   Unless the connection is from a trusted gateway, an origin server
   MUST reject a request if any scheme-specific requirements for the
   target URI are not met.  In particular, a request for an "https"
   resource MUST be rejected unless it has been received over a
   connection that has been secured via a certificate valid for that
   target URI's origin, as defined by Section 4.2.2.
-/

/- RFC 9110 §9.3.6, verbatim:

   The CONNECT method requests that the recipient establish a tunnel to
   the destination origin server identified by the request target and,
   if successful, thereafter restrict its behavior to blind forwarding
   of data, in both directions, until the tunnel is closed.  Tunnels are
   commonly used to create an end-to-end virtual connection, through one
   or more proxies, which can then be secured using TLS (Transport Layer
   Security, [TLS13]).

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,

   A server MUST reject a CONNECT request that targets an empty or
   invalid port number, typically by responding with a 400 (Bad Request)
   status code.

   CONNECT is intended for use in requests to a proxy.  The recipient
   can establish a tunnel either by directly connecting to the server
   identified by the request target or, if configured to use another
   proxy, by forwarding the CONNECT request to the next inbound proxy.
   An origin server MAY accept a CONNECT request, but most origin
   servers do not implement CONNECT.

   A server MUST NOT send any Transfer-Encoding or Content-Length header
   fields in a 2xx (Successful) response to CONNECT.  A client MUST
   ignore any Content-Length or Transfer-Encoding header fields received
   in a successful response to CONNECT.

   A CONNECT request message does not have content.  The interpretation
   of data sent after the header section of the CONNECT request message
   is specific to the version of HTTP in use.
-/

/- RFC 9110 §10.1.1, verbatim:

   Requirements for clients:

   *  A client MUST NOT generate a 100-continue expectation in a request
      that does not include content.

   *  A client that will wait for a 100 (Continue) response before
      sending the request content MUST send an Expect header field
      containing a 100-continue expectation.

   *  A client that sends a 100-continue expectation is not required to
      wait for any specific length of time; such a client MAY proceed to
      send the content even if it has not yet received a response.
      Furthermore, since 100 (Continue) responses cannot be sent through
      an HTTP/1.0 intermediary, such a client SHOULD NOT wait for an
      indefinite period before sending the content.

   *  A client that receives a 417 (Expectation Failed) status code in
      response to a request containing a 100-continue expectation SHOULD
      repeat that request without a 100-continue expectation, since the
      417 response merely indicates that the response chain does not
      support expectations (e.g., it passes through an HTTP/1.0 server).

   Requirements for servers:

   *  A server that receives a 100-continue expectation in an HTTP/1.0
      request MUST ignore that expectation.

   *  A server MAY omit sending a 100 (Continue) response if it has
      already received some or all of the content for the corresponding
      request, or if the framing indicates that there is no content.

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.

   *  A server that responds with a final status code before reading the
      entire request content SHOULD indicate whether it intends to close
      the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue
      reading the request content.

   Upon receiving an HTTP/1.1 (or later) request that has a method,
   target URI, and complete header section that contains a 100-continue
   expectation and indicates a request content will follow, a proxy MUST
   either:

   *  send an immediate response with a final status code, if that
      status can be determined by examining just the method, target URI,
      and header fields, or

   *  forward the request toward the origin server by sending a
      corresponding request-line and header section to the next inbound
      server.
-/

/- RFC 9110 §15.5.12, verbatim:

   The 411 (Length Required) status code indicates that the server
   refuses to accept the request without a defined Content-Length
   (Section 8.6).  The client MAY repeat the request if it adds a valid
   Content-Length header field containing the length of the request
   content.
-/

/- RFC 9110 §15.5.14, verbatim:

   The 413 (Content Too Large) status code indicates that the server is
   refusing to process a request because the request content is larger
   than the server is willing or able to process.  The server MAY
   terminate the request, if the protocol version in use allows it;
   otherwise, the server MAY close the connection.

   If the condition is temporary, the server SHOULD generate a
   Retry-After header field to indicate that it is temporary and after
   what time the client MAY try again.
-/

/- RFC 9110 §15.6.6, verbatim:

   The 505 (HTTP Version Not Supported) status code indicates that the
   server does not support, or refuses to support, the major version of
   HTTP that was used in the request message.  The server is indicating
   that it is unable or unwilling to complete the request using the same
   major version as the client, as described in Section 2.5, other than
   with this error message.  The server SHOULD generate a representation
   for the 505 response that describes why that version is not supported
   and what other protocols are supported by that server.
-/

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
  /-- an HTTP/1.0 request with Transfer-Encoding: "A server or client that
  receives an HTTP/1.0 message containing a Transfer-Encoding header field MUST
  treat the message as if the framing is faulty, even if a Content-Length is
  present, and close the connection after processing the message" (RFC 9112
  6.1). The server may answer it as a request with faulty framing, or decode it
  and answer it; either way it closes after (`ErrorMustClose`, `closeRequired`).
  RFC 9112 6.1 names no status for it. -/
  | oldTransferEncoding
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

/- RFC 9112 §2.1, verbatim:

     HTTP-message   = start-line CRLF
                      *( field-line CRLF )
                      CRLF
                      [ message-body ]
-/

/-- The header section has ended (under the choices), so the server can judge it. -/
def headComplete (ch : Choices) (input : Bytes) : Prop :=
  ∃ start fls rest, HeadSplitAny ch true input start fls rest

/- RFC 9112 §5.1, verbatim:

   Messages are parsed using a generic algorithm, independent of the
   individual field names.  The contents within a given field line value
   are not parsed until a later stage of message interpretation (usually
   after the message's entire field section has been processed).

   No whitespace is allowed between the field name and colon.  In the
   past, differences in the handling of such whitespace have led to
   security vulnerabilities in request routing and response handling.  A
   server MUST reject, with a response status code of 400 (Bad Request),
   any received request message that contains whitespace between a
   header field name and colon.  A proxy MUST remove any such whitespace
   from a response message before forwarding the message downstream.

   A field line value might be preceded and/or followed by optional
   whitespace (OWS); a single SP preceding the field line value is
   preferred for consistent readability by humans.  The field line value
   does not include that leading or trailing whitespace: OWS occurring
   before the first non-whitespace octet of the field line value, or
   after the last non-whitespace octet of the field line value, is
   excluded by parsers when extracting the field line value from a field
   line.
-/

/-- Some field line has whitespace between its name and the colon: a line, after
bare-CR handling, of the form token RWS ":" ... (RFC 9112 5.1). -/
def hasWsBeforeColon (ch : Choices) (input : Bytes) : Prop :=
  ∃ start fls rest, HeadSplit ch true input start fls rest ∧
    ∃ raw ∈ fls, ∃ norm, NormCR ch raw norm ∧ ∃ n w tail, norm = n ++ w ++ [bColon] ++ tail ∧
      token n ∧ RWS w

/- RFC 9112 §5.2, verbatim:

   Historically, HTTP/1.x field values could be extended over multiple
   lines by preceding each extra line with at least one space or
   horizontal tab (obs-fold).  This specification deprecates such line
   folding except within the "message/http" media type (Section 10.1).

     obs-fold     = OWS CRLF RWS
                  ; obsolete line folding

   A sender MUST NOT generate a message that includes line folding
   (i.e., that has any field line value that contains a match to the
   obs-fold rule) unless the message is intended for packaging within
   the "message/http" media type.

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.

   A proxy or gateway that receives an obs-fold in a response message
   that is not within a "message/http" container MUST either discard the
   message and replace it with a 502 (Bad Gateway) response, preferably
   with a representation explaining that unacceptable line folding was
   received, or replace each received obs-fold with one or more SP
   octets prior to interpreting the field value or forwarding the
   message downstream.

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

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

/- RFC 9112 §5.1, verbatim:

   Messages are parsed using a generic algorithm, independent of the
   individual field names.  The contents within a given field line value
   are not parsed until a later stage of message interpretation (usually
   after the message's entire field section has been processed).

   No whitespace is allowed between the field name and colon.  In the
   past, differences in the handling of such whitespace have led to
   security vulnerabilities in request routing and response handling.  A
   server MUST reject, with a response status code of 400 (Bad Request),
   any received request message that contains whitespace between a
   header field name and colon.  A proxy MUST remove any such whitespace
   from a response message before forwarding the message downstream.

   A field line value might be preceded and/or followed by optional
   whitespace (OWS); a single SP preceding the field line value is
   preferred for consistent readability by humans.  The field line value
   does not include that leading or trailing whitespace: OWS occurring
   before the first non-whitespace octet of the field line value, or
   after the last non-whitespace octet of the field line value, is
   excluded by parsers when extracting the field line value from a field
   line.
-/

/-- A field line as the server reads it to find where a rejected request ends:
a field line, or a field line with whitespace between the name and the colon
with that whitespace removed (the field name is the token before it, RFC 9112
5.1). -/
def RecvFieldLineFraming (ch : Choices) (s : Bytes) (f : Field) : Prop :=
  RecvFieldLine ch s f ∨
  ∃ w tail, s = f.name ++ w ++ tail ∧ RWS w ∧ RecvFieldLine ch (f.name ++ tail) f

/- RFC 9112 §5.1, verbatim:

   No whitespace is allowed between the field name and colon.  In the
   past, differences in the handling of such whitespace have led to
   security vulnerabilities in request routing and response handling.  A
   server MUST reject, with a response status code of 400 (Bad Request),
   any received request message that contains whitespace between a
   header field name and colon.  A proxy MUST remove any such whitespace
   from a response message before forwarding the message downstream.
-/

/- RFC 9112 §5.2, verbatim:

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.
-/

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

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   A recipient MUST parse an HTTP message as a sequence of octets in an
   encoding that is a superset of US-ASCII [USASCII].  Parsing an HTTP
   message as a stream of Unicode characters, without regard for the
   specific encoding, creates security vulnerabilities due to the
   varying ways that string processing libraries handle invalid
   multibyte character sequences that contain the octet LF (%x0A).
   String-based parsers can only be safely used within protocol elements
   after the element has been extracted from the message, such as within
   a header field line value after message parsing has delineated the
   individual field lines.

   Although the line terminator for the start-line and fields is the
   sequence CRLF, a recipient MAY recognize a single LF as a line
   terminator and ignore any preceding CR.

   A sender MUST NOT generate a bare CR (a CR character not immediately
   followed by LF) within any protocol elements other than the content.
   A recipient of such a bare CR MUST consider that element to be
   invalid or replace each bare CR with SP before processing the element
   or forwarding the message.

   Older HTTP/1.0 user agent implementations might send an extra CRLF
   after a POST request as a workaround for some early server
   applications that failed to read message body content that was not
   terminated by a line-ending.  An HTTP/1.1 user agent MUST NOT preface
   or follow a request with an extra CRLF.  If terminating the request
   message body with a line-ending is desired, then the user agent MUST
   count the terminating CRLF octets as part of the message body length.

   In the interest of robustness, a server that is expecting to receive
   and parse a request-line SHOULD ignore at least one empty line (CRLF)
   received prior to the request-line.

   A sender MUST NOT send whitespace between the start-line and the
   first header field.

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.

   When a server listening only for HTTP request messages, or processing
   what appears from the start-line to be an HTTP request message,
   receives a sequence of octets that does not match the HTTP-message
   grammar aside from the robustness exceptions listed above, the server
   SHOULD respond with a 400 (Bad Request) response and close the
   connection.
-/

/- RFC 9112 §3, verbatim:

   A request-line begins with a method token, followed by a single space
   (SP), the request-target, and another single space (SP), and ends
   with the protocol version.

     request-line   = method SP request-target SP HTTP-version

   Although the request-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the CRLF terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in request
   smuggling security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.2).

   HTTP does not place a predefined limit on the length of a request-
   line, as described in Section 2.3 of [HTTP].  A server that receives
   a method longer than any that it implements SHOULD respond with a 501
   (Not Implemented) status code.  A server that receives a request-
   target longer than any URI it wishes to parse MUST respond with a 414
   (URI Too Long) status code (see Section 15.5.15 of [HTTP]).

   Various ad hoc limitations on request-line length are found in
   practice.  It is RECOMMENDED that all HTTP senders and recipients
   support, at a minimum, request-line lengths of 8000 octets.
-/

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

/- RFC 9112 §5.2, verbatim:

   Historically, HTTP/1.x field values could be extended over multiple
   lines by preceding each extra line with at least one space or
   horizontal tab (obs-fold).  This specification deprecates such line
   folding except within the "message/http" media type (Section 10.1).

     obs-fold     = OWS CRLF RWS
                  ; obsolete line folding

   A sender MUST NOT generate a message that includes line folding
   (i.e., that has any field line value that contains a match to the
   obs-fold rule) unless the message is intended for packaging within
   the "message/http" media type.

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.

   A proxy or gateway that receives an obs-fold in a response message
   that is not within a "message/http" container MUST either discard the
   message and replace it with a 502 (Bad Gateway) response, preferably
   with a representation explaining that unacceptable line folding was
   received, or replace each received obs-fold with one or more SP
   octets prior to interpreting the field value or forwarding the
   message downstream.

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

/-- The trailer section of the request's chunked body has an obs-fold: a
whitespace-preceded line after a field line (RFC 9112 5.2 covers the whole
request message). -/
def hasTrailerObsFold (ch : Choices) (input : Bytes) : Prop :=
  ∃ rl fs ah others, headDecodes ch input rl fs ah ∧
    Framing ch ⟨true, [], 0, fs⟩ (.ok (.chunked others)) ∧
    ∃ tlines norms, ChunkedTrailerLines ch ah tlines ∧ Each2 (NormCR ch) tlines norms ∧
      ∃ pre a c post, norms = pre ++ a :: c :: post ∧ startsWs a = false ∧ startsWs c = true

/- RFC 9112 §5.2, verbatim:

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.
-/

/-- obs-fold in the request, with the server choosing to reject (RFC 9112 5.2). -/
def obsFoldErrorAt (ch : Choices) (input : Bytes) : Prop :=
  ch.obsFold = .reject ∧ (Inevitably ch input (hasObsFold ch) ∨ hasTrailerObsFold ch input)

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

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

/- RFC 9112 §7.1, verbatim:

     chunk          = chunk-size [ chunk-ext ] CRLF
                      chunk-data CRLF
     chunk-size     = 1*HEXDIG
     last-chunk     = 1*("0") [ chunk-ext ] CRLF
-/

/-- The chunk extension octets of a chunk-size line: what follows its chunk-size
(`ChunkSizeLine`: chunk-size = 1*HEXDIG, then chunk-ext; RFC 9112 7.1, 7.1.1),
BWS and separators included. -/
def chunkExtOctets (line : Bytes) : Nat := (line.dropWhile isHexdig).length

/-- The line that starts at the front of `s`, as far as it has arrived, without
its line end. -/
def lineStart (s : Bytes) : Bytes :=
  let l := s.takeWhile (fun x => x != bLF)
  if l.getLast? = some bCR then l.dropLast else l

/- RFC 9112 §7.1.1, verbatim:

   A recipient MUST ignore unrecognized chunk extensions.  A server
   ought to limit the total length of chunk extensions received in a
   request to an amount reasonable for the services provided, in the
   same way that it applies length limitations and timeouts for other
   parts of a message, and generate an appropriate 4xx (Client Error)
   response if that amount is exceeded.
-/

/-- `n` octets of chunk extensions have arrived in the chunked body at the front
of `s` (RFC 9112 7.1.1: "the total length of chunk extensions received in a
request"): those of whole chunks, and those of the chunk-size or last-chunk
line that follows them, as far as it has arrived. -/
def ChunkExtReceived (ch : Choices) (s : Bytes) (n : Nat) : Prop :=
  ∃ parts chunks tail, s = concat parts ++ tail ∧ Each2 (RecvChunk ch) parts chunks ∧
    n = ((parts.map (fun p => chunkExtOctets (lineStart p))).sum) +
      chunkExtOctets (lineStart tail)

/- RFC 9112 §3.3, verbatim:

   The target URI is the request-target when the request-target is in
   absolute-form.  In that case, a server will parse the URI into its
   generic components for further evaluation.

   Otherwise, the server reconstructs the target URI from the connection
   context and various parts of the request message in order to identify
   the target resource (Section 7.1 of [HTTP]):

   *  If the server's configuration provides for a fixed URI scheme, or
      a scheme is provided by a trusted outbound gateway, that scheme is
      used for the target URI.  This is common in large-scale
      deployments because a gateway server will receive the client's
      connection context and replace that with their own connection to
      the inbound server.  Otherwise, if the request is received over a
      secured connection, the target URI's scheme is "https"; if not,
      the scheme is "http".

   *  If the request-target is in authority-form, the target URI's
      authority component is the request-target.  Otherwise, the target
      URI's authority component is the field value of the Host header
      field.  If there is no Host header field or if its field value is
      empty or invalid, the target URI's authority component is empty.

   *  If the request-target is in authority-form or asterisk-form, the
      target URI's combined path and query component is empty.
      Otherwise, the target URI's combined path and query component is
      the request-target.

   *  The components of a reconstructed target URI, once determined as
      above, can be recombined into absolute-URI form by concatenating
      the scheme, "://", authority, and combined path and query
      component.

   If the target URI's authority component is empty and its URI scheme
   requires a non-empty authority (as is the case for "http" and
   "https"), the server can reject the request or determine whether a
   configured default applies that is consistent with the incoming
   connection's context.  Context might include connection details like
   address and port, what security has been applied, and locally defined
   information specific to that server's configuration.  An empty
   authority is replaced with the configured default before further
   processing of the request.
-/

/-- The scheme of the request's target URI as the server reconstructs it (RFC
9112 3.3): the absolute-form's own, else the connection's. -/
def targetScheme (tctx : TargetContext) : Target → Bytes
  | .absolute u => u.scheme
  | _ => tctx.fixedScheme.getD (if tctx.secured then str "https" else str "http")

/- RFC 9110 §7.4, verbatim:

   Unless the connection is from a trusted gateway, an origin server
   MUST reject a request if any scheme-specific requirements for the
   target URI are not met.  In particular, a request for an "https"
   resource MUST be rejected unless it has been received over a
   connection that has been secured via a certificate valid for that
   target URI's origin, as defined by Section 4.2.2.
-/

/-- RFC 9110 7.4: the request is for an "https" resource and the connection is
not secured via a certificate valid for that origin, and is not from a trusted
gateway. A CONNECT target names a tunnel destination, not a resource of this
origin. -/
def MisdirectedAt (tctx : TargetContext) (rl : RequestLine) (fs : List Field) : Prop :=
  tctx.trustedGateway = false ∧ (∀ h p, rl.target ≠ .authority h p) ∧
  ciEq (targetScheme tctx rl.target) (str "https") = true ∧
  ¬ (tctx.secured = true ∧
    ∃ a, hostInfoOf rl.target fs = some a ∧ tctx.certificateValidFor a = true)

/- RFC 9112 §2.2, verbatim:

   A recipient MUST parse an HTTP message as a sequence of octets in an
   encoding that is a superset of US-ASCII [USASCII].  Parsing an HTTP
   message as a stream of Unicode characters, without regard for the
   specific encoding, creates security vulnerabilities due to the
   varying ways that string processing libraries handle invalid
   multibyte character sequences that contain the octet LF (%x0A).
   String-based parsers can only be safely used within protocol elements
   after the element has been extracted from the message, such as within
   a header field line value after message parsing has delineated the
   individual field lines.

   Older HTTP/1.0 user agent implementations might send an extra CRLF
   after a POST request as a workaround for some early server
   applications that failed to read message body content that was not
   terminated by a line-ending.  An HTTP/1.1 user agent MUST NOT preface
   or follow a request with an extra CRLF.  If terminating the request
   message body with a line-ending is desired, then the user agent MUST
   count the terminating CRLF octets as part of the message body length.

   In the interest of robustness, a server that is expecting to receive
   and parse a request-line SHOULD ignore at least one empty line (CRLF)
   received prior to the request-line.

   When a server listening only for HTTP request messages, or processing
   what appears from the start-line to be an HTTP request message,
   receives a sequence of octets that does not match the HTTP-message
   grammar aside from the robustness exceptions listed above, the server
   SHOULD respond with a 400 (Bad Request) response and close the
   connection.
-/

/- RFC 9112 §3, verbatim:

   HTTP does not place a predefined limit on the length of a request-
   line, as described in Section 2.3 of [HTTP].  A server that receives
   a method longer than any that it implements SHOULD respond with a 501
   (Not Implemented) status code.  A server that receives a request-
   target longer than any URI it wishes to parse MUST respond with a 414
   (URI Too Long) status code (see Section 15.5.15 of [HTTP]).
-/

/- RFC 9112 §5.2, verbatim:

   A sender MUST NOT generate a message that includes line folding
   (i.e., that has any field line value that contains a match to the
   obs-fold rule) unless the message is intended for packaging within
   the "message/http" media type.

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.

   A proxy or gateway that receives an obs-fold in a response message
   that is not within a "message/http" container MUST either discard the
   message and replace it with a 502 (Bad Gateway) response, preferably
   with a representation explaining that unacceptable line folding was
   received, or replace each received obs-fold with one or more SP
   octets prior to interpreting the field value or forwarding the
   message downstream.

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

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
  | .oldTransferEncoding => ∃ rl fs ah, headDecodes ch input rl fs ah ∧
      framingForbidsReuse false rl.version fs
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

/- RFC 9112 §3, verbatim:

   HTTP does not place a predefined limit on the length of a request-
   line, as described in Section 2.3 of [HTTP].  A server that receives
   a method longer than any that it implements SHOULD respond with a 501
   (Not Implemented) status code.  A server that receives a request-
   target longer than any URI it wishes to parse MUST respond with a 414
   (URI Too Long) status code (see Section 15.5.15 of [HTTP]).
-/

/- RFC 9112 §3.2, verbatim:

   Recipients of an invalid request-line SHOULD respond with either a
   400 (Bad Request) error or a 301 (Moved Permanently) redirect with
   the request-target properly encoded.  A recipient SHOULD NOT attempt
   to autocorrect and then process the request without a redirect, since
   the invalid request-line might be deliberately crafted to bypass
   security filters along the request chain.

   A server MUST respond with a 400 (Bad Request) status code to any
   HTTP/1.1 request message that lacks a Host header field and to any
   request message that contains more than one Host header field line or
   a Host header field with an invalid field value.
-/

/- RFC 9112 §5.1, verbatim:

   No whitespace is allowed between the field name and colon.  In the
   past, differences in the handling of such whitespace have led to
   security vulnerabilities in request routing and response handling.  A
   server MUST reject, with a response status code of 400 (Bad Request),
   any received request message that contains whitespace between a
   header field name and colon.  A proxy MUST remove any such whitespace
   from a response message before forwarding the message downstream.
-/

/- RFC 9112 §5.2, verbatim:

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.
-/

/- RFC 9112 §6.3, verbatim:

   4.  If a Transfer-Encoding header field is present and the chunked
       transfer coding (Section 7.1) is the final encoding, the message
       body length is determined by reading and decoding the chunked
       data until the transfer coding indicates the data is complete.

       If a Transfer-Encoding header field is present in a response and
       the chunked transfer coding is not the final encoding, the
       message body length is determined by reading the connection until
       it is closed by the server.

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.

   A server MAY reject a request that contains a message body but not a
   Content-Length by responding with 411 (Length Required).
-/

/- RFC 9112 §7.1.1, verbatim:

   A recipient MUST ignore unrecognized chunk extensions.  A server
   ought to limit the total length of chunk extensions received in a
   request to an amount reasonable for the services provided, in the
   same way that it applies length limitations and timeouts for other
   parts of a message, and generate an appropriate 4xx (Client Error)
   response if that amount is exceeded.
-/

/- RFC 9110 §5.4, verbatim:

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).
-/

/- RFC 9110 §15.5.12, verbatim:

   The 411 (Length Required) status code indicates that the server
   refuses to accept the request without a defined Content-Length
   (Section 8.6).  The client MAY repeat the request if it adds a valid
   Content-Length header field containing the length of the request
   content.
-/

/- RFC 9110 §15.5.14, verbatim:

   The 413 (Content Too Large) status code indicates that the server is
   refusing to process a request because the request content is larger
   than the server is willing or able to process.  The server MAY
   terminate the request, if the protocol version in use allows it;
   otherwise, the server MAY close the connection.
-/

/- RFC 9110 §15.5.18, verbatim:

   The 417 (Expectation Failed) status code indicates that the
   expectation given in the request's Expect header field
   (Section 10.1.1) could not be met by at least one of the inbound
   servers.
-/

/- RFC 9110 §15.6.6, verbatim:

   The 505 (HTTP Version Not Supported) status code indicates that the
   server does not support, or refuses to support, the major version of
   HTTP that was used in the request message.  The server is indicating
   that it is unable or unwilling to complete the request using the same
   major version as the client, as described in Section 2.5, other than
   with this error message.  The server SHOULD generate a representation
   for the 505 response that describes why that version is not supported
   and what other protocols are supported by that server.
-/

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

/- RFC 9112 §6.1, verbatim:

   A server MAY reject a request that contains both Content-Length and
   Transfer-Encoding or process such a request in accordance with the
   Transfer-Encoding alone.  Regardless, the server MUST close the
   connection after responding to such a request to avoid the potential
   attacks.
-/

/- RFC 9112 §6.3, verbatim:

   4.  If a Transfer-Encoding header field is present and the chunked
       transfer coding (Section 7.1) is the final encoding, the message
       body length is determined by reading and decoding the chunked
       data until the transfer coding indicates the data is complete.

       If a Transfer-Encoding header field is present in a response and
       the chunked transfer coding is not the final encoding, the
       message body length is determined by reading the connection until
       it is closed by the server.

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.
-/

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
  | .oldTransferEncoding => true
  | _ => false

/- RFC 9112 §2.2, verbatim:

   When a server listening only for HTTP request messages, or processing
   what appears from the start-line to be an HTTP request message,
   receives a sequence of octets that does not match the HTTP-message
   grammar aside from the robustness exceptions listed above, the server
   SHOULD respond with a 400 (Bad Request) response and close the
   connection.
-/

/- RFC 9112 §3, verbatim:

   Although the request-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the CRLF terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in request
   smuggling security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.2).

   HTTP does not place a predefined limit on the length of a request-
   line, as described in Section 2.3 of [HTTP].  A server that receives
   a method longer than any that it implements SHOULD respond with a 501
   (Not Implemented) status code.  A server that receives a request-
   target longer than any URI it wishes to parse MUST respond with a 414
   (URI Too Long) status code (see Section 15.5.15 of [HTTP]).
-/

/- RFC 9112 §6.1, verbatim:

   The Transfer-Encoding header field lists the transfer coding names
   corresponding to the sequence of transfer codings that have been (or
   will be) applied to the content in order to form the message body.
   Transfer codings are defined in Section 7.

     Transfer-Encoding = #transfer-coding
                          ; defined in [HTTP], Section 10.1.4

   Transfer-Encoding is analogous to the Content-Transfer-Encoding field
   of MIME, which was designed to enable safe transport of binary data
   over a 7-bit transport service ([RFC2045], Section 6).  However, safe
   transport has a different focus for an 8bit-clean transfer protocol.
   In HTTP's case, Transfer-Encoding is primarily intended to accurately
   delimit dynamically generated content.  It also serves to distinguish
   encodings that are only applied in transit from the encodings that
   are a characteristic of the selected representation.

   A recipient MUST be able to parse the chunked transfer coding
   (Section 7.1) because it plays a crucial role in framing messages
   when the content size is not known in advance.  A sender MUST NOT
   apply the chunked transfer coding more than once to a message body
   (i.e., chunking an already chunked message is not allowed).  If any
   transfer coding other than chunked is applied to a request's content,
   the sender MUST apply chunked as the final transfer coding to ensure
   that the message is properly framed.  If any transfer coding other
   than chunked is applied to a response's content, the sender MUST
   either apply chunked as the final transfer coding or terminate the
   message by closing the connection.

   For example,

   Transfer-Encoding: gzip, chunked

   indicates that the content has been compressed using the gzip coding
   and then chunked using the chunked coding while forming the message
   body.

   Unlike Content-Encoding (Section 8.4.1 of [HTTP]), Transfer-Encoding
   is a property of the message, not of the representation.  Any
   recipient along the request/response chain MAY decode the received
   transfer coding(s) or apply additional transfer coding(s) to the
   message body, assuming that corresponding changes are made to the
   Transfer-Encoding field value.  Additional information about the
   encoding parameters can be provided by other header fields not
   defined by this specification.

   Transfer-Encoding MAY be sent in a response to a HEAD request or in a
   304 (Not Modified) response (Section 15.4.5 of [HTTP]) to a GET
   request, neither of which includes a message body, to indicate that
   the origin server would have applied a transfer coding to the message
   body if the request had been an unconditional GET.  This indication
   is not required, however, because any recipient on the response chain
   (including the origin server) can remove transfer codings when they
   are not needed.

   A server MUST NOT send a Transfer-Encoding header field in any
   response with a status code of 1xx (Informational) or 204 (No
   Content).  A server MUST NOT send a Transfer-Encoding header field in
   any 2xx (Successful) response to a CONNECT request (Section 9.3.6 of
   [HTTP]).

   A server that receives a request message with a transfer coding it
   does not understand SHOULD respond with 501 (Not Implemented).

   Transfer-Encoding was added in HTTP/1.1.  It is generally assumed
   that implementations advertising only HTTP/1.0 support will not
   understand how to process transfer-encoded content, and that an
   HTTP/1.0 message received with a Transfer-Encoding is likely to have
   been forwarded without proper handling of the chunked transfer coding
   in transit.

   A client MUST NOT send a request containing Transfer-Encoding unless
   it knows the server will handle HTTP/1.1 requests (or later minor
   revisions); such knowledge might be in the form of specific user
   configuration or by remembering the version of a prior received
   response.  A server MUST NOT send a response containing Transfer-
   Encoding unless the corresponding request indicates HTTP/1.1 (or
   later minor revisions).

   Early implementations of Transfer-Encoding would occasionally send
   both a chunked transfer coding for message framing and an estimated
   Content-Length header field for use by progress bars.  This is why
   Transfer-Encoding is defined as overriding Content-Length, as opposed
   to them being mutually incompatible.  Unfortunately, forwarding such
   a message can lead to vulnerabilities regarding request smuggling
   (Section 11.2) or response splitting (Section 11.1) attacks if any
   downstream recipient fails to parse the message according to this
   specification, particularly when a downstream recipient only
   implements HTTP/1.0.

   A server MAY reject a request that contains both Content-Length and
   Transfer-Encoding or process such a request in accordance with the
   Transfer-Encoding alone.  Regardless, the server MUST close the
   connection after responding to such a request to avoid the potential
   attacks.

   A server or client that receives an HTTP/1.0 message containing a
   Transfer-Encoding header field MUST treat the message as if the
   framing is faulty, even if a Content-Length is present, and close the
   connection after processing the message.  The message sender might
   have retained a portion of the message, in buffer, that could be
   misinterpreted by further use of the connection.
-/

/- RFC 9112 §7.1, verbatim:

   The chunked transfer coding wraps content in order to transfer it as
   a series of chunks, each with its own size indicator, followed by an
   OPTIONAL trailer section containing trailer fields.  Chunked enables
   content streams of unknown size to be transferred as a sequence of
   length-delimited buffers, which enables the sender to retain
   connection persistence and the recipient to know when it has received
   the entire message.

     chunked-body   = *chunk
                      last-chunk
                      trailer-section
                      CRLF

     chunk          = chunk-size [ chunk-ext ] CRLF
                      chunk-data CRLF
     chunk-size     = 1*HEXDIG
     last-chunk     = 1*("0") [ chunk-ext ] CRLF

     chunk-data     = 1*OCTET ; a sequence of chunk-size octets

   The chunk-size field is a string of hex digits indicating the size of
   the chunk-data in octets.  The chunked transfer coding is complete
   when a chunk with a chunk-size of zero is received, possibly followed
   by a trailer section, and finally terminated by an empty line.

   A recipient MUST be able to parse and decode the chunked transfer
   coding.

   HTTP/1.1 does not define any means to limit the size of a chunked
   response such that an intermediary can be assured of buffering the
   entire response.  Additionally, very large chunk sizes may cause
   overflows or loss of precision if their values are not represented
   accurately in a receiving implementation.  Therefore, recipients MUST
   anticipate potentially large hexadecimal numerals and prevent parsing
   errors due to integer conversion overflows or precision loss due to
   integer representation.

   The chunked coding does not define any parameters.  Their presence
   SHOULD be treated as an error.
-/

/- RFC 9112 §7.2, verbatim:

   The following transfer coding names for compression are defined by
   the same algorithm as their corresponding content coding:

   compress (and x-compress)
      See Section 8.4.1.1 of [HTTP].

   deflate
      See Section 8.4.1.2 of [HTTP].

   gzip (and x-gzip)
      See Section 8.4.1.3 of [HTTP].

   The compression codings do not define any parameters.  The presence
   of parameters with any of these compression codings SHOULD be treated
   as an error.
-/

/- RFC 9110 §4.2.4, verbatim:

   The URI generic syntax for authority also includes a userinfo
   subcomponent ([URI], Section 3.2.1) for including user authentication
   information in the URI.  In that subcomponent, the use of the format
   "user:password" is deprecated.

   Some implementations make use of the userinfo component for internal
   configuration of authentication information, such as within command
   invocation options, configuration files, or bookmark lists, even
   though such usage might expose a user identifier or password.

   A sender MUST NOT generate the userinfo subcomponent (and its "@"
   delimiter) when an "http" or "https" URI reference is generated
   within a message as a target URI or field value.

   Before making use of an "http" or "https" URI reference received from
   an untrusted source, a recipient SHOULD parse for userinfo and treat
   its presence as an error; it is likely being used to obscure the
   authority for the sake of phishing attacks.
-/

/- RFC 9110 §9.3.6, verbatim:

   The CONNECT method requests that the recipient establish a tunnel to
   the destination origin server identified by the request target and,
   if successful, thereafter restrict its behavior to blind forwarding
   of data, in both directions, until the tunnel is closed.  Tunnels are
   commonly used to create an end-to-end virtual connection, through one
   or more proxies, which can then be secured using TLS (Transport Layer
   Security, [TLS13]).

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,

   CONNECT server.example.com:80 HTTP/1.1
   Host: server.example.com

   A server MUST reject a CONNECT request that targets an empty or
   invalid port number, typically by responding with a 400 (Bad Request)
   status code.

   Because CONNECT changes the request/response nature of an HTTP
   connection, specific HTTP versions might have different ways of
   mapping its semantics into the protocol's wire format.

   CONNECT is intended for use in requests to a proxy.  The recipient
   can establish a tunnel either by directly connecting to the server
   identified by the request target or, if configured to use another
   proxy, by forwarding the CONNECT request to the next inbound proxy.
   An origin server MAY accept a CONNECT request, but most origin
   servers do not implement CONNECT.

   Any 2xx (Successful) response indicates that the sender (and all
   inbound proxies) will switch to tunnel mode immediately after the
   response header section; data received after that header section is
   from the server identified by the request target.  Any response other
   than a successful response indicates that the tunnel has not yet been
   formed.

   A tunnel is closed when a tunnel intermediary detects that either
   side has closed its connection: the intermediary MUST attempt to send
   any outstanding data that came from the closed side to the other
   side, close both connections, and then discard any remaining data
   left undelivered.

   Proxy authentication might be used to establish the authority to
   create a tunnel.  For example,

   CONNECT server.example.com:443 HTTP/1.1
   Host: server.example.com:443
   Proxy-Authorization: basic aGVsbG86d29ybGQ=

   There are significant risks in establishing a tunnel to arbitrary
   servers, particularly when the destination is a well-known or
   reserved TCP port that is not intended for Web traffic.  For example,
   a CONNECT to "example.com:25" would suggest that the proxy connect to
   the reserved port for SMTP traffic; if allowed, that could trick the
   proxy into relaying spam email.  Proxies that support CONNECT SHOULD
   restrict its use to a limited set of known ports or a configurable
   list of safe request targets.

   A server MUST NOT send any Transfer-Encoding or Content-Length header
   fields in a 2xx (Successful) response to CONNECT.  A client MUST
   ignore any Content-Length or Transfer-Encoding header fields received
   in a successful response to CONNECT.

   A CONNECT request message does not have content.  The interpretation
   of data sent after the header section of the CONNECT request message
   is specific to the version of HTTP in use.

   Responses to the CONNECT method are not cacheable.
-/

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

/- RFC 9112 §6.1, verbatim:

   A client MUST NOT send a request containing Transfer-Encoding unless
   it knows the server will handle HTTP/1.1 requests (or later minor
   revisions); such knowledge might be in the form of specific user
   configuration or by remembering the version of a prior received
   response.  A server MUST NOT send a response containing Transfer-
   Encoding unless the corresponding request indicates HTTP/1.1 (or
   later minor revisions).

   A server MAY reject a request that contains both Content-Length and
   Transfer-Encoding or process such a request in accordance with the
   Transfer-Encoding alone.  Regardless, the server MUST close the
   connection after responding to such a request to avoid the potential
   attacks.
-/

/- RFC 9112 §9.3, verbatim:

   A recipient determines whether a connection is persistent or not
   based on the protocol version and Connection header field
   (Section 7.6.1 of [HTTP]) in the most recently received message, if
   any:

   *  If the "close" connection option is present (Section 9.6), the
      connection will not persist after the current response; else,

   *  If the received protocol is HTTP/1.1 (or later), the connection
      will persist after the current response; else,

   *  If the received protocol is HTTP/1.0, the "keep-alive" connection
      option is present, either the recipient is not a proxy or the
      message is a response, and the recipient wishes to honor the
      HTTP/1.0 "keep-alive" mechanism, the connection will persist after
      the current response; otherwise,

   *  The connection will close after the current response.

   In order to remain persistent, all messages on a connection need to
   have a self-defined message length (i.e., one not defined by closure
   of the connection), as described in Section 6.  A server MUST read
   the entire request message body or close the connection after sending
   its response; otherwise, the remaining data on a persistent
   connection would be misinterpreted as the next request.  Likewise, a
   client MUST read the entire response message body if it intends to
   reuse the same connection for a subsequent request.
-/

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

/- RFC 9112 §9.3, verbatim:

   In order to remain persistent, all messages on a connection need to
   have a self-defined message length (i.e., one not defined by closure
   of the connection), as described in Section 6.  A server MUST read
   the entire request message body or close the connection after sending
   its response; otherwise, the remaining data on a persistent
   connection would be misinterpreted as the next request.  Likewise, a
   client MUST read the entire response message body if it intends to
   reuse the same connection for a subsequent request.
-/

/-- The head frames the request and its body has not fully arrived, and more
bytes could still complete it. A server may keep reading such a body before it
answers, even when an error already applies (RFC 9112 9.3: it MUST read the
entire body or close after responding). -/
def bodyPending (ch : Choices) (input : Bytes) (conn : ConnEnd) : Prop :=
  ∃ rl fs ah kind, headFrames ch input rl fs ah ∧ Framing ch ⟨true, [], 0, fs⟩ (.ok kind) ∧
    (¬ ∃ c t r tl, ReadBody ch true conn kind ah c t (some r) tl) ∧
    (∃ ext c t r tl, ReadBody ch true conn kind (ah ++ ext) c t (some r) tl)

/- RFC 9112 §9.3, verbatim:

   In order to remain persistent, all messages on a connection need to
   have a self-defined message length (i.e., one not defined by closure
   of the connection), as described in Section 6.  A server MUST read
   the entire request message body or close the connection after sending
   its response; otherwise, the remaining data on a persistent
   connection would be misinterpreted as the next request.  Likewise, a
   client MUST read the entire response message body if it intends to
   reuse the same connection for a subsequent request.
-/

/-- The request can be read to its end after an early response without closing:
its head frames it and the connection persists after it. -/
def canFinish (ch : Choices) (input : Bytes) : Prop :=
  ∃ rl fs ah kind, headFrames ch input rl fs ah ∧ ¬ closeRequired ch rl.version fs ∧
    Framing ch ⟨true, [], 0, fs⟩ (.ok kind)

/- RFC 9110 §10.1.1, verbatim:

   Requirements for servers:

   *  A server that receives a 100-continue expectation in an HTTP/1.0
      request MUST ignore that expectation.

   *  A server MAY omit sending a 100 (Continue) response if it has
      already received some or all of the content for the corresponding
      request, or if the framing indicates that there is no content.

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.

   *  A server that responds with a final status code before reading the
      entire request content SHOULD indicate whether it intends to close
      the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue
      reading the request content.
-/

/-- An outcome answers an applicable error: an error response, after which the
server closes or reads to the request's end; sent at once or before the content
has arrived (RFC 9110 10.1.1: "A server that responds with a final status code
before reading the entire request content SHOULD indicate whether it intends to
close the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue reading
the request content."). -/
def AnswersError (ch : Choices) (input : Bytes) (conn : ConnEnd) (e : RequestError) :
    ServerOutcome → Prop
  | .reject s r => ErrorStatusOk e s ∧
      (match r with
       | none => True
       | some rest => ErrorMustClose e = false ∧ RequestEnd ch input conn rest)
  | .respondEarly h s c => h = none ∧ ErrorStatusOk e s ∧ conn = .open ∧ bodyPending ch input conn ∧
      (c = false → ErrorMustClose e = false ∧ canFinish ch input)
  | _ => False

/- RFC 9112 §3.2, verbatim:

   Recipients of an invalid request-line SHOULD respond with either a
   400 (Bad Request) error or a 301 (Moved Permanently) redirect with
   the request-target properly encoded.  A recipient SHOULD NOT attempt
   to autocorrect and then process the request without a redirect, since
   the invalid request-line might be deliberately crafted to bypass
   security filters along the request chain.
-/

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
  | .oldTransferEncoding => true
  | _ => false

/- RFC 9112 §6.3, verbatim:

   A server MAY reject a request that contains a message body but not a
   Content-Length by responding with 411 (Length Required).
-/

/-- Errors the RFC only permits answering (MAY), with no SHOULD to do so. -/
def ErrorMayOnly : RequestError → Bool
  | .versionNotSupported => true
  | .lengthRequired => true
  | .contentTooLarge => true
  | .expectationFailed => true
  | .oldTransferEncoding => true
  | _ => false

/- RFC 9112 §3, verbatim:

   A request-line begins with a method token, followed by a single space
   (SP), the request-target, and another single space (SP), and ends
   with the protocol version.

     request-line   = method SP request-target SP HTTP-version

   Although the request-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the CRLF terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in request
   smuggling security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.2).

   HTTP does not place a predefined limit on the length of a request-
   line, as described in Section 2.3 of [HTTP].  A server that receives
   a method longer than any that it implements SHOULD respond with a 501
   (Not Implemented) status code.  A server that receives a request-
   target longer than any URI it wishes to parse MUST respond with a 414
   (URI Too Long) status code (see Section 15.5.15 of [HTTP]).

   Various ad hoc limitations on request-line length are found in
   practice.  It is RECOMMENDED that all HTTP senders and recipients
   support, at a minimum, request-line lengths of 8000 octets.
-/

/- RFC 9112 §5.1, verbatim:

   Messages are parsed using a generic algorithm, independent of the
   individual field names.  The contents within a given field line value
   are not parsed until a later stage of message interpretation (usually
   after the message's entire field section has been processed).

   No whitespace is allowed between the field name and colon.  In the
   past, differences in the handling of such whitespace have led to
   security vulnerabilities in request routing and response handling.  A
   server MUST reject, with a response status code of 400 (Bad Request),
   any received request message that contains whitespace between a
   header field name and colon.  A proxy MUST remove any such whitespace
   from a response message before forwarding the message downstream.

   A field line value might be preceded and/or followed by optional
   whitespace (OWS); a single SP preceding the field line value is
   preferred for consistent readability by humans.  The field line value
   does not include that leading or trailing whitespace: OWS occurring
   before the first non-whitespace octet of the field line value, or
   after the last non-whitespace octet of the field line value, is
   excluded by parsers when extracting the field line value from a field
   line.
-/

/- RFC 9112 §5.2, verbatim:

   Historically, HTTP/1.x field values could be extended over multiple
   lines by preceding each extra line with at least one space or
   horizontal tab (obs-fold).  This specification deprecates such line
   folding except within the "message/http" media type (Section 10.1).

     obs-fold     = OWS CRLF RWS
                  ; obsolete line folding

   A sender MUST NOT generate a message that includes line folding
   (i.e., that has any field line value that contains a match to the
   obs-fold rule) unless the message is intended for packaging within
   the "message/http" media type.

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.

   A proxy or gateway that receives an obs-fold in a response message
   that is not within a "message/http" container MUST either discard the
   message and replace it with a 502 (Bad Gateway) response, preferably
   with a representation explaining that unacceptable line folding was
   received, or replace each received obs-fold with one or more SP
   octets prior to interpreting the field value or forwarding the
   message downstream.

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

/- RFC 9112 §6.3, verbatim:

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.

   Unless a transfer coding other than chunked has been applied, a
   client that sends a request containing a message body SHOULD use a
   valid Content-Length header field if the message body length is known
   in advance, rather than the chunked transfer coding, since some
   existing services respond to chunked with a 411 (Length Required)
   status code even though they understand the chunked transfer coding.
   This is typically because such services are implemented via a gateway
   that requires a content length in advance of being called, and the
   server is unable or unwilling to buffer the entire request before
   processing.
-/

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

/-- Errors with an explicitly required status or status class take precedence
over optional and generic error responses (RFC 9112 3, 3.2, 5.1, 5.2, 6.3;
RFC 9110 5.4). The RFC does not prescribe precedence between simultaneous
mandatory errors; one applicable mandatory error is answered. -/
def ErrorHasRequiredStatus : RequestError → Bool
  | .wsBeforeColon | .obsFold | .host | .targetTooLong | .headerTooLarge | .trailerTooLarge => true
  | .framing .teNotChunkedFinal | .framing .invalidContentLength | .framing .repeatedClRejected |
    .framing .invalidTransferEncoding => true
  | _ => false

/- RFC 9112 §3, verbatim:

   A request-line begins with a method token, followed by a single space
   (SP), the request-target, and another single space (SP), and ends
   with the protocol version.

     request-line   = method SP request-target SP HTTP-version

   Although the request-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the CRLF terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in request
   smuggling security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.2).

   HTTP does not place a predefined limit on the length of a request-
   line, as described in Section 2.3 of [HTTP].  A server that receives
   a method longer than any that it implements SHOULD respond with a 501
   (Not Implemented) status code.  A server that receives a request-
   target longer than any URI it wishes to parse MUST respond with a 414
   (URI Too Long) status code (see Section 15.5.15 of [HTTP]).

   Various ad hoc limitations on request-line length are found in
   practice.  It is RECOMMENDED that all HTTP senders and recipients
   support, at a minimum, request-line lengths of 8000 octets.
-/

/- RFC 9112 §5.1, verbatim:

   Messages are parsed using a generic algorithm, independent of the
   individual field names.  The contents within a given field line value
   are not parsed until a later stage of message interpretation (usually
   after the message's entire field section has been processed).

   No whitespace is allowed between the field name and colon.  In the
   past, differences in the handling of such whitespace have led to
   security vulnerabilities in request routing and response handling.  A
   server MUST reject, with a response status code of 400 (Bad Request),
   any received request message that contains whitespace between a
   header field name and colon.  A proxy MUST remove any such whitespace
   from a response message before forwarding the message downstream.

   A field line value might be preceded and/or followed by optional
   whitespace (OWS); a single SP preceding the field line value is
   preferred for consistent readability by humans.  The field line value
   does not include that leading or trailing whitespace: OWS occurring
   before the first non-whitespace octet of the field line value, or
   after the last non-whitespace octet of the field line value, is
   excluded by parsers when extracting the field line value from a field
   line.
-/

/- RFC 9112 §5.2, verbatim:

   Historically, HTTP/1.x field values could be extended over multiple
   lines by preceding each extra line with at least one space or
   horizontal tab (obs-fold).  This specification deprecates such line
   folding except within the "message/http" media type (Section 10.1).

     obs-fold     = OWS CRLF RWS
                  ; obsolete line folding

   A sender MUST NOT generate a message that includes line folding
   (i.e., that has any field line value that contains a match to the
   obs-fold rule) unless the message is intended for packaging within
   the "message/http" media type.

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.

   A proxy or gateway that receives an obs-fold in a response message
   that is not within a "message/http" container MUST either discard the
   message and replace it with a 502 (Bad Gateway) response, preferably
   with a representation explaining that unacceptable line folding was
   received, or replace each received obs-fold with one or more SP
   octets prior to interpreting the field value or forwarding the
   message downstream.

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

/- RFC 9112 §6.3, verbatim:

   The length of a message body is determined by one of the following
   (in order of precedence):

   1.  Any response to a HEAD request and any response with a 1xx
       (Informational), 204 (No Content), or 304 (Not Modified) status
       code is always terminated by the first empty line after the
       header fields, regardless of the header fields present in the
       message, and thus cannot contain a message body or trailer
       section.

   2.  Any 2xx (Successful) response to a CONNECT request implies that
       the connection will become a tunnel immediately after the empty
       line that concludes the header fields.  A client MUST ignore any
       Content-Length or Transfer-Encoding header fields received in
       such a message.

   3.  If a message is received with both a Transfer-Encoding and a
       Content-Length header field, the Transfer-Encoding overrides the
       Content-Length.  Such a message might indicate an attempt to
       perform request smuggling (Section 11.2) or response splitting
       (Section 11.1) and ought to be handled as an error.  An
       intermediary that chooses to forward the message MUST first
       remove the received Content-Length field and process the
       Transfer-Encoding (as described below) prior to forwarding the
       message downstream.

   4.  If a Transfer-Encoding header field is present and the chunked
       transfer coding (Section 7.1) is the final encoding, the message
       body length is determined by reading and decoding the chunked
       data until the transfer coding indicates the data is complete.

       If a Transfer-Encoding header field is present in a response and
       the chunked transfer coding is not the final encoding, the
       message body length is determined by reading the connection until
       it is closed by the server.

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.

   6.  If a valid Content-Length header field is present without
       Transfer-Encoding, its decimal value defines the expected message
       body length in octets.  If the sender closes the connection or
       the recipient times out before the indicated number of octets are
       received, the recipient MUST consider the message to be
       incomplete and close the connection.

   7.  If this is a request message and none of the above are true, then
       the message body length is zero (no message body is present).

   8.  Otherwise, this is a response message without a declared message
       body length, so the message body length is determined by the
       number of octets received prior to the server closing the
       connection.

   Since there is no way to distinguish a successfully completed, close-
   delimited response message from a partially received message
   interrupted by network failure, a server SHOULD generate encoding or
   length-delimited messages whenever possible.  The close-delimiting
   feature exists primarily for backwards compatibility with HTTP/1.0.

      |  *Note:* Request messages are never close-delimited because they
      |  are always explicitly framed by length or transfer coding, with
      |  the absence of both implying the request ends immediately after
      |  the header section.

   A server MAY reject a request that contains a message body but not a
   Content-Length by responding with 411 (Length Required).

   Unless a transfer coding other than chunked has been applied, a
   client that sends a request containing a message body SHOULD use a
   valid Content-Length header field if the message body length is known
   in advance, rather than the chunked transfer coding, since some
   existing services respond to chunked with a 411 (Length Required)
   status code even though they understand the chunked transfer coding.
   This is typically because such services are implemented via a gateway
   that requires a content length in advance of being called, and the
   server is unable or unwilling to buffer the entire request before
   processing.

   A user agent that sends a request that contains a message body MUST
   send either a valid Content-Length header field or use the chunked
   transfer coding.  A client MUST NOT use the chunked transfer coding
   unless it knows the server will handle HTTP/1.1 (or later) requests;
   such knowledge can be in the form of specific user configuration or
   by remembering the version of a prior received response.

   If the final response to the last request on a connection has been
   completely received and there remains additional data to read, a user
   agent MAY discard the remaining data or attempt to determine if that
   data belongs as part of the prior message body, which might be the
   case if the prior message's Content-Length value is incorrect.  A
   client MUST NOT process, cache, or forward such extra data as a
   separate response, since such behavior would be vulnerable to cache
   poisoning.
-/

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

/-- Specific required statuses outrank a general 4xx requirement when both
apply (RFC 9112 3, 3.2, 5.1, 5.2, 6.3; RFC 9110 5.4). If two different exact
statuses apply, the RFC supplies no relative precedence. -/
def ErrorExactStatus : RequestError → Option Nat
  | .wsBeforeColon | .obsFold | .host => some 400
  | .targetTooLong => some 414
  | .framing .teNotChunkedFinal | .framing .invalidContentLength | .framing .repeatedClRejected |
    .framing .invalidTransferEncoding => some 400
  | _ => none

/- RFC 9110 §10.1.1, verbatim:

   Requirements for servers:

   *  A server that receives a 100-continue expectation in an HTTP/1.0
      request MUST ignore that expectation.

   *  A server MAY omit sending a 100 (Continue) response if it has
      already received some or all of the content for the corresponding
      request, or if the framing indicates that there is no content.

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.

   *  A server that responds with a final status code before reading the
      entire request content SHOULD indicate whether it intends to close
      the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue
      reading the request content.

   Upon receiving an HTTP/1.1 (or later) request that has a method,
   target URI, and complete header section that contains a 100-continue
   expectation and an indication that request content will follow, an
   origin server MUST send either:

   *  an immediate response with a final status code, if that status can
      be determined by examining just the method, target URI, and header
      fields, or

   *  an immediate 100 (Continue) response to encourage the client to
      send the request content.
-/

/-- The framing indicates that request content will follow: chunked, or a
Content-Length above 0 (RFC 9110 10.1.1: "an indication that request content will
follow"; "if the framing indicates that there is no content" the server may omit
100). -/
def contentFollows : BodyKind → Prop
  | .chunked _ => True
  | .length n => n > 0
  | _ => False

/- RFC 9110 §10.1.1, verbatim:

   Requirements for servers:

   *  A server that receives a 100-continue expectation in an HTTP/1.0
      request MUST ignore that expectation.

   *  A server MAY omit sending a 100 (Continue) response if it has
      already received some or all of the content for the corresponding
      request, or if the framing indicates that there is no content.

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.

   *  A server that responds with a final status code before reading the
      entire request content SHOULD indicate whether it intends to close
      the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue
      reading the request content.

   Upon receiving an HTTP/1.1 (or later) request that has a method,
   target URI, and complete header section that contains a 100-continue
   expectation and an indication that request content will follow, an
   origin server MUST send either:

   *  an immediate response with a final status code, if that status can
      be determined by examining just the method, target URI, and header
      fields, or

   *  an immediate 100 (Continue) response to encourage the client to
      send the request content.
-/

/-- RFC 9110 10.1.1: "Upon receiving an HTTP/1.1 (or later) request that has a
method, target URI, and complete header section that contains a 100-continue
expectation and an indication that request content will follow, an origin server
MUST send either:
*  an immediate response with a final status code, if that status can be
   determined by examining just the method, target URI, and header fields, or
*  an immediate 100 (Continue) response to encourage the client to send the
   request content.
The origin server MUST NOT wait for the content before sending the 100
(Continue) response." The rule binds while none of the content has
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

/- RFC 9112 §6.1, verbatim:

   A recipient MUST be able to parse the chunked transfer coding
   (Section 7.1) because it plays a crucial role in framing messages
   when the content size is not known in advance.  A sender MUST NOT
   apply the chunked transfer coding more than once to a message body
   (i.e., chunking an already chunked message is not allowed).  If any
   transfer coding other than chunked is applied to a request's content,
   the sender MUST apply chunked as the final transfer coding to ensure
   that the message is properly framed.  If any transfer coding other
   than chunked is applied to a response's content, the sender MUST
   either apply chunked as the final transfer coding or terminate the
   message by closing the connection.
-/

/- RFC 9112 §8, verbatim:

   A message body that uses the chunked transfer coding is incomplete if
   the zero-sized chunk that terminates the encoding has not been
   received.  A message that uses a valid Content-Length is incomplete
   if the size of the message body received (in octets) is less than the
   value given by Content-Length.  A response that has neither chunked
   transfer coding nor Content-Length is terminated by closure of the
   connection and, if the header section was received intact, is
   considered complete unless an error was indicated by the underlying
   connection (e.g., an "incomplete close" in TLS would leave the
   response incomplete, as described in Section 9.8).
-/

/- RFC 9112 §9.3, verbatim:

   A recipient determines whether a connection is persistent or not
   based on the protocol version and Connection header field
   (Section 7.6.1 of [HTTP]) in the most recently received message, if
   any:

   *  If the "close" connection option is present (Section 9.6), the
      connection will not persist after the current response; else,

   *  If the received protocol is HTTP/1.1 (or later), the connection
      will persist after the current response; else,

   *  If the received protocol is HTTP/1.0, the "keep-alive" connection
      option is present, either the recipient is not a proxy or the
      message is a response, and the recipient wishes to honor the
      HTTP/1.0 "keep-alive" mechanism, the connection will persist after
      the current response; otherwise,

   *  The connection will close after the current response.

   In order to remain persistent, all messages on a connection need to
   have a self-defined message length (i.e., one not defined by closure
   of the connection), as described in Section 6.  A server MUST read
   the entire request message body or close the connection after sending
   its response; otherwise, the remaining data on a persistent
   connection would be misinterpreted as the next request.  Likewise, a
   client MUST read the entire response message body if it intends to
   reuse the same connection for a subsequent request.
-/

/- RFC 9112 §9.5, verbatim:

   A client, server, or proxy MAY close the transport connection at any
   time.  For example, a client might have started to send a new request
   at the same time that the server has decided to close the "idle"
   connection.  From the server's point of view, the connection is being
   closed while it was idle, but from the client's point of view, a
   request is in progress.
-/

/- RFC 9110 §5.5, verbatim:

   Field values are usually constrained to the range of US-ASCII
   characters [USASCII].  Fields needing a greater range of characters
   can use an encoding, such as the one defined in [RFC8187].
   Historically, HTTP allowed field content with text in the ISO-8859-1
   charset [ISO-8859-1], supporting other charsets only through use of
   [RFC2047] encoding.  Specifications for newly defined fields SHOULD
   limit their values to visible US-ASCII octets (VCHAR), SP, and HTAB.
   A recipient SHOULD treat other allowed octets in field content (i.e.,
   obs-text) as opaque data.

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).

   Because commas (",") are used as the delimiter between members, they
   need to be treated with care if they are allowed as data within a
   member.  This is true for both list-based and singleton fields, since
   a singleton field might be erroneously sent with multiple members and
   detecting such errors improves interoperability.  Fields that expect
   to contain a comma within a member, such as within an HTTP-date or
   URI-reference element, ought to be defined with delimiters around
   that element to distinguish any comma within that data from potential
   list separators.

   Many fields (such as Content-Type, defined in Section 8.3) use a
   common syntax for parameters that allows both unquoted (token) and
   quoted (quoted-string) syntax for a parameter value (Section 5.6.6).
   Use of common syntax allows recipients to reuse existing parser
   components.  When allowing both forms, the meaning of a parameter
   value ought to be the same whether it was received as a token or a
   quoted string.
-/

/- RFC 9110 §10.1.1, verbatim:

   Requirements for servers:

   *  A server that receives a 100-continue expectation in an HTTP/1.0
      request MUST ignore that expectation.

   *  A server MAY omit sending a 100 (Continue) response if it has
      already received some or all of the content for the corresponding
      request, or if the framing indicates that there is no content.

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.

   *  A server that responds with a final status code before reading the
      entire request content SHOULD indicate whether it intends to close
      the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue
      reading the request content.

   The origin server MUST NOT wait for the content before sending the
   100 (Continue) response.
-/

/- RFC 9110 §15.2, verbatim:

   The 1xx (Informational) class of status code indicates an interim
   response for communicating connection status or request progress
   prior to completing the requested action and sending a final
   response.  Since HTTP/1.0 did not define any 1xx status codes, a
   server MUST NOT send a 1xx response to an HTTP/1.0 client.

   A proxy MUST forward 1xx responses unless the proxy itself requested
   the generation of the 1xx response.  For example, if a proxy adds an
   "Expect: 100-continue" header field when it forwards a request, then
   it need not forward the corresponding 100 (Continue) response(s).
-/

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
request whose content is still to come (RFC 9110 15.2: "a server MUST NOT send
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
  -- sending the 100 (Continue) response." For a request behind an earlier one
  -- still unanswered (`Progress.behind`) the answer cannot go yet: RFC 9112
  -- 9.3.2, "it MUST send the corresponding responses in the same order that the
  -- requests were received".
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

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   In the interest of robustness, a server that is expecting to receive
   and parse a request-line SHOULD ignore at least one empty line (CRLF)
   received prior to the request-line.

   When a server listening only for HTTP request messages, or processing
   what appears from the start-line to be an HTTP request message,
   receives a sequence of octets that does not match the HTTP-message
   grammar aside from the robustness exceptions listed above, the server
   SHOULD respond with a 400 (Bad Request) response and close the
   connection.
-/

/- RFC 9110 §4.2.4, verbatim:

   A sender MUST NOT generate the userinfo subcomponent (and its "@"
   delimiter) when an "http" or "https" URI reference is generated
   within a message as a target URI or field value.

   Before making use of an "http" or "https" URI reference received from
   an untrusted source, a recipient SHOULD parse for userinfo and treat
   its presence as an error; it is likely being used to obscure the
   authority for the sake of phishing attacks.
-/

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

/-- RFC 9110 2.3: "At a minimum, a recipient MUST be able to parse and process
protocol element lengths that are at least as long as the values that it
generates for those same protocol elements in other messages." For a server:
the limits `lim` its recipient holds (`ServerAllowed`) are at least the limits
`own` it generates its responses within (`ServerSendCtx.ownLimits`), for the
elements it both generates and receives: the field line, the header section
and the trailer section. -/
def ServerHoldsOwnLengths (own lim : Limits) : Prop :=
  own.maxFieldLine ≤ lim.maxFieldLine ∧ own.maxHeader ≤ lim.maxHeader ∧
    own.maxTrailer ≤ lim.maxTrailer

/-- A server conforms when, with one fixed set of limits, at least the limits
`own` it generates its responses within (RFC 9110 2.3, `ServerHoldsOwnLengths`),
each of its decisions is allowed, whatever it has already sent for the current
request. -/
def ServerConforms (impl : Progress → Bytes → ConnEnd → ServerOutcome)
    (understood : TransferCoding → Bool) (tctx : TargetContext) (defs : FieldDefs)
    (own : Limits) : Prop :=
  (∀ tc, isChunked tc = true ∧ tc.params = [] → understood tc = true) ∧
  ∃ lim, ServerHoldsOwnLengths own lim ∧ ∀ prog input conn,
    ServerAllowed lim understood tctx defs prog input conn (impl prog input conn)

/-! ## Client: what it may do with received bytes -/

/- RFC 9112 §6.3, verbatim:

   2.  Any 2xx (Successful) response to a CONNECT request implies that
       the connection will become a tunnel immediately after the empty
       line that concludes the header fields.  A client MUST ignore any
       Content-Length or Transfer-Encoding header fields received in
       such a message.
-/

/- RFC 9110 §7.8, verbatim:

   For example, if the Upgrade header field is received in a GET request
   and the server decides to switch protocols, it first responds with a
   101 (Switching Protocols) message in HTTP/1.1 and then immediately
   follows that with the new protocol's equivalent of a response to a
   GET on the target resource.  This allows a connection to be upgraded
   to protocols with the same semantics as HTTP without the latency cost
   of an additional round trip.  A server MUST NOT switch protocols
   unless the received message semantics can be honored by the new
   protocol; an OPTIONS request can be honored by any protocol.
-/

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

/- RFC 9112 §6.3, verbatim:

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.
-/

/- RFC 9112 §8, verbatim:

   A client that receives an incomplete response message, which can
   occur when a connection is closed prematurely or when decoding a
   supposedly chunked transfer coding fails, MUST record the message as
   incomplete.  Cache requirements for incomplete responses are defined
   in Section 3.3 of [CACHING].

   A message body that uses the chunked transfer coding is incomplete if
   the zero-sized chunk that terminates the encoding has not been
   received.  A message that uses a valid Content-Length is incomplete
   if the size of the message body received (in octets) is less than the
   value given by Content-Length.  A response that has neither chunked
   transfer coding nor Content-Length is terminated by closure of the
   connection and, if the header section was received intact, is
   considered complete unless an error was indicated by the underlying
   connection (e.g., an "incomplete close" in TLS would leave the
   response incomplete, as described in Section 9.8).
-/

/- RFC 9112 §9.5, verbatim:

   A client, server, or proxy MAY close the transport connection at any
   time.  For example, a client might have started to send a new request
   at the same time that the server has decided to close the "idle"
   connection.  From the server's point of view, the connection is being
   closed while it was idle, but from the client's point of view, a
   request is in progress.
-/

/- RFC 9110 §15, verbatim:

   The status code of a response is a three-digit integer code that
   describes the result of the request and the semantics of the
   response, including whether the request was successful and what
   content is enclosed (if any).  All valid status codes are within the
   range of 100 to 599, inclusive.

   The first digit of the status code defines the class of response.
   The last two digits do not have any categorization role.  There are
   five values for the first digit:

   *  1xx (Informational): The request was received, continuing process

   *  2xx (Successful): The request was successfully received,
      understood, and accepted

   *  3xx (Redirection): Further action needs to be taken in order to
      complete the request

   *  4xx (Client Error): The request contains bad syntax or cannot be
      fulfilled

   *  5xx (Server Error): The server failed to fulfill an apparently
      valid request

   HTTP status codes are extensible.  A client is not required to
   understand the meaning of all registered status codes, though such
   understanding is obviously desirable.  However, a client MUST
   understand the class of any status code, as indicated by the first
   digit, and treat an unrecognized status code as being equivalent to
   the x00 status code of that class.

   For example, if a client receives an unrecognized status code of 471,
   it can see from the first digit that there was something wrong with
   its request and treat the response as if it had received a 400 (Bad
   Request) status code.  The response message will usually contain a
   representation that explains the status.

   Values outside the range 100..599 are invalid.  Implementations often
   use three-digit integer values outside of that range (i.e., 600..999)
   for internal communication of non-HTTP status (e.g., library errors).
   A client that receives a response with an invalid status code SHOULD
   process the response as if it had a 5xx (Server Error) status code.

   A single request can have multiple associated responses: zero or more
   "interim" (non-final) responses with status codes in the
   "informational" (1xx) range, followed by exactly one "final" response
   with a status code in one of the other ranges.
-/

inductive ClientOutcome where
  /-- deliver the response `r`, processed as status `treatedAs` (RFC 9110 15) -/
  | response (r : Response) (treatedAs : Nat) (after : After)
  /-- record the response as incomplete; the connection is closed (RFC 9112 8) -/
  | incomplete
  /-- close the connection and discard the response (RFC 9112 6.3 item 5) -/
  | discard
  /-- close the connection on the client's own initiative (RFC 9112 9.5: "A
  client, server, or proxy MAY close the transport connection at any time"). A
  response not yet complete is then incomplete (RFC 9112 8). A complete valid
  response is not processed: RFC 9110 2.3 leaves that only for a response with
  an element longer than the client's own, or a status-line longer than the
  client reads (`ResponseWithin`, `ClientAllowedUnder`). -/
  | abort
  | wait
deriving DecidableEq, Repr

/- RFC 9112 §5.2, verbatim:

   A server that receives an obs-fold in a request message that is not
   within a "message/http" container MUST either reject the message by
   sending a 400 (Bad Request), preferably with a representation
   explaining that obsolete line folding is unacceptable, or replace
   each received obs-fold with one or more SP octets prior to
   interpreting the field value or forwarding the message downstream.

   A proxy or gateway that receives an obs-fold in a response message
   that is not within a "message/http" container MUST either discard the
   message and replace it with a 502 (Bad Gateway) response, preferably
   with a representation explaining that unacceptable line folding was
   received, or replace each received obs-fold with one or more SP
   octets prior to interpreting the field value or forwarding the
   message downstream.

   A user agent that receives an obs-fold in a response message that is
   not within a "message/http" container MUST replace each received
   obs-fold with one or more SP octets prior to interpreting the field
   value.
-/

/- RFC 9112 §6.1, verbatim:

   Early implementations of Transfer-Encoding would occasionally send
   both a chunked transfer coding for message framing and an estimated
   Content-Length header field for use by progress bars.  This is why
   Transfer-Encoding is defined as overriding Content-Length, as opposed
   to them being mutually incompatible.  Unfortunately, forwarding such
   a message can lead to vulnerabilities regarding request smuggling
   (Section 11.2) or response splitting (Section 11.1) attacks if any
   downstream recipient fails to parse the message according to this
   specification, particularly when a downstream recipient only
   implements HTTP/1.0.

   A server or client that receives an HTTP/1.0 message containing a
   Transfer-Encoding header field MUST treat the message as if the
   framing is faulty, even if a Content-Length is present, and close the
   connection after processing the message.  The message sender might
   have retained a portion of the message, in buffer, that could be
   misinterpreted by further use of the connection.
-/

/- RFC 9112 §9.3, verbatim:

   HTTP/1.1 defaults to the use of "persistent connections", allowing
   multiple requests and responses to be carried over a single
   connection.  HTTP implementations SHOULD support persistent
   connections.

   A recipient determines whether a connection is persistent or not
   based on the protocol version and Connection header field
   (Section 7.6.1 of [HTTP]) in the most recently received message, if
   any:

   *  If the "close" connection option is present (Section 9.6), the
      connection will not persist after the current response; else,

   *  If the received protocol is HTTP/1.1 (or later), the connection
      will persist after the current response; else,

   *  If the received protocol is HTTP/1.0, the "keep-alive" connection
      option is present, either the recipient is not a proxy or the
      message is a response, and the recipient wishes to honor the
      HTTP/1.0 "keep-alive" mechanism, the connection will persist after
      the current response; otherwise,

   *  The connection will close after the current response.

   A client that does not support persistent connections MUST send the
   "close" connection option in every request message.

   A server that does not support persistent connections MUST send the
   "close" connection option in every response message that does not
   have a 1xx (Informational) status code.

   A client MAY send additional requests on a persistent connection
   until it sends or receives a "close" connection option or receives an
   HTTP/1.0 response without a "keep-alive" connection option.

   In order to remain persistent, all messages on a connection need to
   have a self-defined message length (i.e., one not defined by closure
   of the connection), as described in Section 6.  A server MUST read
   the entire request message body or close the connection after sending
   its response; otherwise, the remaining data on a persistent
   connection would be misinterpreted as the next request.  Likewise, a
   client MUST read the entire response message body if it intends to
   reuse the same connection for a subsequent request.

   A proxy server MUST NOT maintain a persistent connection with an
   HTTP/1.0 client (see Appendix C.2.2 for information and discussion of
   the problems with the Keep-Alive header field implemented by many
   HTTP/1.0 clients).

   See Appendix C.2.2 for more information on backwards compatibility
   with HTTP/1.0 clients.
-/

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

/- RFC 9110 §5.4, verbatim:

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

/- RFC 9110 §6.6.1, verbatim:

   A recipient with a clock that receives a response message without a
   Date header field MUST record the time it was received and append a
   corresponding Date header field to the message's header section if it
   is cached or forwarded downstream.

   A recipient with a clock that receives a response with an invalid
   Date header field value MAY replace that value with the time that
   response was received.
-/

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

/- RFC 9112 §6.1, verbatim:

   Early implementations of Transfer-Encoding would occasionally send
   both a chunked transfer coding for message framing and an estimated
   Content-Length header field for use by progress bars.  This is why
   Transfer-Encoding is defined as overriding Content-Length, as opposed
   to them being mutually incompatible.  Unfortunately, forwarding such
   a message can lead to vulnerabilities regarding request smuggling
   (Section 11.2) or response splitting (Section 11.1) attacks if any
   downstream recipient fails to parse the message according to this
   specification, particularly when a downstream recipient only
   implements HTTP/1.0.

   A server MAY reject a request that contains both Content-Length and
   Transfer-Encoding or process such a request in accordance with the
   Transfer-Encoding alone.  Regardless, the server MUST close the
   connection after responding to such a request to avoid the potential
   attacks.

   A server or client that receives an HTTP/1.0 message containing a
   Transfer-Encoding header field MUST treat the message as if the
   framing is faulty, even if a Content-Length is present, and close the
   connection after processing the message.  The message sender might
   have retained a portion of the message, in buffer, that could be
   misinterpreted by further use of the connection.
-/

/- RFC 9112 §6.3, verbatim:

   2.  Any 2xx (Successful) response to a CONNECT request implies that
       the connection will become a tunnel immediately after the empty
       line that concludes the header fields.  A client MUST ignore any
       Content-Length or Transfer-Encoding header fields received in
       such a message.

   3.  If a message is received with both a Transfer-Encoding and a
       Content-Length header field, the Transfer-Encoding overrides the
       Content-Length.  Such a message might indicate an attempt to
       perform request smuggling (Section 11.2) or response splitting
       (Section 11.1) and ought to be handled as an error.  An
       intermediary that chooses to forward the message MUST first
       remove the received Content-Length field and process the
       Transfer-Encoding (as described below) prior to forwarding the
       message downstream.

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.

   6.  If a valid Content-Length header field is present without
       Transfer-Encoding, its decimal value defines the expected message
       body length in octets.  If the sender closes the connection or
       the recipient times out before the indicated number of octets are
       received, the recipient MUST consider the message to be
       incomplete and close the connection.
-/

/- RFC 9110 §7.6.1, verbatim:

   Furthermore, intermediaries SHOULD remove or replace fields that are
   known to require removal before forwarding, whether or not they
   appear as a connection-option, after applying those fields'
   semantics.  This includes but is not limited to:

   *  Proxy-Connection (Appendix C.2.2 of [HTTP/1.1])

   *  Keep-Alive (Section 19.7.1 of [RFC2068])

   *  TE (Section 10.1.4)

   *  Transfer-Encoding (Section 6.1 of [HTTP/1.1])

   *  Upgrade (Section 7.8)
-/

/- RFC 9110 §7.8, verbatim:

   The "Upgrade" header field is intended to provide a simple mechanism
   for transitioning from HTTP/1.1 to some other protocol on the same
   connection.

   A client MAY send a list of protocol names in the Upgrade header
   field of a request to invite the server to switch to one or more of
   the named protocols, in order of descending preference, before
   sending the final response.  A server MAY ignore a received Upgrade
   header field if it wishes to continue using the current protocol on
   that connection.  Upgrade cannot be used to insist on a protocol
   change.

     Upgrade          = #protocol

     protocol         = protocol-name ["/" protocol-version]
     protocol-name    = token
     protocol-version = token

   Although protocol names are registered with a preferred case,
   recipients SHOULD use case-insensitive comparison when matching each
   protocol-name to supported protocols.

   A server that sends a 101 (Switching Protocols) response MUST send an
   Upgrade header field to indicate the new protocol(s) to which the
   connection is being switched; if multiple protocol layers are being
   switched, the sender MUST list the protocols in layer-ascending
   order.  A server MUST NOT switch to a protocol that was not indicated
   by the client in the corresponding request's Upgrade header field.  A
   server MAY choose to ignore the order of preference indicated by the
   client and select the new protocol(s) based on other factors, such as
   the nature of the request or the current load on the server.

   A server that sends a 426 (Upgrade Required) response MUST send an
   Upgrade header field to indicate the acceptable protocols, in order
   of descending preference.

   A server MAY send an Upgrade header field in any other response to
   advertise that it implements support for upgrading to the listed
   protocols, in order of descending preference, when appropriate for a
   future request.

   The following is a hypothetical example sent by a client:

   GET /hello HTTP/1.1
   Host: www.example.com
   Connection: upgrade
   Upgrade: websocket, IRC/6.9, RTA/x11

   The capabilities and nature of the application-level communication
   after the protocol change is entirely dependent upon the new
   protocol(s) chosen.  However, immediately after sending the 101
   (Switching Protocols) response, the server is expected to continue
   responding to the original request as if it had received its
   equivalent within the new protocol (i.e., the server still has an
   outstanding request to satisfy after the protocol has been changed,
   and is expected to do so without requiring the request to be
   repeated).

   For example, if the Upgrade header field is received in a GET request
   and the server decides to switch protocols, it first responds with a
   101 (Switching Protocols) message in HTTP/1.1 and then immediately
   follows that with the new protocol's equivalent of a response to a
   GET on the target resource.  This allows a connection to be upgraded
   to protocols with the same semantics as HTTP without the latency cost
   of an additional round trip.  A server MUST NOT switch protocols
   unless the received message semantics can be honored by the new
   protocol; an OPTIONS request can be honored by any protocol.

   The following is an example response to the above hypothetical
   request:

   HTTP/1.1 101 Switching Protocols
   Connection: upgrade
   Upgrade: websocket

   [... data stream switches to websocket with an appropriate response
   (as defined by new protocol) to the "GET /hello" request ...]

   A sender of Upgrade MUST also send an "Upgrade" connection option in
   the Connection header field (Section 7.6.1) to inform intermediaries
   not to forward this field.  A server that receives an Upgrade header
   field in an HTTP/1.0 request MUST ignore that Upgrade field.

   A client cannot begin using an upgraded protocol on the connection
   until it has completely sent the request message (i.e., the client
   can't change the protocol it is sending in the middle of a message).
   If a server receives both an Upgrade and an Expect header field with
   the "100-continue" expectation (Section 10.1.1), the server MUST send
   a 100 (Continue) response before sending a 101 (Switching Protocols)
   response.

   The Upgrade header field only applies to switching protocols on top
   of the existing connection; it cannot be used to switch the
   underlying connection (transport) protocol, nor to switch the
   existing communication to a different connection.  For those
   purposes, it is more appropriate to use a 3xx (Redirection) response
   (Section 15.4).

   This specification only defines the protocol name "HTTP" for use by
   the family of Hypertext Transfer Protocols, as defined by the HTTP
   version rules of Section 2.5 and future updates to this
   specification.  Additional protocol names ought to be registered
   using the registration procedure defined in Section 16.7.
-/

/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Because Content-Length is used for message delimitation in HTTP/1.1,
   its field value can impact how the message is parsed by downstream
   recipients even when the immediate connection is not using HTTP/1.1.
   If the message is forwarded by a downstream intermediary, a Content-
   Length field value that is inconsistent with the received message
   framing might cause a security failure due to request smuggling or
   response splitting.
-/

/-- Fields that frame the message or control the connection, which can never
be dropped without changing the message framing (RFC 9112 6.1, 6.3; RFC 9110
7.6.1, 7.8, 8.6). -/
def framingField (n : Bytes) : Bool :=
  ciEq n (str "Content-Length") || ciEq n (str "Transfer-Encoding") ||
    ciEq n (str "Connection") || ciEq n (str "Upgrade")

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

/-- A field line the client may discard or truncate (RFC 9110 5.4). -/
def ClientFieldLimit.mayTrim (cl : ClientFieldLimit) (f : Field) : Bool :=
  decide (f.name.length + 1 + f.value.length > cl.maxFieldLine) && cl.ignorable f.name &&
    !framingField f.name

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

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

/- RFC 9112 §7.1.2, verbatim:

   A trailer section allows the sender to include additional fields at
   the end of a chunked message in order to supply metadata that might
   be dynamically generated while the content is sent, such as a message
   integrity check, digital signature, or post-processing status.  The
   proper use and limitations of trailer fields are defined in
   Section 6.5 of [HTTP].

     trailer-section   = *( field-line CRLF )

   A recipient that removes the chunked coding from a message MAY
   selectively retain or discard the received trailer fields.  A
   recipient that retains a received trailer field MUST either store/
   forward the trailer field separately from the received header fields
   or merge the received trailer field into the header section.  A
   recipient MUST NOT merge a received trailer field into the header
   section unless its corresponding header field definition explicitly
   permits and instructs how the trailer field value can be safely
   merged.
-/

/- RFC 9110 §5.3, verbatim:

   This means that, aside from the well-known exception noted below, a
   sender MUST NOT generate multiple field lines with the same name in a
   message (whether in the headers or trailers) or append a field line
   when a field line of the same name already exists in the message,
   unless that field's definition allows multiple field line values to
   be recombined as a comma-separated list (i.e., at least one
   alternative of the field's definition allows a comma-separated list,
   such as an ABNF rule of #(values) defined in Section 5.6.1).
-/

/- RFC 9110 §5.4, verbatim:

   HTTP does not place a predefined limit on the length of each field
   line, field value, or on the length of a header or trailer section as
   a whole, as described in Section 2.  Various ad hoc limitations on
   individual lengths are found in practice, often depending on the
   specific field's semantics.

   A server that receives a request header field line, field value, or
   set of fields larger than it wishes to process MUST respond with an
   appropriate 4xx (Client Error) status code.  Ignoring such header
   fields would increase the server's vulnerability to request smuggling
   attacks (Section 11.2 of [HTTP/1.1]).

   A client MAY discard or truncate received field lines that are larger
   than the client wishes to process if the field semantics are such
   that the dropped value(s) can be safely ignored without changing the
   message framing or response semantics.
-/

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

/- RFC 9112 §6.3, verbatim:

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.
-/

/- RFC 9112 §8, verbatim:

   A message body that uses the chunked transfer coding is incomplete if
   the zero-sized chunk that terminates the encoding has not been
   received.  A message that uses a valid Content-Length is incomplete
   if the size of the message body received (in octets) is less than the
   value given by Content-Length.  A response that has neither chunked
   transfer coding nor Content-Length is terminated by closure of the
   connection and, if the header section was received intact, is
   considered complete unless an error was indicated by the underlying
   connection (e.g., an "incomplete close" in TLS would leave the
   response incomplete, as described in Section 9.8).
-/

/- RFC 9112 §9.2, verbatim:

   HTTP/1.1 does not include a request identifier for associating a
   given request message with its corresponding one or more response
   messages.  Hence, it relies on the order of response arrival to
   correspond exactly to the order in which requests are made on the
   same connection.  More than one response message per request only
   occurs when one or more informational responses (1xx; see
   Section 15.2 of [HTTP]) precede a final response to the same request.

   A client that has more than one outstanding request on a connection
   MUST maintain a list of outstanding requests in the order sent and
   MUST associate each received response message on that connection to
   the first outstanding request that has not yet received a final (non-
   1xx) response.

   If a client receives data on a connection that doesn't have
   outstanding requests, the client MUST NOT consider that data to be a
   valid response; the client SHOULD close the connection, since message
   delimitation is now ambiguous, unless the data consists only of one
   or more CRLF (which can be discarded per Section 2.2).
-/

/- RFC 9112 §9.5, verbatim:

   A client or server that wishes to time out SHOULD issue a graceful
   close on the connection.  Implementations SHOULD constantly monitor
   open connections for a received closure signal and respond to it as
   appropriate, since prompt closure of both sides of a connection
   enables allocated system resources to be reclaimed.

   A client, server, or proxy MAY close the transport connection at any
   time.  For example, a client might have started to send a new request
   at the same time that the server has decided to close the "idle"
   connection.  From the server's point of view, the connection is being
   closed while it was idle, but from the client's point of view, a
   request is in progress.

   A client sending a message body SHOULD monitor the network connection
   for an error response while it is transmitting the request.  If the
   client sees a response that indicates the server does not wish to
   receive the message body and is closing the connection, the client
   SHOULD immediately cease transmitting the body and close its side of
   the connection.
-/

/- RFC 9112 §9.8, verbatim:

   When an implementation knows that it has sent or received all the
   message data that it cares about, typically by detecting HTTP message
   boundaries, it might generate an "incomplete close" by sending a
   closure alert and then closing the connection without waiting to
   receive the corresponding closure alert from its peer.

   An incomplete close does not call into question the security of the
   data already received, but it could indicate that subsequent data
   might have been truncated.  As TLS is not directly aware of HTTP
   message framing, it is necessary to examine the HTTP data itself to
   determine whether messages are complete.  Handling of incomplete
   messages is defined in Section 8.

   A response that has neither chunked transfer coding nor Content-
   Length is complete only if a valid closure alert has been received.
   Treating an incomplete message as complete could expose
   implementations to attack.
-/

/- RFC 9110 §5.5, verbatim:

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).

   Many fields (such as Content-Type, defined in Section 8.3) use a
   common syntax for parameters that allows both unquoted (token) and
   quoted (quoted-string) syntax for a parameter value (Section 5.6.6).
   Use of common syntax allows recipients to reuse existing parser
   components.  When allowing both forms, the meaning of a parameter
   value ought to be the same whether it was received as a token or a
   quoted string.
-/

/- RFC 9110 §8.6, verbatim:

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Any Content-Length field value greater than or equal to zero is
   valid.  Since there is no predefined limit to the length of content,
   a recipient MUST anticipate potentially large decimal numerals and
   prevent parsing errors due to integer conversion overflows or
   precision loss due to integer conversion (Section 17.5).

   Because Content-Length is used for message delimitation in HTTP/1.1,
   its field value can impact how the message is parsed by downstream
   recipients even when the immediate connection is not using HTTP/1.1.
   If the message is forwarded by a downstream intermediary, a Content-
   Length field value that is inconsistent with the received message
   framing might cause a security failure due to request smuggling or
   response splitting.

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/- RFC 9110 §15, verbatim:

   The status code of a response is a three-digit integer code that
   describes the result of the request and the semantics of the
   response, including whether the request was successful and what
   content is enclosed (if any).  All valid status codes are within the
   range of 100 to 599, inclusive.

   The first digit of the status code defines the class of response.
   The last two digits do not have any categorization role.  There are
   five values for the first digit:

   *  1xx (Informational): The request was received, continuing process

   *  2xx (Successful): The request was successfully received,
      understood, and accepted

   *  3xx (Redirection): Further action needs to be taken in order to
      complete the request

   *  4xx (Client Error): The request contains bad syntax or cannot be
      fulfilled

   *  5xx (Server Error): The server failed to fulfill an apparently
      valid request

   HTTP status codes are extensible.  A client is not required to
   understand the meaning of all registered status codes, though such
   understanding is obviously desirable.  However, a client MUST
   understand the class of any status code, as indicated by the first
   digit, and treat an unrecognized status code as being equivalent to
   the x00 status code of that class.
-/

/- RFC 9110 §2.3, verbatim:

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.
-/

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

/-- The response at the front of `input`, answering a request with method
`method`, has its status-line within the client's `maxStatusLine` (RFC 9110 2.3:
"fit within a reasonable buffer size"), and its header section (with the empty
line that ends it), its field lines and, for a chunked body, its trailer section
within `lim`: the lengths the client generates its own requests within
(`SectionWithin` in `RequestSendWith` and `ChunkedSend`), so the lengths RFC
9110 2.3 requires it to parse and process. -/
def ResponseWithin (lim : Limits) (ch : Choices) (method input : Bytes) : Prop :=
  ∃ start fls ah, HeadSplit ch false input start fls ah ∧
    start.length ≤ lim.maxStatusLine ∧
    SectionWithin lim.maxHeader lim.maxFieldLine (joinLines fls ++ CRLF) fls ∧
    ∀ sl fs others tlines, RecvStatusLine ch start sl → RecvFieldSection ch true true fls fs →
      Framing ch ⟨false, method, sl.code, fs⟩ (.ok (.chunked others)) →
      ChunkedTrailerLines ch ah tlines →
      SectionWithin lim.maxTrailer lim.maxFieldLine (joinLines tlines) tlines

/-- What a user agent may do with the bytes received for the first outstanding
request (method `method`: the method of the first request in
`outstandingMethods`, RFC 9112 9.2), MUST level plus the explicit choices.
`lim` holds the lengths the client generates its requests within
(`ClientSendCtx.ownLimits`, RFC 9110 2.3); `known` is the set of status codes
the client recognizes; `cl` its limit on field lines; `defs` what it knows of
field definitions. `conn` says whether and how the connection ended: a response
delimited by the close is delivered only after a clean close, and after a close
with an error it is incomplete (RFC 9112 8, 9.8; see `ReadBody`). -/
def ClientAllowedUnder (lim : Limits) (ch : Choices) (known : Nat → Bool) (cl : ClientFieldLimit)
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
     (conn = .open ∨ ∃ r a, RecvResponse ch method input conn r a) ∧
     -- RFC 9110 2.3: the client MUST be able to parse and process a response
     -- within the lengths it generates. Closing does not undo the receipt of a
     -- complete one (RFC 9112 8 makes a response incomplete only by what was
     -- received), so such a response is processed, not dropped by the close.
     ¬ ((∃ r a, RecvResponse ch method input conn r a) ∧ ResponseWithin lim ch method input)) ∨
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

def ClientAllowed (lim : Limits) (known : Nat → Bool) (cl : ClientFieldLimit) (defs : FieldDefs)
    (method : Bytes) (requestFields : List Field) (input : Bytes) (conn : ConnEnd)
    (out : ClientOutcome) : Prop :=
  ∃ ch, ClientAllowedUnder lim ch known cl defs method requestFields input conn out

/- RFC 9112 §7.1, verbatim:

   The chunked coding does not define any parameters.  Their presence
   SHOULD be treated as an error.
-/

/- RFC 9112 §7.2, verbatim:

   The following transfer coding names for compression are defined by
   the same algorithm as their corresponding content coding:

   The compression codings do not define any parameters.  The presence
   of parameters with any of these compression codings SHOULD be treated
   as an error.
-/

/- RFC 9110 §15, verbatim:

   The status code of a response is a three-digit integer code that
   describes the result of the request and the semantics of the
   response, including whether the request was successful and what
   content is enclosed (if any).  All valid status codes are within the
   range of 100 to 599, inclusive.

   The first digit of the status code defines the class of response.
   The last two digits do not have any categorization role.  There are
   five values for the first digit:

   *  1xx (Informational): The request was received, continuing process

   *  2xx (Successful): The request was successfully received,
      understood, and accepted

   *  3xx (Redirection): Further action needs to be taken in order to
      complete the request

   *  4xx (Client Error): The request contains bad syntax or cannot be
      fulfilled

   *  5xx (Server Error): The server failed to fulfill an apparently
      valid request

   Values outside the range 100..599 are invalid.  Implementations often
   use three-digit integer values outside of that range (i.e., 600..999)
   for internal communication of non-HTTP status (e.g., library errors).
   A client that receives a response with an invalid status code SHOULD
   process the response as if it had a 5xx (Server Error) status code.
-/

/-- The SHOULD-level client: an invalid status code is processed as a 5xx
(RFC 9110 15), and parameters on the chunked coding or a compression coding are
treated as an error, so such a response is not delivered as valid (RFC 9112 7.1,
7.2). -/
def ClientRecommended (lim : Limits) (known : Nat → Bool) (cl : ClientFieldLimit)
    (defs : FieldDefs) (method : Bytes) (requestFields : List Field) (input : Bytes)
    (conn : ConnEnd) (out : ClientOutcome) : Prop :=
  ClientAllowed lim known cl defs method requestFields input conn out ∧
  ∀ r t a, out = .response r t a → StatusTreatmentRecommended known r.status t ∧
    ∀ ch r0, RecvResponse ch method input conn r0 a →
      ¬ chunkedHasParams r0.headers ∧ ¬ compressionHasParams r0.headers


/-- RFC 9110 2.3, a user agent as the recipient, with `own` the limits it
generates its requests within (`ClientSendCtx.ownLimits`): it processes,
without discarding or truncating, a received field line as long as the ones it
generates. RFC 9110 5.4 lets a client discard or truncate only field lines
"larger than the client wishes to process" (`ClientFieldLimit`). -/
def ClientHoldsOwnLengths (own : Limits) (cl : ClientFieldLimit) : Prop :=
  own.maxFieldLine ≤ cl.maxFieldLine

/-- A user agent conforms when, with the limits `lim` it generates its requests
within, its field-line limit holds them (RFC 9110 2.3, `ClientHoldsOwnLengths`)
and each of its decisions is allowed, for every request it awaits a response
to (`method`, `requestFields`). -/
def ClientConforms (impl : Bytes → List Field → Bytes → ConnEnd → ClientOutcome)
    (lim : Limits) (known : Nat → Bool) (cl : ClientFieldLimit) (defs : FieldDefs) : Prop :=
  ClientHoldsOwnLengths lim cl ∧ ∀ method requestFields input conn,
    ClientAllowed lim known cl defs method requestFields input conn
      (impl method requestFields input conn)

/-! ## Senders: what a request must look like -/

/- RFC 9110 §5.3, verbatim:

   This means that, aside from the well-known exception noted below, a
   sender MUST NOT generate multiple field lines with the same name in a
   message (whether in the headers or trailers) or append a field line
   when a field line of the same name already exists in the message,
   unless that field's definition allows multiple field line values to
   be recombined as a comma-separated list (i.e., at least one
   alternative of the field's definition allows a comma-separated list,
   such as an ABNF rule of #(values) defined in Section 5.6.1).
-/

/-- RFC 9110 5.3: a sender MUST NOT generate several lines of one name in a message,
headers and trailers together, unless the field is list-based, with the stated
Set-Cookie exception. Set-Cookie remains non-combinable. -/
def NoForbiddenRepeats (listBased : Bytes → Bool) (fs : List Field) : Prop :=
  ∀ f ∈ fs, countOf fs f.name ≥ 2 →
    listBased f.name = true ∨ ciEq f.name (str "Set-Cookie") = true

/- RFC 9112 §5.1, verbatim:

   A field line value might be preceded and/or followed by optional
   whitespace (OWS); a single SP preceding the field line value is
   preferred for consistent readability by humans.  The field line value
   does not include that leading or trailing whitespace: OWS occurring
   before the first non-whitespace octet of the field line value, or
   after the last non-whitespace octet of the field line value, is
   excluded by parsers when extracting the field line value from a field
   line.
-/

/- RFC 9110 §5.6.3, verbatim:

   The OWS rule is used where zero or more linear whitespace octets
   might appear.  For protocol elements where optional whitespace is
   preferred to improve readability, a sender SHOULD generate the
   optional whitespace as a single SP; otherwise, a sender SHOULD NOT
   generate optional whitespace except as needed to overwrite invalid or
   unwanted protocol elements during in-place message filtering.
-/

/-- The field line a sender SHOULD write (RFC 9112 5; RFC 9110 5.6.3). RFC 9112
5.1: "A field line value might be preceded and/or followed by optional
whitespace (OWS); a single SP preceding the field line value is preferred for
consistent readability by humans". RFC 9110 5.6.3: "For protocol elements where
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

/- RFC 9112 §5, verbatim:

   Each field line consists of a case-insensitive field name followed by
   a colon (":"), optional leading whitespace, the field line value, and
   optional trailing whitespace.

     field-line   = field-name ":" OWS field-value OWS

   Rules for parsing within field values are defined in Section 5.5 of
   [HTTP].  This section covers the generic syntax for header field
   inclusion within, and extraction from, HTTP/1.1 messages.
-/

/-- A field section a sender generates: each line matches `line`, which is
field-line (RFC 9112 5) for the MUST-level rules and `FieldLineSpare` for the
SHOULD-level ones. No obs-fold (5.2) or bare CR (2.2) can occur, since
field-value excludes CR and LF. `lines` are the raw lines. -/
def SendFields (line : Bytes → Field → Prop) (lines : List Bytes) (fs : List Field) : Prop :=
  Each2 line lines fs

/- RFC 9110 §5.6.3, verbatim:

   The RWS rule is used when at least one linear whitespace octet is
   required to separate field tokens.  A sender SHOULD generate RWS as a
   single SP.
-/

/- RFC 9110 §5.6.4, verbatim:

   A sender SHOULD NOT generate a quoted-pair in a quoted-string except
   where necessary to quote DQUOTE and backslash octets occurring within
   that string.  A sender SHOULD NOT generate a quoted-pair in a comment
   except where necessary to quote parentheses ["(" and ")"] and
   backslash octets occurring within that comment.
-/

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

/- RFC 9110 §5.6.3, verbatim:

   This specification uses three rules to denote the use of linear
   whitespace: OWS (optional whitespace), RWS (required whitespace), and
   BWS ("bad" whitespace).

   The OWS rule is used where zero or more linear whitespace octets
   might appear.  For protocol elements where optional whitespace is
   preferred to improve readability, a sender SHOULD generate the
   optional whitespace as a single SP; otherwise, a sender SHOULD NOT
   generate optional whitespace except as needed to overwrite invalid or
   unwanted protocol elements during in-place message filtering.

   The RWS rule is used when at least one linear whitespace octet is
   required to separate field tokens.  A sender SHOULD generate RWS as a
   single SP.

   OWS and RWS have the same semantics as a single SP.  Any content
   known to be defined as OWS or RWS MAY be replaced with a single SP
   before interpreting it or forwarding the message downstream.

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.

   BWS has no semantics.  Any content known to be defined as BWS MAY be
   removed before interpreting it or forwarding the message downstream.

     OWS            = *( SP / HTAB )
                    ; optional whitespace
     RWS            = 1*( SP / HTAB )
                    ; required whitespace
     BWS            = OWS
                    ; "bad" whitespace
-/

/- RFC 9110 §5.6.4, verbatim:

   A string of text is parsed as a single value if it is quoted using
   double-quote marks.

     quoted-string  = DQUOTE *( qdtext / quoted-pair ) DQUOTE
     qdtext         = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text

   The backslash octet ("\") can be used as a single-octet quoting
   mechanism within quoted-string and comment constructs.  Recipients
   that process the value of a quoted-string MUST handle a quoted-pair
   as if it were replaced by the octet following the backslash.

     quoted-pair    = "\" ( HTAB / SP / VCHAR / obs-text )

   A sender SHOULD NOT generate a quoted-pair in a quoted-string except
   where necessary to quote DQUOTE and backslash octets occurring within
   that string.  A sender SHOULD NOT generate a quoted-pair in a comment
   except where necessary to quote parentheses ["(" and ")"] and
   backslash octets occurring within that comment.
-/

/-- RFC 9110 5.6.3, 5.6.4: every known field of a message a sender generates
is written sparingly. -/
def SpareFields (fs : List Field) : Prop :=
  ∀ f ∈ fs, knownSyntaxField f.name = true → spareValue f.value = true

/- RFC 9112 §6.1, verbatim:

     Transfer-Encoding = #transfer-coding
                          ; defined in [HTTP], Section 10.1.4
-/

/- RFC 9110 §5.6.1.1, verbatim:

   In any production that uses the list construct, a sender MUST NOT
   generate empty list elements.  In other words, a sender has to
   generate lists that satisfy the following syntax:

     1#element => element *( OWS "," OWS element )

   and:

     #element => [ 1#element ]

   and for n >= 1 and m > 1:

     <n>#<m>element => element <n-1>*<m-1>( OWS "," OWS element )

   Appendix A shows the collected ABNF for senders after the list
   constructs have been expanded.
-/

/- RFC 9110 §5.6.3, verbatim:

   This specification uses three rules to denote the use of linear
   whitespace: OWS (optional whitespace), RWS (required whitespace), and
   BWS ("bad" whitespace).

   The OWS rule is used where zero or more linear whitespace octets
   might appear.  For protocol elements where optional whitespace is
   preferred to improve readability, a sender SHOULD generate the
   optional whitespace as a single SP; otherwise, a sender SHOULD NOT
   generate optional whitespace except as needed to overwrite invalid or
   unwanted protocol elements during in-place message filtering.

   The RWS rule is used when at least one linear whitespace octet is
   required to separate field tokens.  A sender SHOULD generate RWS as a
   single SP.

   OWS and RWS have the same semantics as a single SP.  Any content
   known to be defined as OWS or RWS MAY be replaced with a single SP
   before interpreting it or forwarding the message downstream.

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.

   BWS has no semantics.  Any content known to be defined as BWS MAY be
   removed before interpreting it or forwarding the message downstream.

     OWS            = *( SP / HTAB )
                    ; optional whitespace
     RWS            = 1*( SP / HTAB )
                    ; required whitespace
     BWS            = OWS
                    ; "bad" whitespace
-/

/-- Transfer-Encoding as a sender generates it: `#transfer-coding` in the sender
list syntax, without BWS (RFC 9112 6.1, RFC 9110 5.6.1.1, 5.6.3). -/
def SenderTransferEncoding (s : Bytes) (tcs : List TransferCoding) : Prop :=
  ∃ raws, SenderList (fun r => ∃ tc, TransferCodingParseB (lit []) r tc) s raws ∧
    Each2 (TransferCodingParseB (lit [])) raws tcs

/- RFC 9110 §14.4, verbatim:

     range-resp          = incl-range "/" ( complete-length / "*" )
     incl-range          = first-pos "-" last-pos
     unsatisfied-range   = "*/" complete-length
-/

/-- A Content-Range field value (RFC 9110 14.4). -/
inductive ContentRange where
  /-- range-resp = incl-range "/" ( complete-length / "*" ), with incl-range =
  first-pos "-" last-pos, in units of `unit`; `complete` is `none` for "*" -/
  | range (unit : Bytes) (first last : Nat) (complete : Option Nat)
  /-- unsatisfied-range = "*/" complete-length -/
  | unsatisfied (unit : Bytes) (complete : Nat)
deriving DecidableEq, Repr

/- RFC 9110 §14.1, verbatim:

     range-unit       = token
-/

/- RFC 9110 §14.4, verbatim:

     Content-Range       = range-unit SP
                           ( range-resp / unsatisfied-range )

     complete-length     = 1*DIGIT
-/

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

/- RFC 9110 §14.4, verbatim:

   A Content-Range field value is invalid if it contains a range-resp
   that has a last-pos value less than its first-pos value, or a
   complete-length value less than or equal to its last-pos value.  The
   recipient of an invalid Content-Range MUST NOT attempt to recombine
   the received content with a stored representation.
-/

/-- RFC 9110 14.4: "A Content-Range field value is invalid if it contains a
range-resp that has a last-pos value less than its first-pos value, or a
complete-length value less than or equal to its last-pos value." -/
def ContentRange.Valid : ContentRange → Prop
  | .range _ first last complete => first ≤ last ∧ ∀ n, complete = some n → last < n
  | .unsatisfied _ _ => True

/- RFC 9112 §6.1, verbatim:

   Transfer-Encoding is analogous to the Content-Transfer-Encoding field
   of MIME, which was designed to enable safe transport of binary data
   over a 7-bit transport service ([RFC2045], Section 6).  However, safe
   transport has a different focus for an 8bit-clean transfer protocol.
   In HTTP's case, Transfer-Encoding is primarily intended to accurately
   delimit dynamically generated content.  It also serves to distinguish
   encodings that are only applied in transit from the encodings that
   are a characteristic of the selected representation.

   A client MUST NOT send a request containing Transfer-Encoding unless
   it knows the server will handle HTTP/1.1 requests (or later minor
   revisions); such knowledge might be in the form of specific user
   configuration or by remembering the version of a prior received
   response.  A server MUST NOT send a response containing Transfer-
   Encoding unless the corresponding request indicates HTTP/1.1 (or
   later minor revisions).

   Early implementations of Transfer-Encoding would occasionally send
   both a chunked transfer coding for message framing and an estimated
   Content-Length header field for use by progress bars.  This is why
   Transfer-Encoding is defined as overriding Content-Length, as opposed
   to them being mutually incompatible.  Unfortunately, forwarding such
   a message can lead to vulnerabilities regarding request smuggling
   (Section 11.2) or response splitting (Section 11.1) attacks if any
   downstream recipient fails to parse the message according to this
   specification, particularly when a downstream recipient only
   implements HTTP/1.0.

   A server MAY reject a request that contains both Content-Length and
   Transfer-Encoding or process such a request in accordance with the
   Transfer-Encoding alone.  Regardless, the server MUST close the
   connection after responding to such a request to avoid the potential
   attacks.

   A server or client that receives an HTTP/1.0 message containing a
   Transfer-Encoding header field MUST treat the message as if the
   framing is faulty, even if a Content-Length is present, and close the
   connection after processing the message.  The message sender might
   have retained a portion of the message, in buffer, that could be
   misinterpreted by further use of the connection.
-/

/- RFC 9112 §9.6, verbatim:

   Note that the field name "Close" is reserved, since using that name
   as a header field might conflict with the "close" connection option.
-/

/- RFC 9110 §2.2, verbatim:

   A sender MUST NOT generate protocol elements that do not match the
   grammar defined by the corresponding ABNF rules.  Within a given
   message, a sender MUST NOT generate protocol elements or syntax
   alternatives that are only allowed to be generated by participants in
   other roles (i.e., a role that the sender does not have for that
   message).
-/

/- RFC 9110 §5.6.7, verbatim:

     HTTP-date    = IMF-fixdate / obs-date

   A recipient that parses a timestamp value in an HTTP field MUST
   accept all three HTTP-date formats.  When a sender generates a field
   that contains one or more timestamps defined as HTTP-date, the sender
   MUST generate those timestamps in the IMF-fixdate format.

   A sender MUST NOT generate additional whitespace in an HTTP-date
   beyond that specifically included as SP in the grammar.  The
   semantics of day-name, day, month, year, and time-of-day are the same
   as those defined for the Internet Message Format constructs with the
   corresponding name ([RFC5322], Section 3.3).
-/

/- RFC 9110 §6.6.1, verbatim:

     Date = HTTP-date
-/

/- RFC 9110 §6.6.2, verbatim:

     Trailer = #field-name
-/

/- RFC 9110 §9.1, verbatim:

     method = token
-/

/- RFC 9110 §10.1.1, verbatim:

     Expect =      #expectation
     expectation = token [ "=" ( token / quoted-string ) parameters ]
-/

/- RFC 9110 §10.2.1, verbatim:

     Allow = #method
-/

/- RFC 9110 §14.4, verbatim:

   Content-Range might also be sent as a request modifier to request a
   partial PUT, as described in Section 14.5, based on private
   agreements between client and origin server.  A server MUST ignore a
   Content-Range header field received in a request with a method for
   which Content-Range support is not defined.

   A Content-Range field value is invalid if it contains a range-resp
   that has a last-pos value less than its first-pos value, or a
   complete-length value less than or equal to its last-pos value.  The
   recipient of an invalid Content-Range MUST NOT attempt to recombine
   the received content with a stored representation.
-/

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

/- RFC 9110 §2.3, verbatim:

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.
-/

/- RFC 9112 §7.1, verbatim:

   The chunked transfer coding wraps content in order to transfer it as
   a series of chunks, each with its own size indicator, followed by an
   OPTIONAL trailer section containing trailer fields.  Chunked enables
   content streams of unknown size to be transferred as a sequence of
   length-delimited buffers, which enables the sender to retain
   connection persistence and the recipient to know when it has received
   the entire message.

   The chunk-size field is a string of hex digits indicating the size of
   the chunk-data in octets.  The chunked transfer coding is complete
   when a chunk with a chunk-size of zero is received, possibly followed
   by a trailer section, and finally terminated by an empty line.
-/

/- RFC 9110 §2.3, verbatim:

   A recipient SHOULD parse a received protocol element defensively,
   with only marginal expectations that the element will conform to its
   ABNF grammar and fit within a reasonable buffer size.

   HTTP does not have specific length limitations for many of its
   protocol elements because the lengths that might be appropriate will
   vary widely, depending on the deployment context and purpose of the
   implementation.  Hence, interoperability between senders and
   recipients depends on shared expectations regarding what is a
   reasonable length for each protocol element.  Furthermore, what is
   commonly understood to be a reasonable length for some protocol
   elements has changed over the course of the past three decades of
   HTTP use and is expected to continue changing in the future.

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.

   Many received protocol elements are only parsed to the extent
   necessary to identify and forward that element downstream.  For
   example, an intermediary might parse a received field into its field
   name and field value components, but then forward the field without
   further parsing inside the field value.
-/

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

/- RFC 9112 §7.1, verbatim:

   The chunked transfer coding wraps content in order to transfer it as
   a series of chunks, each with its own size indicator, followed by an
   OPTIONAL trailer section containing trailer fields.  Chunked enables
   content streams of unknown size to be transferred as a sequence of
   length-delimited buffers, which enables the sender to retain
   connection persistence and the recipient to know when it has received
   the entire message.

   The chunk-size field is a string of hex digits indicating the size of
   the chunk-data in octets.  The chunked transfer coding is complete
   when a chunk with a chunk-size of zero is received, possibly followed
   by a trailer section, and finally terminated by an empty line.

   HTTP/1.1 does not define any means to limit the size of a chunked
   response such that an intermediary can be assured of buffering the
   entire response.  Additionally, very large chunk sizes may cause
   overflows or loss of precision if their values are not represented
   accurately in a receiving implementation.  Therefore, recipients MUST
   anticipate potentially large hexadecimal numerals and prevent parsing
   errors due to integer conversion overflows or precision loss due to
   integer representation.
-/

/- RFC 9110 §2.3, verbatim:

   A recipient SHOULD parse a received protocol element defensively,
   with only marginal expectations that the element will conform to its
   ABNF grammar and fit within a reasonable buffer size.

   HTTP does not have specific length limitations for many of its
   protocol elements because the lengths that might be appropriate will
   vary widely, depending on the deployment context and purpose of the
   implementation.  Hence, interoperability between senders and
   recipients depends on shared expectations regarding what is a
   reasonable length for each protocol element.  Furthermore, what is
   commonly understood to be a reasonable length for some protocol
   elements has changed over the course of the past three decades of
   HTTP use and is expected to continue changing in the future.

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.

   Many received protocol elements are only parsed to the extent
   necessary to identify and forward that element downstream.  For
   example, an intermediary might parse a received field into its field
   name and field value components, but then forward the field without
   further parsing inside the field value.
-/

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

/- RFC 9112 §9.3, verbatim:

   A recipient determines whether a connection is persistent or not
   based on the protocol version and Connection header field
   (Section 7.6.1 of [HTTP]) in the most recently received message, if
   any:

   *  If the "close" connection option is present (Section 9.6), the
      connection will not persist after the current response; else,

   *  If the received protocol is HTTP/1.1 (or later), the connection
      will persist after the current response; else,

   *  If the received protocol is HTTP/1.0, the "keep-alive" connection
      option is present, either the recipient is not a proxy or the
      message is a response, and the recipient wishes to honor the
      HTTP/1.0 "keep-alive" mechanism, the connection will persist after
      the current response; otherwise,

   *  The connection will close after the current response.

   A proxy server MUST NOT maintain a persistent connection with an
   HTTP/1.0 client (see Appendix C.2.2 for information and discussion of
   the problems with the Keep-Alive header field implemented by many
   HTTP/1.0 clients).
-/

/- RFC 9110 §7.6.1, verbatim:

   The "Connection" header field allows the sender to list desired
   control options for the current connection.

   When a field aside from Connection is used to supply control
   information for or about the current connection, the sender MUST list
   the corresponding field name within the Connection header field.
   Note that some versions of HTTP prohibit the use of fields for such
   information, and therefore do not allow the Connection field.

   Furthermore, intermediaries SHOULD remove or replace fields that are
   known to require removal before forwarding, whether or not they
   appear as a connection-option, after applying those fields'
   semantics.  This includes but is not limited to:

   *  Proxy-Connection (Appendix C.2.2 of [HTTP/1.1])

   *  Keep-Alive (Section 19.7.1 of [RFC2068])

   *  TE (Section 10.1.4)

   *  Transfer-Encoding (Section 6.1 of [HTTP/1.1])

   *  Upgrade (Section 7.8)
-/

/- RFC 9110 §10.1.4, verbatim:

   The "TE" header field describes capabilities of the client with
   regard to transfer codings and trailer sections.

   As described in Section 6.5, a TE field with a "trailers" member sent
   in a request indicates that the client will not discard trailer
   fields.

   TE is also used within HTTP/1.1 to advise servers about which
   transfer codings the client is able to accept in a response.  As of
   publication, only HTTP/1.1 uses transfer codings (see Section 7 of
   [HTTP/1.1]).

   The TE field value is a list of members, with each member (aside from
   "trailers") consisting of a transfer coding name token with an
   optional weight indicating the client's relative preference for that
   transfer coding (Section 12.4.2) and optional parameters for that
   transfer coding.

     TE                 = #t-codings
     t-codings          = "trailers" / ( transfer-coding [ weight ] )
     transfer-coding    = token *( OWS ";" OWS transfer-parameter )
     transfer-parameter = token BWS "=" BWS ( token / quoted-string )

   A sender of TE MUST also send a "TE" connection option within the
   Connection header field (Section 7.6.1) to inform intermediaries not
   to forward this field.
-/

/-- Fields that supply control information for or about the current connection
(RFC 9110 7.6.1). Known to this spec: TE (RFC 9110 10.1.4, 7.6.1), Upgrade
(7.8), Keep-Alive (7.6.1, the HTTP/1.0 mechanism of RFC 9112 9.3). Other fields:
the caller says. -/
def connectionSpecificKnown (other : Bytes → Bool) (n : Bytes) : Bool :=
  ciEq n (str "TE") || ciEq n (str "Upgrade") || ciEq n (str "Keep-Alive") || other n

/- RFC 9110 §7.6.1, verbatim:

   A sender MUST NOT send a connection option corresponding to a field
   that is intended for all recipients of the content.  For example,
   Cache-Control is never appropriate as a connection option
   (Section 5.2 of [CACHING]).
-/

/-- Fields intended for all recipients of the content (RFC 9110 7.6.1). Known to
this spec: Cache-Control, the RFC's example. Other fields: the caller says. -/
def endToEndKnown (other : Bytes → Bool) (n : Bytes) : Bool :=
  ciEq n (str "Cache-Control") || ciEq n (str "Content-Type") ||
    ciEq n (str "Content-Length") || ciEq n (str "Content-Encoding") ||
    ciEq n (str "Content-Language") || ciEq n (str "Content-Location") ||
    ciEq n (str "Date") || ciEq n (str "Trailer") || ciEq n (str "Expect") ||
    ciEq n (str "Host") || other n

/- RFC 9110 §7.6.1, verbatim:

   When a field aside from Connection is used to supply control
   information for or about the current connection, the sender MUST list
   the corresponding field name within the Connection header field.
   Note that some versions of HTTP prohibit the use of fields for such
   information, and therefore do not allow the Connection field.

   A sender MUST NOT send a connection option corresponding to a field
   that is intended for all recipients of the content.  For example,
   Cache-Control is never appropriate as a connection option
   (Section 5.2 of [CACHING]).
-/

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

/- RFC 9110 §4.2.1, verbatim:

   The "http" URI scheme is hereby defined for minting identifiers
   within the hierarchical namespace governed by a potential HTTP origin
   server listening for TCP ([TCP]) connections on a given port.

     http-URI = "http" "://" authority path-abempty [ "?" query ]

   The origin server for an "http" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 80 (the reserved port
   for WWW services) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.2.

   A sender MUST NOT generate an "http" URI with an empty host
   identifier.  A recipient that processes such a URI reference MUST
   reject it as invalid.

   The hierarchical path component and optional query component identify
   the target resource within that origin server's namespace.
-/

/- RFC 9110 §4.2.2, verbatim:

   The "https" URI scheme is hereby defined for minting identifiers
   within the hierarchical namespace governed by a potential origin
   server listening for TCP connections on a given port and capable of
   establishing a TLS ([TLS13]) connection that has been secured for
   HTTP communication.  In this context, "secured" specifically means
   that the server has been authenticated as acting on behalf of the
   identified authority and all HTTP communication with that server has
   confidentiality and integrity protection that is acceptable to both
   client and server.

   The origin server for an "https" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 443 (the reserved port
   for HTTP over TLS) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.3.

   Resources made available via the "https" scheme have no shared
   identity with the "http" scheme.  They are distinct origins with
   separate namespaces.  However, extensions to HTTP that are defined as
   applying to all origins with the same host, such as the Cookie
   protocol [COOKIE], allow information set by one service to impact
   communication with other services within a matching group of host
   domains.  Such extensions ought to be designed with great care to
   prevent information obtained from a secured connection being
   inadvertently exchanged within an unsecured context.
-/

/-- The default port of a scheme: 80 for "http" (RFC 9110 4.2.1), 443 for
"https" (RFC 9110 4.2.2); other schemes: the caller says. -/
def defaultPortOf (other : Bytes → Option Bytes) (scheme : Bytes) : Option Bytes :=
  if ciEq scheme (str "http") then some (str "80")
  else if ciEq scheme (str "https") then some (str "443")
  else other scheme

/- RFC 9112 §3.2, verbatim:

   The request-target identifies the target resource upon which to apply
   the request.  The client derives a request-target from its desired
   target URI.  There are four distinct formats for the request-target,
   depending on both the method being requested and whether the request
   is to a proxy.
-/

/- RFC 9112 §6.1, verbatim:

   The Transfer-Encoding header field lists the transfer coding names
   corresponding to the sequence of transfer codings that have been (or
   will be) applied to the content in order to form the message body.
   Transfer codings are defined in Section 7.

   Transfer-Encoding is analogous to the Content-Transfer-Encoding field
   of MIME, which was designed to enable safe transport of binary data
   over a 7-bit transport service ([RFC2045], Section 6).  However, safe
   transport has a different focus for an 8bit-clean transfer protocol.
   In HTTP's case, Transfer-Encoding is primarily intended to accurately
   delimit dynamically generated content.  It also serves to distinguish
   encodings that are only applied in transit from the encodings that
   are a characteristic of the selected representation.

   A recipient MUST be able to parse the chunked transfer coding
   (Section 7.1) because it plays a crucial role in framing messages
   when the content size is not known in advance.  A sender MUST NOT
   apply the chunked transfer coding more than once to a message body
   (i.e., chunking an already chunked message is not allowed).  If any
   transfer coding other than chunked is applied to a request's content,
   the sender MUST apply chunked as the final transfer coding to ensure
   that the message is properly framed.  If any transfer coding other
   than chunked is applied to a response's content, the sender MUST
   either apply chunked as the final transfer coding or terminate the
   message by closing the connection.

   A client MUST NOT send a request containing Transfer-Encoding unless
   it knows the server will handle HTTP/1.1 requests (or later minor
   revisions); such knowledge might be in the form of specific user
   configuration or by remembering the version of a prior received
   response.  A server MUST NOT send a response containing Transfer-
   Encoding unless the corresponding request indicates HTTP/1.1 (or
   later minor revisions).
-/

/- RFC 9112 §6.3, verbatim:

   1.  Any response to a HEAD request and any response with a 1xx
       (Informational), 204 (No Content), or 304 (Not Modified) status
       code is always terminated by the first empty line after the
       header fields, regardless of the header fields present in the
       message, and thus cannot contain a message body or trailer
       section.

   3.  If a message is received with both a Transfer-Encoding and a
       Content-Length header field, the Transfer-Encoding overrides the
       Content-Length.  Such a message might indicate an attempt to
       perform request smuggling (Section 11.2) or response splitting
       (Section 11.1) and ought to be handled as an error.  An
       intermediary that chooses to forward the message MUST first
       remove the received Content-Length field and process the
       Transfer-Encoding (as described below) prior to forwarding the
       message downstream.

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.

   6.  If a valid Content-Length header field is present without
       Transfer-Encoding, its decimal value defines the expected message
       body length in octets.  If the sender closes the connection or
       the recipient times out before the indicated number of octets are
       received, the recipient MUST consider the message to be
       incomplete and close the connection.

   8.  Otherwise, this is a response message without a declared message
       body length, so the message body length is determined by the
       number of octets received prior to the server closing the
       connection.

   Unless a transfer coding other than chunked has been applied, a
   client that sends a request containing a message body SHOULD use a
   valid Content-Length header field if the message body length is known
   in advance, rather than the chunked transfer coding, since some
   existing services respond to chunked with a 411 (Length Required)
   status code even though they understand the chunked transfer coding.
   This is typically because such services are implemented via a gateway
   that requires a content length in advance of being called, and the
   server is unable or unwilling to buffer the entire request before
   processing.

   A user agent that sends a request that contains a message body MUST
   send either a valid Content-Length header field or use the chunked
   transfer coding.  A client MUST NOT use the chunked transfer coding
   unless it knows the server will handle HTTP/1.1 (or later) requests;
   such knowledge can be in the form of specific user configuration or
   by remembering the version of a prior received response.
-/

/- RFC 9112 §9.3, verbatim:

   A recipient determines whether a connection is persistent or not
   based on the protocol version and Connection header field
   (Section 7.6.1 of [HTTP]) in the most recently received message, if
   any:

   *  If the "close" connection option is present (Section 9.6), the
      connection will not persist after the current response; else,

   *  If the received protocol is HTTP/1.1 (or later), the connection
      will persist after the current response; else,

   *  If the received protocol is HTTP/1.0, the "keep-alive" connection
      option is present, either the recipient is not a proxy or the
      message is a response, and the recipient wishes to honor the
      HTTP/1.0 "keep-alive" mechanism, the connection will persist after
      the current response; otherwise,

   *  The connection will close after the current response.

   A client that does not support persistent connections MUST send the
   "close" connection option in every request message.

   A server that does not support persistent connections MUST send the
   "close" connection option in every response message that does not
   have a 1xx (Informational) status code.

   In order to remain persistent, all messages on a connection need to
   have a self-defined message length (i.e., one not defined by closure
   of the connection), as described in Section 6.  A server MUST read
   the entire request message body or close the connection after sending
   its response; otherwise, the remaining data on a persistent
   connection would be misinterpreted as the next request.  Likewise, a
   client MUST read the entire response message body if it intends to
   reuse the same connection for a subsequent request.
-/

/- RFC 9112 §9.6, verbatim:

   The "close" connection option is defined as a signal that the sender
   will close this connection after completion of the response.  A
   sender SHOULD send a Connection header field (Section 7.6.1 of
   [HTTP]) containing the "close" connection option when it intends to
   close a connection.  For example,

   A server that receives a "close" connection option MUST initiate
   closure of the connection (see below) after it sends the final
   response to the request that contained the "close" connection option.
   The server SHOULD send a "close" connection option in its final
   response on that connection.  The server MUST NOT process any further
   requests received on that connection.

   A server that sends a "close" connection option MUST initiate closure
   of the connection (see below) after it sends the response containing
   the "close" connection option.  The server MUST NOT process any
   further requests received on that connection.

   A client that receives a "close" connection option MUST cease sending
   requests on that connection and close the connection after reading
   the response message containing the "close" connection option; if
   additional pipelined requests had been sent on the connection, the
   client SHOULD NOT assume that they will be processed by the server.
-/

/- RFC 9110 §2.3, verbatim:

   HTTP does not have specific length limitations for many of its
   protocol elements because the lengths that might be appropriate will
   vary widely, depending on the deployment context and purpose of the
   implementation.  Hence, interoperability between senders and
   recipients depends on shared expectations regarding what is a
   reasonable length for each protocol element.  Furthermore, what is
   commonly understood to be a reasonable length for some protocol
   elements has changed over the course of the past three decades of
   HTTP use and is expected to continue changing in the future.

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.
-/

/- RFC 9110 §4.2.2, verbatim:

   The "https" URI scheme is hereby defined for minting identifiers
   within the hierarchical namespace governed by a potential origin
   server listening for TCP connections on a given port and capable of
   establishing a TLS ([TLS13]) connection that has been secured for
   HTTP communication.  In this context, "secured" specifically means
   that the server has been authenticated as acting on behalf of the
   identified authority and all HTTP communication with that server has
   confidentiality and integrity protection that is acceptable to both
   client and server.

   The origin server for an "https" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 443 (the reserved port
   for HTTP over TLS) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.3.

   A client MUST ensure that its HTTP requests for an "https" resource
   are secured, prior to being communicated, and that it only accepts
   secured responses to those requests.  Note that the definition of
   what cryptographic mechanisms are acceptable to client and server are
   usually negotiated and can change over time.
-/

/- RFC 9110 §6.2, verbatim:

   A client SHOULD send a request version equal to the highest version
   to which the client is conformant and whose major version is no
   higher than the highest version supported by the server, if this is
   known.  A client MUST NOT send a version to which it is not
   conformant.

   A client MAY send a lower request version if it is known that the
   server incorrectly implements the HTTP specification, but only after
   the client has attempted at least one normal request and determined
   from the response status code or header fields (e.g., Server) that
   the server improperly handles higher request versions.
-/

/- RFC 9110 §6.5.1, verbatim:

   A trailer section is only possible when supported by the version of
   HTTP in use and enabled by an explicit framing mechanism.  For
   example, the chunked transfer coding in HTTP/1.1 allows a trailer
   section to be sent after the content (Section 7.1.2 of [HTTP/1.1]).

   Many fields cannot be processed outside the header section because
   their evaluation is necessary prior to receiving the content, such as
   those that describe message framing, routing, authentication, request
   modifiers, response controls, or content format.  A sender MUST NOT
   generate a trailer field unless the sender knows the corresponding
   header field name's definition permits the field to be sent in
   trailers.

   Trailer fields can be difficult to process by intermediaries that
   forward messages from one protocol version to another.  If the entire
   message can be buffered in transit, some intermediaries could merge
   trailer fields into the header section (as appropriate) before it is
   forwarded.  However, in most cases, the trailers are simply
   discarded.  A recipient MUST NOT merge a trailer field into a header
   section unless the recipient understands the corresponding header
   field definition and that definition explicitly permits and defines
   how trailer field values can be safely merged.
-/

/- RFC 9110 §7.6.1, verbatim:

   The "Connection" header field allows the sender to list desired
   control options for the current connection.

   Intermediaries MUST parse a received Connection header field before a
   message is forwarded and, for each connection-option in this field,
   remove any header or trailer field(s) from the message with the same
   name as the connection-option, and then remove the Connection header
   field itself (or replace it with the intermediary's own control
   options for the forwarded message).

   Hence, the Connection header field provides a declarative way of
   distinguishing fields that are only intended for the immediate
   recipient ("hop-by-hop") from those fields that are intended for all
   recipients on the chain ("end-to-end"), enabling the message to be
   self-descriptive and allowing future connection-specific extensions
   to be deployed without fear that they will be blindly forwarded by
   older intermediaries.

   Connection options do not always correspond to a field present in the
   message, since a connection-specific field might not be needed if
   there are no parameters associated with a connection option.  In
   contrast, a connection-specific field received without a
   corresponding connection option usually indicates that the field has
   been improperly forwarded by an intermediary and ought to be ignored
   by the recipient.
-/

/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.
-/

/- RFC 9110 §9.3.1, verbatim:

   Although request message framing is independent of the method used,
   content received in a GET request has no generally defined semantics,
   cannot alter the meaning or target of the request, and might lead
   some implementations to reject the request and close the connection
   because of its potential as a request smuggling attack (Section 11.2
   of [HTTP/1.1]).  A client SHOULD NOT generate content in a GET
   request unless it is made directly to an origin server that has
   previously indicated, in or out of band, that such a request has a
   purpose and will be adequately supported.  An origin server SHOULD
   NOT rely on private agreements to receive content, since participants
   in HTTP communication are often unaware of intermediaries along the
   request chain.
-/

/- RFC 9110 §9.3.2, verbatim:

   Although request message framing is independent of the method used,
   content received in a HEAD request has no generally defined
   semantics, cannot alter the meaning or target of the request, and
   might lead some implementations to reject the request and close the
   connection because of its potential as a request smuggling attack
   (Section 11.2 of [HTTP/1.1]).  A client SHOULD NOT generate content
   in a HEAD request unless it is made directly to an origin server that
   has previously indicated, in or out of band, that such a request has
   a purpose and will be adequately supported.  An origin server SHOULD
   NOT rely on private agreements to receive content, since participants
   in HTTP communication are often unaware of intermediaries along the
   request chain.
-/

/- RFC 9110 §9.3.5, verbatim:

   Although request message framing is independent of the method used,
   content received in a DELETE request has no generally defined
   semantics, cannot alter the meaning or target of the request, and
   might lead some implementations to reject the request and close the
   connection because of its potential as a request smuggling attack
   (Section 11.2 of [HTTP/1.1]).  A client SHOULD NOT generate content
   in a DELETE request unless it is made directly to an origin server
   that has previously indicated, in or out of band, that such a request
   has a purpose and will be adequately supported.  An origin server
   SHOULD NOT rely on private agreements to receive content, since
   participants in HTTP communication are often unaware of
   intermediaries along the request chain.
-/

/- RFC 9110 §9.3.8, verbatim:

   The TRACE method requests a remote, application-level loop-back of
   the request message.  The final recipient of the request SHOULD
   reflect the message received, excluding some fields described below,
   back to the client as the content of a 200 (OK) response.  The
   "message/http" format (Section 10.1 of [HTTP/1.1]) is one way to do
   so.  The final recipient is either the origin server or the first
   server to receive a Max-Forwards value of zero (0) in the request
   (Section 7.6.2).

   A client MUST NOT generate fields in a TRACE request containing
   sensitive data that might be disclosed by the response.  For example,
   it would be foolish for a user agent to send stored user credentials
   (Section 11) or cookies [COOKIE] in a TRACE request.  The final
   recipient of the request SHOULD exclude any request fields that are
   likely to contain sensitive data when that recipient generates the
   response content.
-/

/- RFC 9110 §10.1.1, verbatim:

   A "100-continue" expectation informs recipients that the client is
   about to send (presumably large) content in this request and wishes
   to receive a 100 (Continue) interim response if the method, target
   URI, and header fields are not sufficient to cause an immediate
   success, redirect, or error response.  This allows the client to wait
   for an indication that it is worthwhile to send the content before
   actually doing so, which can improve efficiency when the data is huge
   or when the client anticipates that an error is likely (e.g., when
   sending a state-changing method, for the first time, without
   previously verified authentication credentials).

   Requirements for clients:

   *  A client MUST NOT generate a 100-continue expectation in a request
      that does not include content.

   *  A client that will wait for a 100 (Continue) response before
      sending the request content MUST send an Expect header field
      containing a 100-continue expectation.

   *  A client that sends a 100-continue expectation is not required to
      wait for any specific length of time; such a client MAY proceed to
      send the content even if it has not yet received a response.
      Furthermore, since 100 (Continue) responses cannot be sent through
      an HTTP/1.0 intermediary, such a client SHOULD NOT wait for an
      indefinite period before sending the content.

   *  A client that receives a 417 (Expectation Failed) status code in
      response to a request containing a 100-continue expectation SHOULD
      repeat that request without a 100-continue expectation, since the
      417 response merely indicates that the response chain does not
      support expectations (e.g., it passes through an HTTP/1.0 server).

   Requirements for servers:

   *  A server that receives a 100-continue expectation in an HTTP/1.0
      request MUST ignore that expectation.

   *  A server MAY omit sending a 100 (Continue) response if it has
      already received some or all of the content for the corresponding
      request, or if the framing indicates that there is no content.

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.

   *  A server that responds with a final status code before reading the
      entire request content SHOULD indicate whether it intends to close
      the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue
      reading the request content.

   Upon receiving an HTTP/1.1 (or later) request that has a method,
   target URI, and complete header section that contains a 100-continue
   expectation and an indication that request content will follow, an
   origin server MUST send either:

   *  an immediate response with a final status code, if that status can
      be determined by examining just the method, target URI, and header
      fields, or

   *  an immediate 100 (Continue) response to encourage the client to
      send the request content.

   The origin server MUST NOT wait for the content before sending the
   100 (Continue) response.

   Upon receiving an HTTP/1.1 (or later) request that has a method,
   target URI, and complete header section that contains a 100-continue
   expectation and indicates a request content will follow, a proxy MUST
   either:

   *  send an immediate response with a final status code, if that
      status can be determined by examining just the method, target URI,
      and header fields, or

   *  forward the request toward the origin server by sending a
      corresponding request-line and header section to the next inbound
      server.

   If the proxy believes (from configuration or past interaction) that
   the next inbound server only supports HTTP/1.0, the proxy MAY
   generate an immediate 100 (Continue) response to encourage the client
   to begin sending the content.
-/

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

/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MAY send a Content-Length header field in a response to a
   HEAD request (Section 9.3.2); a server MUST NOT send Content-Length
   in such a response unless its field value equals the decimal number
   of octets that would have been sent in the content of a response if
   the same request had used the GET method.
-/

/-- The methods whose definition gives enclosed content a meaning (RFC 9110
8.6): POST (9.3.3) and PUT (9.3.4); others: the caller says. Method names are
case-sensitive (9.1). -/
def anticipatesContentKnown (other : Bytes → Bool) (m : Bytes) : Bool :=
  m == str "POST" || m == str "PUT" || other m

/- RFC 9112 §2.1, verbatim:

   An HTTP/1.1 message consists of a start-line followed by a CRLF and a
   sequence of octets in a format similar to the Internet Message Format
   [RFC5322]: zero or more header field lines (collectively referred to
   as the "headers" or the "header section"), an empty line indicating
   the end of the header section, and an optional message body.

     HTTP-message   = start-line CRLF
                      *( field-line CRLF )
                      CRLF
                      [ message-body ]

   A message can be either a request from client to server or a response
   from server to client.  Syntactically, the two types of messages
   differ only in the start-line, which is either a request-line (for
   requests) or a status-line (for responses), and in the algorithm for
   determining the length of the message body (Section 6).

   In theory, a client could receive requests and a server could receive
   responses, distinguishing them by their different start-line formats.
   In practice, servers are implemented to only expect a request (a
   response is interpreted as an unknown or invalid request method), and
   clients are implemented to only expect a response.
-/

/- RFC 9112 §2.2, verbatim:

   The normal procedure for parsing an HTTP message is to read the
   start-line into a structure, read each header field line into a hash
   table by field name until the empty line, and then use the parsed
   data to determine if a message body is expected.  If a message body
   has been indicated, then it is read as a stream until an amount of
   octets equal to the message body length is read or the connection is
   closed.

   Older HTTP/1.0 user agent implementations might send an extra CRLF
   after a POST request as a workaround for some early server
   applications that failed to read message body content that was not
   terminated by a line-ending.  An HTTP/1.1 user agent MUST NOT preface
   or follow a request with an extra CRLF.  If terminating the request
   message body with a line-ending is desired, then the user agent MUST
   count the terminating CRLF octets as part of the message body length.

   A sender MUST NOT send whitespace between the start-line and the
   first header field.

   A recipient that receives whitespace between the start-line and the
   first header field MUST either reject the message as invalid or
   consume each whitespace-preceded line without further processing of
   it (i.e., ignore the entire line, along with any subsequent lines
   preceded by whitespace, until a properly formed header field is
   received or the header section is terminated).  Rejection or removal
   of invalid whitespace-preceded lines is necessary to prevent their
   misinterpretation by downstream recipients that might be vulnerable
   to request smuggling (Section 11.2) or response splitting
   (Section 11.1) attacks.

   When a server listening only for HTTP request messages, or processing
   what appears from the start-line to be an HTTP request message,
   receives a sequence of octets that does not match the HTTP-message
   grammar aside from the robustness exceptions listed above, the server
   SHOULD respond with a 400 (Bad Request) response and close the
   connection.
-/

/- RFC 9112 §3.2.1, verbatim:

   When making a request directly to an origin server, other than a
   CONNECT or server-wide OPTIONS request (as detailed below), a client
   MUST send only the absolute path and query components of the target
   URI as the request-target.  If the target URI's path component is
   empty, the client MUST send "/" as the path within the origin-form of
   request-target.  A Host header field is also sent, as defined in
   Section 7.2 of [HTTP].
-/

/- RFC 9112 §3.2.2, verbatim:

   When making a request to a proxy, other than a CONNECT or server-wide
   OPTIONS request (as detailed below), a client MUST send the target
   URI in "absolute-form" as the request-target.

   The proxy is requested to either service that request from a valid
   cache, if possible, or make the same request on the client's behalf
   either to the next inbound proxy server or directly to the origin
   server indicated by the request-target.  Requirements on such
   "forwarding" of messages are defined in Section 7.6 of [HTTP].

   When an origin server receives a request with an absolute-form of
   request-target, the origin server MUST ignore the received Host
   header field (if any) and instead use the host information of the
   request-target.  Note that if the request-target does not have an
   authority component, an empty Host header field will be sent in this
   case.
-/

/- RFC 9112 §3.2.3, verbatim:

   When making a CONNECT request to establish a tunnel through one or
   more proxies, a client MUST send only the host and port of the tunnel
   destination as the request-target.  The client obtains the host and
   port from the target URI's authority component, except that it sends
   the scheme's default port if the target URI elides the port.  For
   example, a CONNECT request to "http://www.example.com" looks like the
   following:
-/

/- RFC 9112 §3.2.4, verbatim:

   If a proxy receives an OPTIONS request with an absolute-form of
   request-target in which the URI has an empty path and no query
   component, then the last proxy on the request chain MUST send a
   request-target of "*" when it forwards the request to the indicated
   origin server.
-/

/- RFC 9112 §6, verbatim:

   The presence of a message body in a request is signaled by a
   Content-Length or Transfer-Encoding header field.  Request message
   framing is independent of method semantics.
-/

/- RFC 9112 §6.3, verbatim:

   A user agent that sends a request that contains a message body MUST
   send either a valid Content-Length header field or use the chunked
   transfer coding.  A client MUST NOT use the chunked transfer coding
   unless it knows the server will handle HTTP/1.1 (or later) requests;
   such knowledge can be in the form of specific user configuration or
   by remembering the version of a prior received response.
-/

/- RFC 9112 §7.4, verbatim:

   The TE field (Section 10.1.4 of [HTTP]) is used in HTTP/1.1 to
   indicate what transfer codings, besides chunked, the client is
   willing to accept in the response and whether the client is willing
   to preserve trailer fields in a chunked transfer coding.

   A client MUST NOT send the chunked transfer coding name in TE;
   chunked is always acceptable for HTTP/1.1 recipients.

   When multiple transfer codings are acceptable, the client MAY rank
   the codings by preference using a case-insensitive "q" parameter
   (similar to the qvalues used in content negotiation fields; see
   Section 12.4.2 of [HTTP]).  The rank value is a real number in the
   range 0 through 1, where 0.001 is the least preferred and 1 is the
   most preferred; a value of 0 means "not acceptable".

   If the TE field value is empty or if no TE field is present, the only
   acceptable transfer coding is chunked.  A message with no transfer
   coding is always acceptable.
-/

/- RFC 9112 §9.3, verbatim:

   A recipient determines whether a connection is persistent or not
   based on the protocol version and Connection header field
   (Section 7.6.1 of [HTTP]) in the most recently received message, if
   any:

   *  If the "close" connection option is present (Section 9.6), the
      connection will not persist after the current response; else,

   *  If the received protocol is HTTP/1.1 (or later), the connection
      will persist after the current response; else,

   *  If the received protocol is HTTP/1.0, the "keep-alive" connection
      option is present, either the recipient is not a proxy or the
      message is a response, and the recipient wishes to honor the
      HTTP/1.0 "keep-alive" mechanism, the connection will persist after
      the current response; otherwise,

   *  The connection will close after the current response.

   A client MAY send additional requests on a persistent connection
   until it sends or receives a "close" connection option or receives an
   HTTP/1.0 response without a "keep-alive" connection option.
-/

/- RFC 9110 §2.3, verbatim:

   HTTP does not have specific length limitations for many of its
   protocol elements because the lengths that might be appropriate will
   vary widely, depending on the deployment context and purpose of the
   implementation.  Hence, interoperability between senders and
   recipients depends on shared expectations regarding what is a
   reasonable length for each protocol element.  Furthermore, what is
   commonly understood to be a reasonable length for some protocol
   elements has changed over the course of the past three decades of
   HTTP use and is expected to continue changing in the future.

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.

   Many received protocol elements are only parsed to the extent
   necessary to identify and forward that element downstream.  For
   example, an intermediary might parse a received field into its field
   name and field value components, but then forward the field without
   further parsing inside the field value.
-/

/- RFC 9110 §2.5, verbatim:

   HTTP's version number consists of two decimal digits separated by a
   "." (period or decimal point).  The first digit (major version)
   indicates the messaging syntax, whereas the second digit (minor
   version) indicates the highest minor version within that major
   version to which the sender is conformant (able to understand for
   future communication).

   While HTTP's core semantics don't change between protocol versions,
   their expression "on the wire" can change, and so the HTTP version
   number changes when incompatible changes are made to the wire format.
   Additionally, HTTP allows incremental, backwards-compatible changes
   to be made to the protocol without changing its version through the
   use of defined extension points (Section 16).
-/

/- RFC 9110 §4.2.1, verbatim:

   The origin server for an "http" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 80 (the reserved port
   for WWW services) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.2.

   The hierarchical path component and optional query component identify
   the target resource within that origin server's namespace.
-/

/- RFC 9110 §4.2.2, verbatim:

   A client MUST ensure that its HTTP requests for an "https" resource
   are secured, prior to being communicated, and that it only accepts
   secured responses to those requests.  Note that the definition of
   what cryptographic mechanisms are acceptable to client and server are
   usually negotiated and can change over time.
-/

/- RFC 9110 §6.5.1, verbatim:

   A trailer section is only possible when supported by the version of
   HTTP in use and enabled by an explicit framing mechanism.  For
   example, the chunked transfer coding in HTTP/1.1 allows a trailer
   section to be sent after the content (Section 7.1.2 of [HTTP/1.1]).

   Many fields cannot be processed outside the header section because
   their evaluation is necessary prior to receiving the content, such as
   those that describe message framing, routing, authentication, request
   modifiers, response controls, or content format.  A sender MUST NOT
   generate a trailer field unless the sender knows the corresponding
   header field name's definition permits the field to be sent in
   trailers.

   Trailer fields can be difficult to process by intermediaries that
   forward messages from one protocol version to another.  If the entire
   message can be buffered in transit, some intermediaries could merge
   trailer fields into the header section (as appropriate) before it is
   forwarded.  However, in most cases, the trailers are simply
   discarded.  A recipient MUST NOT merge a trailer field into a header
   section unless the recipient understands the corresponding header
   field definition and that definition explicitly permits and defines
   how trailer field values can be safely merged.
-/

/- RFC 9110 §7.6.1, verbatim:

   Intermediaries MUST parse a received Connection header field before a
   message is forwarded and, for each connection-option in this field,
   remove any header or trailer field(s) from the message with the same
   name as the connection-option, and then remove the Connection header
   field itself (or replace it with the intermediary's own control
   options for the forwarded message).

   Furthermore, intermediaries SHOULD remove or replace fields that are
   known to require removal before forwarding, whether or not they
   appear as a connection-option, after applying those fields'
   semantics.  This includes but is not limited to:

   *  Proxy-Connection (Appendix C.2.2 of [HTTP/1.1])

   *  Keep-Alive (Section 19.7.1 of [RFC2068])

   *  TE (Section 10.1.4)

   *  Transfer-Encoding (Section 6.1 of [HTTP/1.1])

   *  Upgrade (Section 7.8)

   A sender MUST NOT send a connection option corresponding to a field
   that is intended for all recipients of the content.  For example,
   Cache-Control is never appropriate as a connection option
   (Section 5.2 of [CACHING]).

   Connection options do not always correspond to a field present in the
   message, since a connection-specific field might not be needed if
   there are no parameters associated with a connection option.  In
   contrast, a connection-specific field received without a
   corresponding connection option usually indicates that the field has
   been improperly forwarded by an intermediary and ought to be ignored
   by the recipient.

   When defining a new connection option that does not correspond to a
   field, specification authors ought to reserve the corresponding field
   name anyway in order to avoid later collisions.  Such reserved field
   names are registered in the "Hypertext Transfer Protocol (HTTP) Field
   Name Registry" (Section 16.3.1).
-/

/- RFC 9110 §7.8, verbatim:

   A client MAY send a list of protocol names in the Upgrade header
   field of a request to invite the server to switch to one or more of
   the named protocols, in order of descending preference, before
   sending the final response.  A server MAY ignore a received Upgrade
   header field if it wishes to continue using the current protocol on
   that connection.  Upgrade cannot be used to insist on a protocol
   change.

   For example, if the Upgrade header field is received in a GET request
   and the server decides to switch protocols, it first responds with a
   101 (Switching Protocols) message in HTTP/1.1 and then immediately
   follows that with the new protocol's equivalent of a response to a
   GET on the target resource.  This allows a connection to be upgraded
   to protocols with the same semantics as HTTP without the latency cost
   of an additional round trip.  A server MUST NOT switch protocols
   unless the received message semantics can be honored by the new
   protocol; an OPTIONS request can be honored by any protocol.

   A client cannot begin using an upgraded protocol on the connection
   until it has completely sent the request message (i.e., the client
   can't change the protocol it is sending in the middle of a message).
   If a server receives both an Upgrade and an Expect header field with
   the "100-continue" expectation (Section 10.1.1), the server MUST send
   a 100 (Continue) response before sending a 101 (Switching Protocols)
   response.

   This specification only defines the protocol name "HTTP" for use by
   the family of Hypertext Transfer Protocols, as defined by the HTTP
   version rules of Section 2.5 and future updates to this
   specification.  Additional protocol names ought to be registered
   using the registration procedure defined in Section 16.7.
-/

/- RFC 9110 §9.3.6, verbatim:

   A CONNECT request message does not have content.  The interpretation
   of data sent after the header section of the CONNECT request message
   is specific to the version of HTTP in use.
-/

/- RFC 9110 §9.3.7, verbatim:

   The OPTIONS method requests information about the communication
   options available for the target resource, at either the origin
   server or an intervening intermediary.  This method allows a client
   to determine the options and/or requirements associated with a
   resource, or the capabilities of a server, without implying a
   resource action.

   An OPTIONS request with an asterisk ("*") as the request target
   (Section 7.1) applies to the server in general rather than to a
   specific resource.  Since a server's communication options typically
   depend on the resource, the "*" request is only useful as a "ping" or
   "no-op" type of method; it does nothing beyond allowing the client to
   test the capabilities of the server.  For example, this can be used
   to test a proxy for HTTP/1.1 conformance (or lack thereof).

   If the request target is not an asterisk, the OPTIONS request applies
   to the options that are available when communicating with the target
   resource.

   A server generating a successful response to OPTIONS SHOULD send any
   header that might indicate optional features implemented by the
   server and applicable to the target resource (e.g., Allow), including
   potential extensions not defined by this specification.  The response
   content, if any, might also describe the communication options in a
   machine or human-readable representation.  A standard format for such
   a representation is not defined by this specification, but might be
   defined by future extensions to HTTP.

   A client MAY send a Max-Forwards header field in an OPTIONS request
   to target a specific recipient in the request chain (see
   Section 7.6.2).  A proxy MUST NOT generate a Max-Forwards header
   field while forwarding a request unless that request was received
   with a Max-Forwards field.

   A client that generates an OPTIONS request containing content MUST
   send a valid Content-Type header field describing the representation
   media type.  Note that this specification does not define any use for
   such content.
-/

/- RFC 9110 §9.3.8, verbatim:

   A client MUST NOT generate fields in a TRACE request containing
   sensitive data that might be disclosed by the response.  For example,
   it would be foolish for a user agent to send stored user credentials
   (Section 11) or cookies [COOKIE] in a TRACE request.  The final
   recipient of the request SHOULD exclude any request fields that are
   likely to contain sensitive data when that recipient generates the
   response content.
-/

/- RFC 9110 §10.1.1, verbatim:

   Requirements for clients:

   *  A client MUST NOT generate a 100-continue expectation in a request
      that does not include content.

   *  A client that will wait for a 100 (Continue) response before
      sending the request content MUST send an Expect header field
      containing a 100-continue expectation.

   *  A client that sends a 100-continue expectation is not required to
      wait for any specific length of time; such a client MAY proceed to
      send the content even if it has not yet received a response.
      Furthermore, since 100 (Continue) responses cannot be sent through
      an HTTP/1.0 intermediary, such a client SHOULD NOT wait for an
      indefinite period before sending the content.

   *  A client that receives a 417 (Expectation Failed) status code in
      response to a request containing a 100-continue expectation SHOULD
      repeat that request without a 100-continue expectation, since the
      417 response merely indicates that the response chain does not
      support expectations (e.g., it passes through an HTTP/1.0 server).
-/

/- RFC 9110 §12.4.2, verbatim:

   A sender of qvalue MUST NOT generate more than three digits after the
   decimal point.  User configuration of these values ought to be
   limited in the same fashion.
-/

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
    -- One Host line, in every request version: RFC 9110 7.2, "A user agent MUST
    -- generate a Host header field in a request unless it sends that
    -- information as an ":authority" pseudo-header field" (HTTP/1 has no
    -- pseudo-header fields), and RFC 9112 3.2, "A client MUST send a Host header
    -- field (Section 7.2 of [HTTP]) in all HTTP/1.1 request messages". One line
    -- only: Host is not list-based (RFC 9110 5.3). Its value, RFC 9112 3.2: "If
    -- the target URI includes an authority component, then a client MUST send a
    -- field value for Host that is identical to that authority component,
    -- excluding any userinfo subcomponent and its "@" delimiter ... If the
    -- authority component is missing or undefined for the target URI, then a
    -- client MUST send a Host header field with an empty field value."
    valuesOf req.headers (str "Host") = [ctx.targetUri.hostInfo] ∧
    -- RFC 9112 3.2.4: server-wide OPTIONS
    (ctx.serverWide = true → req.method = str "OPTIONS") ∧
    -- RFC 9112 3.2.1 - 3.2.4: the request-target, derived from the target URI
    (match req.target with
     | .authority h p =>
         -- RFC 9112 3.2.3: host and port from the target URI's authority, "except
         -- that it sends the scheme's default port if the target URI elides the
         -- port". RFC 9110 9.3.6: the port is always sent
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

/- RFC 9112 §5.1, verbatim:

   Messages are parsed using a generic algorithm, independent of the
   individual field names.  The contents within a given field line value
   are not parsed until a later stage of message interpretation (usually
   after the message's entire field section has been processed).

   No whitespace is allowed between the field name and colon.  In the
   past, differences in the handling of such whitespace have led to
   security vulnerabilities in request routing and response handling.  A
   server MUST reject, with a response status code of 400 (Bad Request),
   any received request message that contains whitespace between a
   header field name and colon.  A proxy MUST remove any such whitespace
   from a response message before forwarding the message downstream.

   A field line value might be preceded and/or followed by optional
   whitespace (OWS); a single SP preceding the field line value is
   preferred for consistent readability by humans.  The field line value
   does not include that leading or trailing whitespace: OWS occurring
   before the first non-whitespace octet of the field line value, or
   after the last non-whitespace octet of the field line value, is
   excluded by parsers when extracting the field line value from a field
   line.
-/

/- RFC 9112 §6.3, verbatim:

   Unless a transfer coding other than chunked has been applied, a
   client that sends a request containing a message body SHOULD use a
   valid Content-Length header field if the message body length is known
   in advance, rather than the chunked transfer coding, since some
   existing services respond to chunked with a 411 (Length Required)
   status code even though they understand the chunked transfer coding.
   This is typically because such services are implemented via a gateway
   that requires a content length in advance of being called, and the
   server is unable or unwilling to buffer the entire request before
   processing.
-/

/- RFC 9112 §9.6, verbatim:

   The "close" connection option is defined as a signal that the sender
   will close this connection after completion of the response.  A
   sender SHOULD send a Connection header field (Section 7.6.1 of
   [HTTP]) containing the "close" connection option when it intends to
   close a connection.  For example,
-/

/- RFC 9110 §5.6.3, verbatim:

   The OWS rule is used where zero or more linear whitespace octets
   might appear.  For protocol elements where optional whitespace is
   preferred to improve readability, a sender SHOULD generate the
   optional whitespace as a single SP; otherwise, a sender SHOULD NOT
   generate optional whitespace except as needed to overwrite invalid or
   unwanted protocol elements during in-place message filtering.

   The RWS rule is used when at least one linear whitespace octet is
   required to separate field tokens.  A sender SHOULD generate RWS as a
   single SP.

   OWS and RWS have the same semantics as a single SP.  Any content
   known to be defined as OWS or RWS MAY be replaced with a single SP
   before interpreting it or forwarding the message downstream.

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.

   BWS has no semantics.  Any content known to be defined as BWS MAY be
   removed before interpreting it or forwarding the message downstream.
-/

/- RFC 9110 §5.6.4, verbatim:

   A string of text is parsed as a single value if it is quoted using
   double-quote marks.

     quoted-string  = DQUOTE *( qdtext / quoted-pair ) DQUOTE
     qdtext         = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text

   The backslash octet ("\") can be used as a single-octet quoting
   mechanism within quoted-string and comment constructs.  Recipients
   that process the value of a quoted-string MUST handle a quoted-pair
   as if it were replaced by the octet following the backslash.

     quoted-pair    = "\" ( HTAB / SP / VCHAR / obs-text )

   A sender SHOULD NOT generate a quoted-pair in a quoted-string except
   where necessary to quote DQUOTE and backslash octets occurring within
   that string.  A sender SHOULD NOT generate a quoted-pair in a comment
   except where necessary to quote parentheses ["(" and ")"] and
   backslash octets occurring within that comment.
-/

/- RFC 9110 §7.2, verbatim:

   The target URI's authority information is critical for handling a
   request.  A user agent MUST generate a Host header field in a request
   unless it sends that information as an ":authority" pseudo-header
   field.  A user agent that sends Host SHOULD send it as the first
   field in the header section of a request.
-/

/- RFC 9110 §8.6, verbatim:

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.
-/

/- RFC 9110 §9.3.1, verbatim:

   Although request message framing is independent of the method used,
   content received in a GET request has no generally defined semantics,
   cannot alter the meaning or target of the request, and might lead
   some implementations to reject the request and close the connection
   because of its potential as a request smuggling attack (Section 11.2
   of [HTTP/1.1]).  A client SHOULD NOT generate content in a GET
   request unless it is made directly to an origin server that has
   previously indicated, in or out of band, that such a request has a
   purpose and will be adequately supported.  An origin server SHOULD
   NOT rely on private agreements to receive content, since participants
   in HTTP communication are often unaware of intermediaries along the
   request chain.
-/

/- RFC 9110 §9.3.2, verbatim:

   Although request message framing is independent of the method used,
   content received in a HEAD request has no generally defined
   semantics, cannot alter the meaning or target of the request, and
   might lead some implementations to reject the request and close the
   connection because of its potential as a request smuggling attack
   (Section 11.2 of [HTTP/1.1]).  A client SHOULD NOT generate content
   in a HEAD request unless it is made directly to an origin server that
   has previously indicated, in or out of band, that such a request has
   a purpose and will be adequately supported.  An origin server SHOULD
   NOT rely on private agreements to receive content, since participants
   in HTTP communication are often unaware of intermediaries along the
   request chain.
-/

/- RFC 9110 §9.3.5, verbatim:

   Although request message framing is independent of the method used,
   content received in a DELETE request has no generally defined
   semantics, cannot alter the meaning or target of the request, and
   might lead some implementations to reject the request and close the
   connection because of its potential as a request smuggling attack
   (Section 11.2 of [HTTP/1.1]).  A client SHOULD NOT generate content
   in a DELETE request unless it is made directly to an origin server
   that has previously indicated, in or out of band, that such a request
   has a purpose and will be adequately supported.  An origin server
   SHOULD NOT rely on private agreements to receive content, since
   participants in HTTP communication are often unaware of
   intermediaries along the request chain.
-/

/-- The SHOULD-level request: `RequestSendOk` with every field line written as
`FieldLineSpare` (RFC 9112 5.1; RFC 9110 5.6.3), and
* RFC 9110 5.6.3, 5.6.4: known field values without whitespace or quoted-pairs
  they could do without (`SpareFields`).
* Host first: "A user agent that sends Host SHOULD send it as the first field
  in the header section of a request" (RFC 9110 7.2).
* Close announced: “A sender SHOULD send a Connection header field (Section
  7.6.1 of [HTTP]) containing the "close" connection option when it intends to
  close a connection” (RFC 9112 9.6).
* Content-Length over chunked: "Unless a transfer coding other than chunked has
  been applied, a client that sends a request containing a message body SHOULD
  use a valid Content-Length header field if the message body length is known
  in advance, rather than the chunked transfer coding" (RFC 9112 6.3).
* Content-Length when content is meant: "A user agent SHOULD send
  Content-Length in a request when the method defines a meaning for enclosed
  content and it is not sending Transfer-Encoding. ... A user agent SHOULD NOT
  send a Content-Length header field when the request message does not contain
  content and the method semantics do not anticipate such data" (RFC 9110 8.6).
* No content in GET: "A client SHOULD NOT generate content in a GET request
  unless it is made directly to an origin server that has previously indicated,
  in or out of band, that such a request has a purpose and will be adequately
  supported" (RFC 9110 9.3.1); the same for HEAD and for DELETE (RFC 9110 9.3.2,
  9.3.5). -/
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

/- RFC 9112 §2.3, verbatim:

   HTTP uses a "<major>.<minor>" numbering scheme to indicate versions
   of the protocol.  This specification defines version "1.1".
   Section 2.5 of [HTTP] specifies the semantics of HTTP version
   numbers.

   Intermediaries that process HTTP messages (i.e., all intermediaries
   other than those acting as tunnels) MUST send their own HTTP-version
   in forwarded messages, unless it is purposefully downgraded as a
   workaround for an upstream issue.  In other words, an intermediary is
   not allowed to blindly forward the start-line without ensuring that
   the protocol version in that message matches a version to which that
   intermediary is conformant for both the receiving and sending of
   messages.  Forwarding an HTTP message without rewriting the HTTP-
   version might result in communication errors when downstream
   recipients use the message sender's version to determine what
   features are safe to use for later communication with that sender.

   A server MAY send an HTTP/1.0 response to an HTTP/1.1 request if it
   is known or suspected that the client incorrectly implements the HTTP
   specification and is incapable of correctly processing later version
   responses, such as when a client fails to parse the version number
   correctly or when an intermediary is known to blindly forward the
   HTTP-version even when it doesn't conform to the given minor version
   of the protocol.  Such protocol downgrades SHOULD NOT be performed
   unless triggered by specific client attributes, such as when one or
   more of the request header fields (e.g., User-Agent) uniquely match
   the values sent by a client known to be in error.
-/

/- RFC 9112 §6.3, verbatim:

   Unless a transfer coding other than chunked has been applied, a
   client that sends a request containing a message body SHOULD use a
   valid Content-Length header field if the message body length is known
   in advance, rather than the chunked transfer coding, since some
   existing services respond to chunked with a 411 (Length Required)
   status code even though they understand the chunked transfer coding.
   This is typically because such services are implemented via a gateway
   that requires a content length in advance of being called, and the
   server is unable or unwilling to buffer the entire request before
   processing.
-/

/- RFC 9110 §2.3, verbatim:

   HTTP does not have specific length limitations for many of its
   protocol elements because the lengths that might be appropriate will
   vary widely, depending on the deployment context and purpose of the
   implementation.  Hence, interoperability between senders and
   recipients depends on shared expectations regarding what is a
   reasonable length for each protocol element.  Furthermore, what is
   commonly understood to be a reasonable length for some protocol
   elements has changed over the course of the past three decades of
   HTTP use and is expected to continue changing in the future.

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.
-/

/- RFC 9110 §5.6.7, verbatim:

   A "clock" is an implementation capable of providing a reasonable
   approximation of the current instant in UTC.  A clock implementation
   ought to use NTP ([RFC5905]), or some similar protocol, to
   synchronize with UTC.
-/

/- RFC 9110 §6.4.1, verbatim:

   Responses to the HEAD request method (Section 9.3.2) never include
   content; the associated response header fields indicate only what
   their values would have been if the request method had been GET
   (Section 9.3.1).
-/

/- RFC 9110 §7.6.1, verbatim:

   Hence, the Connection header field provides a declarative way of
   distinguishing fields that are only intended for the immediate
   recipient ("hop-by-hop") from those fields that are intended for all
   recipients on the chain ("end-to-end"), enabling the message to be
   self-descriptive and allowing future connection-specific extensions
   to be deployed without fear that they will be blindly forwarded by
   older intermediaries.

   Furthermore, intermediaries SHOULD remove or replace fields that are
   known to require removal before forwarding, whether or not they
   appear as a connection-option, after applying those fields'
   semantics.  This includes but is not limited to:

   *  Proxy-Connection (Appendix C.2.2 of [HTTP/1.1])

   *  Keep-Alive (Section 19.7.1 of [RFC2068])

   *  TE (Section 10.1.4)

   *  Transfer-Encoding (Section 6.1 of [HTTP/1.1])

   *  Upgrade (Section 7.8)

   Connection options do not always correspond to a field present in the
   message, since a connection-specific field might not be needed if
   there are no parameters associated with a connection option.  In
   contrast, a connection-specific field received without a
   corresponding connection option usually indicates that the field has
   been improperly forwarded by an intermediary and ought to be ignored
   by the recipient.

   When defining a new connection option that does not correspond to a
   field, specification authors ought to reserve the corresponding field
   name anyway in order to avoid later collisions.  Such reserved field
   names are registered in the "Hypertext Transfer Protocol (HTTP) Field
   Name Registry" (Section 16.3.1).
-/

/- RFC 9110 §7.8, verbatim:

   A client MAY send a list of protocol names in the Upgrade header
   field of a request to invite the server to switch to one or more of
   the named protocols, in order of descending preference, before
   sending the final response.  A server MAY ignore a received Upgrade
   header field if it wishes to continue using the current protocol on
   that connection.  Upgrade cannot be used to insist on a protocol
   change.
-/

/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.
-/

/- RFC 9110 §9.3.2, verbatim:

   The server SHOULD send the same header fields in response to a HEAD
   request as it would have sent if the request method had been GET.
   However, a server MAY omit header fields for which a value is
   determined only while generating the content.  For example, some
   servers buffer a dynamic response to GET until a minimum amount of
   data is generated so that they can more efficiently delimit small
   responses or make late decisions with regard to content selection.
   Such a response to GET might contain Content-Length and Vary fields,
   for example, that are not generated within a HEAD response.  These
   minor inconsistencies are considered preferable to generating and
   discarding the content for a HEAD request, since HEAD is usually
   requested for the sake of efficiency.
-/

/- RFC 9110 §9.3.4, verbatim:

   An origin server MUST NOT send a validator field (Section 8.8), such
   as an ETag or Last-Modified field, in a successful response to PUT
   unless the request's representation data was saved without any
   transformation applied to the content (i.e., the resource's new
   representation data is identical to the content received in the PUT
   request) and the validator field value reflects the new
   representation.  This requirement allows a user agent to know when
   the representation it sent (and retains in memory) is the result of
   the PUT, and thus it doesn't need to be retrieved again from the
   origin server.  The new validator(s) received in the response can be
   used for future conditional requests in order to prevent accidental
   overwrites (Section 13.1).
-/

/- RFC 9110 §10.1.1, verbatim:

   A "100-continue" expectation informs recipients that the client is
   about to send (presumably large) content in this request and wishes
   to receive a 100 (Continue) interim response if the method, target
   URI, and header fields are not sufficient to cause an immediate
   success, redirect, or error response.  This allows the client to wait
   for an indication that it is worthwhile to send the content before
   actually doing so, which can improve efficiency when the data is huge
   or when the client anticipates that an error is likely (e.g., when
   sending a state-changing method, for the first time, without
   previously verified authentication credentials).

   Requirements for servers:

   *  A server that receives a 100-continue expectation in an HTTP/1.0
      request MUST ignore that expectation.

   *  A server MAY omit sending a 100 (Continue) response if it has
      already received some or all of the content for the corresponding
      request, or if the framing indicates that there is no content.

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.

   *  A server that responds with a final status code before reading the
      entire request content SHOULD indicate whether it intends to close
      the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue
      reading the request content.

   Upon receiving an HTTP/1.1 (or later) request that has a method,
   target URI, and complete header section that contains a 100-continue
   expectation and an indication that request content will follow, an
   origin server MUST send either:

   *  an immediate response with a final status code, if that status can
      be determined by examining just the method, target URI, and header
      fields, or

   *  an immediate 100 (Continue) response to encourage the client to
      send the request content.

   Upon receiving an HTTP/1.1 (or later) request that has a method,
   target URI, and complete header section that contains a 100-continue
   expectation and indicates a request content will follow, a proxy MUST
   either:

   *  send an immediate response with a final status code, if that
      status can be determined by examining just the method, target URI,
      and header fields, or

   *  forward the request toward the origin server by sending a
      corresponding request-line and header section to the next inbound
      server.
-/

/- RFC 9110 §10.2.1, verbatim:

   The "Allow" header field lists the set of methods advertised as
   supported by the target resource.  The purpose of this field is
   strictly to inform the recipient of valid request methods associated
   with the resource.

   The actual set of allowed methods is defined by the origin server at
   the time of each request.  An origin server MUST generate an Allow
   header field in a 405 (Method Not Allowed) response and MAY do so in
   any other response.  An empty Allow field value indicates that the
   resource allows no methods, which might occur in a 405 response if
   the resource has been temporarily disabled by configuration.

   A proxy MUST NOT modify the Allow header field -- it does not need to
   understand all of the indicated methods in order to handle them
   according to the generic message handling rules.
-/

/- RFC 9110 §11.6.1, verbatim:

   The "WWW-Authenticate" response header field indicates the
   authentication scheme(s) and parameters applicable to the target
   resource.

   A server generating a 401 (Unauthorized) response MUST send a WWW-
   Authenticate header field containing at least one challenge.  A
   server MAY generate a WWW-Authenticate header field in other response
   messages to indicate that supplying credentials (or different
   credentials) might affect the response.

   User agents are advised to take special care in parsing the field
   value, as it might contain more than one challenge, and each
   challenge can contain a comma-separated list of authentication
   parameters.  Furthermore, the header field itself can occur multiple
   times.
-/

/- RFC 9110 §14.6, verbatim:

   When a 206 (Partial Content) response message includes the content of
   multiple ranges, they are transmitted as body parts in a multipart
   message body ([RFC2046], Section 5.1) with the media type of
   "multipart/byteranges".

   The "multipart/byteranges" media type includes one or more body
   parts, each with its own Content-Type and Content-Range fields.  The
   required boundary parameter specifies the boundary string used to
   separate each body part.

   HTTP/1.1 206 Partial Content
   Date: Tue, 14 Nov 1995 06:25:24 GMT
   Last-Modified: Tue, 14 July 04:58:08 GMT
   Content-Length: 2331785
   Content-Type: multipart/byteranges; boundary=THIS_STRING_SEPARATES
-/

/- RFC 9110 §15.3.7, verbatim:

   The 206 (Partial Content) status code indicates that the server is
   successfully fulfilling a range request for the target resource by
   transferring one or more parts of the selected representation.

   A sender that generates a 206 response to a request with an If-Range
   header field SHOULD NOT generate other representation header fields
   beyond those required because the client already has a prior response
   containing those header fields.  Otherwise, a sender MUST generate
   all of the representation header fields that would have been sent in
   a 200 (OK) response to the same request.
-/

/- RFC 9110 §15.4.5, verbatim:

   The 304 (Not Modified) status code indicates that a conditional GET
   or HEAD request has been received and would have resulted in a 200
   (OK) response if it were not for the fact that the condition
   evaluated to false.  In other words, there is no need for the server
   to transfer a representation of the target resource because the
   request indicates that the client, which made the request
   conditional, already has a valid representation; the server is
   therefore redirecting the client to make use of that stored
   representation as if it were the content of a 200 (OK) response.
-/

/- RFC 9110 §15.5, verbatim:

   The 4xx (Client Error) class of status code indicates that the client
   seems to have erred.  Except when responding to a HEAD request, the
   server SHOULD send a representation containing an explanation of the
   error situation, and whether it is a temporary or permanent
   condition.  These status codes are applicable to any request method.
   User agents SHOULD display any included representation to the user.
-/

/- RFC 9110 §15.6.6, verbatim:

   The 505 (HTTP Version Not Supported) status code indicates that the
   server does not support, or refuses to support, the major version of
   HTTP that was used in the request message.  The server is indicating
   that it is unable or unwilling to complete the request using the same
   major version as the client, as described in Section 2.5, other than
   with this error message.  The server SHOULD generate a representation
   for the 505 response that describes why that version is not supported
   and what other protocols are supported by that server.
-/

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
  /-- RFC 9110 15.5, 15.6: this content is "a representation containing an
  explanation of the error situation, and whether it is a temporary or
  permanent condition"; for a 505 (15.6.6), one "that describes why that
  version is not supported and what other protocols are supported by that
  server". From the server, which knows the condition. -/
  explainsError : Bytes → Bool := fun _ => false
  /-- RFC 9110 15.5.14: the condition a 413 reports is temporary. -/
  conditionTemporary : Bool := false

/- RFC 9112 §7, verbatim:

   All transfer-coding names are case-insensitive and ought to be
   registered within the HTTP Transfer Coding registry, as defined in
   Section 7.3.  They are used in the Transfer-Encoding (Section 6.1)
   and TE (Section 10.1.4 of [HTTP]) header fields (the latter also
   defining the "transfer-coding" grammar).
-/

/- RFC 9112 §7.4, verbatim:

   A client MUST NOT send the chunked transfer coding name in TE;
   chunked is always acceptable for HTTP/1.1 recipients.

   If the TE field value is empty or if no TE field is present, the only
   acceptable transfer coding is chunked.  A message with no transfer
   coding is always acceptable.
-/

/-- A transfer coding is acceptable to the client that sent the request fields
`reqFields` (RFC 9112 7.4): chunked always ("chunked is always acceptable for
HTTP/1.1 recipients"); another coding only when the request's TE lists it with
a weight other than 0 (“a value of 0 means "not acceptable"”; "If the TE field
value is empty or if no TE field is present, the only acceptable transfer coding
is chunked"). Names compare case-insensitively (RFC 9112 7: "All transfer-coding
names are case-insensitive"). -/
def acceptableCoding (reqFields : List Field) (tc : TransferCoding) : Prop :=
  isChunked tc = true ∨
  ∃ tv ms, combinedValue reqFields (str "TE") = some tv ∧ TEValue tv ms ∧
    (∃ tc' w, TEMember.coding tc' w ∈ ms ∧ ciEq tc'.name tc.name = true ∧ w ≠ some 0) ∧
    (∀ tc' w, TEMember.coding tc' w ∈ ms → ciEq tc'.name tc.name = true → w ≠ some 0)

/- RFC 9110 §7.8, verbatim:

     Upgrade          = #protocol
-/

/-- The protocols of an Upgrade field value as a sender lists them, parsed. -/
def upgradeList (fs : List Field) (ps : List Bytes) : Prop :=
  ∃ v, combinedValue fs (str "Upgrade") = some v ∧ UpgradeValue v ps

/- RFC 9110 §7.8, verbatim:

     protocol         = protocol-name ["/" protocol-version]
     protocol-name    = token
     protocol-version = token
-/

/-- RFC 9110 7.8: protocol-name comparisons can ignore case; protocol-version
is an opaque token and is not implicitly case-folded with the name. -/
def ProtocolMatches (p q : Bytes) : Prop :=
  ∃ pn qn suffix, token pn ∧ token qn ∧ ciEq pn qn = true ∧
    (suffix = [] ∨ ∃ v, token v ∧ suffix = bSlash :: v) ∧
    p = pn ++ suffix ∧ q = qn ++ suffix

/- RFC 9110 §15.3.7, verbatim:

   A server that generates a 206 response MUST generate the following
   header fields, in addition to those required in the subsections
   below, if the field would have been sent in a 200 (OK) response to
   the same request: Date, Cache-Control, ETag, Expires,
   Content-Location, and Vary.
-/

/- RFC 9110 §15.4.5, verbatim:

   The server generating a 304 response MUST generate any of the
   following header fields that would have been sent in a 200 (OK)
   response to the same request:

   *  Content-Location, Date, ETag, and Vary

   *  Cache-Control and Expires (see [CACHING])
-/

/-- RFC 9110 15.3.7, 15.4.5: the header fields a 206 and a 304 response carry
whenever the 200 (OK) response to the same request would: "Date, Cache-Control,
ETag, Expires, Content-Location, and Vary" (15.3.7); "Content-Location, Date,
ETag, and Vary", "Cache-Control and Expires" (15.4.5). -/
def sameAsIn200 (n : Bytes) : Bool :=
  ciEq n (str "Date") || ciEq n (str "Cache-Control") || ciEq n (str "ETag") ||
    ciEq n (str "Expires") || ciEq n (str "Content-Location") || ciEq n (str "Vary")

/- RFC 9110 §8.3, verbatim:

   The "Content-Type" header field indicates the media type of the
   associated representation: either the representation enclosed in the
   message content or the selected representation, as determined by the
   message semantics.  The indicated media type defines both the data
   format and how that data is intended to be processed by a recipient,
   within the scope of the received message semantics, after any content
   codings indicated by Content-Encoding are decoded.

   A sender that generates a message containing content SHOULD generate
   a Content-Type header field in that message unless the intended media
   type of the enclosed representation is unknown to the sender.  If a
   Content-Type header field is not present, the recipient MAY either
   assume a media type of "application/octet-stream" ([RFC2046],
   Section 4.5.1) or examine the data to determine its type.

   In practice, resource owners do not always properly configure their
   origin server to provide the correct Content-Type for a given
   representation.  Some user agents examine the content and, in certain
   cases, override the received type (for example, see [Sniffing]).
   This "MIME sniffing" risks drawing incorrect conclusions about the
   data, which might expose the user to additional security risks (e.g.,
   "privilege escalation").  Furthermore, distinct media types often
   share a common data format, differing only in how the data is
   intended to be processed, which is impossible to distinguish by
   inspecting the data alone.  When sniffing is implemented,
   implementers are encouraged to provide a means for the user to
   disable it.
-/

/- RFC 9110 §8.8, verbatim:

   Resource metadata is referred to as a "validator" if it can be used
   within a precondition (Section 13.1) to make a conditional request
   (Section 13).  Validator fields convey a current validator for the
   selected representation (Section 3.2).

   In responses to safe requests, validator fields describe the selected
   representation chosen by the origin server while handling the
   response.  Note that, depending on the method and status code
   semantics, the selected representation for a given response is not
   necessarily the same as the representation enclosed as response
   content.

   In a successful response to a state-changing request, validator
   fields describe the new representation that has replaced the prior
   selected representation as a result of processing the request.
-/

/-- Representation header fields (RFC 9110 8.3 to 8.8): Content-Type,
Content-Encoding, Content-Language, Content-Location and the validators
Last-Modified and ETag. Content-Length (8.6) is left out: in a 206 it is the
length of the content sent, not the selected representation's (15.3.7), and a
206 may be chunked. Other fields: the caller says. -/
def representationHeaderKnown (other : Bytes → Bool) (n : Bytes) : Bool :=
  ciEq n (str "Content-Type") || ciEq n (str "Content-Encoding") ||
    ciEq n (str "Content-Language") || ciEq n (str "Content-Location") ||
    ciEq n (str "Last-Modified") || ciEq n (str "ETag") || other n

/- RFC 9110 §8.3.1, verbatim:

     media-type = type "/" subtype parameters
     type       = token
     subtype    = token
-/

/-- The media type of this Content-Type value (media-type = type "/" subtype
parameters, RFC 9110 8.3.1) is "multipart/byteranges" (14.6); type and subtype
are case-insensitive, and the subtype ends where the tokens end. -/
def isMultipartByteranges (v : Bytes) : Bool :=
  ciEq (v.take 20) (str "multipart/byteranges") && !((v.drop 20).head?.any isTchar)

/- RFC 9112 §2.3, verbatim:

   HTTP uses a "<major>.<minor>" numbering scheme to indicate versions
   of the protocol.  This specification defines version "1.1".
   Section 2.5 of [HTTP] specifies the semantics of HTTP version
   numbers.

   When an HTTP/1.1 message is sent to an HTTP/1.0 recipient [HTTP/1.0]
   or a recipient whose version is unknown, the HTTP/1.1 message is
   constructed such that it can be interpreted as a valid HTTP/1.0
   message if all of the newer features are ignored.  This specification
   places recipient-version requirements on some new features so that a
   conformant sender will only use compatible features until it has
   determined, through configuration or the receipt of a message, that
   the recipient supports HTTP/1.1.

   Intermediaries that process HTTP messages (i.e., all intermediaries
   other than those acting as tunnels) MUST send their own HTTP-version
   in forwarded messages, unless it is purposefully downgraded as a
   workaround for an upstream issue.  In other words, an intermediary is
   not allowed to blindly forward the start-line without ensuring that
   the protocol version in that message matches a version to which that
   intermediary is conformant for both the receiving and sending of
   messages.  Forwarding an HTTP message without rewriting the HTTP-
   version might result in communication errors when downstream
   recipients use the message sender's version to determine what
   features are safe to use for later communication with that sender.

   A server MAY send an HTTP/1.0 response to an HTTP/1.1 request if it
   is known or suspected that the client incorrectly implements the HTTP
   specification and is incapable of correctly processing later version
   responses, such as when a client fails to parse the version number
   correctly or when an intermediary is known to blindly forward the
   HTTP-version even when it doesn't conform to the given minor version
   of the protocol.  Such protocol downgrades SHOULD NOT be performed
   unless triggered by specific client attributes, such as when one or
   more of the request header fields (e.g., User-Agent) uniquely match
   the values sent by a client known to be in error.
-/

/- RFC 9112 §4, verbatim:

   The first line of a response message is the status-line, consisting
   of the protocol version, a space (SP), the status code, and another
   space and ending with an OPTIONAL textual phrase describing the
   status code.

   Although the status-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the line terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in response
   splitting security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.1).

   The status-code element is a 3-digit integer code describing the
   result of the server's attempt to understand and satisfy the client's
   corresponding request.  A recipient parses and interprets the
   remainder of the response message in light of the semantics defined
   for that status code, if the status code is recognized by that
   recipient, or in accordance with the class of that status code when
   the specific code is unrecognized.

   HTTP's core status codes are defined in Section 15 of [HTTP], along
   with the classes of status codes, considerations for the definition
   of new status codes, and the IANA registry for collecting such
   definitions.

   The reason-phrase element exists for the sole purpose of providing a
   textual description associated with the numeric status code, mostly
   out of deference to earlier Internet application protocols that were
   more frequently used with interactive text clients.
-/

/- RFC 9112 §6.1, verbatim:

   The Transfer-Encoding header field lists the transfer coding names
   corresponding to the sequence of transfer codings that have been (or
   will be) applied to the content in order to form the message body.
   Transfer codings are defined in Section 7.

   Transfer-Encoding is analogous to the Content-Transfer-Encoding field
   of MIME, which was designed to enable safe transport of binary data
   over a 7-bit transport service ([RFC2045], Section 6).  However, safe
   transport has a different focus for an 8bit-clean transfer protocol.
   In HTTP's case, Transfer-Encoding is primarily intended to accurately
   delimit dynamically generated content.  It also serves to distinguish
   encodings that are only applied in transit from the encodings that
   are a characteristic of the selected representation.

   A recipient MUST be able to parse the chunked transfer coding
   (Section 7.1) because it plays a crucial role in framing messages
   when the content size is not known in advance.  A sender MUST NOT
   apply the chunked transfer coding more than once to a message body
   (i.e., chunking an already chunked message is not allowed).  If any
   transfer coding other than chunked is applied to a request's content,
   the sender MUST apply chunked as the final transfer coding to ensure
   that the message is properly framed.  If any transfer coding other
   than chunked is applied to a response's content, the sender MUST
   either apply chunked as the final transfer coding or terminate the
   message by closing the connection.

   Transfer-Encoding MAY be sent in a response to a HEAD request or in a
   304 (Not Modified) response (Section 15.4.5 of [HTTP]) to a GET
   request, neither of which includes a message body, to indicate that
   the origin server would have applied a transfer coding to the message
   body if the request had been an unconditional GET.  This indication
   is not required, however, because any recipient on the response chain
   (including the origin server) can remove transfer codings when they
   are not needed.

   Early implementations of Transfer-Encoding would occasionally send
   both a chunked transfer coding for message framing and an estimated
   Content-Length header field for use by progress bars.  This is why
   Transfer-Encoding is defined as overriding Content-Length, as opposed
   to them being mutually incompatible.  Unfortunately, forwarding such
   a message can lead to vulnerabilities regarding request smuggling
   (Section 11.2) or response splitting (Section 11.1) attacks if any
   downstream recipient fails to parse the message according to this
   specification, particularly when a downstream recipient only
   implements HTTP/1.0.
-/

/- RFC 9112 §6.3, verbatim:

   1.  Any response to a HEAD request and any response with a 1xx
       (Informational), 204 (No Content), or 304 (Not Modified) status
       code is always terminated by the first empty line after the
       header fields, regardless of the header fields present in the
       message, and thus cannot contain a message body or trailer
       section.

   2.  Any 2xx (Successful) response to a CONNECT request implies that
       the connection will become a tunnel immediately after the empty
       line that concludes the header fields.  A client MUST ignore any
       Content-Length or Transfer-Encoding header fields received in
       such a message.
-/

/- RFC 9112 §7.4, verbatim:

   When multiple transfer codings are acceptable, the client MAY rank
   the codings by preference using a case-insensitive "q" parameter
   (similar to the qvalues used in content negotiation fields; see
   Section 12.4.2 of [HTTP]).  The rank value is a real number in the
   range 0 through 1, where 0.001 is the least preferred and 1 is the
   most preferred; a value of 0 means "not acceptable".
-/

/- RFC 9112 §9.3, verbatim:

   HTTP/1.1 defaults to the use of "persistent connections", allowing
   multiple requests and responses to be carried over a single
   connection.  HTTP implementations SHOULD support persistent
   connections.

   A recipient determines whether a connection is persistent or not
   based on the protocol version and Connection header field
   (Section 7.6.1 of [HTTP]) in the most recently received message, if
   any:

   *  If the "close" connection option is present (Section 9.6), the
      connection will not persist after the current response; else,

   *  If the received protocol is HTTP/1.1 (or later), the connection
      will persist after the current response; else,

   *  If the received protocol is HTTP/1.0, the "keep-alive" connection
      option is present, either the recipient is not a proxy or the
      message is a response, and the recipient wishes to honor the
      HTTP/1.0 "keep-alive" mechanism, the connection will persist after
      the current response; otherwise,

   *  The connection will close after the current response.

   A server that does not support persistent connections MUST send the
   "close" connection option in every response message that does not
   have a 1xx (Informational) status code.

   A client MAY send additional requests on a persistent connection
   until it sends or receives a "close" connection option or receives an
   HTTP/1.0 response without a "keep-alive" connection option.

   In order to remain persistent, all messages on a connection need to
   have a self-defined message length (i.e., one not defined by closure
   of the connection), as described in Section 6.  A server MUST read
   the entire request message body or close the connection after sending
   its response; otherwise, the remaining data on a persistent
   connection would be misinterpreted as the next request.  Likewise, a
   client MUST read the entire response message body if it intends to
   reuse the same connection for a subsequent request.
-/

/- RFC 9112 §9.6, verbatim:

   The "close" connection option is defined as a signal that the sender
   will close this connection after completion of the response.  A
   sender SHOULD send a Connection header field (Section 7.6.1 of
   [HTTP]) containing the "close" connection option when it intends to
   close a connection.  For example,

   A client that sends a "close" connection option MUST NOT send further
   requests on that connection (after the one containing the "close")
   and MUST close the connection after reading the final response
   message corresponding to this request.

   A server that receives a "close" connection option MUST initiate
   closure of the connection (see below) after it sends the final
   response to the request that contained the "close" connection option.
   The server SHOULD send a "close" connection option in its final
   response on that connection.  The server MUST NOT process any further
   requests received on that connection.

   A server that sends a "close" connection option MUST initiate closure
   of the connection (see below) after it sends the response containing
   the "close" connection option.  The server MUST NOT process any
   further requests received on that connection.

   A client that receives a "close" connection option MUST cease sending
   requests on that connection and close the connection after reading
   the response message containing the "close" connection option; if
   additional pipelined requests had been sent on the connection, the
   client SHOULD NOT assume that they will be processed by the server.

   To avoid the TCP reset problem, servers typically close a connection
   in stages.  First, the server performs a half-close by closing only
   the write side of the read/write connection.  The server then
   continues to read from the connection until it receives a
   corresponding close by the client, or until the server is reasonably
   certain that its own TCP stack has received the client's
   acknowledgement of the packet(s) containing the server's last
   response.  Finally, the server fully closes the connection.
-/

/- RFC 9110 §2.3, verbatim:

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.
-/

/- RFC 9110 §6.6.1, verbatim:

   An origin server with a clock (as defined in Section 5.6.7) MUST
   generate a Date header field in all 2xx (Successful), 3xx
   (Redirection), and 4xx (Client Error) responses, and MAY generate a
   Date header field in 1xx (Informational) and 5xx (Server Error)
   responses.

   An origin server without a clock MUST NOT generate a Date header
   field.
-/

/- RFC 9110 §7.6.1, verbatim:

   Intermediaries MUST parse a received Connection header field before a
   message is forwarded and, for each connection-option in this field,
   remove any header or trailer field(s) from the message with the same
   name as the connection-option, and then remove the Connection header
   field itself (or replace it with the intermediary's own control
   options for the forwarded message).

   Furthermore, intermediaries SHOULD remove or replace fields that are
   known to require removal before forwarding, whether or not they
   appear as a connection-option, after applying those fields'
   semantics.  This includes but is not limited to:

   *  Proxy-Connection (Appendix C.2.2 of [HTTP/1.1])

   *  Keep-Alive (Section 19.7.1 of [RFC2068])

   *  TE (Section 10.1.4)

   *  Transfer-Encoding (Section 6.1 of [HTTP/1.1])

   *  Upgrade (Section 7.8)

   Connection options do not always correspond to a field present in the
   message, since a connection-specific field might not be needed if
   there are no parameters associated with a connection option.  In
   contrast, a connection-specific field received without a
   corresponding connection option usually indicates that the field has
   been improperly forwarded by an intermediary and ought to be ignored
   by the recipient.

   When defining a new connection option that does not correspond to a
   field, specification authors ought to reserve the corresponding field
   name anyway in order to avoid later collisions.  Such reserved field
   names are registered in the "Hypertext Transfer Protocol (HTTP) Field
   Name Registry" (Section 16.3.1).
-/

/- RFC 9110 §7.8, verbatim:

   A client MAY send a list of protocol names in the Upgrade header
   field of a request to invite the server to switch to one or more of
   the named protocols, in order of descending preference, before
   sending the final response.  A server MAY ignore a received Upgrade
   header field if it wishes to continue using the current protocol on
   that connection.  Upgrade cannot be used to insist on a protocol
   change.

   A server that sends a 101 (Switching Protocols) response MUST send an
   Upgrade header field to indicate the new protocol(s) to which the
   connection is being switched; if multiple protocol layers are being
   switched, the sender MUST list the protocols in layer-ascending
   order.  A server MUST NOT switch to a protocol that was not indicated
   by the client in the corresponding request's Upgrade header field.  A
   server MAY choose to ignore the order of preference indicated by the
   client and select the new protocol(s) based on other factors, such as
   the nature of the request or the current load on the server.

   A server that sends a 426 (Upgrade Required) response MUST send an
   Upgrade header field to indicate the acceptable protocols, in order
   of descending preference.
-/

/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MUST NOT send a Content-Length header field in any response
   with a status code of 1xx (Informational) or 204 (No Content).  A
   server MUST NOT send a Content-Length header field in any 2xx
   (Successful) response to a CONNECT request (Section 9.3.6).

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.
-/

/- RFC 9110 §9.3.4, verbatim:

   An origin server MUST NOT send a validator field (Section 8.8), such
   as an ETag or Last-Modified field, in a successful response to PUT
   unless the request's representation data was saved without any
   transformation applied to the content (i.e., the resource's new
   representation data is identical to the content received in the PUT
   request) and the validator field value reflects the new
   representation.  This requirement allows a user agent to know when
   the representation it sent (and retains in memory) is the result of
   the PUT, and thus it doesn't need to be retrieved again from the
   origin server.  The new validator(s) received in the response can be
   used for future conditional requests in order to prevent accidental
   overwrites (Section 13.1).
-/

/- RFC 9110 §15.2, verbatim:

   The 1xx (Informational) class of status code indicates an interim
   response for communicating connection status or request progress
   prior to completing the requested action and sending a final
   response.  Since HTTP/1.0 did not define any 1xx status codes, a
   server MUST NOT send a 1xx response to an HTTP/1.0 client.
-/

/- RFC 9110 §15.3.6, verbatim:

   The 205 (Reset Content) status code indicates that the server has
   fulfilled the request and desires that the user agent reset the
   "document view", which caused the request to be sent, to its original
   state as received from the origin server.

   This response is intended to support a common data entry use case
   where the user receives content that supports data entry (a form,
   notepad, canvas, etc.), enters or manipulates data in that space,
   causes the entered data to be submitted in a request, and then the
   data entry mechanism is reset for the next entry so that the user can
   easily initiate another input action.

   Since the 205 status code implies that no additional content will be
   provided, a server MUST NOT generate content in a 205 response.
-/

/- RFC 9110 §15.3.7, verbatim:

   A server that generates a 206 response MUST generate the following
   header fields, in addition to those required in the subsections
   below, if the field would have been sent in a 200 (OK) response to
   the same request: Date, Cache-Control, ETag, Expires,
   Content-Location, and Vary.

   A sender that generates a 206 response to a request with an If-Range
   header field SHOULD NOT generate other representation header fields
   beyond those required because the client already has a prior response
   containing those header fields.  Otherwise, a sender MUST generate
   all of the representation header fields that would have been sent in
   a 200 (OK) response to the same request.
-/

/- RFC 9110 §15.3.7.1, verbatim:

   If a single part is being transferred, the server generating the 206
   response MUST generate a Content-Range header field, describing what
   range of the selected representation is enclosed, and a content
   consisting of the range.  For example:
-/

/- RFC 9110 §15.3.7.2, verbatim:

   If multiple parts are being transferred, the server generating the
   206 response MUST generate "multipart/byteranges" content, as defined
   in Section 14.6, and a Content-Type header field containing the
   "multipart/byteranges" media type and its required boundary
   parameter.  To avoid confusion with single-part responses, a server
   MUST NOT generate a Content-Range header field in the HTTP header
   section of a multiple part response (this field will be sent in each
   part instead).

   A server MUST NOT generate a multipart response to a request for a
   single range, since a client that does not request multiple parts
   might not support multipart responses.  However, a server MAY
   generate a "multipart/byteranges" response with only a single body
   part if multiple ranges were requested and only one range was found
   to be satisfiable or only one range remained after coalescing.  A
   client that cannot process a "multipart/byteranges" response MUST NOT
   generate a request that asks for multiple ranges.
-/

/- RFC 9110 §15.4.5, verbatim:

   The server generating a 304 response MUST generate any of the
   following header fields that would have been sent in a 200 (OK)
   response to the same request:

   *  Content-Location, Date, ETag, and Vary

   *  Cache-Control and Expires (see [CACHING])
-/

/- RFC 9110 §15.5.2, verbatim:

   The 401 (Unauthorized) status code indicates that the request has not
   been applied because it lacks valid authentication credentials for
   the target resource.  The server generating a 401 response MUST send
   a WWW-Authenticate header field (Section 11.6.1) containing at least
   one challenge applicable to the target resource.
-/

/- RFC 9110 §15.5.6, verbatim:

   The 405 (Method Not Allowed) status code indicates that the method
   received in the request-line is known by the origin server but not
   supported by the target resource.  The origin server MUST generate an
   Allow header field in a 405 response containing a list of the target
   resource's currently supported methods.
-/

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
    -- (OK) response to the same request". RFC 9110 15.4.5: "The server
    -- generating a 304 response MUST generate any of the following header fields
    -- that would have been sent in a 200 (OK) response to the same request"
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

/- RFC 9112 §5.1, verbatim:

   Messages are parsed using a generic algorithm, independent of the
   individual field names.  The contents within a given field line value
   are not parsed until a later stage of message interpretation (usually
   after the message's entire field section has been processed).

   No whitespace is allowed between the field name and colon.  In the
   past, differences in the handling of such whitespace have led to
   security vulnerabilities in request routing and response handling.  A
   server MUST reject, with a response status code of 400 (Bad Request),
   any received request message that contains whitespace between a
   header field name and colon.  A proxy MUST remove any such whitespace
   from a response message before forwarding the message downstream.

   A field line value might be preceded and/or followed by optional
   whitespace (OWS); a single SP preceding the field line value is
   preferred for consistent readability by humans.  The field line value
   does not include that leading or trailing whitespace: OWS occurring
   before the first non-whitespace octet of the field line value, or
   after the last non-whitespace octet of the field line value, is
   excluded by parsers when extracting the field line value from a field
   line.
-/

/- RFC 9112 §6.3, verbatim:

   Since there is no way to distinguish a successfully completed, close-
   delimited response message from a partially received message
   interrupted by network failure, a server SHOULD generate encoding or
   length-delimited messages whenever possible.  The close-delimiting
   feature exists primarily for backwards compatibility with HTTP/1.0.
-/

/- RFC 9112 §9.6, verbatim:

   The "close" connection option is defined as a signal that the sender
   will close this connection after completion of the response.  A
   sender SHOULD send a Connection header field (Section 7.6.1 of
   [HTTP]) containing the "close" connection option when it intends to
   close a connection.  For example,
-/

/- RFC 9110 §5.6.3, verbatim:

   The OWS rule is used where zero or more linear whitespace octets
   might appear.  For protocol elements where optional whitespace is
   preferred to improve readability, a sender SHOULD generate the
   optional whitespace as a single SP; otherwise, a sender SHOULD NOT
   generate optional whitespace except as needed to overwrite invalid or
   unwanted protocol elements during in-place message filtering.

   The RWS rule is used when at least one linear whitespace octet is
   required to separate field tokens.  A sender SHOULD generate RWS as a
   single SP.

   OWS and RWS have the same semantics as a single SP.  Any content
   known to be defined as OWS or RWS MAY be replaced with a single SP
   before interpreting it or forwarding the message downstream.

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.

   BWS has no semantics.  Any content known to be defined as BWS MAY be
   removed before interpreting it or forwarding the message downstream.
-/

/- RFC 9110 §5.6.4, verbatim:

   A sender SHOULD NOT generate a quoted-pair in a quoted-string except
   where necessary to quote DQUOTE and backslash octets occurring within
   that string.  A sender SHOULD NOT generate a quoted-pair in a comment
   except where necessary to quote parentheses ["(" and ")"] and
   backslash octets occurring within that comment.
-/

/- RFC 9110 §6.6.1, verbatim:

   A sender that generates a Date header field SHOULD generate its field
   value as the best available approximation of the date and time of
   message generation.  In theory, the date ought to represent the
   moment just before generating the message content.  In practice, a
   sender can generate the date value at any time during message
   origination.
-/

/- RFC 9110 §9.3.2, verbatim:

   The server SHOULD send the same header fields in response to a HEAD
   request as it would have sent if the request method had been GET.
   However, a server MAY omit header fields for which a value is
   determined only while generating the content.  For example, some
   servers buffer a dynamic response to GET until a minimum amount of
   data is generated so that they can more efficiently delimit small
   responses or make late decisions with regard to content selection.
   Such a response to GET might contain Content-Length and Vary fields,
   for example, that are not generated within a HEAD response.  These
   minor inconsistencies are considered preferable to generating and
   discarding the content for a HEAD request, since HEAD is usually
   requested for the sake of efficiency.
-/

/- RFC 9110 §10.1.1, verbatim:

   Requirements for servers:

   *  A server that receives a 100-continue expectation in an HTTP/1.0
      request MUST ignore that expectation.

   *  A server MAY omit sending a 100 (Continue) response if it has
      already received some or all of the content for the corresponding
      request, or if the framing indicates that there is no content.

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.

   *  A server that responds with a final status code before reading the
      entire request content SHOULD indicate whether it intends to close
      the connection (e.g., see Section 9.6 of [HTTP/1.1]) or continue
      reading the request content.
-/

/- RFC 9110 §15.5, verbatim:

   The 4xx (Client Error) class of status code indicates that the client
   seems to have erred.  Except when responding to a HEAD request, the
   server SHOULD send a representation containing an explanation of the
   error situation, and whether it is a temporary or permanent
   condition.  These status codes are applicable to any request method.
   User agents SHOULD display any included representation to the user.
-/

/- RFC 9110 §15.5.14, verbatim:

   If the condition is temporary, the server SHOULD generate a
   Retry-After header field to indicate that it is temporary and after
   what time the client MAY try again.
-/

/- RFC 9110 §15.6.6, verbatim:

   The 505 (HTTP Version Not Supported) status code indicates that the
   server does not support, or refuses to support, the major version of
   HTTP that was used in the request message.  The server is indicating
   that it is unable or unwilling to complete the request using the same
   major version as the client, as described in Section 2.5, other than
   with this error message.  The server SHOULD generate a representation
   for the 505 response that describes why that version is not supported
   and what other protocols are supported by that server.
-/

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
  only while generating the content" (`fieldsAsGet`).
* RFC 9110 15.5 (and 15.6 in the same words for 5xx): "Except when responding
  to a HEAD request, the server SHOULD send a representation containing an
  explanation of the error situation, and whether it is a temporary or
  permanent condition" (`explainsError`), judged on the content the server
  generates; for a body that runs to the close, the content it writes before
  closing. RFC 9110 15.6.6: "The server SHOULD
  generate a representation for the 505 response that describes why that
  version is not supported and what other protocols are supported by that
  server" (`explainsError` too).
* RFC 9110 15.5.14: "If the condition is temporary, the server SHOULD generate
  a Retry-After header field to indicate that it is temporary and after what
  time the client MAY try again" (`conditionTemporary`). -/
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
    ctx.fieldsAsGet (fs.map (·.name)) = true) ∧
  (isErrorStatus resp.status = true → ctx.method ≠ str "HEAD" →
    resp.content ≠ [] ∧ ctx.explainsError resp.content = true) ∧
  (resp.status = 413 → ctx.conditionTemporary = true →
    countOf fs (str "Retry-After") > 0)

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


def bigLimits : Limits := ⟨8000, 65536, 64, 65536, 8192, 65536, 8074⟩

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

/-- `head_from_lines` for octets written out whole: the octets equal the
split form, which evaluation checks. -/
private theorem head_from_lines_of_eq (server : Bool) (start : Bytes) (ls : List Bytes)
    (body raw : Bytes) (hs : start ≠ []) (hlf : bLF ∉ start)
    (hl : ∀ l ∈ ls, l ≠ [] ∧ bLF ∉ l)
    (hraw : start ++ CRLF ++ joinLines ls ++ CRLF ++ body = raw) :
    HeadSplit strictChoices server raw start ls body :=
  hraw ▸ head_from_lines server start ls body hs hlf hl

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

/-- RFC 9110 3.9: decode the complete response octets and consume exactly
the declared content, including its trailing CRLF. -/
example : RecvResponse strictChoices (str "GET")
    (str "HTTP/1.1 200 OK\r\nDate: Mon, 27 Jul 2009 12:28:53 GMT\r\nServer: Apache\r\nLast-Modified: Wed, 22 Jul 2009 19:15:56 GMT\r\nETag: \"34aa387-d-1568eb00\"\r\nAccept-Ranges: bytes\r\nContent-Length: 51\r\nVary: Accept-Encoding\r\nContent-Type: text/plain\r\n\r\nHello World! My content includes a trailing CRLF.\r\n")
    .open helloResponse (.next []) := by
  refine ⟨str "HTTP/1.1 200 OK", exampleLines helloResponse.headers, helloResponse.content,
    ⟨http11, 200, str "OK"⟩, .length 51, some [],
    ?_, ?_, ?_,
    rfl, rfl, rfl, ?_, ⟨0, ?_⟩, rfl, ?_⟩
  · apply head_from_lines_of_eq false (str "HTTP/1.1 200 OK")
      (exampleLines helloResponse.headers) helloResponse.content <;> decide +kernel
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

/-- RFC 9110 15.5.22: decode the literal 426 response, preserving the
required Upgrade, its Connection option and exactly 53 content octets. -/
example : RecvResponse strictChoices (str "GET")
    (str "HTTP/1.1 426 Upgrade Required\r\nUpgrade: HTTP/3.0\r\nConnection: Upgrade\r\nContent-Length: 53\r\nContent-Type: text/plain\r\n\r\nThis service requires use of the HTTP/3.0 protocol.\r\n")
    .open upgradeRequiredResponse (.next []) := by
  refine ⟨str "HTTP/1.1 426 Upgrade Required", exampleLines upgradeRequiredResponse.headers,
    upgradeRequiredResponse.content, ⟨http11, 426, str "Upgrade Required"⟩, .length 53, some [],
    ?_, ?_, ?_, rfl, rfl, rfl, ?_, ⟨0, ?_⟩, rfl, ?_⟩
  · apply head_from_lines_of_eq false (str "HTTP/1.1 426 Upgrade Required")
      (exampleLines upgradeRequiredResponse.headers) upgradeRequiredResponse.content <;> decide +kernel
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

end Http1Spec
