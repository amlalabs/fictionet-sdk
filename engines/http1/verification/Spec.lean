/-
HTTP/1.1 engine specification: RFC 9112 (HTTP/1.1 message syntax, framing
and connection management) and the parts of RFC 9110 (HTTP semantics) that
one HTTP/1.1 connection needs. Section numbers without an RFC name are RFC
9112; "9110 n" is RFC 9110 section n.

The engine is one end of one HTTP/1.1 connection, as a client (user agent)
or as an origin server. It reads octets, frames messages, hands heads and
body octets to the application, writes the application's messages, and
decides when the connection persists or closes. The specification has five
layers, each stated as the RFC states it:

1. Octets, lines and syntax (2.1, 2.2, 2.3, 3, 4, 5, 5.1, 5.2, 7.1, 7.1.1;
   9110 5.5, 5.6). Where the RFC lets a recipient either reject or repair
   (bare CR, bare LF, obs-fold, whitespace after the start-line, NUL and
   other CTLs, whitespace before the colon, lenient start-line parsing),
   each occurrence may take either path: `Fix` records the choice per line
   and `ReadHead` ranges over every allowed choice. A recipient never
   rejects a strictly valid head (`readHead` with no fixes).
2. Field semantics: Host (3.2; 9110 7.2; RFC 3986 3.2.2, 3.2.3),
   Content-Length (9110 8.6), Transfer-Encoding as a list over all its field
   lines (6.1; 9110 5.2, 5.3, 10.1.4), Connection (9110 7.6.1; 9.3, 9.6) and
   Expect (9110 10.1.1). Numbers are exact naturals, and a value above the
   engine's configured bound is a named fault (9110 8.6, 7.1), never a
   truncated value.
3. Message body length (6.3) in the RFC's order of precedence, for requests
   and responses separately, with each fault named (`Fault`) and mapped to
   the status a server must send (`Fault.Status`).
4. Connection behavior (`Move`, `Step`): the queue of outstanding requests
   (9.2), pipelined requests at the server (9.3.2), 1xx responses before the
   final one (9110 15.2), 100-continue (9110 10.1.1), persistence and close
   (9.3, 9.6), CONNECT tunnels (9110 9.3.6), incomplete messages (8), and
   what the engine writes (sender rules: 2.2, 3.2, 5.2, 6.1, 6.2, 6.3, 7.4,
   9.5; 9110 5.3, 5.6.1.1, 6.2, 7.2, 8.6, 9.3.2, 9.3.6, 10.1.1, 15, 15.2).
5. Liveness (`Liveness`): the obligations that the RFC states as
   "ultimately" or "after", each with the fairness assumption it needs and
   why the RFC places it there.

Errors. A request fault makes the server answer with the fault's status in
request order and then close (3.2, 5.1, 5.2, 6.1, 6.3 rules 4 and 5, 2.2,
9110 5.4, 8.6, 15.5.14, 15.5.15, 15.6.2, 15.6.6). A response fault makes the
client report the error, discard the response and close (6.3 rule 5;
9.2). An incomplete message is reported as incomplete (8; 6.3 rule 6),
and so is a response whose chunked decoding fails, after its cause (8,
`BodyFault`).

Conventions. A SHOULD is stated as a requirement unless the section below
it says the deviation is an allowed choice. Where the RFC allows several
outcomes, the relation allows all of them. Every rejection names the RFC
rule it comes from, so an engine that accepts a valid message cannot reject
it, and an engine that rejects everything does not satisfy `Step`.

Left out, with the reason:
- Upgrade and 101 (9110 7.8, 15.2.2): a server MAY ignore Upgrade, and this
  engine always does; its clients never send Upgrade. So a 101 is never sent
  and a received 101 answers a request that offered no protocol, which
  9110 7.8 forbids (`Fault.switching`).
- Client pipelining (9.3.2): a client MAY pipeline. This engine's client
  sends a request only when no request is outstanding. The server side
  accepts pipelined requests as the RFC requires.
- Timeouts (9.5): the RFC states only SHOULDs for them and the engine has
  no timers. The other 9.5 rule, ceasing a request body when the server
  answers and closes, is stated (`ceaseBody`).
  A client sending 100-continue therefore never waits for 100 (9110 10.1.1
  lets it proceed at once).
- Proxies, gateways and tunnels as intermediaries (3.2.2 proxy rules, 5.1
  and 5.2 proxy rules, 6.3 rule 3 forwarding, 9110 7.6, 9.3.6 intermediary
  rules): the engine is an endpoint. A client may be configured to send its
  requests to a proxy (`Config.toProxy`); that changes only the
  request-target form it sends (3.2.1, 3.2.2).
- Target URI reconstruction (3.3) and resource semantics (9110 7, 9, 15):
  the application's. The engine checks the request-target's form and
  octets (3.2), the Host field (3.2) and the CONNECT port (9110 9.3.6).
  Method semantics appear only where framing depends on them (HEAD,
  CONNECT, OPTIONS). A method within the request-line limit passes through,
  and a method the application does not implement is the application's to
  answer (9110 9.1, 15.6.2). A method too long for any request-line within
  the limit is longer than any the engine passes on, so the engine answers it with 501
  itself (3, `Fault.methodTooLong`).
- Transfer codings other than chunked (7.2, 7.3): decoding them is outside
  the engine; `Config.decodes` says which the application can decode, and a
  request using another gets 501 (6.1).
- Trailer field semantics (9110 6.5): trailers are read and checked as
  fields, then delivered separately or discarded, which 7.1.2 allows; they
  are never merged into the header section (7.1.2 MUST NOT). The engine
  writes no trailers and no chunk extensions.
- Content-Length accuracy for HEAD and 304 responses the application writes
  (9110 8.6): it depends on the representation, which only the application
  knows. For the error responses the engine writes itself, the rule is
  stated (`Wire.error`).
- Host identity with the target URI for origin-form requests (3.2): the
  target URI is the application's; the engine checks identity where the
  request-target carries the authority (absolute-form).
- message/http and application/http (10), caching (RFC 9111), TLS
  initiation (9.7). TLS closure (9.8) enters as the `clean` flag of a peer
  close: false when the transport reports an incomplete close.
-/

namespace HttpSpec

/-! ## Roles -/

/-- Section 2.1: a client sends requests and reads responses; a server reads
requests and sends responses. -/
inductive Role where
  | client | server
  deriving DecidableEq, Repr

/-! ## Octets (RFC 5234 Appendix B.1; 9110 5.5, 5.6.2, 5.6.3, 5.6.4) -/

abbrev Octets := List UInt8

/-- The US-ASCII octets of a string literal (2.2: messages are parsed as
octets in a superset of US-ASCII). -/
def bytes (s : String) : Octets := s.toList.map (fun c => c.toNat.toUInt8)

def SP : UInt8 := 32
def HTAB : UInt8 := 9
def CR : UInt8 := 13
def LF : UInt8 := 10
def NUL : UInt8 := 0
def DQUOTE : UInt8 := 34
def BACKSLASH : UInt8 := 92
def COMMA : UInt8 := 44
def SEMI : UInt8 := 59
def COLON : UInt8 := 58
def EQUALS : UInt8 := 61
def DOT : UInt8 := 46
def SLASH : UInt8 := 47
def PERCENT : UInt8 := 37

def inRange (lo hi b : UInt8) : Bool := decide (lo ≤ b) && decide (b ≤ hi)

def isDigit (b : UInt8) : Bool := inRange 48 57 b
def isAlpha (b : UInt8) : Bool := inRange 65 90 b || inRange 97 122 b
def isHexDig (b : UInt8) : Bool := isDigit b || inRange 65 70 b || inRange 97 102 b
def isVChar (b : UInt8) : Bool := inRange 0x21 0x7E b
/-- 9110 5.5: obs-text = %x80-FF. -/
def isObsText (b : UInt8) : Bool := inRange 0x80 0xFF b
/-- 9110 5.6.3: OWS and RWS are made of SP and HTAB. -/
def isWS (b : UInt8) : Bool := b == SP || b == HTAB
def isCtl (b : UInt8) : Bool := inRange 0 0x1F b || b == 0x7F
/-- 9110 5.6.2: tchar. -/
def isTChar (b : UInt8) : Bool := isDigit b || isAlpha b || (bytes "!#$%&'*+-.^_`|~").contains b
/-- 9110 5.6.2: token = 1*tchar. -/
def isToken (s : Octets) : Bool := !s.isEmpty && s.all isTChar

/-- Case folding for case-insensitive names and options (9110 5.1, 7.6.1,
10.1.1; 7: transfer coding names). -/
def lower (b : UInt8) : UInt8 := if inRange 65 90 b then b + 32 else b
def lowerAll (s : Octets) : Octets := s.map lower

def trimLeft (s : Octets) : Octets := s.dropWhile isWS
def trimRight (s : Octets) : Octets := (s.reverse.dropWhile isWS).reverse
/-- 5.1 and 9110 5.5: OWS before and after a field value is not part of it. -/
def trim (s : Octets) : Octets := trimRight (trimLeft s)

def splitWhen (p : UInt8 → Bool) : Octets → List Octets
  | [] => [[]]
  | x :: xs =>
    if p x then [] :: splitWhen p xs
    else match splitWhen p xs with
      | [] => [[x]]
      | w :: ws => (x :: w) :: ws

def splitOn (sep : UInt8) (s : Octets) : List Octets := splitWhen (· == sep) s

def joinWith (sep : UInt8) : List Octets → Octets
  | [] => []
  | [w] => w
  | w :: ws => w ++ sep :: joinWith sep ws

/-! ## Numerals (9110 8.6; 7.1) -/

/-- 9110 8.6: Content-Length = 1*DIGIT, read as an exact natural number. -/
def decimal (s : Octets) : Option Nat :=
  if !s.isEmpty && s.all isDigit then some (s.foldl (fun n d => 10 * n + (d.toNat - 48)) 0)
  else none

def hexValue (b : UInt8) : Nat :=
  if isDigit b then b.toNat - 48 else if inRange 65 70 b then b.toNat - 55 else b.toNat - 87

/-- 7.1: chunk-size = 1*HEXDIG, read as an exact natural number. -/
def hexadecimal (s : Octets) : Option Nat :=
  if !s.isEmpty && s.all isHexDig then some (s.foldl (fun n d => 16 * n + hexValue d) 0)
  else none

/-! ## Quoted strings and lists (9110 5.6.1, 5.6.4) -/

/-- 9110 5.6.4: qdtext. -/
def isQdText (b : UInt8) : Bool :=
  b == HTAB || b == SP || b == 0x21 || inRange 0x23 0x5B b || inRange 0x5D 0x7E b || isObsText b

/-- The rest of a quoted-string after its opening DQUOTE (9110 5.6.4). -/
def quotedRest : Octets → Bool
  | [] => false
  | b :: tl =>
    if b == DQUOTE then tl.isEmpty
    else if b == BACKSLASH then
      match tl with
      | [] => false
      | c :: more => (c == HTAB || c == SP || isVChar c || isObsText c) && quotedRest more
    else isQdText b && quotedRest tl

def quotedString : Octets → Bool
  | [] => false
  | b :: tl => b == DQUOTE && quotedRest tl

/-- Splits at `sep` outside quoted strings. -/
def splitTopAux (sep : UInt8) : Bool → Bool → Octets → Octets → List Octets
  | _, _, cur, [] => [cur.reverse]
  | quoted, escaped, cur, b :: rest =>
    if quoted then
      if escaped then splitTopAux sep true false (b :: cur) rest
      else if b == BACKSLASH then splitTopAux sep true true (b :: cur) rest
      else if b == DQUOTE then splitTopAux sep false false (b :: cur) rest
      else splitTopAux sep true false (b :: cur) rest
    else if b == sep then cur.reverse :: splitTopAux sep false false [] rest
    else if b == DQUOTE then splitTopAux sep true false (b :: cur) rest
    else splitTopAux sep false false (b :: cur) rest

def splitTop (sep : UInt8) (s : Octets) : List Octets := splitTopAux sep false false [] s

/-- 9110 5.6.1.2: a recipient parses a list and ignores empty elements. -/
def listMembers (v : Octets) : List Octets :=
  ((splitTop COMMA v).map trim).filter (fun m => !m.isEmpty)

/-- 9110 5.6.1.1: a sender does not generate empty list elements. -/
def noEmptyMembers (v : Octets) : Bool :=
  v.isEmpty || (splitTop COMMA v).all (fun m => !(trim m).isEmpty)

/-! ## Lines (2.1, 2.2) -/

/-- One received line: the octets before its LF, without a CR that comes
right before the LF. `crlf` is false when the line ended in a bare LF. Any
CR left in `body` is a bare CR (2.2). -/
structure RawLine where
  body : Octets
  crlf : Bool
  deriving DecidableEq, Repr

def takeLine (s : Octets) : Option (RawLine × Octets) :=
  match s.span (fun b => b != LF) with
  | (_, []) => none
  | (pre, _ :: rest) =>
    match pre.getLast? with
    | some c => if c == CR then some (⟨pre.dropLast, true⟩, rest) else some (⟨pre, false⟩, rest)
    | none => some (⟨[], false⟩, rest)

/-- Lines up to and including the first empty line (2.1: the header
section ends at an empty line; 7.1.2: so does the trailer section). -/
def takeSection : Nat → Octets → Option (List RawLine × Octets)
  | 0, _ => none
  | fuel + 1, s =>
    match takeLine s with
    | none => none
    | some (l, rest) =>
      if l.body.isEmpty then some ([l], rest)
      else match takeSection fuel rest with
        | none => none
        | some (ls, r) => some (l :: ls, r)

def takeHead (s : Octets) : Option (List RawLine × Octets) := takeSection (s.length + 1) s

/-- Octets before the first LF, including a CR before it. -/
def lineLength (s : Octets) : Nat := (s.takeWhile (fun b => b != LF)).length

/-- The section starting at `s` is longer than `limit` octets, or has not
ended within it. -/
def sectionTooLong (limit : Nat) (s : Octets) : Bool :=
  match takeHead s with
  | none => decide (limit < s.length)
  | some (_, rest) => decide (limit < s.length - rest.length)

/-! ## Start lines (2.3, 3, 4; 9110 2.5, 6.2, 15) -/

structure Version where
  major : Nat
  minor : Nat
  deriving DecidableEq, Repr

/-- 9110 6.2: a recipient processes a higher 1.x minor version as the
highest it implements, 1.1. -/
def Version.atLeast11 (v : Version) : Bool := v.major == 1 && decide (1 ≤ v.minor)

/-- 2.3: HTTP-version = "HTTP" "/" DIGIT "." DIGIT, case-sensitive. -/
def parseVersion (s : Octets) : Option Version :=
  if s.length == 8 && s.take 5 == bytes "HTTP/" then
    match s.drop 5 with
    | [d1, dot, d2] =>
      if isDigit d1 && dot == DOT && isDigit d2 then some ⟨d1.toNat - 48, d2.toNat - 48⟩ else none
    | _ => none
  else none

inductive StartLine where
  | request (method target : Octets) (version : Version)
  | status (version : Version) (code : Nat)
  deriving DecidableEq, Repr

structure Field where
  name : Octets
  value : Octets
  deriving DecidableEq, Repr

structure Head where
  start : StartLine
  fields : List Field
  deriving DecidableEq, Repr

/-- 3.2: no whitespace is allowed in the request-target. The request-line
parser takes it as one run of visible characters; its grammar, by form, is
checked afterwards (`targetFormOk`, a `badTarget` fault). -/
def targetOctets (t : Octets) : Bool := !t.isEmpty && t.all isVChar

/-- 3: request-line = method SP request-target SP HTTP-version. -/
def parseRequestLine (body : Octets) : Option StartLine :=
  match splitOn SP body with
  | [m, t, v] => if isToken m && targetOctets t then (parseVersion v).map (StartLine.request m t) else none
  | _ => none

/-- 4: status-line = HTTP-version SP status-code SP [ reason-phrase ], with
status-code = 3DIGIT and reason-phrase = 1*( HTAB / SP / VCHAR / obs-text ). -/
def parseStatusLine (body : Octets) : Option StartLine :=
  match parseVersion (body.take 8), body.drop 8 with
  | some v, s1 :: c1 :: c2 :: c3 :: s2 :: reason =>
    if s1 == SP && s2 == SP && isDigit c1 && isDigit c2 && isDigit c3 &&
        reason.all (fun b => isWS b || isVChar b || isObsText b) then
      some (.status v ((c1.toNat - 48) * 100 + (c2.toNat - 48) * 10 + (c3.toNat - 48)))
    else none
  | _, _ => none

/-- 3 and 4: the whitespace a recipient MAY treat as SP: SP, HTAB, VT, FF
and bare CR. -/
def isLooseWS (b : UInt8) : Bool := b == SP || b == HTAB || b == 0x0B || b == 0x0C || b == CR

def words (s : Octets) : List Octets := (splitWhen isLooseWS s).filter (fun w => !w.isEmpty)

/-- 3 and 4 (MAY): parsing on whitespace-delimited word boundaries,
ignoring leading and trailing whitespace. The result is the start-line with
single SP separators; a status-line keeps the SP before its (possibly
empty) reason. -/
def normalizeStart (role : Role) (body : Octets) : Octets :=
  match role, words body with
  | .server, ws => joinWith SP ws
  | .client, v :: c :: rest => v ++ [SP] ++ c ++ [SP] ++ joinWith SP rest
  | .client, ws => joinWith SP ws

/-! ## Reading a head (2.2, 5, 5.1, 5.2; 9110 5.5) -/

/-- The repairs a recipient applies to one received line, each one a choice
the RFC allows in place of rejecting:
- `lf`: accept a bare LF as the line terminator (2.2 MAY).
- `cr`: replace each bare CR with SP (2.2).
- `nul`: replace each NUL in the field value with SP (9110 5.5).
- `ctl`: retain other CTLs in the value of a field the engine does not
  interpret, a safe context (9110 5.5 MAY; `valueOk`).
- `colon`: drop whitespace between field name and colon; only a client may
  (5.1: a server MUST reject).
- `lenient`: whitespace-delimited start-line parsing (3, 4 MAY).
- `skip`: ignore a whitespace-preceded line before the first field (2.2).
- `join`: replace an obs-fold with SP (5.2); a client MUST (5.2). -/
structure Fix where
  lf : Bool := false
  cr : Bool := false
  nul : Bool := false
  ctl : Bool := false
  colon : Bool := false
  lenient : Bool := false
  skip : Bool := false
  join : Bool := false
  deriving DecidableEq, Repr

def Fix.strict : Fix := {}

/-- What a server rejects with 400, and what makes a client reject a
response (2.2, 3, 4, 5.1, 5.2; 9110 5.5). -/
inductive SyntaxError where
  | bareLF | bareCR | startLine | wsAfterStartLine | obsFold | spaceBeforeColon
  | fieldName | fieldValue
  deriving DecidableEq, Repr

def terminated (f : Fix) (l : RawLine) : Bool := l.crlf || f.lf

/-- 2.2: a bare CR makes the element invalid, unless replaced with SP. -/
def crFixed (f : Fix) (s : Octets) : Except SyntaxError Octets :=
  if s.contains CR then
    if f.cr then .ok (s.map (fun b => if b == CR then SP else b)) else .error .bareCR
  else .ok s

def parseStart (role : Role) (f : Fix) (l : RawLine) : Except SyntaxError StartLine :=
  if !terminated f l then .error .bareLF else
  let parsed : Except SyntaxError Octets :=
    if f.lenient then .ok (normalizeStart role l.body) else crFixed f l.body
  match parsed with
  | .error e => .error e
  | .ok body =>
    let line := match role with
      | .server => parseRequestLine body
      | .client => parseStatusLine body
    match line with
    | some s => .ok s
    | none => .error .startLine

/-- The fields whose values the engine itself parses, for framing,
persistence, the request-target's authority and 100-continue (3.2, 6.1,
6.3, 7.4, 9.3, 9.6; 9110 7.2, 7.6.1, 8.6, 10.1.1). A value of one of them is
never a safe context in the sense of 9110 5.5: the engine is the HTTP parser
that processes it. -/
def interpreted (name : Octets) : Bool :=
  [bytes "connection", bytes "content-length", bytes "transfer-encoding", bytes "host",
    bytes "expect", bytes "te"].contains (lowerAll name)

/-- 9110 5.5: field-value = *field-content of VCHAR, obs-text, SP and HTAB.
CR, LF and NUL are invalid. Other CTLs MAY be retained "when they appear
within a safe context (e.g., an application-specific quoted string that will
not be processed by any downstream HTTP parser)": only in the value of a
field the engine does not interpret (`interpreted`). -/
def valueOk (f : Fix) (name v : Octets) : Bool :=
  v.all (fun b => isVChar b || isObsText b || isWS b ||
    (f.ctl && !interpreted name && isCtl b && b != NUL && b != CR && b != LF))

def fieldValue (f : Fix) (name post : Octets) : Except SyntaxError Octets :=
  let fixed : Except SyntaxError Octets :=
    if post.contains NUL then
      if f.nul then .ok (post.map (fun b => if b == NUL then SP else b)) else .error .fieldValue
    else .ok post
  match fixed with
  | .error e => .error e
  | .ok p => if valueOk f name (trim p) then .ok (trim p) else .error .fieldValue

/-- 5 and 5.1: field-line = field-name ":" OWS field-value OWS. -/
inductive LineShape where
  | field (name post : Octets)
  | spaceBeforeColon (name post : Octets)
  | continuation (text : Octets)
  | malformed
  deriving DecidableEq, Repr

def lineShape (body : Octets) : LineShape :=
  match body with
  | [] => .malformed
  | b :: _ =>
    if isWS b then .continuation body else
    match body.span (fun x => x != COLON) with
    | (_, []) => .malformed
    | (pre, _ :: post) =>
      if !isToken (trimRight pre) then .malformed
      else if (trimRight pre).length == pre.length then .field pre post
      else .spaceBeforeColon (trimRight pre) post

/-- 5.2: an obs-fold is replaced by SP. -/
def joinFold (a : Field) (more : Octets) : Field := { a with value := trim (a.value ++ [SP] ++ more) }

/-- The field lines up to the empty line, with the chosen repairs. A
whitespace-preceded line before any field is the 2.2 case; after a field it
is an obs-fold (5.2). -/
def readFields : List (Fix × RawLine) → List Field → Except SyntaxError (List Field)
  | [], _ => .error .fieldName
  | (f, l) :: rest, acc =>
    if !terminated f l then .error .bareLF else
    match crFixed f l.body with
    | .error e => .error e
    | .ok body =>
      if body.isEmpty then .ok acc.reverse else
      match lineShape body with
      | .continuation text =>
        match acc with
        | [] => if f.skip then readFields rest [] else .error .wsAfterStartLine
        | a :: older =>
          if f.join then
            match fieldValue f a.name text with
            | .error e => .error e
            | .ok more => readFields rest (joinFold a more :: older)
          else .error .obsFold
      | .field name post =>
        match fieldValue f name post with
        | .error e => .error e
        | .ok v => readFields rest (⟨name, v⟩ :: acc)
      | .spaceBeforeColon name post =>
        if f.colon then
          match fieldValue f name post with
          | .error e => .error e
          | .ok v => readFields rest (⟨name, v⟩ :: acc)
        else .error .spaceBeforeColon
      | .malformed => .error .fieldName

def readHead (role : Role) : List (Fix × RawLine) → Except SyntaxError Head
  | [] => .error .startLine
  | (f, l) :: rest =>
    match parseStart role f l with
    | .error e => .error e
    | .ok s =>
      match readFields rest [] with
      | .error e => .error e
      | .ok fs => .ok ⟨s, fs⟩

/-- Which repairs a recipient in `role` may choose (5.1, 5.2). -/
def FixAllowed (role : Role) (f : Fix) : Prop :=
  (role = .server → f.colon = false) ∧ (role = .client → f.join = true)

/-- The outcomes the RFC allows for reading a received head: any allowed
choice of repairs per line, then the grammar. A recipient in `role` reads
requests (server) or responses (client). -/
def ReadHead (role : Role) (lines : List RawLine) (r : Except SyntaxError Head) : Prop :=
  ∃ fixes : List Fix, fixes.length = lines.length ∧ (∀ f ∈ fixes, FixAllowed role f) ∧
    readHead role (fixes.zip lines) = r

/-- 7.1.2: trailer-section = *( field-line CRLF ), read like header fields;
2.2's skipping applies only after a start-line. -/
def ReadTrailers (role : Role) (lines : List RawLine) (r : Except SyntaxError (List Field)) : Prop :=
  ∃ fixes : List Fix, fixes.length = lines.length ∧
    (∀ f ∈ fixes, FixAllowed role f ∧ f.skip = false ∧ f.lenient = false) ∧
    readFields (fixes.zip lines) [] = r

def strictLines (lines : List RawLine) : List (Fix × RawLine) := lines.map (fun l => (Fix.strict, l))

/-- What a sender writes for a head: octets that read back as that head with
no repairs. This carries every sender MUST NOT of the syntax: no bare CR
(2.2), no whitespace between the start-line and the first field (2.2), no
obs-fold (5.2), no whitespace before a colon (5.1), field values without
CR, LF, NUL or other CTLs (9110 5.5), the SP after the status code (4),
CRLF line endings, and no extra CRLF before or after a request (2.2). -/
def Serializes (reader : Role) (h : Head) (w : Octets) : Prop :=
  ∃ lines, takeHead w = some (lines, []) ∧ readHead reader (strictLines lines) = .ok h

/-! ## Host and request targets (3.2; 9110 7.2, 9.3.6; RFC 3986 3.2) -/

def isUnreserved (b : UInt8) : Bool := isAlpha b || isDigit b || (bytes "-._~").contains b
def isSubDelim (b : UInt8) : Bool := (bytes "!$&'()*+,;=").contains b

/-- RFC 3986 2.1: a run of octets each allowed by `ok` or a pct-encoded
triplet "%" HEXDIG HEXDIG. -/
def pctSeq (ok : UInt8 → Bool) : Octets → Bool
  | [] => true
  | b :: rest =>
    if b == PERCENT then
      match rest with
      | h1 :: h2 :: more => isHexDig h1 && isHexDig h2 && pctSeq ok more
      | _ => false
    else ok b && pctSeq ok rest

/-- RFC 3986 3.2.2: reg-name = *( unreserved / pct-encoded / sub-delims ).
An IPv4address is also a reg-name. -/
def regName (s : Octets) : Bool := pctSeq (fun b => isUnreserved b || isSubDelim b) s

/-- RFC 3986 3.2.2: dec-octet. -/
def decOctet (s : Octets) : Bool :=
  match decimal s with
  | some n => decide (n ≤ 255) && decide (s.length ≤ 3) && (s.length == 1 || s.head? != some 48)
  | none => false

def ipv4 (s : Octets) : Bool :=
  match splitOn DOT s with
  | [a, b, c, d] => decOctet a && decOctet b && decOctet c && decOctet d
  | _ => false

def h16 (s : Octets) : Bool := !s.isEmpty && decide (s.length ≤ 4) && s.all isHexDig

/-- The number of 16-bit pieces in a run of h16 separated by colons; an
IPv4address may end the run when `v4`, counting two (ls32). -/
def pieces (v4 : Bool) (s : Octets) : Option Nat :=
  if s.isEmpty then some 0 else
  let gs := splitOn COLON s
  match gs.getLast? with
  | none => none
  | some last =>
    if gs.dropLast.all h16 then
      if h16 last then some gs.length
      else if v4 && ipv4 last then some (gs.length + 1)
      else none
    else none

/-- The text before and after the first "::". -/
def findDouble : Octets → Option (Octets × Octets)
  | [] => none
  | a :: tl =>
    match tl with
    | [] => none
    | b :: rest =>
      if a == COLON && b == COLON then some ([], rest)
      else (findDouble tl).map (fun p => (a :: p.1, p.2))

/-- RFC 3986 3.2.2: IPv6address. Its nine alternatives say exactly: without
"::", eight pieces; with one "::", at most seven, where an IPv4address may
only end the address and counts two. -/
def ipv6 (s : Octets) : Bool :=
  match findDouble s with
  | none => pieces true s == some 8
  | some (l, r) =>
    (findDouble r).isNone &&
      (match pieces false l, pieces true r with
       | some a, some b => decide (a + b ≤ 7)
       | _, _ => false)

/-- RFC 3986 3.2.2: IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ). -/
def ipvFuture (s : Octets) : Bool :=
  match s with
  | [] => false
  | v :: rest =>
    (v == 118 || v == 86) &&
      (match rest.span isHexDig with
       | (hx, d :: tail) =>
         !hx.isEmpty && d == DOT && !tail.isEmpty &&
           tail.all (fun b => isUnreserved b || isSubDelim b || b == COLON)
       | _ => false)

/-- RFC 3986 3.2.2: IP-literal = "[" ( IPv6address / IPvFuture ) "]". -/
def ipLiteral (s : Octets) : Bool :=
  match s with
  | [] => false
  | b :: rest => b == 91 && rest.getLast? == some 93 && (ipv6 rest.dropLast || ipvFuture rest.dropLast)

def uriHost (s : Octets) : Bool := ipLiteral s || regName s

/-- Splits uri-host [ ":" port ]. -/
def splitHostPort (v : Octets) : Option (Octets × Option Octets) :=
  if v.head? == some 91 then
    match v.span (fun b => b != 93) with
    | (pre, _ :: post) =>
      if post.isEmpty then some (pre ++ [93], none)
      else if post.head? == some COLON then some (pre ++ [93], some (post.drop 1))
      else none
    | _ => none
  else
    match splitOn COLON v with
    | [h] => some (h, none)
    | [h, p] => some (h, some p)
    | _ => none

/-- 9110 7.2: Host = uri-host [ ":" port ], port = *DIGIT. The empty value is
valid (3.2: sent when the target URI has no authority). -/
def validHost (v : Octets) : Bool :=
  match splitHostPort v with
  | some (h, none) => uriHost h
  | some (h, some p) => uriHost h && p.all isDigit
  | none => false

/-- 3.2.3 and 9110 9.3.6: authority-form = uri-host ":" port, with a port
that is neither empty nor outside the TCP port range (9110 4.2.1). -/
def authorityForm (t : Octets) : Bool :=
  match splitHostPort t with
  | some (h, some p) =>
    uriHost h && (match decimal p with | some n => decide (n ≤ 65535) | none => false)
  | _ => false

/-- RFC 3986 3.1: scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ). -/
def isScheme (s : Octets) : Bool :=
  match s with
  | [] => false
  | a :: rest => isAlpha a && rest.all (fun b => isAlpha b || isDigit b || b == 43 || b == 45 || b == DOT)

/-- RFC 3986 3.3: pchar = unreserved / pct-encoded / sub-delims / ":" / "@". -/
def isPChar (b : UInt8) : Bool := isUnreserved b || isSubDelim b || b == COLON || b == 64

/-- RFC 3986 3.3: a run of segments, each *pchar, separated by "/". -/
def pathOk (p : Octets) : Bool := pctSeq (fun b => isPChar b || b == SLASH) p

/-- RFC 3986 3.4: query = *( pchar / "/" / "?" ). -/
def queryOk (q : Octets) : Bool := pctSeq (fun b => isPChar b || b == SLASH || b == 63) q

/-- Splits at the first "?": no path or authority octet is a "?" (RFC 3986
3.2, 3.3), so what follows it is the query. -/
def splitQuery (t : Octets) : Octets × Option Octets :=
  match t.span (fun b => b != 63) with
  | (p, []) => (p, none)
  | (p, _ :: q) => (p, some q)

def queryPart : Option Octets → Bool
  | none => true
  | some q => queryOk q

/-- RFC 3986 3.2: authority = [ userinfo "@" ] host [ ":" port ], with
userinfo = *( unreserved / pct-encoded / sub-delims / ":" ). No part but the
delimiter holds an "@". -/
def authorityOk (a : Octets) : Bool :=
  match a.span (fun b => b != 64) with
  | (hp, []) => validHost hp
  | (ui, _ :: hp) => pctSeq (fun b => isUnreserved b || isSubDelim b || b == COLON) ui && validHost hp

/-- RFC 3986 3: hier-part = "//" authority path-abempty / path-absolute /
path-rootless / path-empty. A hier-part not starting with "//" is one of the
last three exactly when its octets are pchars and slashes. -/
def hierPart (h : Octets) : Bool :=
  if h.take 2 == bytes "//" then
    match (h.drop 2).span (fun b => b != SLASH) with
    | (a, p) => authorityOk a && pathOk p
  else pathOk h

/-- 3.2.2: absolute-form = absolute-URI; RFC 3986 4.3: absolute-URI = scheme
":" hier-part [ "?" query ]. No fragment. -/
def absoluteForm (t : Octets) : Bool :=
  match t.span (fun b => b != COLON) with
  | (sch, _ :: rest) => isScheme sch && hierPart (splitQuery rest).1 && queryPart (splitQuery rest).2
  | _ => false

/-- 3.2.1: origin-form = absolute-path [ "?" query ]; 9110 4.1:
absolute-path = 1*( "/" segment ). No fragment. -/
def originForm (t : Octets) : Bool :=
  (splitQuery t).1.head? == some SLASH && pathOk (splitQuery t).1 && queryPart (splitQuery t).2

/-- 3.2.4: asterisk-form = "*". -/
def asteriskForm (t : Octets) : Bool := t == [42]

/-- The authority component of an absolute-form target without userinfo
(3.2; RFC 3986 3.2); empty when the URI has none. -/
def authorityOf (t : Octets) : Octets :=
  match t.span (fun b => b != COLON) with
  | (_, _ :: rest) =>
    if rest.take 2 == bytes "//" then
      let a := (rest.drop 2).takeWhile (fun b => b != SLASH && b != 63 && b != 35)
      if a.contains 64 then (a.reverse.takeWhile (fun b => b != 64)).reverse else a
    else []
  | _ => []

/-! ## Methods and field semantics -/

/-- The methods framing depends on (6.3, 3.2.3, 3.2.4); others pass through. -/
inductive Method where
  | head | connect | options | other
  deriving DecidableEq, Repr

/-- 3.1: methods are case-sensitive. -/
def methodOf (m : Octets) : Method :=
  if m == bytes "HEAD" then .head
  else if m == bytes "CONNECT" then .connect
  else if m == bytes "OPTIONS" then .options
  else .other

/-- 3.2.1 to 3.2.4: which request-target forms a server accepts for a method
(3.2.2: "A server MUST accept the absolute-form"). -/
def targetFormOk (m : Method) (t : Octets) : Bool :=
  match m with
  | .connect => authorityForm t
  | .options => asteriskForm t || originForm t || absoluteForm t
  | _ => originForm t || absoluteForm t

/-- 3.2.1 to 3.2.4: the form a client sends: origin-form directly to an
origin server, absolute-form to a proxy (3.2.2), both except for CONNECT
(authority-form, 3.2.3) and server-wide OPTIONS ("*", 3.2.4). -/
def clientTargetOk (toProxy : Bool) (m : Method) (t : Octets) : Bool :=
  match m with
  | .connect => authorityForm t
  | .options => asteriskForm t || (if toProxy then absoluteForm t else originForm t)
  | _ => if toProxy then absoluteForm t else originForm t

/-- The method a request-line starts with, read as its first
whitespace-delimited word, for a request whose head is not read (9110
9.3.2: the error response to a HEAD request carries no content). -/
def leadMethod (line : Octets) : Method := methodOf ((words line).headD [])

def Head.version (h : Head) : Version :=
  match h.start with
  | .request _ _ v => v
  | .status v _ => v

def Head.method (h : Head) : Method :=
  match h.start with
  | .request m _ _ => methodOf m
  | .status _ _ => .other

def Head.target (h : Head) : Octets :=
  match h.start with
  | .request _ t _ => t
  | .status _ _ => []

def statusOf (h : Head) : Option Nat :=
  match h.start with
  | .status _ s => some s
  | .request _ _ _ => none

/-- 9110 5.1: field names are case-insensitive; `n` is given in lower case. -/
def named (n : String) (f : Field) : Bool := lowerAll f.name == bytes n

/-- The field line values of one field, in order (9110 5.2, 5.3). -/
def valuesOf (n : String) (h : Head) : List Octets := (h.fields.filter (named n)).map (·.value)

/-- The members of a list-based field over all its lines (9110 5.2, 5.3,
5.6.1). -/
def membersOf (n : String) (h : Head) : List Octets := (valuesOf n h).flatMap listMembers

def present (n : String) (h : Head) : Bool := !(valuesOf n h).isEmpty

/-- 9110 7.6.1: Connection = #connection-option; options are case-insensitive. -/
def hasOption (o : String) (h : Head) : Bool := (membersOf "connection" h).any (fun m => lowerAll m == bytes o)

/-- 9110 10.1.1: Expect is case-insensitive; "100-continue" is the only
expectation defined. -/
def expects100 (h : Head) : Bool := (membersOf "expect" h).any (fun m => lowerAll m == bytes "100-continue")

/-- 9110 8.6 and 6.3 rule 5. -/
inductive LengthField where
  | absent
  | valid (n : Nat)
  /-- A list of equal valid values, over one or more lines. -/
  | repeated (n : Nat)
  | invalid
  deriving DecidableEq, Repr

def lengthField (h : Head) : LengthField :=
  match valuesOf "content-length" h with
  | [] => .absent
  | vs =>
    match (vs.flatMap listMembers).map decimal with
    | [] => .invalid
    | [some n] => .valid n
    | some n :: more => if more.all (· == some n) then .repeated n else .invalid
    | none :: _ => .invalid

/-- 9110 10.1.4: transfer-coding = token *( OWS ";" OWS transfer-parameter ). -/
structure Coding where
  name : Octets
  params : Bool
  deriving DecidableEq, Repr

/-- 9110 10.1.4: transfer-parameter = token BWS "=" BWS ( token / quoted-string ). -/
def transferParam (p : Octets) : Bool :=
  match p.span (fun b => b != EQUALS) with
  | (k, _ :: v) => isToken (trim k) && (isToken (trim v) || quotedString (trim v))
  | _ => false

def parseCoding (m : Octets) : Option Coding :=
  match splitTop SEMI m with
  | [] => none
  | n :: ps =>
    if isToken (trim n) && ps.all (fun p => transferParam (trim p)) then
      some ⟨lowerAll (trim n), !ps.isEmpty⟩
    else none

/-- 6.1: Transfer-Encoding = #transfer-coding, as one list over all its
lines (9110 5.2, 5.3). `none` when a member is not a transfer-coding. -/
def codingsOf (h : Head) : Option (List Coding) := (membersOf "transfer-encoding" h).mapM parseCoding

def CHUNKED : Octets := bytes "chunked"

/-- 6.3 rule 4: chunked is the final encoding. -/
def chunkedFinal (cs : List Coding) : Bool :=
  match cs.getLast? with
  | some c => c.name == CHUNKED
  | none => false

def chunkedCount (cs : List Coding) : Nat := (cs.filter (fun c => c.name == CHUNKED)).length

/-- 7.1 and 7.2: chunked and the compression codings define no parameters;
their presence SHOULD be treated as an error. -/
def paramFault (cs : List Coding) : Bool :=
  cs.any (fun c => c.params &&
    [CHUNKED, bytes "compress", bytes "x-compress", bytes "deflate", bytes "gzip", bytes "x-gzip"].contains c.name)

/-- 9110 15.2: 1xx. -/
def informational (s : Nat) : Bool := decide (100 ≤ s) && decide (s < 200)

/-- 6.3 rule 1 and 9110 6.4.1: responses with no content. -/
def bodiless (m : Method) (s : Nat) : Bool := m == .head || informational s || s == 204 || s == 304

/-- 6.3 rule 2 and 9110 9.3.6: any 2xx to CONNECT makes a tunnel. -/
def connectSuccess (m : Method) (s : Nat) : Bool := m == .connect && decide (200 ≤ s) && decide (s < 300)

/-! ## Configuration -/

structure Config where
  role : Role
  /-- Longest start-line read, in octets without its terminator. -/
  maxLine : Nat
  /-- Longest header or trailer section read, in octets with terminators
  (9110 5.4). -/
  maxHead : Nat
  /-- Longest chunk-size line, extensions included (7.1.1). -/
  maxSizeLine : Nat
  /-- Largest Content-Length or chunk-size the engine represents (9110 8.6,
  7.1). -/
  maxLength : Nat
  /-- Transfer codings other than chunked that can be decoded (6.1, 7). -/
  decodes : Octets → Bool
  /-- Client: configuration says the server handles HTTP/1.1 (6.1, 6.3). -/
  peer11 : Bool
  /-- Client: requests go to a configured proxy rather than directly to the
  origin server (3.2.1, 3.2.2). -/
  toProxy : Bool
  /-- Server: the content of the error response the engine writes with each
  status to a request other than HEAD. A HEAD request gets the same head
  with no content (9110 9.3.2, 8.6). -/
  errorBody : Nat → Octets

/-- 3: senders and recipients are RECOMMENDED to support request-lines of at
least 8000 octets. The other bounds are the engine's; acceptance of valid
messages is stated for messages within them. -/
def Config.Valid (c : Config) : Prop :=
  8000 ≤ c.maxLine ∧ c.maxLine + 2 ≤ c.maxHead ∧ 3 ≤ c.maxSizeLine

/-! ## Body length (6.3) -/

inductive Body where
  | fixed (n : Nat)
  | chunked
  | untilClose
  | tunnel
  deriving DecidableEq, Repr

/-- Each way a message can be rejected, by the RFC rule that rejects it. -/
inductive Fault where
  /-- 2.2, 3, 4, 5.1, 5.2; 9110 5.5. -/
  | syntax (e : SyntaxError)
  /-- 9110 6.2, 15.6.6: a major version other than 1. -/
  | version
  /-- 3.2: an HTTP/1.1 request without Host. -/
  | noHost
  /-- 3.2: more than one Host line, in any version. -/
  | manyHosts
  /-- 3.2: an invalid Host value. -/
  | badHost
  /-- 3.2.1 to 3.2.4; 9110 9.3.6: a target form the method may not use,
  including CONNECT with an empty or invalid port. -/
  | badTarget
  /-- 6.3 rule 5. -/
  | badLength
  /-- 9110 8.6: a recipient MAY reject a list of equal values. -/
  | repeatedLength
  /-- 9110 8.6, 7.1, 15.5.14: a length beyond what the engine represents. -/
  | tooLarge
  /-- 6.1 and 6.3 rule 3: both Transfer-Encoding and Content-Length. -/
  | bothFraming
  /-- 6.1: an HTTP/1.0 message with Transfer-Encoding. -/
  | transferIn10
  /-- 6.1, 7.1, 7.2; 9110 10.1.4: a member that is not a transfer coding,
  or parameters on chunked or a compression coding. -/
  | badCoding
  /-- 6.3 rule 4: a request whose final coding is not chunked. -/
  | chunkedNotFinal
  /-- 6.1: chunked applied more than once. -/
  | chunkedTwice
  /-- 6.1: a coding the server does not understand. -/
  | unknownCoding
  /-- 3: a request-line beyond the configured limit because its
  request-target leaves no room for the request-line within it
  (`linePart`). -/
  | lineTooLong
  /-- 3: a request-line beyond the configured limit because its method
  leaves no room for a request-line within it: longer than any method the
  engine passes on (`linePart`). -/
  | methodTooLong
  /-- 9110 5.4: a header or trailer section beyond the configured limit. -/
  | headTooLarge
  /-- 7.1.1: a chunk-size line (with its extensions) beyond the limit. -/
  | chunkLineTooLong
  /-- 7.1: a chunk-size line or chunk-data CRLF that breaks the grammar. -/
  | badChunk
  /-- 8 and 6.3 rule 6. -/
  | incomplete
  /-- 9.2: data on a connection with no outstanding request. -/
  | unsolicited
  /-- 9110 7.8: a 101 to a request that offered no Upgrade. -/
  | switching
  deriving DecidableEq, Repr

/-- The status a server sends for each fault. -/
def Fault.Status : Fault → Nat → Prop
  /- 9110 15.6.6: "can send a 505"; 400 otherwise. -/
  | .version, s => s = 505 ∨ s = 400
  /- 3: "MUST respond with a 414". -/
  | .lineTooLong, s => s = 414
  /- 3: "A server that receives a method longer than any that it implements
     SHOULD respond with a 501 (Not Implemented) status code." -/
  | .methodTooLong, s => s = 501
  /- 9110 5.4: "an appropriate 4xx". -/
  | .headTooLarge, s => 400 ≤ s ∧ s < 500
  /- 7.1.1: "an appropriate 4xx". -/
  | .chunkLineTooLong, s => 400 ≤ s ∧ s < 500
  /- 3.2: "Recipients of an invalid request-line SHOULD respond with either a
     400 (Bad Request) error or a 301 (Moved Permanently) redirect with the
     request-target properly encoded" (the redirect's Location: `Wire`). -/
  | .syntax .startLine, s => s = 400 ∨ s = 301
  | .badTarget, s => s = 400 ∨ s = 301
  /- 9110 15.5.14. -/
  | .tooLarge, s => s = 413
  /- 6.1: "SHOULD respond with 501". -/
  | .unknownCoding, s => s = 501
  /- 3.2, 5.1, 5.2, 6.3 rules 4 and 5, 2.2, 9110 9.3.6: 400; 8: an incomplete
     request MAY get an error response. -/
  | _, s => s = 400

inductive Outcome where
  | body (b : Body) (closeAfter : Bool)
  | fault (f : Fault)
  deriving DecidableEq, Repr

/-- The connection closes after the exchange (6.1). -/
def Outcome.closing : Outcome → Outcome
  | .body b _ => .body b true
  | .fault f => .fault f

/-- 6.3 rule 4 and 6.1 for a request with Transfer-Encoding. -/
inductive TERequest (cfg : Config) (h : Head) : Outcome → Prop
  | syntax : codingsOf h = none → TERequest cfg h (.fault .badCoding)
  | notFinal (cs : List Coding) : codingsOf h = some cs → chunkedFinal cs = false →
      TERequest cfg h (.fault .chunkedNotFinal)
  | params (cs : List Coding) : codingsOf h = some cs → paramFault cs = true →
      TERequest cfg h (.fault .badCoding)
  | twice (cs : List Coding) : codingsOf h = some cs → 1 < chunkedCount cs →
      TERequest cfg h (.fault .chunkedTwice)
  | unknown (cs : List Coding) (c : Coding) : codingsOf h = some cs → chunkedFinal cs = true →
      c ∈ cs → c.name ≠ CHUNKED → cfg.decodes c.name = false →
      TERequest cfg h (.fault .unknownCoding)
  | chunked (cs : List Coding) : codingsOf h = some cs → chunkedFinal cs = true →
      paramFault cs = false → (∀ c ∈ cs, c.name ≠ CHUNKED → cfg.decodes c.name = true) →
      TERequest cfg h (.body .chunked false)

/-- 6.3 rule 4 and 6.1 for a response with Transfer-Encoding. A response
whose final coding is not chunked is read until close. -/
inductive TEResponse (h : Head) : Outcome → Prop
  | syntaxReject : codingsOf h = none → TEResponse h (.fault .badCoding)
  | syntaxClose : codingsOf h = none → TEResponse h (.body .untilClose false)
  | notFinal (cs : List Coding) : codingsOf h = some cs → chunkedFinal cs = false →
      TEResponse h (.body .untilClose false)
  | params (cs : List Coding) : codingsOf h = some cs → paramFault cs = true →
      TEResponse h (.fault .badCoding)
  | twice (cs : List Coding) : codingsOf h = some cs → 1 < chunkedCount cs →
      TEResponse h (.fault .chunkedTwice)
  | chunked (cs : List Coding) : codingsOf h = some cs → chunkedFinal cs = true →
      paramFault cs = false → TEResponse h (.body .chunked false)

/-- 6.3 rules 5 to 8 for a message without Transfer-Encoding. -/
inductive LengthRule (cfg : Config) (request : Bool) (h : Head) : Outcome → Prop
  /- Rule 7. -/
  | absentRequest : lengthField h = .absent → request = true →
      LengthRule cfg request h (.body (.fixed 0) false)
  /- Rule 8. -/
  | absentResponse : lengthField h = .absent → request = false →
      LengthRule cfg request h (.body .untilClose false)
  /- Rule 5. -/
  | invalid : lengthField h = .invalid → LengthRule cfg request h (.fault .badLength)
  /- Rule 5 processes a list of equal values as one; 9110 8.6 MAY reject it. -/
  | repeatedReject (n : Nat) : lengthField h = .repeated n →
      LengthRule cfg request h (.fault .repeatedLength)
  | repeated (n : Nat) : lengthField h = .repeated n → n ≤ cfg.maxLength →
      LengthRule cfg request h (.body (.fixed n) false)
  | repeatedLarge (n : Nat) : lengthField h = .repeated n → cfg.maxLength < n →
      LengthRule cfg request h (.fault .tooLarge)
  /- Rule 6. -/
  | valid (n : Nat) : lengthField h = .valid n → n ≤ cfg.maxLength →
      LengthRule cfg request h (.body (.fixed n) false)
  | large (n : Nat) : lengthField h = .valid n → cfg.maxLength < n →
      LengthRule cfg request h (.fault .tooLarge)

/-- 6.3 for a request, in order of precedence (6: request framing does not
depend on the method). -/
inductive RequestFraming (cfg : Config) (h : Head) : Outcome → Prop
  /- 6.1: a server MAY reject a request with both fields or process it by
     Transfer-Encoding alone, and MUST close after responding. -/
  | bothReject : present "transfer-encoding" h = true → present "content-length" h = true →
      RequestFraming cfg h (.fault .bothFraming)
  | both (o : Outcome) : present "transfer-encoding" h = true → present "content-length" h = true →
      TERequest cfg h o → RequestFraming cfg h o.closing
  /- 6.1: an HTTP/1.0 message with Transfer-Encoding is treated as faulty
     framing, and the connection closes after processing it. -/
  | oldReject : present "transfer-encoding" h = true → h.version.minor = 0 →
      RequestFraming cfg h (.fault .transferIn10)
  | old (o : Outcome) : present "transfer-encoding" h = true → h.version.minor = 0 →
      TERequest cfg h o → RequestFraming cfg h o.closing
  /- Rule 4. -/
  | transfer (o : Outcome) : present "transfer-encoding" h = true →
      present "content-length" h = false → h.version.minor ≠ 0 →
      TERequest cfg h o → RequestFraming cfg h o
  /- Rules 5 to 7. -/
  | length (o : Outcome) : present "transfer-encoding" h = false →
      LengthRule cfg true h o → RequestFraming cfg h o

/-- 6.3 for a response to a request with method `m`, in order of precedence. -/
inductive ResponseFraming (cfg : Config) (m : Method) (h : Head) : Outcome → Prop
  /- Rule 2: a tunnel after the empty line; the client MUST ignore
     Content-Length and Transfer-Encoding. -/
  | tunnel (s : Nat) : statusOf h = some s → connectSuccess m s = true →
      ResponseFraming cfg m h (.body .tunnel false)
  /- Rule 1: ends at the empty line, whatever the fields. 6.1: an HTTP/1.0
     message with Transfer-Encoding closes the connection after processing. -/
  | bodiless (s : Nat) : statusOf h = some s → connectSuccess m s = false → bodiless m s = true →
      ResponseFraming cfg m h
        (.body (.fixed 0) (present "transfer-encoding" h && h.version.minor == 0))
  /- Rule 3: both fields "ought to be handled as an error"; Transfer-Encoding
     overrides Content-Length. -/
  | bothReject (s : Nat) : statusOf h = some s → connectSuccess m s = false → bodiless m s = false →
      present "transfer-encoding" h = true → present "content-length" h = true →
      ResponseFraming cfg m h (.fault .bothFraming)
  | both (s : Nat) (o : Outcome) (ca : Bool) : statusOf h = some s → connectSuccess m s = false →
      bodiless m s = false → present "transfer-encoding" h = true →
      present "content-length" h = true → TEResponse h o →
      ResponseFraming cfg m h (if ca then o.closing else o)
  /- 6.1: HTTP/1.0 with Transfer-Encoding. -/
  | oldReject (s : Nat) : statusOf h = some s → connectSuccess m s = false → bodiless m s = false →
      present "transfer-encoding" h = true → h.version.minor = 0 →
      ResponseFraming cfg m h (.fault .transferIn10)
  | old (s : Nat) (o : Outcome) : statusOf h = some s → connectSuccess m s = false →
      bodiless m s = false → present "transfer-encoding" h = true → h.version.minor = 0 →
      TEResponse h o → ResponseFraming cfg m h o.closing
  /- Rule 4. -/
  | transfer (s : Nat) (o : Outcome) : statusOf h = some s → connectSuccess m s = false →
      bodiless m s = false → present "transfer-encoding" h = true →
      present "content-length" h = false → h.version.minor ≠ 0 →
      TEResponse h o → ResponseFraming cfg m h o
  /- Rules 5, 6 and 8. -/
  | length (s : Nat) (o : Outcome) : statusOf h = some s → connectSuccess m s = false →
      bodiless m s = false → present "transfer-encoding" h = false →
      LengthRule cfg false h o → ResponseFraming cfg m h o

/-- Request faults other than framing (3.2, 3.2.1 to 3.2.4; 9110 6.2,
9.3.6). -/
inductive RequestFault (h : Head) : Fault → Prop
  | version : h.version.major ≠ 1 → RequestFault h .version
  | noHost : h.version.atLeast11 = true → valuesOf "host" h = [] → RequestFault h .noHost
  | manyHosts : 2 ≤ (valuesOf "host" h).length → RequestFault h .manyHosts
  | badHost (v : Octets) : valuesOf "host" h = [v] → validHost v = false → RequestFault h .badHost
  | badTarget : targetFormOk h.method h.target = false → RequestFault h .badTarget

/-! ## Chunked coding (7.1, 7.1.1) -/

/-- 7.1.1: chunk-ext = *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS
chunk-ext-val ] ), chunk-ext-val = token / quoted-string. Unrecognized
extensions are ignored. -/
def chunkExtOk (ext : Octets) : Bool :=
  match splitTop SEMI ext with
  | [] => true
  | first :: exts =>
    (trim first).isEmpty && exts.all (fun x =>
      match (trim x).span (fun b => b != EQUALS) with
      | (name, []) => isToken name
      | (name, _ :: v) => isToken (trim name) && (isToken (trim v) || quotedString (trim v)))

inductive SizeLine where
  | ok (n : Nat)
  | bad
  | tooLarge
  deriving DecidableEq, Repr

/-- 7.1: chunk-size [ chunk-ext ] CRLF, with last-chunk = 1*("0") [ chunk-ext ]
CRLF. Body lines need CRLF: the bare-LF allowance of 2.2 covers only the
start-line and fields. -/
def readSizeLine (cfg : Config) (l : RawLine) : SizeLine :=
  if !l.crlf then .bad else
  match l.body.span isHexDig with
  | (digits, ext) =>
    match hexadecimal digits with
    | none => .bad
    | some n => if !chunkExtOk ext then .bad else if cfg.maxLength < n then .tooLarge else .ok n

/-! ## Receiving: from octets to pieces -/

/-- Which part of a request-line makes it run past the limit (3): the
method, the request-target, or neither. `rest` means the method and the
target, followed by SP and an 8-octet HTTP-version, would fit within the
limit, so the line overflows only because octets follow where the
request-line allows none (3: request-line = method SP request-target SP
HTTP-version). -/
inductive LinePart where
  | method | target | rest
  deriving DecidableEq, Repr

def notLooseWS (b : UInt8) : Bool := !isLooseWS b

/-- 3: the part of the request-line `l` (octets before its LF) that makes it
run past `limit` octets, reading words as the lenient parser does (3 MAY),
so no choice of parsing places the overflow in an earlier part. A
request-line with method `m` and target `t` is at least `m + 1 + t + 9`
octets (SP, then SP "HTTP/" DIGIT "." DIGIT). The method is too long when
no request-line with it fits, even with a one-octet target (`m + 11`); it is
then longer than any method the engine passes on. Otherwise the target is
too long when the sum exceeds the limit, whatever follows. Only beyond a
full request-line is the overflow in the grammar (3.2), never inside a
valid one. -/
def linePart (limit : Nat) (l : Octets) : LinePart :=
  let s := l.dropWhile isLooseWS
  let m := s.takeWhile notLooseWS
  let t := ((s.drop m.length).dropWhile isLooseWS).takeWhile notLooseWS
  if limit < m.length + 1 + 1 + 9 then .method
  else if limit < m.length + 1 + t.length + 9 then .target
  else .rest

inductive Limit where
  | line (part : LinePart) | head | sizeLine | trailers
  deriving DecidableEq, Repr

/-- What the engine takes from the received octets in one step. -/
inductive Piece where
  /-- An empty line where a start-line is expected (2.2, 9.2). -/
  | blank
  /-- A start-line and its field lines through the empty line (2.1). -/
  | head (lines : List RawLine)
  /-- A part of the message goes beyond a configured limit before it ends.
  For a request head, `m` is the method its request-line starts with
  (`leadMethod`), so a HEAD request's error response carries no content
  (9110 9.3.2); `.other` for the other limits. -/
  | overflow (l : Limit) (m : Method)
  /-- A chunk-size line (7.1). -/
  | sizeLine (l : RawLine)
  /-- Body or tunnel octets. -/
  | data (n : Nat)
  /-- The two octets after chunk-data, which must be CRLF (7.1). -/
  | dataEnd (octets : Octets)
  /-- The trailer section through its empty line (7.1.2). -/
  | trailers (lines : List RawLine)
  deriving DecidableEq, Repr

/-- How the current message body is being read. -/
inductive Reading where
  | fixed (remaining : Nat)
  | size
  | data (remaining : Nat)
  | dataEnd
  | trailers
  | untilClose
  deriving DecidableEq, Repr

/-- Where reading goes when the current message ends. -/
inductive After where
  /-- The next start-line. -/
  | start
  /-- Server, after a CONNECT request: wait for its final response, which
  decides whether what follows is a tunnel or the next request (9110 9.3.6). -/
  | hold
  /-- Server: no further requests are processed (9.3, 9.6). -/
  | discard
  /-- Client: close after this response (9.3, 9.6). -/
  | close
  deriving DecidableEq, Repr

inductive Recv where
  | start
  | body (r : Reading) (after : After)
  | hold
  | tunnel
  /-- Octets are read and dropped (9.6 staged close; no further requests). -/
  | discard
  /-- Nothing more is read. -/
  | done
  deriving DecidableEq, Repr

/-- How the received octets `s` are cut into the next piece in each reading
state, leaving `rest`. -/
inductive NextPiece (cfg : Config) : Recv → Octets → Piece → Octets → Prop
  | blank (s rest : Octets) (l : RawLine) : takeLine s = some (l, rest) → l.body = [] →
      NextPiece cfg .start s .blank rest
  | head (s rest : Octets) (lines : List RawLine) : takeHead s = some (lines, rest) →
      (lines.head?.map (·.body)) ≠ some [] → lineLength s ≤ cfg.maxLine + 1 →
      s.length - rest.length ≤ cfg.maxHead → NextPiece cfg .start s (.head lines) rest
  | longLine (s : Octets) : cfg.maxLine + 1 < lineLength s →
      NextPiece cfg .start s
        (.overflow (.line (linePart cfg.maxLine (s.takeWhile (fun b => b != LF))))
          (leadMethod (s.takeWhile (fun b => b != LF)))) []
  | longHead (s : Octets) : lineLength s ≤ cfg.maxLine + 1 → sectionTooLong cfg.maxHead s = true →
      NextPiece cfg .start s (.overflow .head (leadMethod (s.takeWhile (fun b => b != LF)))) []
  /- 7.1.1: the limit counts the line's octets before its LF, a CR included,
     against `maxSizeLine` plus one for that CR; the two cases are exact
     complements, so every line is cut or overflows. A bare-LF line within
     the bound is cut and then rejected by `readSizeLine` (7.1: CRLF). -/
  | sizeLine (a : After) (s rest : Octets) (l : RawLine) : takeLine s = some (l, rest) →
      lineLength s ≤ cfg.maxSizeLine + 1 → NextPiece cfg (.body .size a) s (.sizeLine l) rest
  | longSizeLine (a : After) (s : Octets) : cfg.maxSizeLine + 1 < lineLength s →
      NextPiece cfg (.body .size a) s (.overflow .sizeLine .other) []
  | fixed (r : Nat) (a : After) (s : Octets) (k : Nat) : 0 < k → k ≤ r → k ≤ s.length →
      NextPiece cfg (.body (.fixed r) a) s (.data k) (s.drop k)
  | chunk (r : Nat) (a : After) (s : Octets) (k : Nat) : 0 < k → k ≤ r → k ≤ s.length →
      NextPiece cfg (.body (.data r) a) s (.data k) (s.drop k)
  | dataEnd (a : After) (s : Octets) : 2 ≤ s.length →
      NextPiece cfg (.body .dataEnd a) s (.dataEnd (s.take 2)) (s.drop 2)
  | trailers (a : After) (s rest : Octets) (lines : List RawLine) : takeHead s = some (lines, rest) →
      s.length - rest.length ≤ cfg.maxHead → NextPiece cfg (.body .trailers a) s (.trailers lines) rest
  | longTrailers (a : After) (s : Octets) : sectionTooLong cfg.maxHead s = true →
      NextPiece cfg (.body .trailers a) s (.overflow .trailers .other) []
  | untilClose (a : After) (s : Octets) (k : Nat) : 0 < k → k ≤ s.length →
      NextPiece cfg (.body .untilClose a) s (.data k) (s.drop k)
  | tunnel (s : Octets) (k : Nat) : 0 < k → k ≤ s.length → NextPiece cfg .tunnel s (.data k) (s.drop k)
  | discard (s : Octets) (k : Nat) : 0 < k → k ≤ s.length → NextPiece cfg .discard s (.data k) (s.drop k)

/-! ## Connection state -/

/-- An outstanding request (9.2): received, at a server; sent, at a client. -/
structure Exchange where
  method : Method := .other
  /-- The request's minor version (its major version is 1). -/
  minor : Nat := 1
  /-- The request carried the "close" option (9.6). -/
  closeOpt : Bool := false
  /-- 9.3: the connection persists after the response, judged from the request. -/
  persist : Bool := true
  /-- 6.1: framing faults processed anyway; close after responding. -/
  closeAfter : Bool := false
  /-- Server: 100 (Continue) or a final status is owed (9110 10.1.1), until
  either is written or some of the request's content is taken
  (`Conn.opened`). -/
  expect : Bool := false
  /-- Server: reading the request body failed; close after its response. -/
  aborted : Bool := false
  /-- Server: the engine answers this request with this status, then closes. -/
  error : Option Nat := none
  deriving DecidableEq, Repr

inductive Writing where
  | fixed (remaining : Nat)
  | chunked
  | untilClose
  deriving DecidableEq, Repr

inductive Send where
  | ready
  /-- Writing a message body; `closing` when the connection closes after it. -/
  | body (w : Writing) (closing : Bool)
  | tunnel
  /-- The write side is closed. -/
  | shut
  deriving DecidableEq, Repr

structure Conn where
  recv : Recv
  send : Send
  /-- Requests without a final response, oldest first (9.2). -/
  queue : List Exchange
  /-- Client: no further requests are sent (9.3, 9.6). Server: no further
  requests are processed (9.3, 9.6). -/
  stop : Bool
  /-- The peer sent an HTTP/1.1 (or later) message on this connection
  (6.1, 6.3: what a client may know about the server). -/
  peer11 : Bool
  live : Bool
  deriving DecidableEq, Repr

def Conn.initial : Conn :=
  { recv := .start, send := .ready, queue := [], stop := false, peer11 := false, live := true }

def Conn.closed (c : Conn) : Conn := { c with recv := .done, send := .shut, queue := [], live := false }

/-! ## Inputs and outputs -/

inductive Command where
  /-- Client: send a request head. -/
  | request (h : Head)
  /-- Server: send a response head, interim or final, to the oldest request. -/
  | respond (h : Head)
  /-- Server: send 100 (Continue) to the oldest request (9110 10.1.1). -/
  | proceed
  | data (n : Nat)
  /-- End a chunked or close-delimited body. -/
  | finish
  /-- 9.5: close at any time. -/
  | close
  deriving DecidableEq, Repr

inductive Input where
  | piece (p : Piece)
  /-- The peer closed. `clean` is false when the transport reports an
  incomplete close (9.8). `leftover` when octets of an unfinished piece
  remain. -/
  | peerClosed (clean leftover : Bool)
  | app (c : Command)
  | idle
  deriving DecidableEq, Repr

inductive Out where
  | writeHead (h : Head)
  | writeData (n : Nat)
  | writeChunk (n : Nat)
  | writeLastChunk
  /-- An engine-generated error response with this status and "close", to a
  request with method `method`. -/
  | writeError (status : Nat) (method : Method)
  | deliverHead (h : Head)
  | deliverInterim (h : Head)
  | deliverData (n : Nat)
  | deliverTrailers (fs : List Field)
  | deliverEnd
  | deliverError (f : Fault)
  | deliverEof
  /-- Close the write side: initiating closure (9.6). -/
  | shutWrite
  | close
  deriving DecidableEq, Repr

/-- 9110 5.6.1.1: no empty list elements in the list fields the engine reads;
9110 5.3 and 8.6: Content-Length is a singleton holding one decimal. -/
def fieldsOk (h : Head) : Bool :=
  ["connection", "transfer-encoding", "te", "expect"].all (fun n => (valuesOf n h).all noEmptyMembers) &&
  (match valuesOf "content-length" h with
   | [] => true
   | [v] => (decimal v).isSome
   | _ => false)

def Role.peer : Role → Role
  | .client => .server
  | .server => .client

/-- The octets each write puts on the wire. Chunks carry no extensions and
the last chunk no trailers (7.1). -/
inductive Wire (cfg : Config) : Out → Octets → Prop
  | head (h : Head) (w : Octets) : Serializes cfg.role.peer h w → Wire cfg (.writeHead h) w
  | data (n : Nat) (w : Octets) : w.length = n → Wire cfg (.writeData n) w
  | chunk (n : Nat) (digits w : Octets) : hexadecimal digits = some n → 0 < n → w.length = n →
      Wire cfg (.writeChunk n) (digits ++ [CR, LF] ++ w ++ [CR, LF])
  | lastChunk (zeros : Nat) : 0 < zeros →
      Wire cfg .writeLastChunk (List.replicate zeros 48 ++ [CR, LF, CR, LF])
  /- 9.6: "close" in the response; 6.2: a self-delimited body; 9110 9.3.2:
     "the server MUST NOT send content in the response" to HEAD; 9110 8.6: a
     response to HEAD carries no Content-Length, or the length the same
     request with GET would have had as content ("MUST NOT send
     Content-Length in such a response unless its field value equals the
     decimal number of octets that would have been sent in the content of a
     response if the same request had used the GET method"); 3.2: a 301
     carries the request-target properly encoded, in Location (9110 15.4.2,
     10.2.2). -/
  | error (s : Nat) (m : Method) (h : Head) (w content : Octets) : cfg.role = .server →
      h.start = .status ⟨1, 1⟩ s → hasOption "close" h = true →
      present "transfer-encoding" h = false → fieldsOk h = true →
      (m ≠ .head → content = cfg.errorBody s ∧ lengthField h = .valid content.length) →
      (m = .head → content = [] ∧
        (lengthField h = .absent ∨ lengthField h = .valid (cfg.errorBody s).length)) →
      (s = 301 → ∃ v, valuesOf "location" h = [v] ∧ (originForm v || absoluteForm v) = true) →
      Serializes .client h w → Wire cfg (.writeError s m) (w ++ content)

/-- The outputs that put octets on the wire. -/
def Out.writes : Out → Bool
  | .writeHead _ | .writeData _ | .writeChunk _ | .writeLastChunk | .writeError _ _ => true
  | _ => false

/-- The octets a step's outputs write, in order: each write as `Wire` says,
and nothing for the other outputs. -/
inductive Writes (cfg : Config) : List Out → Octets → Prop
  | nil : Writes cfg [] []
  | write (o : Out) (os : List Out) (w ws : Octets) :
      Wire cfg o w → Writes cfg os ws → Writes cfg (o :: os) (w ++ ws)
  | silent (o : Out) (os : List Out) (ws : Octets) :
      o.writes = false → Writes cfg os ws → Writes cfg (o :: os) ws

/-! ## Sender rules -/

/-- How the sender frames the body of the head it writes (6.3 from the
sender's side). -/
def outBody (m : Method) (h : Head) : Body :=
  match h.start with
  | .request _ _ _ =>
    if present "transfer-encoding" h then .chunked
    else match lengthField h with
      | .valid n => .fixed n
      | _ => .fixed 0
  | .status _ s =>
    if connectSuccess m s then .tunnel
    else if bodiless m s then .fixed 0
    else if present "transfer-encoding" h then
      match codingsOf h with
      | some cs => if chunkedFinal cs then .chunked else .untilClose
      | none => .untilClose
    else match lengthField h with
      | .valid n => .fixed n
      | _ => .untilClose

/-- What a client may send as a request head. -/
def RequestOk (cfg : Config) (c : Conn) (h : Head) : Prop :=
  ∃ m t, h.start = .request m t ⟨1, 1⟩ ∧
    /- 3.2; 9110 7.2: exactly one valid Host (9110 5.3: a singleton). -/
    (∃ v, valuesOf "host" h = [v] ∧ validHost v = true) ∧
    /- 9110 7.2: "A user agent that sends Host SHOULD send it as the first
       field in the header section of a request." -/
    (h.fields.head?.map (named "host")) = some true ∧
    /- 3.2: Host is the target's authority when the target carries it. -/
    (absoluteForm t = true → methodOf m ≠ .connect → valuesOf "host" h = [authorityOf t]) ∧
    /- 3.2.1 to 3.2.4; 9110 9.3.6: origin-form to an origin server,
       absolute-form to a proxy, authority-form with a port for CONNECT, "*"
       for server-wide OPTIONS. -/
    clientTargetOk cfg.toProxy (methodOf m) t = true ∧
    fieldsOk h = true ∧
    /- 6.1, 6.2, 6.3: Transfer-Encoding only to a server known to handle
       HTTP/1.1, never with Content-Length, chunked final and applied once. -/
    (present "transfer-encoding" h = true →
      (cfg.peer11 = true ∨ c.peer11 = true) ∧ present "content-length" h = false ∧
      ∃ cs, codingsOf h = some cs ∧ chunkedFinal cs = true ∧ chunkedCount cs = 1) ∧
    /- 9110 10.1.1: no 100-continue in a request without content. -/
    (expects100 h = true → outBody .other h ≠ .fixed 0) ∧
    /- 9110 9.3.6: "A CONNECT request message does not have content." -/
    (methodOf m = .connect → outBody .other h = .fixed 0) ∧
    /- 7.4: no chunked in TE, and "TE" listed in Connection. 9110 10.1.4:
       t-codings = "trailers" / ( transfer-coding [ weight ] ), so each
       member is read as a coding name with parameters (a weight is one)
       and the name compared. -/
    (present "te" h = true →
      (membersOf "te" h).all (fun x =>
        match parseCoding x with
        | some c => c.name != CHUNKED
        | none => false) = true ∧ hasOption "te" h = true) ∧
    /- Scope: the engine offers no Upgrade. -/
    present "upgrade" h = false

/-- The server must close after the final response to this exchange (6.1,
9.3, 9.6, 6.3: a close-delimited body). -/
def mustClose (e : Exchange) (b : Body) : Bool :=
  e.closeOpt || !e.persist || e.closeAfter || e.aborted || b == .untilClose

/-- What a server may send as a response head to exchange `e`. -/
def ResponseOk (e : Exchange) (h : Head) : Prop :=
  ∃ s, h.start = .status ⟨1, 1⟩ s ∧
    /- 9110 15: valid codes are 100 to 599. Scope: no 101. -/
    100 ≤ s ∧ s ≤ 599 ∧ s ≠ 101 ∧
    /- 9110 15.2: no 1xx to an HTTP/1.0 client. -/
    (informational s = true → 1 ≤ e.minor) ∧
    /- 6.1; 9110 8.6, 9.3.6: no Transfer-Encoding or Content-Length in 1xx,
       204, or 2xx to CONNECT. -/
    ((informational s = true ∨ s = 204 ∨ connectSuccess e.method s = true) →
      present "transfer-encoding" h = false ∧ present "content-length" h = false) ∧
    /- 6.1, 6.2: Transfer-Encoding only to an HTTP/1.1 request, never with
       Content-Length, chunked at most once and only valid codings. -/
    (present "transfer-encoding" h = true →
      1 ≤ e.minor ∧ present "content-length" h = false ∧
      ∃ cs, codingsOf h = some cs ∧ chunkedCount cs ≤ 1) ∧
    fieldsOk h = true ∧
    /- 9.6: a server that will close sends "close" in its final response. -/
    (informational s = false → outBody e.method h ≠ .tunnel →
      mustClose e (outBody e.method h) = true → hasOption "close" h = true)

def continueHead : Head := ⟨.status ⟨1, 1⟩ 100, []⟩

/-! ## Persistence (9.3) -/

/-- 9.3, from a received request: close option, then HTTP/1.1, then
HTTP/1.0 with keep-alive if the server wishes to honor it. -/
inductive ServerPersist (h : Head) : Bool → Prop
  | close : hasOption "close" h = true → ServerPersist h false
  | current : hasOption "close" h = false → h.version.atLeast11 = true → ServerPersist h true
  | keepAlive (p : Bool) : hasOption "close" h = false → h.version.minor = 0 →
      hasOption "keep-alive" h = true → ServerPersist h p
  | old : hasOption "close" h = false → h.version.minor = 0 →
      hasOption "keep-alive" h = false → ServerPersist h false

/-- 9.3 and 9.6, from a final response to `e`: the client closes after its
own "close", after a received "close", after a close-delimited body, after a
6.1 framing fault, and after HTTP/1.0 without keep-alive; HTTP/1.0 with
keep-alive persists if the client wishes. -/
inductive ClientPersist (e : Exchange) (h : Head) (b : Body) (ca : Bool) : Bool → Prop
  | forced : (ca = true ∨ e.closeOpt = true ∨ hasOption "close" h = true ∨ b = .untilClose) →
      ClientPersist e h b ca false
  | current : ca = false → e.closeOpt = false → hasOption "close" h = false → b ≠ .untilClose →
      h.version.atLeast11 = true → ClientPersist e h b ca true
  | keepAlive (p : Bool) : ca = false → e.closeOpt = false → hasOption "close" h = false →
      b ≠ .untilClose → h.version.minor = 0 → hasOption "keep-alive" h = true →
      ClientPersist e h b ca p
  | old : ca = false → e.closeOpt = false → hasOption "close" h = false → b ≠ .untilClose →
      h.version.minor = 0 → hasOption "keep-alive" h = false → ClientPersist e h b ca false

/-! ## Transitions -/

def errorExchange (m : Method) (s : Nat) : Exchange :=
  { method := m, persist := false, closeAfter := true, error := some s }

/-- Server: a request fault in a request with method `m`. Reading stops; the
error response is sent in request order, then the connection closes. -/
def Conn.failServer (c : Conn) (m : Method) (s : Nat) : Conn :=
  { c with recv := .discard, queue := c.queue ++ [errorExchange m s], stop := true }

def After.next : After → Recv
  | .start => .start
  | .hold => .hold
  | .discard => .discard
  | .close => .done

def reading : Body → Reading
  | .fixed n => .fixed n
  | .chunked => .size
  | _ => .untilClose

def writing : Body → Writing
  | .fixed n => .fixed n
  | .chunked => .chunked
  | _ => .untilClose

def afterRequest (m : Method) (persist : Bool) : After :=
  if m = .connect then .hold else if persist then .start else .discard

/-- 9110 10.1.1: 100-continue counts for an HTTP/1.1 request with content;
a server ignores it in HTTP/1.0. -/
def requestExchange (h : Head) (b : Body) (ca p : Bool) : Exchange :=
  { method := h.method, minor := h.version.minor, closeOpt := hasOption "close" h, persist := p,
    closeAfter := ca, expect := h.version.atLeast11 && expects100 h && b != .fixed 0 }

def acceptRequest (c : Conn) (h : Head) (b : Body) (ca p : Bool) : Conn :=
  { c with
    recv := if b = .fixed 0 then (afterRequest h.method p).next else .body (reading b) (afterRequest h.method p),
    queue := c.queue ++ [requestExchange h b ca p],
    stop := !p,
    peer11 := c.peer11 || h.version.atLeast11 }

def acceptOut (h : Head) (b : Body) : List Out :=
  if b = .fixed 0 then [.deliverHead h, .deliverEnd] else [.deliverHead h]

/-- The end of a received message. -/
def endMessage (role : Role) (c : Conn) (a : After) : List Out × Conn :=
  match role, a with
  | .client, .close => ([.close], c.closed)
  | _, _ => ([], { c with recv := a.next })

def markLast (g : Exchange → Exchange) (q : List Exchange) : List Exchange :=
  match q.reverse with
  | [] => []
  | x :: xs => (g x :: xs).reverse

/-- A fault in a body already delivered. A server stops processing requests
and closes after the response to this request.

While the faulty request still awaits its final response (it is then the
last in the queue), the server answers it with the fault's status itself
(`replace`): 2.2 (400, a SHOULD stated as a requirement), 9110 5.4 ("MUST
respond with an appropriate 4xx") for a trailer section beyond the limit,
7.1.1 (4xx) for a chunk line beyond it, 9110 15.5.14 (413) for a size it
cannot represent. The error response waits for earlier responses (9.2,
9.3.2). Only once the final response to it has begun (the queue is empty)
can no status be sent, and the server marks the exchange aborted (`abort`).
For an incomplete request, 8 makes the error response a MAY ("MAY send an
error response prior to closing the connection"), so `abort` is allowed
then too.

A client reports the error, discards the response and closes (6.3 rule 5).
8: "A client that receives an incomplete response message, which can occur
when a connection is closed prematurely or when decoding a supposedly
chunked transfer coding fails, MUST record the message as incomplete": every
body fault at a client is one of those, so the client reports the message as
incomplete, after the cause when the cause is another fault. -/
inductive BodyFault (cfg : Config) (c : Conn) (f : Fault) : List Out → Conn → Prop
  | abort : cfg.role = .server → (c.queue = [] ∨ f = .incomplete) →
      BodyFault cfg c f [.deliverError f]
        { c with recv := .discard, stop := true, queue := markLast (fun e => { e with aborted := true }) c.queue }
  | replace (s : Nat) : cfg.role = .server → f.Status s → c.queue ≠ [] →
      BodyFault cfg c f [.deliverError f]
        { c with recv := .discard, stop := true, queue := markLast (fun e => { e with error := some s }) c.queue }
  | client : cfg.role = .client →
      BodyFault cfg c f
        ((if f = .incomplete then [] else [.deliverError f]) ++ [.deliverError .incomplete, .close]) c.closed

/-- Server: the final response to the oldest request is fully written.
9.6: after a response with "close", initiate closure and process no
further requests. -/
def finishFinal (closing : Bool) (c : Conn) : List Out × Conn :=
  if closing then
    ([.shutWrite], { c with send := .shut, queue := [], recv := if c.recv = .done then .done else .discard })
  else ([], { c with send := .ready })

def completeSend (role : Role) (closing : Bool) (c : Conn) : List Out × Conn :=
  match role with
  | .server => finishFinal closing c
  | .client => ([], { c with send := .ready })

/-- Server: a final response to the held CONNECT request that is not 2xx;
what follows is the next request (9110 9.3.6). -/
def releaseHold (c : Conn) : Conn :=
  if c.recv = .hold then { c with recv := if c.stop then .discard else .start } else c

/-- Server: after every step, write any error response that is next in
order (3.2, 6.3, 9.2, 9.3.2), and initiate closure when no request is left
to answer and none will be read (9.6; 9.6: a client half-close does not end
interest in responses, so outstanding ones are still sent). -/
def settleQueue (role : Role) (c : Conn) : List Out × Conn :=
  match role with
  | .client => ([], c)
  | .server =>
    if c.live && c.send == .ready then
      match c.queue with
      | e :: _ =>
        match e.error with
        | some s =>
          ([.writeError s e.method, .shutWrite],
            { c with send := .shut, queue := [], recv := if c.recv = .done then .done else .discard })
        | none => ([], c)
      | [] =>
        if c.recv == .done || c.recv == .discard then ([.shutWrite], { c with send := .shut }) else ([], c)
    else ([], c)

/-- Both directions are finished: close (9.6). -/
def settleClose (c : Conn) : List Out × Conn :=
  if c.live && c.send == .shut && c.recv == .done then ([.close], c.closed) else ([], c)

def settle (role : Role) (c : Conn) : List Out × Conn :=
  let p := settleQueue role c
  let q := settleClose p.2
  (p.1 ++ q.1, q.2)

/-- 9110 10.1.1: "A server MAY omit sending a 100 (Continue) response if it
has already received some or all of the content for the corresponding
request." The request being read is the last in the queue (an earlier one's
content ended before it was read; a request whose final response was sent
has left the queue). A body piece is cut from octets already received
(`NextPiece`), so a server that takes one has received some of that
request's content, and the 100 it owed becomes optional: taking the piece
clears `expect`. Until then the 100 or a final status is owed without
waiting for content that has not arrived (`ContinueLive`). -/
def Conn.opened (cfg : Config) (c : Conn) : Conn :=
  match cfg.role with
  | .server => { c with queue := markLast (fun e => { e with expect := false }) c.queue }
  | .client => c

/-- 9.5: "If the client sees a response that indicates the server does not
wish to receive the message body and is closing the connection, the client
SHOULD immediately cease transmitting the body and close its side of the
connection." A final response arriving while the request body is still being
written was decided without the rest of that body; it says the server is
closing when it carries "close" (9.6), is HTTP/1.0 without keep-alive (9.3),
or is close-delimited (6.3 rule 8). -/
def ceaseBody (c : Conn) (h : Head) (b : Body) : Bool :=
  (match c.send with | .body _ _ => true | _ => false) &&
    (hasOption "close" h || (h.version.minor == 0 && !hasOption "keep-alive" h) || b == .untilClose)

/-- One move of the engine, before settling. -/
inductive Move (cfg : Config) : Conn → Input → List Out → Conn → Prop
  /- ### Server: reading requests -/
  /- 2.2: SHOULD ignore an empty line before the request-line. -/
  | serverBlank (c : Conn) : cfg.role = .server → c.recv = .start → Move cfg c (.piece .blank) [] c
  /- 9110 5.3: the request goes to the application only once its header
     section is complete. A request with no fault is accepted. -/
  | serverAccept (c : Conn) (lines : List RawLine) (h : Head) (b : Body) (ca p : Bool) :
      cfg.role = .server → c.recv = .start → ReadHead .server lines (.ok h) →
      (∀ f, ¬ RequestFault h f) → RequestFraming cfg h (.body b ca) → ServerPersist h p →
      Move cfg c (.piece (.head lines)) (acceptOut h b) (acceptRequest c h b ca p)
  | serverSyntax (c : Conn) (lines : List RawLine) (e : SyntaxError) (s : Nat) :
      cfg.role = .server → c.recv = .start → ReadHead .server lines (.error e) →
      (Fault.syntax e).Status s →
      Move cfg c (.piece (.head lines)) [] (c.failServer (leadMethod ((lines.head?.map (·.body)).getD [])) s)
  | serverFault (c : Conn) (lines : List RawLine) (h : Head) (f : Fault) (s : Nat) :
      cfg.role = .server → c.recv = .start → ReadHead .server lines (.ok h) →
      RequestFault h f → f.Status s → Move cfg c (.piece (.head lines)) [] (c.failServer h.method s)
  | serverFraming (c : Conn) (lines : List RawLine) (h : Head) (f : Fault) (s : Nat) :
      cfg.role = .server → c.recv = .start → ReadHead .server lines (.ok h) →
      RequestFraming cfg h (.fault f) → f.Status s →
      Move cfg c (.piece (.head lines)) [] (c.failServer h.method s)
  /- 3: 414 for a request-target that leaves no room for a request-line
     within the limit, 501 for a method that does; when both fit with the
     SP and HTTP-version after them, the octets past the limit follow a full
     request-line, which breaks its grammar (400 or 301, 3.2; `linePart`).
     9110 5.4: 4xx for fields. -/
  | serverOverflow (c : Conn) (l : Limit) (m : Method) (f : Fault) (s : Nat) :
      cfg.role = .server → c.recv = .start →
      ((l = .line .target ∧ f = .lineTooLong) ∨ (l = .line .method ∧ f = .methodTooLong) ∨
        (l = .line .rest ∧ f = .syntax .startLine) ∨ (l = .head ∧ f = .headTooLarge)) → f.Status s →
      Move cfg c (.piece (.overflow l m)) [] (c.failServer m s)
  /- 8: a server MAY send an error response to an incomplete request. A
     client half-close leaves earlier responses owed (9.6). The partial
     request's method is not known, so its error response is the one for
     HEAD, without content (9110 9.3.2). -/
  | serverEofStart (c : Conn) (clean left : Bool) :
      cfg.role = .server → c.recv = .start →
      Move cfg c (.peerClosed clean left) [] { c with recv := .done, stop := true }
  | serverEofPartial (c : Conn) (clean : Bool) :
      cfg.role = .server → c.recv = .start →
      Move cfg c (.peerClosed clean true) [] { c.failServer .head 400 with recv := .done }
  | serverEofHold (c : Conn) (clean left : Bool) :
      cfg.role = .server → c.recv = .hold →
      Move cfg c (.peerClosed clean left) [] { c with recv := .done, stop := true }
  | eofDiscard (c : Conn) (clean left : Bool) :
      c.recv = .discard → Move cfg c (.peerClosed clean left) [] { c with recv := .done }
  | discardData (c : Conn) (k : Nat) : c.recv = .discard → Move cfg c (.piece (.data k)) [] c

  /- ### Bodies (7.1, 6.3), both roles
     Each body piece is content already received, so a server that takes
     one may omit the 100 it owed (9110 10.1.1; `Conn.opened`). -/
  | fixedMore (c : Conn) (r k : Nat) (a : After) :
      c.recv = .body (.fixed r) a → k < r →
      Move cfg c (.piece (.data k)) [.deliverData k] { Conn.opened cfg c with recv := .body (.fixed (r - k)) a }
  | fixedLast (c : Conn) (r : Nat) (a : After) :
      c.recv = .body (.fixed r) a →
      Move cfg c (.piece (.data r)) (.deliverData r :: .deliverEnd :: (endMessage cfg.role (Conn.opened cfg c) a).1)
        (endMessage cfg.role (Conn.opened cfg c) a).2
  | sizeZero (c : Conn) (l : RawLine) (a : After) :
      c.recv = .body .size a → readSizeLine cfg l = .ok 0 →
      Move cfg c (.piece (.sizeLine l)) [] { Conn.opened cfg c with recv := .body .trailers a }
  | sizeSome (c : Conn) (l : RawLine) (n : Nat) (a : After) :
      c.recv = .body .size a → readSizeLine cfg l = .ok n → 0 < n →
      Move cfg c (.piece (.sizeLine l)) [] { Conn.opened cfg c with recv := .body (.data n) a }
  | sizeBad (c : Conn) (l : RawLine) (a : After) (o : List Out) (c' : Conn) :
      c.recv = .body .size a → readSizeLine cfg l = .bad → BodyFault cfg (Conn.opened cfg c) .badChunk o c' →
      Move cfg c (.piece (.sizeLine l)) o c'
  /- 7.1 and 9110 8.6: a size the engine cannot represent is a fault, never a
     truncated boundary. -/
  | sizeLarge (c : Conn) (l : RawLine) (a : After) (o : List Out) (c' : Conn) :
      c.recv = .body .size a → readSizeLine cfg l = .tooLarge → BodyFault cfg (Conn.opened cfg c) .tooLarge o c' →
      Move cfg c (.piece (.sizeLine l)) o c'
  | chunkMore (c : Conn) (r k : Nat) (a : After) :
      c.recv = .body (.data r) a → k < r →
      Move cfg c (.piece (.data k)) [.deliverData k] { Conn.opened cfg c with recv := .body (.data (r - k)) a }
  | chunkLast (c : Conn) (r : Nat) (a : After) :
      c.recv = .body (.data r) a →
      Move cfg c (.piece (.data r)) [.deliverData r] { Conn.opened cfg c with recv := .body .dataEnd a }
  | chunkEnd (c : Conn) (a : After) :
      c.recv = .body .dataEnd a →
      Move cfg c (.piece (.dataEnd [CR, LF])) [] { Conn.opened cfg c with recv := .body .size a }
  | chunkEndBad (c : Conn) (a : After) (octets : Octets) (o : List Out) (c' : Conn) :
      c.recv = .body .dataEnd a → octets ≠ [CR, LF] → BodyFault cfg (Conn.opened cfg c) .badChunk o c' →
      Move cfg c (.piece (.dataEnd octets)) o c'
  /- 7.1.2: trailer fields MAY be retained (separately from the header
     section, never merged) or discarded. -/
  | trailers (c : Conn) (lines : List RawLine) (fs : List Field) (a : After) (keep : Bool) :
      c.recv = .body .trailers a → ReadTrailers cfg.role lines (.ok fs) →
      Move cfg c (.piece (.trailers lines))
        ((if keep then [.deliverTrailers fs] else []) ++ .deliverEnd :: (endMessage cfg.role (Conn.opened cfg c) a).1)
        (endMessage cfg.role (Conn.opened cfg c) a).2
  | trailersBad (c : Conn) (lines : List RawLine) (e : SyntaxError) (a : After) (o : List Out) (c' : Conn) :
      c.recv = .body .trailers a → ReadTrailers cfg.role lines (.error e) →
      BodyFault cfg (Conn.opened cfg c) (.syntax e) o c' → Move cfg c (.piece (.trailers lines)) o c'
  | bodyOverflow (c : Conn) (r : Reading) (a : After) (l : Limit) (m : Method) (f : Fault) (o : List Out)
      (c' : Conn) :
      c.recv = .body r a →
      ((l = .sizeLine ∧ f = .chunkLineTooLong) ∨ (l = .trailers ∧ f = .headTooLarge)) →
      BodyFault cfg (Conn.opened cfg c) f o c' → Move cfg c (.piece (.overflow l m)) o c'
  | untilCloseData (c : Conn) (k : Nat) (a : After) :
      c.recv = .body .untilClose a → Move cfg c (.piece (.data k)) [.deliverData k] c
  /- 8 and 6.3 rule 6: a peer close before the body ends leaves the message
     incomplete; the connection closes. -/
  | bodyEof (c : Conn) (r : Reading) (a : After) (clean left : Bool) (o : List Out) (c' : Conn) :
      c.recv = .body r a → r ≠ .untilClose → BodyFault cfg c .incomplete o c' →
      Move cfg c (.peerClosed clean left) o { c' with recv := .done }
  /- 6.3 rule 8, 8 and 9.8: a close-delimited body is complete at a clean
     close, incomplete otherwise. -/
  | untilCloseEnd (c : Conn) (a : After) (left : Bool) :
      c.recv = .body .untilClose a →
      Move cfg c (.peerClosed true left) [.deliverEnd, .close] c.closed
  | untilCloseCut (c : Conn) (a : After) (left : Bool) :
      c.recv = .body .untilClose a →
      Move cfg c (.peerClosed false left) [.deliverError .incomplete, .close] c.closed

  /- ### Tunnels (9110 9.3.6) -/
  | tunnelData (c : Conn) (k : Nat) : c.recv = .tunnel → Move cfg c (.piece (.data k)) [.deliverData k] c
  | tunnelEof (c : Conn) (clean left : Bool) :
      c.recv = .tunnel → Move cfg c (.peerClosed clean left) [.deliverEof] { c with recv := .done }
  | tunnelSend (c : Conn) (n : Nat) : c.send = .tunnel → 0 < n → Move cfg c (.app (.data n)) [.writeData n] c

  /- ### Client: reading responses -/
  /- 9.2: data with no outstanding request is not a response; the client
     closes, except that empty lines are discarded. -/
  | clientIdleBlank (c : Conn) : cfg.role = .client → c.recv = .start → c.queue = [] →
      Move cfg c (.piece .blank) [] c
  | clientUnsolicited (c : Conn) (p : Piece) : cfg.role = .client → c.recv = .start → c.queue = [] →
      p ≠ .blank → Move cfg c (.piece p) [.deliverError .unsolicited, .close] c.closed
  /- An empty line before a status-line is outside the grammar; ignoring it
     is the robustness of 2.2. Either is allowed. -/
  | clientBlankIgnore (c : Conn) : cfg.role = .client → c.recv = .start → c.queue ≠ [] →
      Move cfg c (.piece .blank) [] c
  | clientBlankReject (c : Conn) : cfg.role = .client → c.recv = .start → c.queue ≠ [] →
      Move cfg c (.piece .blank) [.deliverError (.syntax .startLine), .close] c.closed
  | clientOverflow (c : Conn) (l : Limit) (m : Method) : cfg.role = .client → c.recv = .start → c.queue ≠ [] →
      Move cfg c (.piece (.overflow l m)) [.deliverError .headTooLarge, .close] c.closed
  | clientSyntax (c : Conn) (lines : List RawLine) (e : SyntaxError) :
      cfg.role = .client → c.recv = .start → c.queue ≠ [] → ReadHead .client lines (.error e) →
      Move cfg c (.piece (.head lines)) [.deliverError (.syntax e), .close] c.closed
  | clientVersion (c : Conn) (lines : List RawLine) (h : Head) :
      cfg.role = .client → c.recv = .start → c.queue ≠ [] → ReadHead .client lines (.ok h) →
      h.version.major ≠ 1 → Move cfg c (.piece (.head lines)) [.deliverError .version, .close] c.closed
  | clientSwitching (c : Conn) (lines : List RawLine) (h : Head) :
      cfg.role = .client → c.recv = .start → c.queue ≠ [] → ReadHead .client lines (.ok h) →
      statusOf h = some 101 → Move cfg c (.piece (.head lines)) [.deliverError .switching, .close] c.closed
  /- 9110 15.2: a client parses any number of 1xx before the final response
     and MAY ignore them; they do not end the exchange (9.2). -/
  | clientInterim (c : Conn) (lines : List RawLine) (h : Head) (e : Exchange) (rest : List Exchange)
      (s : Nat) (shown : Bool) :
      cfg.role = .client → c.recv = .start → c.queue = e :: rest → ReadHead .client lines (.ok h) →
      h.version.major = 1 → statusOf h = some s → informational s = true → s ≠ 101 →
      ResponseFraming cfg e.method h (.body (.fixed 0) false) →
      Move cfg c (.piece (.head lines)) (if shown then [.deliverInterim h] else [])
        { c with peer11 := c.peer11 || h.version.atLeast11 }
  /- 6.1: an interim HTTP/1.0 response with Transfer-Encoding: close after it. -/
  | clientInterimClose (c : Conn) (lines : List RawLine) (h : Head) (e : Exchange) (rest : List Exchange)
      (s : Nat) :
      cfg.role = .client → c.recv = .start → c.queue = e :: rest → ReadHead .client lines (.ok h) →
      h.version.major = 1 → statusOf h = some s → informational s = true → s ≠ 101 →
      ResponseFraming cfg e.method h (.body (.fixed 0) true) →
      Move cfg c (.piece (.head lines)) [.deliverInterim h, .deliverError .incomplete, .close] c.closed
  /- The final response to the oldest request (9.2). 9110 15: a status
     outside 100 to 599 is processed as a 5xx, which these rules already do
     for every code that is not 1xx, 204, 304 or 2xx. -/
  | clientFinal (c : Conn) (lines : List RawLine) (h : Head) (e : Exchange) (rest : List Exchange)
      (s : Nat) (b : Body) (ca p : Bool) :
      cfg.role = .client → c.recv = .start → c.queue = e :: rest → ReadHead .client lines (.ok h) →
      h.version.major = 1 → statusOf h = some s → informational s = false →
      ResponseFraming cfg e.method h (.body b ca) → b ≠ .tunnel → b ≠ .fixed 0 →
      ClientPersist e h b ca p →
      Move cfg c (.piece (.head lines)) (.deliverHead h :: (if ceaseBody c h b then [.shutWrite] else []))
        { c with recv := .body (reading b) (if p then .start else .close), queue := rest,
                 send := if ceaseBody c h b then .shut else c.send,
                 stop := c.stop || !p, peer11 := c.peer11 || h.version.atLeast11 }
  /- clientFinalEmpty: a response that says the server is closing makes `p`
     false, so the client closes at once, which also ceases the body (9.5). -/
  | clientFinalEmpty (c : Conn) (lines : List RawLine) (h : Head) (e : Exchange) (rest : List Exchange)
      (s : Nat) (ca p : Bool) :
      cfg.role = .client → c.recv = .start → c.queue = e :: rest → ReadHead .client lines (.ok h) →
      h.version.major = 1 → statusOf h = some s → informational s = false →
      ResponseFraming cfg e.method h (.body (.fixed 0) ca) → ClientPersist e h (.fixed 0) ca p →
      Move cfg c (.piece (.head lines))
        (if p then [.deliverHead h, .deliverEnd] else [.deliverHead h, .deliverEnd, .close])
        (if p then { c with queue := rest, peer11 := c.peer11 || h.version.atLeast11 } else c.closed)
  /- 9110 9.3.6: after a 2xx to CONNECT both directions are a tunnel. -/
  | clientTunnel (c : Conn) (lines : List RawLine) (h : Head) (e : Exchange) (rest : List Exchange)
      (s : Nat) :
      cfg.role = .client → c.recv = .start → c.queue = e :: rest → ReadHead .client lines (.ok h) →
      h.version.major = 1 → statusOf h = some s → informational s = false →
      ResponseFraming cfg e.method h (.body .tunnel false) →
      Move cfg c (.piece (.head lines)) [.deliverHead h]
        { c with recv := .tunnel, send := .tunnel, queue := rest }
  | clientFraming (c : Conn) (lines : List RawLine) (h : Head) (e : Exchange) (rest : List Exchange)
      (s : Nat) (f : Fault) :
      cfg.role = .client → c.recv = .start → c.queue = e :: rest → ReadHead .client lines (.ok h) →
      h.version.major = 1 → statusOf h = some s → s ≠ 101 →
      ResponseFraming cfg e.method h (.fault f) →
      Move cfg c (.piece (.head lines)) [.deliverError f, .close] c.closed
  /- 8: a close before the response is complete leaves it incomplete. -/
  | clientEofStart (c : Conn) (clean left : Bool) :
      cfg.role = .client → c.recv = .start → c.queue ≠ [] →
      Move cfg c (.peerClosed clean left) [.deliverError .incomplete, .close] c.closed
  | clientEofIdle (c : Conn) (clean left : Bool) :
      cfg.role = .client → c.recv = .start → c.queue = [] →
      Move cfg c (.peerClosed clean left) [.close] c.closed

  /- ### Client: writing requests -/
  /- Scope: no pipelining; a request is sent when none is outstanding, and
     never after "close" was sent or received (9.3, 9.6). -/
  | clientRequest (c : Conn) (h : Head) :
      cfg.role = .client → c.send = .ready → c.recv = .start → c.queue = [] → c.stop = false →
      RequestOk cfg c h →
      Move cfg c (.app (.request h)) [.writeHead h]
        { c with
          queue := [{ method := h.method, closeOpt := hasOption "close" h }],
          send := if outBody .other h = .fixed 0 then .ready else .body (writing (outBody .other h)) false,
          stop := hasOption "close" h }

  /- ### Server: writing responses, in request order (9.2, 9.3.2)
     A CONNECT request is answered once it has been read, since its final
     response decides how the octets after it are read (9110 9.3.6). -/
  | serverInterim (c : Conn) (h : Head) (e : Exchange) (rest : List Exchange) (s : Nat) :
      cfg.role = .server → c.send = .ready → c.queue = e :: rest → e.error = none →
      ResponseOk e h → statusOf h = some s → informational s = true →
      Move cfg c (.app (.respond h)) [.writeHead h]
        { c with queue := { e with expect := if s = 100 then false else e.expect } :: rest }
  /- 9110 10.1.1: 100 (Continue) without waiting for the content. -/
  | serverProceed (c : Conn) (e : Exchange) (rest : List Exchange) :
      cfg.role = .server → c.send = .ready → c.queue = e :: rest → e.error = none → e.expect = true →
      Move cfg c (.app .proceed) [.writeHead continueHead] { c with queue := { e with expect := false } :: rest }
  /- 9110 10.1.1: the obligation is the origin server's, so the engine sends
     100 itself when the application has not answered: an origin server "MUST
     send either: an immediate response with a final status code ... or an
     immediate 100 (Continue) response". -/
  | serverContinue (c : Conn) (e : Exchange) (rest : List Exchange) :
      cfg.role = .server → c.send = .ready → c.queue = e :: rest → e.error = none → e.expect = true →
      Move cfg c .idle [.writeHead continueHead] { c with queue := { e with expect := false } :: rest }
  | serverFinal (c : Conn) (h : Head) (e : Exchange) (rest : List Exchange) (s : Nat) :
      cfg.role = .server → c.send = .ready → c.queue = e :: rest → e.error = none →
      ResponseOk e h → statusOf h = some s → informational s = false →
      (e.method = .connect → ∀ r a, c.recv ≠ .body r a) →
      outBody e.method h ≠ .tunnel → outBody e.method h ≠ .fixed 0 →
      Move cfg c (.app (.respond h)) [.writeHead h]
        { (if e.method = .connect then releaseHold c else c) with
          queue := rest, send := .body (writing (outBody e.method h)) (hasOption "close" h) }
  | serverFinalEmpty (c : Conn) (h : Head) (e : Exchange) (rest : List Exchange) (s : Nat) :
      cfg.role = .server → c.send = .ready → c.queue = e :: rest → e.error = none →
      ResponseOk e h → statusOf h = some s → informational s = false →
      (e.method = .connect → ∀ r a, c.recv ≠ .body r a) →
      outBody e.method h = .fixed 0 →
      Move cfg c (.app (.respond h))
        (.writeHead h :: (finishFinal (hasOption "close" h)
          { (if e.method = .connect then releaseHold c else c) with queue := rest }).1)
        (finishFinal (hasOption "close" h) { (if e.method = .connect then releaseHold c else c) with queue := rest }).2
  /- 9110 9.3.6: a 2xx to CONNECT, once the request is read, makes a tunnel. -/
  | serverTunnel (c : Conn) (h : Head) (e : Exchange) (s : Nat) :
      cfg.role = .server → c.send = .ready → c.queue = [e] → e.error = none → c.recv = .hold →
      ResponseOk e h → statusOf h = some s → outBody e.method h = .tunnel →
      Move cfg c (.app (.respond h)) [.writeHead h] { c with queue := [], send := .tunnel, recv := .tunnel }

  /- ### Writing bodies, both roles (6.3, 7.1) -/
  | sendMore (c : Conn) (r n : Nat) (cl : Bool) :
      c.send = .body (.fixed r) cl → 0 < n → n < r →
      Move cfg c (.app (.data n)) [.writeData n] { c with send := .body (.fixed (r - n)) cl }
  | sendLast (c : Conn) (r : Nat) (cl : Bool) :
      c.send = .body (.fixed r) cl → 0 < r →
      Move cfg c (.app (.data r)) (.writeData r :: (completeSend cfg.role cl c).1) (completeSend cfg.role cl c).2
  | sendChunk (c : Conn) (n : Nat) (cl : Bool) :
      c.send = .body .chunked cl → 0 < n → Move cfg c (.app (.data n)) [.writeChunk n] c
  | sendLastChunk (c : Conn) (cl : Bool) :
      c.send = .body .chunked cl →
      Move cfg c (.app .finish) (.writeLastChunk :: (completeSend cfg.role cl c).1) (completeSend cfg.role cl c).2
  | sendRaw (c : Conn) (n : Nat) (cl : Bool) :
      c.send = .body .untilClose cl → 0 < n → Move cfg c (.app (.data n)) [.writeData n] c
  /- 6.1, 6.3 rule 8: a close-delimited body ends by closing. -/
  | sendRawEnd (c : Conn) (cl : Bool) :
      c.send = .body .untilClose cl →
      Move cfg c (.app .finish) (completeSend cfg.role true c).1 (completeSend cfg.role true c).2

  /- 9.5: either side MAY close at any time. -/
  | close (c : Conn) : Move cfg c (.app .close) [.close] c.closed

/-- A step: a move, then the settling that the RFC makes immediate. -/
inductive Step (cfg : Config) : Conn → Input → List Out → Conn → Prop
  | move (c c' : Conn) (i : Input) (o : List Out) :
      c.live = true → Move cfg c i o c' → Step cfg c i (o ++ (settle cfg.role c').1) (settle cfg.role c').2
  | idle (c : Conn) : Step cfg c .idle [] c

/-! ## Runs and liveness -/

/-- A run of the engine against its environment: the octets buffered from
the peer (`stream`), what arrives at each step (`arrive`), the octets the
engine writes at each step (`wire`), and the inputs, outputs and states.
Pieces come from the buffered octets (`NextPiece`); the written octets are
the ones the step's outputs write (`Writes`, `Wire`), so every sender rule
on octets binds the engine.

The peer's close comes after every octet it sent, so the engine takes the
close only once no piece can be cut from the buffered octets: what is left
is the start of an unfinished piece, or nothing. A complete request or
response that arrives with the FIN is read as a message first (9.6: "a TCP
connection that is half-closed by the client does not delimit a request
message, nor does it imply that the client is no longer interested in a
response"; 8: a message is incomplete only when its octets did not all
arrive). -/
structure Run (cfg : Config) where
  conn : Nat → Conn
  input : Nat → Input
  out : Nat → List Out
  stream : Nat → Octets
  arrive : Nat → Octets
  wire : Nat → Octets
  init : conn 0 = Conn.initial ∧ stream 0 = []
  step : ∀ n, Step cfg (conn n) (input n) (out n) (conn (n + 1))
  written : ∀ n, Writes cfg (out n) (wire n)
  feed : ∀ n,
    (∀ p, input n = .piece p →
      ∃ rest, NextPiece cfg (conn n).recv (stream n) p rest ∧ stream (n + 1) = rest ++ arrive n) ∧
    ((∀ p, input n ≠ .piece p) → stream (n + 1) = stream n ++ arrive n) ∧
    (∀ clean left, input n = .peerClosed clean left →
      left = !(stream n).isEmpty ∧ ∀ p rest, ¬ NextPiece cfg (conn n).recv (stream n) p rest)
  quiet : ∀ n m clean left, input n = .peerClosed clean left → n < m → arrive m = []

def finalHead (h : Head) : Bool :=
  match statusOf h with
  | some s => !informational s
  | none => false

/-- A piece can be cut from the received octets and the engine has a move
for it: the connection is live, `NextPiece` cuts a piece in the current
reading state, and some `Move` takes that piece. -/
def PieceReady (cfg : Config) (c : Conn) (s : Octets) : Prop :=
  c.live = true ∧ ∃ p rest o c', NextPiece cfg c.recv s p rest ∧ Move cfg c (.piece p) o c'

/-- Weak fairness on reading (2.2, 3.2, 9.2, 9.3.2): received octets the
engine can take are taken. If a piece is ready at step `n`, then at some
later step a piece is taken, or no piece is ready any more. Without it an
engine that never reads would conform, and a complete request head could
wait in the received octets forever without its response or its 400. This
asks nothing of the peer or the application: the octets are already
received and the move is the engine's own. -/
def ReadLive {cfg : Config} (r : Run cfg) : Prop :=
  ∀ n, PieceReady cfg (r.conn n) (r.stream n) →
    ∃ m, n ≤ m ∧ ((∃ p, r.input m = .piece p) ∨ ¬ PieceReady cfg (r.conn m) (r.stream m))

/-- Server: the oldest outstanding request is completely received: a later
request has been read after it, or its content is not being read (it had
none, it ended, its reading failed, or it is a CONNECT waiting for its
answer). -/
def HeadComplete (c : Conn) : Prop :=
  ∃ e rest, c.queue = e :: rest ∧ (rest ≠ [] ∨ ∀ r a, c.recv ≠ .body r a)

/-- Fairness of the application, which is part of the origin server and
chooses each final response (9110 15): once a request has been completely
received (9110 10.1.1: "once it receives and processes the request
content"), the application eventually answers it with a final status, and
it finishes each body it starts. Nothing is assumed about the peer: a
request whose content never arrives is owed no answer by the application,
and the engine's own obligations (100 below, error responses, closure,
reading) do not rest on the application answering. -/
def AppFair {cfg : Config} (r : Run cfg) : Prop :=
  (∀ n e rest, (r.conn n).queue = e :: rest → e.error = none →
    (rest ≠ [] ∨ ∀ rd a, (r.conn n).recv ≠ .body rd a) →
    ∃ m, n ≤ m ∧ ((r.conn m).live = false ∨ ∃ h, r.input m = .app (.respond h) ∧ finalHead h = true)) ∧
  (∀ n w cl, (r.conn n).send = .body w cl →
    ∃ m, n ≤ m ∧ ((r.conn m).live = false ∨ (r.conn m).send = .ready ∨ (r.conn m).send = .shut))

/-- 9110 10.1.1: an origin server that receives 100-continue sends 100 or a
final status, without waiting for the content, unless it "has already
received some or all of the content" (MAY omit the 100). The third
disjunct is that choice: the server takes a body piece, octets of the
content already received. While `expect` is set on the oldest request, no
piece of its content has been taken (`Conn.opened` clears it), so it is the
request being read and a body piece taken is its content. A client that
waits for the 100 sends no content, no body piece can be cut, and only the
100 or a final status meets this. This is the engine's obligation: the
application's fairness gives no answer for a request whose content has not
arrived, so the engine sends 100 itself (`serverContinue`) when the
application does not answer. Only the second clause of `AppFair` is used: a
response body already being written to an earlier request must end before
the 100 (9.2, 9.3.2: responses in request order). -/
def ContinueLive {cfg : Config} (r : Run cfg) : Prop :=
  ∀ n e rest, (r.conn n).queue = e :: rest → e.expect = true →
    ∃ m, n ≤ m ∧ ((r.conn m).live = false ∨
      (∃ h, Out.writeHead h ∈ r.out m ∧ (statusOf h = some 100 ∨ finalHead h = true)) ∨
      ∃ p rd a, r.input m = .piece p ∧ (r.conn m).recv = .body rd a)

/-- 9110 10.1.1: "A server that sends a 100 (Continue) response MUST
ultimately send a final status code, once it receives and processes the
request content, unless the connection is closed prematurely." The final
status is owed once the request answered with 100 (the oldest outstanding
one, which it stays until its final response) is completely received. -/
def FinalLive {cfg : Config} (r : Run cfg) : Prop :=
  ∀ n, Out.writeHead continueHead ∈ r.out n →
    (∃ k, n ≤ k ∧ HeadComplete (r.conn k)) →
    ∃ m, n ≤ m ∧ ((r.conn m).live = false ∨ (∃ h, Out.writeHead h ∈ r.out m ∧ finalHead h = true) ∨
      ∃ s meth, Out.writeError s meth ∈ r.out m)

/-- 3.2, 6.1, 6.3 rules 4 and 5, 5.1, 5.2: a request fault is answered with
its status, in request order. -/
def ErrorLive {cfg : Config} (r : Run cfg) : Prop :=
  ∀ n s, (∃ e ∈ (r.conn n).queue, e.error = some s) →
    ∃ m, n ≤ m ∧ ((r.conn m).live = false ∨ ∃ meth, Out.writeError s meth ∈ r.out m)

/-- 9.6: a server initiates closure after it sends a final response with
"close"; 6.1: after responding to a request with framing faults. -/
def ClosureLive {cfg : Config} (r : Run cfg) : Prop :=
  ∀ n h, cfg.role = .server → Out.writeHead h ∈ r.out n → finalHead h = true → hasOption "close" h = true →
    ∃ m, n ≤ m ∧ ((r.conn m).live = false ∨ Out.shutWrite ∈ r.out m)

/-- The liveness an engine owes: reading without any assumption, the rest
under application fairness. -/
def Liveness {cfg : Config} (r : Run cfg) : Prop :=
  ReadLive r ∧ (AppFair r → ContinueLive r ∧ FinalLive r ∧ ErrorLive r ∧ ClosureLive r)

/-- An engine conforms when every run it produces is a `Run` (each step a
`Step`, pieces cut by `NextPiece`, the written octets as `Writes` and `Wire`
say) and satisfies `Liveness`. -/
def Conforms (cfg : Config) (runs : Run cfg → Prop) : Prop :=
  cfg.Valid ∧ ∀ r, runs r → Liveness r

/-! ## Checks on the statement -/

/-- 6.3 rule 2: a 2xx to CONNECT is a tunnel whatever its fields. -/
theorem connect_success_is_tunnel (cfg : Config) (h : Head) (s : Nat)
    (hs : statusOf h = some s) (ok : connectSuccess .connect s = true) :
    ResponseFraming cfg .connect h (.body .tunnel false) :=
  .tunnel s hs ok

/-- 6.3 rule 1: a response to HEAD has no body, whatever its fields. -/
theorem head_response_empty (cfg : Config) (h : Head) (o : Outcome)
    (r : ResponseFraming cfg .head h o) : ∃ ca, o = .body (.fixed 0) ca := by
  cases r with
  | tunnel s _ ok => simp [connectSuccess] at ok
  | bodiless s _ _ _ => exact ⟨_, rfl⟩
  | bothReject s _ _ b => simp [bodiless] at b
  | both s o ca _ _ b => simp [bodiless] at b
  | oldReject s _ _ b => simp [bodiless] at b
  | old s o _ _ b => simp [bodiless] at b
  | transfer s o _ _ b => simp [bodiless] at b
  | length s o _ _ b => simp [bodiless] at b

/-- 6.3, note: requests are never close-delimited. -/
theorem request_not_until_close (cfg : Config) (h : Head) (o : Outcome)
    (r : RequestFraming cfg h o) (ca : Bool) : o ≠ .body .untilClose ca := by
  have te : ∀ o', TERequest cfg h o' → ∀ ca', o' ≠ .body .untilClose ca' := by
    intro o' t ca'
    cases t <;> simp
  have teClosing : ∀ o', TERequest cfg h o' → ∀ ca', o'.closing ≠ .body .untilClose ca' := by
    intro o' t ca'
    cases t <;> simp [Outcome.closing]
  cases r with
  | bothReject _ _ => simp
  | both o _ _ t => exact teClosing o t ca
  | oldReject _ _ => simp
  | old o _ _ t => exact teClosing o t ca
  | transfer o _ _ _ t => exact te o t ca
  | length o _ l =>
    cases l with
    | absentRequest _ _ => simp
    | absentResponse _ req => simp at req
    | invalid _ => simp
    | repeatedReject _ _ => simp
    | repeated _ _ _ => simp
    | repeatedLarge _ _ _ => simp
    | valid _ _ _ => simp
    | large _ _ _ => simp

/-- 6.3 rule 4: a request whose final coding is not chunked is rejected,
never read. -/
theorem request_chunked_final (cfg : Config) (h : Head) (o : Outcome) (b : Body) (ca : Bool)
    (r : RequestFraming cfg h o) (ob : o = .body b ca) (te : present "transfer-encoding" h = true) :
    b = .chunked := by
  have key : ∀ o, TERequest cfg h o → ∀ b' ca', (o = .body b' ca' ∨ o.closing = .body b' ca') →
      b' = .chunked := by
    intro o t b' ca' e
    cases t <;> simp [Outcome.closing] at e <;> (rcases e with e | e <;> exact e.1.symm)
  cases r with
  | bothReject _ _ => simp at ob
  | both o _ _ t => exact key o t b ca (.inr ob)
  | oldReject _ _ => simp at ob
  | old o _ _ t => exact key o t b ca (.inr ob)
  | transfer o _ _ _ t => exact key o t b ca (.inl ob)
  | length o nte _ => simp [te] at nte

/-- 7.4 and 9110 10.1.4: a TE member with a weight still names its coding,
so "chunked;q=0.5" names chunked. -/
theorem te_weight_names_coding :
    (parseCoding (bytes "chunked;q=0.5")).map (·.name) = some CHUNKED := by
  decide

/-- 3: a request-line whose method alone runs past the limit overflows in
its method (501), not its target (414). -/
theorem long_method_part : linePart 3 (bytes "LONGMETHOD / HTTP/1.1") = .method := by
  decide

theorem long_target_part : linePart 20 (bytes "GET /longpath HTTP/1.1") = .target := by
  decide

/-- 3: a grammatically valid request-line that overflows the limit by less
than its " HTTP/1.1" tail overflows in its target (414), not in the grammar
(400 or 301). -/
theorem valid_line_overflow_is_target : linePart 21 (bytes "GET /longpath HTTP/1.1") = .target := by
  decide

/-- 3.2: octets after a full request-line are what overflows (400 or 301). -/
theorem trailing_octets_part : linePart 22 (bytes "GET /longpath HTTP/1.1 x") = .rest := by
  decide

end HttpSpec
