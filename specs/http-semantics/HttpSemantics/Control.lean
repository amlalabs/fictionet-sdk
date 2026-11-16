import HttpSemantics.Fields

namespace HttpSemantics

/-- RFC 9110 section 9.1: the eight methods defined there; extension methods
remain tokens and are not collapsed to an unknown enum value. -/
def standardMethod (m : Bytes) : Bool :=
  ["GET", "HEAD", "POST", "PUT", "DELETE", "CONNECT", "OPTIONS", "TRACE"].any
    (fun n => m == ascii n)
/-- RFC 9110 section 9.1: method comparison is case-sensitive. -/
def method (m : Bytes) : Bool := fieldName m
/-- RFC 9110 sections 9.2.1 and 9.2.2: fixed properties of the standard methods;
extension metadata cannot change a standard method's properties. -/
def safe (extension : Bytes → Bool) (m : Bytes) : Bool :=
  if standardMethod m then ["GET", "HEAD", "OPTIONS", "TRACE"].any (fun n => m == ascii n)
  else extension m
/-- RFC 9110 section 9.2.2: all safe methods plus PUT and DELETE are idempotent. -/
def idempotent (extensionSafe extensionIdempotent : Bytes → Bool) (m : Bytes) : Bool :=
  safe extensionSafe m || m == ascii "PUT" || m == ascii "DELETE" ||
    (!standardMethod m && extensionIdempotent m)
/-- RFC 9110 section 9.2.3: GET, HEAD and POST define caching semantics.
This does not assert that any particular response is storable (RFC 9111). -/
def cacheSemantics (extension : Bytes → Bool) (m : Bytes) : Bool :=
  if standardMethod m then m == ascii "GET" || m == ascii "HEAD" || m == ascii "POST"
  else extension m
/-- RFC 9110 section 9.1: general-purpose servers implement GET and HEAD;
other methods remain optional. -/
def GeneralPurposeServer (supports : Bytes → Bool) : Prop :=
  supports (ascii "GET") = true ∧ supports (ascii "HEAD") = true
/-- RFC 9110 section 9.2.1: URI-selected unsafe actions are disallowed for
safe methods. The effect describes what the user requested, not logging. -/
def ResourceAction (extensionSafe : Bytes → Bool) (m : Bytes)
    (unsafeAction allowed : Bool) : Prop :=
  safe extensionSafe m = true → unsafeAction = true → allowed = false
/-- RFC 9110 section 9.2.2: a proxy cannot automatically retry a non-idempotent
request. A client's retry restriction and retrying a failed retry are SHOULD NOT,
and are deliberately not promoted to MUST NOT here. -/
def ProxyRetry (extensionSafe extensionIdempotent : Bytes → Bool) (m : Bytes)
    (requestKnownIdempotent automatic : Bool) : Prop :=
  automatic = true → idempotent extensionSafe extensionIdempotent m = true ∨
    requestKnownIdempotent = true

/-- RFC 9110 section 15: valid status codes, including unregistered ones. -/
def statusValid (n : Nat) : Bool := 100 ≤ n && n ≤ 599
/-- RFC 9110 section 15: the five classes, without assigning a class to invalid codes. -/
inductive StatusClass where
  | informational | successful | redirection | clientError | serverError
  deriving DecidableEq, Repr
/-- RFC 9110 section 15: classification by the hundreds digit only. -/
def statusClass (n : Nat) : Option StatusClass :=
  match n / 100 with
  | 1 => some .informational
  | 2 => some .successful
  | 3 => some .redirection
  | 4 => some .clientError
  | 5 => some .serverError
  | _ => none
/-- RFC 9110 section 15: 1xx is interim. -/
def informational (n : Nat) : Bool := 100 ≤ n && n < 200
/-- RFC 9110 sections 9.3.6 and 15: 2xx completes CONNECT. -/
def successful (n : Nat) : Bool := 200 ≤ n && n < 300
/-- RFC 9110 sections 8.6 and 15: exact, unbounded decimal conversion. -/
def decimal (bs : Bytes) : Option Nat :=
  if !bs.isEmpty && bs.all digit then
    some (bs.foldl (fun n b => 10 * n + (b.val - 48)) 0)
  else none
/-- RFC 9110 section 15: exactly three digits with value 100 through 599. -/
def parseStatus (bs : Bytes) : Option Nat :=
  if bs.length == 3 then (decimal bs).filter statusValid else none
/-- RFC 9110 section 15: unknown valid statuses are treated as their class's x00.
The invalid-code 5xx handling is a SHOULD; `StatusRecommended` states it separately. -/
def StatusTreatment (recognized : Nat → Bool) (received treated : Nat) : Prop :=
  statusValid received = true → treated = if recognized received then received else received / 100 * 100
/-- RFC 9110 section 15: recommended treatment of invalid status codes. -/
def StatusRecommended (recognized : Nat → Bool) (received treated : Nat) : Prop :=
  StatusTreatment recognized received treated ∧
  (statusValid received = false → statusClass treated = some .serverError)
/-- RFC 9110 section 15.1: heuristic caching is a status property, not cache permission. -/
def heuristicallyCacheable (n : Nat) : Bool :=
  [200, 203, 204, 206, 300, 301, 308, 404, 405, 410, 414, 501].contains n

/-- RFC 9110 section 6.2: versions whose common semantics are stated here. -/
inductive Version where
  | http1 | http2 | http3
  deriving DecidableEq, Repr
/-- RFC 9110 sections 6.3 and 6.5; RFC 9113 section 8.3; RFC 9114 section 4.3. -/
inductive Section where
  | request | response | trailers
  deriving DecidableEq, Repr
/-- RFC 9113 section 8.2.3; RFC 9114 section 4.2.1: Cookie may be split
before compression without being declared a comma-list field. -/
def SendRepeatsFor (v : Version) (listBased : Bytes → Bool) (fs : List Field) : Prop :=
  SendRepeats listBased (if v = .http1 then fs else fs.filter (fun f => !sameName f.name (ascii "cookie")))
/-- RFC 9113 section 8.3; RFC 9114 section 4.3: the reserved colon prefix. -/
def pseudo (fname : Bytes) : Bool := fname.head? == some (Wire.byte 58)
/-- RFC 9113 section 8.2.1: mandatory minimum on received names. Full token
validation is recommended, and is mandatory when generating fields (RFC 9110 2.2).
Only the first colon of a pseudo-header is exempt. -/
def h2NameMinimum (fname : Bytes) : Bool :=
  let tail := if pseudo fname then fname.drop 1 else fname
  tail.all (fun b =>
    33 ≤ b.val && b.val ≤ 126 && !upper b && b.val != 58)
/-- RFC 9113 section 8.2.1: mandatory minimum on received values. Unlike
HTTP/3, even otherwise legal whitespace at either end is forbidden. -/
def h2ValueMinimum (v : Bytes) : Bool :=
  !(v.any dangerous) && !v.head?.any wsp && !v.getLast?.any wsp
/-- RFC 9110 section 5.1; RFC 9113 section 8.3; RFC 9114 sections 4.2 and 4.3. -/
def multiplexName (fname : Bytes) : Bool :=
  fieldName (if pseudo fname then fname.drop 1 else fname) && !(fname.any upper)
/-- RFC 9113 section 8.2.1; RFC 9114 sections 4.2 and 10.3: mandatory receiver
checks differ. HTTP/3 excludes surrounding whitespace before field evaluation. -/
def receivedField (version : Version) (f : Field) : Bool :=
  match version with
  | .http1 => fieldName f.name && fieldChars f.value
  | .http2 => h2NameMinimum f.name && h2ValueMinimum f.value
  | .http3 => multiplexName f.name && fieldChars f.value
/-- RFC 9110 section 2.2; RFC 9113 section 8.2; RFC 9114 section 4.2:
generated names use token grammar, lowercase in HTTP/2 and HTTP/3. -/
def sentField (version : Version) (f : Field) : Bool :=
  match version with
  | .http1 => fieldName f.name && fieldValue f.value
  | .http2 | .http3 => multiplexName f.name && fieldValue f.value
/-- RFC 9110 section 5.5: pseudo-header values are control data, not HTTP
fields, and are never trimmed before checking their own grammar. -/
def evaluated (f : Field) : Bytes := if pseudo f.name then f.value else trim f.value
/-- RFC 9110 sections 5.1 and 5.5: evaluated lookup retains order. -/
def evaluatedValues (fs : List Field) (fname : Bytes) : List Bytes :=
  (fs.filter (fun f => sameName f.name fname)).map evaluated
/-- RFC 9113 section 8.3; RFC 9114 section 4.3: all pseudo-headers first. -/
def pseudoOrder : Bool → List Field → Bool
  | _, [] => true
  | regular, f :: rest =>
    if pseudo f.name then !regular && pseudoOrder false rest else pseudoOrder true rest
/-- RFC 9113 section 8.3: every pseudo-header name is unique. RFC 9114 does
not state this blanket rule, so HTTP/3 checks required multiplicities individually. -/
def pseudoUnique (fs : List Field) : Bool :=
  (fs.filter (fun f => pseudo f.name)).map (·.name) |>.all fun n =>
    ((fs.filter (fun f => f.name == n)).length == 1)
/-- RFC 9113 sections 8.3.1 and 8.3.2; RFC 9114 sections 4.3.1 and 4.3.2:
base pseudo-headers are valid only in their defined context. Negotiated extensions
must supply their additional semantics in their own specification. -/
def pseudoAllowed (site : Section) (fname : Bytes) : Bool :=
  match site with
  | .request => [":method", ":scheme", ":authority", ":path"].any (fun n => fname == ascii n)
  | .response => fname == ascii ":status"
  | .trailers => false
/-- RFC 9113 section 8.2.2; RFC 9114 section 4.2: TE is request-header only
and every nonempty member is trailers (case-insensitive, RFC 9110 10.1.4).
The #rule permits an empty list and recipients ignore empty list elements.
This is a token-only grammar, so commas cannot occur inside a valid member. -/
def teValid (site : Section) (fs : List Field) : Bool :=
  match evaluatedValues fs (ascii "te") with
  | [] => true
  | lines => site == .request && lines.all (fun v =>
      (v.splitOn (Wire.byte 44)).all (fun p => (trim p).isEmpty || sameName (trim p) (ascii "trailers")))
/-- RFC 9110 section 5.6.1.1; RFC 9113 section 8.2.2; RFC 9114 section 4.2:
generated TE may be an empty whole list but cannot contain empty members. -/
def teSendValid (fs : List Field) : Bool :=
  match combined fs (ascii "te") with
  | none => true
  | some [] => true
  | some raw => (raw.splitOn (Wire.byte 44)).all (fun p => sameName (trim p) (ascii "trailers"))
/-- RFC 9113 sections 8.2 and 8.3; RFC 9114 sections 4.2 and 4.3: common
section checks. `extraConnection` describes extension-defined connection fields;
the fixed prohibitions cannot be overridden. -/
def sectionFields (version : Version) (site : Section) (extraConnection : Bytes → Bool)
    (fs : List Field) : Bool :=
  version != .http1 && fs.all (receivedField version) && pseudoOrder false fs &&
  (version != .http2 || pseudoUnique fs) && teValid site fs &&
  fs.all (fun f => !connectionSpecific f.name && !extraConnection (lower f.name) &&
    (!pseudo f.name || pseudoAllowed site f.name))

/-- RFC 3986 section 2.1: hexadecimal digits in URI escape sequences. -/
def hexdig (b : Byte) : Bool := digit b || (65 ≤ b.val && b.val ≤ 70) || (97 ≤ b.val && b.val ≤ 102)
/-- RFC 3986 section 2.3: unreserved URI octets. -/
def unreserved (b : Byte) : Bool := alpha b || digit b || (ascii "-._~").contains b
/-- RFC 3986 section 2.2: sub-delimiters. -/
def subdelim (b : Byte) : Bool := (ascii "!$&'()*+,;=").contains b
/-- RFC 3986 section 3.3: pchar except pct-encoded, handled separately. -/
def pchar (b : Byte) : Bool := unreserved b || subdelim b || b.val == 58 || b.val == 64
/-- RFC 3986 sections 2.1 and 3: complete percent-encoded strings. -/
def uriChars (allowed : Byte → Bool) : Bytes → Bool
  | [] => true
  | b :: rest =>
    if b.val == 37 then
      match rest with
      | a :: c :: tail => hexdig a && hexdig c && uriChars allowed tail
      | _ => false
    else allowed b && uriChars allowed rest
/-- RFC 3986 section 3: split at a first component delimiter. -/
def splitFirst (sep : Byte) : Bytes → Bytes × Option Bytes
  | [] => ([], none)
  | b :: rest => if b == sep then ([], some rest)
    else let p := splitFirst sep rest; (b :: p.1, p.2)
/-- RFC 3986 section 3.1: scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ). -/
def scheme (bs : Bytes) : Bool :=
  match bs with
  | [] => false
  | b :: rest => alpha b && rest.all (fun c => alpha c || digit c || (ascii "+-.").contains c)
/-- RFC 9110 sections 4.2.1 and 4.2.2: these two schemes require a nonempty host. -/
def httpScheme (s : Bytes) : Bool := sameName s (ascii "http") || sameName s (ascii "https")
/-- RFC 3986 section 3.2.2: a decimal IPv4 component has no leading zeros. -/
def decOctet (bs : Bytes) : Bool :=
  1 ≤ bs.length && bs.length ≤ 3 && (bs.length == 1 || bs.head? != some (Wire.byte 48)) &&
  (decimal bs).any (fun n => n ≤ 255)
/-- RFC 3986 section 3.2.2: IPv4address. -/
def ipv4 (bs : Bytes) : Bool :=
  let parts := bs.splitOn (Wire.byte 46)
  parts.length == 4 && parts.all decOctet
/-- RFC 3986 section 3.2.2: h16. -/
def h16 (bs : Bytes) : Bool := 1 ≤ bs.length && bs.length ≤ 4 && bs.all hexdig
/-- RFC 3986 section 3.2.2: number of sixteen-bit IPv6 pieces on one side
of a double colon; a final IPv4 address occupies two pieces. -/
def ipv6Pieces (bs : Bytes) (last : Bool) : Option Nat :=
  if bs.isEmpty then some 0 else
    let parts := bs.splitOn (Wire.byte 58)
    match parts.getLast? with
    | none => none
    | some p => if last && ipv4 p && parts.dropLast.all h16 then some (parts.length + 1)
      else if parts.all h16 then some parts.length else none
/-- RFC 3986 section 3.2.2: split the one permitted compression marker. -/
def doubleColon : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: rest =>
    match rest with
    | c :: tail => if b.val == 58 && c.val == 58 then some ([], tail)
      else (doubleColon rest).map (fun p => (b :: p.1, p.2))
    | [] => none
/-- RFC 3986 section 3.2.2: all nine IPv6 alternatives, including embedded IPv4. -/
def ipv6 (bs : Bytes) : Bool :=
  match doubleColon bs with
  | none => ipv6Pieces bs true == some 8
  | some (a, b) =>
    match ipv6Pieces a false, ipv6Pieces b true with
    | some n, some m => n + m ≤ 7
    | _, _ => false
/-- RFC 3986 section 3.2.2: IPvFuture. -/
def ipvFuture (bs : Bytes) : Bool :=
  match bs with
  | [] => false
  | v :: rest => (v.val == 118 || v.val == 86) &&
    (match splitFirst (Wire.byte 46) rest with
    | (hex, some address) => !hex.isEmpty && hex.all hexdig && !address.isEmpty &&
      address.all (fun b => unreserved b || subdelim b || b.val == 58)
    | _ => false)
/-- RFC 3986 section 3.2.2: reg-name, IPv4address, or bracketed IP-literal. -/
def host (bs : Bytes) : Bool :=
  match bs with
  | b :: rest => if b.val == 91 then
      rest.getLast? == some (Wire.byte 93) && (ipv6 rest.dropLast || ipvFuture rest.dropLast)
    else uriChars (fun c => unreserved c || subdelim c) bs
  | [] => true
/-- RFC 3986 section 3.2: no userinfo is consumed by this host/port split. -/
def hostPort (bs : Bytes) : Option (Bytes × Option Bytes) :=
  match bs with
  | b :: rest => if b.val == 91 then
      match splitFirst (Wire.byte 93) rest with
      | (inside, some []) => some (b :: (inside ++ [Wire.byte 93]), none)
      | (inside, some (c :: port)) => if c.val == 58 then
          some (b :: (inside ++ [Wire.byte 93]), some port) else none
      | _ => none
    else some (splitFirst (Wire.byte 58) bs)
  | [] => some ([], none)
/-- RFC 3986 section 3.2: authority, permitting userinfo only for non-http schemes. -/
def authority (bs : Bytes) : Bool :=
  let (user, hp) := splitFirst (Wire.byte 64) bs
  let (userOk, hp) := match hp with
    | some hp => (uriChars (fun b => unreserved b || subdelim b || b.val == 58) user, hp)
    | none => (true, bs)
  userOk && (match hostPort hp with
    | some (h, p) => host h && (p.all (fun v => v.all digit))
    | none => false)
/-- RFC 9110 section 9.3.6: explicit, nonempty valid TCP port; no default.
The port is a sixteen-bit transport port, including zero (RFC 6335 section 6). -/
def connectAuthority (bs : Bytes) : Bool :=
  match hostPort bs with
  | some (h, some p) => !h.isEmpty && host h && (decimal p).any (fun n => n < 65536)
  | _ => false
/-- RFC 9113 section 8.3.1 uses absolute-path (RFC 9110 4.1), permitting
multiple leading slashes; RFC 9114 section 4.3.1 uses path-absolute (RFC 3986 3.3),
whose optional first segment is nonempty. Asterisk is only for OPTIONS. -/
def requestPath (v : Version) (isHttp : Bool) (m pathQuery : Bytes) : Bool :=
  if pathQuery == ascii "*" then m == ascii "OPTIONS"
  else if pathQuery.isEmpty then !isHttp
  else
    let (path, query) := splitFirst (Wire.byte 63) pathQuery
    path.head? == some (Wire.byte 47) &&
      (v != .http3 || (path.drop 1).head? != some (Wire.byte 47)) &&
      uriChars (fun b => pchar b || b.val == 47) path &&
      query.all (uriChars (fun b => pchar b || b.val == 47 || b.val == 63))

/-- RFC 9114 section 4.3.1: other schemes specify whether authority is
mandatory. The HTTP and HTTPS requirements cannot be weakened by this argument. -/
def authorityMandatory (other : Bytes → Bool) (s : Bytes) : Bool := httpScheme s || other (lower s)
/-- RFC 9113 section 8.3.1; RFC 9114 sections 4.3.1 and 4.4: base request
pseudo-header grammar, separate from contextual authority generation duties. -/
def requestPseudo (v : Version) (otherMandatory : Bytes → Bool) (fs : List Field) : Bool :=
  let get := evaluatedValues fs
  let auths := get (ascii ":authority")
  let hosts := get (ascii "host")
  match get (ascii ":method") with
  | [m] =>
    if m == ascii "CONNECT" then
      (get (ascii ":scheme")).isEmpty && (get (ascii ":path")).isEmpty &&
      !auths.isEmpty && auths.all connectAuthority
    else match get (ascii ":scheme"), get (ascii ":path") with
    | [s], [p] => method m && scheme s && requestPath v (httpScheme s) m p &&
      auths.all authority &&
      (!httpScheme s || auths.all (fun a => !a.contains (Wire.byte 64) &&
        (hostPort a).any (fun hp => !hp.1.isEmpty))) &&
      (v != .http3 ||
        (if authorityMandatory otherMandatory s then
          (!auths.isEmpty || !hosts.isEmpty) && auths.all (fun a => !a.isEmpty) &&
          hosts.all (fun h => !h.isEmpty) &&
          (auths.isEmpty || hosts.all (fun h => auths.all (fun a => a == h)))
        else !auths.isEmpty || hosts.isEmpty))
    | _, _ => false
  | _ => false
/-- RFC 9113 section 8.3.2; RFC 9114 sections 4.3.2 and 4.5: one valid
status, including interim responses; 101 is unsupported on multiplexed versions. -/
def responsePseudo (fs : List Field) : Bool :=
  match evaluatedValues fs (ascii ":status") with
  | [s] => (parseStatus s).any (fun n => n != 101)
  | _ => false
/-- RFC 9113 sections 8.1.1 to 8.3; RFC 9114 sections 4.1.2 to 4.3:
mandatory field and pseudo-header checks at a complete decoded section. -/
def sectionValid (v : Version) (site : Section)
    (extraConnection otherMandatory : Bytes → Bool) (fs : List Field) : Bool :=
  sectionFields v site extraConnection fs &&
    (match site with
    | .request => requestPseudo v otherMandatory fs
    | .response => responsePseudo fs
    | .trailers => true)

/-- RFC 9113 section 8.2.1 recommends full generic field validation in
addition to its mandatory minimum. RFC 9114 section 4.3.1 leaves repeated
:authority handling unspecified, unlike RFC 9113 section 8.3's blanket ban.
These choices never waive a mandatory failure. -/
structure SectionChoices where
  fullH2Validation : Bool
  rejectRepeatedAuthority : Bool
  deriving DecidableEq, Repr
/-- RFC 9113 sections 8.2.1 and 8.3; RFC 9114 sections 4.1.2 and 4.3.1:
the exact receiver result under explicit permitted validation choices. -/
def sectionDecision (choice : SectionChoices) (v : Version) (site : Section)
    (extraConnection otherMandatory : Bytes → Bool) (fs : List Field) : Bool :=
  sectionValid v site extraConnection otherMandatory fs &&
    (v != .http2 || !choice.fullH2Validation || fs.all (fun f => multiplexName f.name && fieldValue f.value)) &&
    (!choice.rejectRepeatedAuthority || (evaluatedValues fs (ascii ":authority")).length ≤ 1)

end HttpSemantics
