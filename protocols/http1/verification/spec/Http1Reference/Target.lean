import Http1Reference.Ip
import Http1Reference.Version

/-!
# Authority, absolute-URI, request-target, Host and the request-line
(RFC 3986 3, 3.2, 4.3; RFC 9110 4.1, 7.2; RFC 9112 3, 3.2)

Each parser reads its input once from the front: a scanner reads one component
and hands what follows to the next. Nothing is read twice, except that the
request-line is first cut at its two SP into three words and the target word is
then parsed on its own.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## host and port -/

/-- `[ ":" port ]` as it is written. -/
def portTail : Option Bytes → Bytes
  | some p => bColon :: p
  | none => []

/-- host at the front and what follows it: an IP-literal when the input begins
with "[", otherwise the longest reg-name. -/
def scanHost (s : Bytes) : Option (Bytes × Bytes) :=
  if startsBracket s then scanIpLiteral s else spanPct isRegChar s

/-- `host [ ":" port ]` at the front: the host, the port when a ":" follows the
host, and what follows them. The port is read to its last digit. -/
def scanHostPort (s : Bytes) : Option (Bytes × Option Bytes × Bytes) :=
  match scanHost s with
  | none => none
  | some (h, []) => some (h, none, [])
  | some (h, c :: r) =>
    if c == bColon then some (h, some (r.takeWhile isDigit), r.dropWhile isDigit)
    else some (h, none, c :: r)

/-- Host = uri-host [ ":" port ] (RFC 9110 7.2). -/
def hostValueB (s : Bytes) : Bool :=
  match scanHostPort s with
  | some (_, _, []) => true
  | _ => false

theorem hostValueB_iff (s : Bytes) : hostValueB s = true ↔ hostValue s := by
  sorry

/-! ## authority -/

def authorityValidB (a : Authority) : Bool :=
  a.userinfo.all userinfoB && hostB a.host && a.port.all portB

theorem authorityValidB_iff (a : Authority) : authorityValidB a = true ↔ a.Valid := by
  sorry

/-- What may follow an authority inside a URI: the end, "/" or "?". -/
def isAuthEnd : Bytes → Bool
  | [] => true
  | x :: _ => x == bSlash || x == bQuestion

/-- authority at the front, up to the end, a "/" or a "?", and what follows it.

The octets before an "@" are userinfo, and until the "@" is seen they read as a
reg-name and a port as well. So the scanner reads `host [ ":" port ]` first. If
the authority ends there, that was the host. Otherwise it reads on to the "@":
what it has read was the start of the userinfo, and `host [ ":" port ]` follows
the "@". An IP-literal is never userinfo ("[" is not a userinfo octet). -/
def scanAuthority (s : Bytes) : Option (Authority × Bytes) :=
  match scanHostPort s with
  | none => none
  | some (h, p, rest) =>
    if isAuthEnd rest then some (⟨none, h, p⟩, rest)
    else if startsBracket s then none
    else
      match spanPct isUserChar rest with
      | some (u, c :: r2) =>
        if c == bAt then
          match scanHostPort r2 with
          | some (h2, p2, rest2) =>
            if isAuthEnd rest2 then some (⟨some (h ++ portTail p ++ u), h2, p2⟩, rest2) else none
          | none => none
        else none
      | _ => none

/-- authority = [ userinfo "@" ] host [ ":" port ] (RFC 3986 3.2). -/
def parseAuthority (s : Bytes) : Option Authority :=
  match scanAuthority s with
  | some (a, []) => some a
  | _ => none

theorem parseAuthority_iff (s : Bytes) (a : Authority) :
    parseAuthority s = some a ↔ a.Valid ∧ a.render = s := by
  sorry

/-! ## absolute-URI -/

def absUriValidB (u : AbsUri) : Bool :=
  schemeB u.scheme &&
    (match u.authority with
     | some a => authorityValidB a && pathAbemptyB u.path
     | none => pathAbsoluteB u.path || pathRootlessB u.path || u.path.isEmpty) &&
    u.query.all queryB

theorem absUriValidB_iff (u : AbsUri) : absUriValidB u = true ↔ u.Valid := by
  sorry

/-- `[ "?" query ]` as it is written. -/
def queryTail : Option Bytes → Bytes
  | some q => bQuestion :: q
  | none => []

/-- A path and `[ "?" query ]` to the end of the input: the longest run of path
octets, then nothing or a "?" and a query. The first "?" starts the query. -/
def scanPathQuery (s : Bytes) : Option (Bytes × Option Bytes) :=
  match spanPct isPathChar s with
  | some (p, []) => some (p, none)
  | some (p, c :: q) => if c == bQuestion && queryB q then some (p, some q) else none
  | none => none

/-- What follows a leading "//". -/
def afterSlashes : Bytes → Option Bytes
  | a :: b :: r => if a == bSlash && b == bSlash then some r else none
  | _ => none

/-- absolute-URI = scheme ":" hier-part [ "?" query ] (RFC 3986 4.3), with
hier-part = "//" authority path-abempty / path-absolute / path-rootless /
path-empty. The scheme ends at the first ":"; "//" after it starts an authority,
never a path. -/
def parseAbsUri (s : Bytes) : Option AbsUri :=
  match s with
  | [] => none
  | x :: r =>
    if isAlpha x then
      match r.dropWhile isSchemeChar with
      | [] => none
      | c :: r1 =>
        if c == bColon then
          match afterSlashes r1 with
          | some r2 =>
            match scanAuthority r2 with
            | some (a, r3) =>
              (scanPathQuery r3).map
                (fun pq => ⟨x :: r.takeWhile isSchemeChar, some a, pq.1, pq.2⟩)
            | none => none
          | none =>
            (scanPathQuery r1).map (fun pq => ⟨x :: r.takeWhile isSchemeChar, none, pq.1, pq.2⟩)
        else none
    else none

theorem parseAbsUri_iff (s : Bytes) (u : AbsUri) :
    parseAbsUri s = some u ↔ u.Valid ∧ u.render = s := by
  sorry

/-! ## request-target -/

def targetValidB : Target → Bool
  | .origin p q => absolutePathB p && q.all queryB
  | .absolute u => absUriValidB u
  | .authority h p => hostB h && portB p
  | .asterisk => true

theorem targetValidB_iff (t : Target) : targetValidB t = true ↔ t.Valid := by
  sorry

/-- The request-target for a request with this method (RFC 9112 3.2): authority-form
only for CONNECT, asterisk-form only for OPTIONS. Otherwise a target that begins
with "/" is origin-form, and any other is absolute-form. -/
def parseTarget (method : Bytes) (s : Bytes) : Option Target :=
  if method == str "CONNECT" then
    match scanHostPort s with
    | some (h, some p, []) => some (.authority h p)
    | _ => none
  else
    match s with
    | [] => none
    | x :: r =>
      if x == bSlash then (scanPathQuery s).map (fun pq => .origin pq.1 pq.2)
      else if x == bStar && r.isEmpty then
        if method == str "OPTIONS" then some .asterisk else none
      else (parseAbsUri s).map .absolute

theorem parseTarget_iff (method s : Bytes) (t : Target) :
    parseTarget method s = some t ↔ t.Valid ∧ t.fitsMethod method ∧ t.render = s := by
  sorry

/-! ## request-line -/

/-- An octet of a request-target word: neither SP, which ends the word, nor CR,
which no start-line element holds (RFC 9112 2.2). -/
def isTargetOctet (x : Byte) : Bool := x != bSP && x != bCR

/-- The three words of a request-line whose target need not be a valid URI (for the
length checks of RFC 9112 3): a token, SP, octets other than SP and CR, SP, and an
HTTP-version to the end. -/
def parseRequestWords (raw : Bytes) : Option (Bytes × Bytes × Version) :=
  match raw.dropWhile isTchar with
  | [] => none
  | c1 :: r1 =>
    match r1.dropWhile isTargetOctet with
    | [] => none
    | c2 :: r2 =>
      match parseVersion r2 with
      | none => none
      | some v =>
        if c1 == bSP && c2 == bSP && !(raw.takeWhile isTchar).isEmpty &&
            !(r1.takeWhile isTargetOctet).isEmpty then
          some (raw.takeWhile isTchar, r1.takeWhile isTargetOctet, v)
        else none

theorem parseRequestWords_iff (raw m t : Bytes) (v : Version) :
    parseRequestWords raw = some (m, t, v) ↔
      token m ∧ t ≠ [] ∧ v.Valid ∧ t.all (fun x => x != bSP) = true ∧ bCR ∉ t ∧
        raw = m ++ [bSP] ++ t ++ [bSP] ++ v.render := by
  sorry

/-- request-line = method SP request-target SP HTTP-version, read strictly: the method is
the octets before the first SP, the version the last eight octets after the last SP. -/
def parseRequestLine (raw : Bytes) : Option RequestLine :=
  match parseRequestWords raw with
  | none => none
  | some (m, t, v) => (parseTarget m t).map (fun tg => ⟨m, tg, v⟩)

theorem parseRequestLine_iff (raw : Bytes) (rl : RequestLine) :
    parseRequestLine raw = some rl ↔ rl.Valid ∧ rl.render = raw := by
  sorry

/-- Under strict start-line parsing the spec's relations are these functions. -/
theorem recvRequestLine_iff (ch : Choices) (hcr : ch.bareCR = .reject)
    (hl : ch.lenientStartLine = false) (raw : Bytes) (rl : RequestLine) :
    RecvRequestLine ch raw rl ↔ parseRequestLine raw = some rl := by
  sorry

theorem recvRequestWords_iff (ch : Choices) (hcr : ch.bareCR = .reject)
    (hl : ch.lenientStartLine = false) (raw m t : Bytes) (v : Version) :
    RecvRequestWords ch raw m t v ↔ parseRequestWords raw = some (m, t, v) := by
  sorry

/-- A valid request-line reads as three words. -/
theorem recvRequestLine_words (ch : Choices) (raw : Bytes) (rl : RequestLine)
    (h : RecvRequestLine ch raw rl) (hl : ch.lenientStartLine = false) :
    RecvRequestWords ch raw rl.method rl.target.render rl.version := by
  sorry

/-! ## Checks -/

/-- RFC 9112 3.2.1 -/
example : parseTarget (str "GET") (str "/where?q=now") =
    some (.origin (str "/where") (some (str "q=now"))) := by decide
/-- RFC 9112 3.2.2 -/
example : parseTarget (str "GET") (str "http://www.example.org/pub/WWW/TheProject.html") =
    some (.absolute ⟨str "http", some ⟨none, str "www.example.org", none⟩,
      str "/pub/WWW/TheProject.html", none⟩) := by decide
/-- RFC 9112 3.2.3 -/
example : parseTarget (str "CONNECT") (str "www.example.com:80") =
    some (.authority (str "www.example.com") (str "80")) := by decide
/-- The same octets with another method are absolute-form. -/
example : parseTarget (str "GET") (str "www.example.com:80") =
    some (.absolute ⟨str "www.example.com", none, str "80", none⟩) := by decide
/-- RFC 9112 3.2.4 -/
example : parseTarget (str "OPTIONS") (str "*") = some .asterisk := by decide
example : parseTarget (str "GET") (str "*") = none := by decide
example : parseTarget (str "CONNECT") (str "/") = none := by decide
example : parseTarget (str "CONNECT") (str "[::1]:8080") =
    some (.authority (str "[::1]") (str "8080")) := by decide
example : parseTarget (str "CONNECT") (str "[2001:db8::7]:1") =
    some (.authority (str "[2001:db8::7]") (str "1")) := by decide
example : parseTarget (str "CONNECT") (str "[1:2:3:4:5:6:7:8:9]:1") = none := by decide
example : parseTarget (str "GET") (str "/a%4") = none := by decide
example : parseTarget (str "GET") (str "/a%zz") = none := by decide
example : parseTarget (str "GET") (str "/a b") = none := by decide
example : hostValueB (str "[::1]:8080") = true := by decide
example : hostValueB (str "[::ffff:192.0.2.1]") = true := by decide
example : hostValueB (str "[v1.x]") = true := by decide
example : hostValueB (str "[::1::2]") = false := by decide
example : hostValueB (str "256.1.1.1") = true := by decide
example : hostValueB (str "a:b") = false := by decide
example : parseAuthority (str "u:p@[::1]:80") =
    some ⟨some (str "u:p"), str "[::1]", some (str "80")⟩ := by decide
example : parseAuthority (str "h:80") = some ⟨none, str "h", some (str "80")⟩ := by decide
example : parseAuthority (str "a@b@c") = none := by decide
example : parseAbsUri (str "s://u@h:1/p?q") =
    some ⟨str "s", some ⟨some (str "u"), str "h", some (str "1")⟩, str "/p",
      some (str "q")⟩ := by decide
example : parseRequestLine (str "GET /where?q=now HTTP/1.1") =
    some ⟨str "GET", .origin (str "/where") (some (str "q=now")), http11⟩ := by decide
example : parseRequestLine (str "OPTIONS * HTTP/1.1") =
    some ⟨str "OPTIONS", .asterisk, http11⟩ := by decide
example : parseRequestLine (str "GET  / HTTP/1.1") = none := by decide
example : parseRequestLine (str "GET / HTTP/1.1 ") = none := by decide
example : parseRequestLine (str "GET / http/1.1") = none := by decide
example : parseRequestWords (str "GET /a%4 HTTP/1.1") =
    some (str "GET", str "/a%4", http11) := by decide

end Http1Spec.Ref
