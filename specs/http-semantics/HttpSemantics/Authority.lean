import HttpSemantics.Framing

namespace HttpSemantics

/-- RFC 3986 sections 2.1 and 6.2.2: the numeric value of a checked HEXDIG. -/
def hexValue (b : Byte) : Nat :=
  if digit b then b.val - 48 else if upper b then b.val - 55 else b.val - 87
/-- RFC 3986 section 6.2.2: decode percent-encoded unreserved host octets;
other escape sequences compare with folded hex digits. Invalid escapes remain
invalid under `host`, not silently repaired by normalization. -/
def percentNormalize : Bytes → Bytes
  | a :: b :: c :: rest =>
    if a.val == 37 && hexdig b && hexdig c then
      let decoded := Wire.byte (16 * hexValue b + hexValue c)
      if unreserved decoded then decoded :: percentNormalize rest
      else a :: lowerByte b :: lowerByte c :: percentNormalize rest
    else a :: percentNormalize (b :: c :: rest)
  | rest => rest
/-- RFC 3986 section 3.2.2: hexadecimal value of a checked h16. -/
def hexWord (bs : Bytes) : Nat := bs.foldl (fun n b => 16 * n + hexValue b) 0
/-- RFC 3986 section 3.2.2: an embedded IPv4 tail is two sixteen-bit words. -/
def ipv4Words (bs : Bytes) : Option (List Nat) :=
  if ipv4 bs then
    match (bs.splitOn (Wire.byte 46)).mapM decimal with
    | some [a, b, c, d] => some [256 * a + b, 256 * c + d]
    | _ => none
  else none
/-- RFC 3986 section 3.2.2: one side of an IPv6 compression marker, as words. -/
def ipv6SideWords (last : Bool) (bs : Bytes) : Option (List Nat) :=
  if bs.isEmpty then some [] else
    let parts := bs.splitOn (Wire.byte 58)
    match parts.getLast? with
    | some p =>
      if last && ipv4 p && parts.dropLast.all h16 then
        (ipv4Words p).map (fun tail => parts.dropLast.map hexWord ++ tail)
      else if parts.all h16 then some (parts.map hexWord) else none
    | none => none
/-- RFC 3986 sections 3.2.2 and 6.2: equivalent IPv6 spellings have one
eight-word value; compression always represents at least one zero word. -/
def ipv6Words (bs : Bytes) : Option (List Nat) :=
  match doubleColon bs with
  | none => (ipv6SideWords true bs).filter (fun words => words.length == 8)
  | some (left, right) =>
    match ipv6SideWords false left, ipv6SideWords true right with
    | some a, some b => if a.length + b.length < 8 then
        some (a ++ List.replicate (8 - a.length - b.length) 0 ++ b) else none
    | _, _ => none
/-- RFC 3986 sections 3.2.2 and 6.2: host comparison distinguishes address
values from registered names and future literal syntax. -/
inductive HostKey where
  | name (bytes : Bytes)
  | ipv6 (words : List Nat)
  | future (bytes : Bytes)
  deriving DecidableEq, Repr
/-- RFC 3986 sections 3.2.2 and 6.2.2: case/percent normalization for names
and value normalization for IPv6, including embedded IPv4. -/
def hostKey (bs : Bytes) : Option HostKey :=
  if !host bs then none else
    match bs with
    | b :: rest => if b.val == 91 then
        if ipvFuture rest.dropLast then some (.future (lower rest.dropLast))
        else (ipv6Words rest.dropLast).map .ipv6
      else some (.name (lower (percentNormalize bs)))
    | [] => some (.name [])
/-- RFC 3986 section 6.2.3; RFC 9110 sections 4.2.1 to 4.2.3: scheme-based
authority comparison removes empty/default HTTP(S) ports and folds only the host.
Userinfo is not legal in HTTP(S) target authority. This key is for host/port
authorities, not a general normalization algorithm for arbitrary scheme userinfo. -/
def authorityKey (scheme authority : Bytes) : Option (HostKey × Option Nat) := do
  let (h, port) ← hostPort authority
  let key ← hostKey h
  let p ← match port with
    | none | some [] => some none
    | some raw => (decimal raw).map some
  let defaultPort := (sameName scheme (ascii "http") && p == some 80) ||
    (sameName scheme (ascii "https") && p == some 443)
  return (key, if defaultPort then none else p)
/-- RFC 9113 section 8.3.1; RFC 3986 section 6.2.3: scheme-normalized
authority comparison, also suitable as an origin server's permitted choice. -/
def SameAuthority (s a b : Bytes) : Prop :=
  ∃ key, authorityKey s a = some key ∧ authorityKey s b = some key
/-- RFC 9113 section 8.3.1: when authority exists, Host cannot override it. -/
def targetAuthority (fs : List Field) : Option Bytes :=
  match evaluatedValues fs (ascii ":authority") with
  | [] => (evaluatedValues fs (ascii "host")).head?
  | first :: _ => some first
/-- RFC 9113 section 8.3.1: direct and forwarded requests convey the original
target's authority information, or omit authority if there is none. CONNECT's
method-specific authority requirement is handled by `requestPseudo`. -/
def AuthorityConveyed (original : Option Bytes) (fs : List Field) : Prop :=
  evaluatedValues fs (ascii ":authority") = original.toList
/-- RFC 9113 section 8.3.1; RFC 9114 section 4.3.1: conversion to HTTP/1
replaces Host for HTTP/2; HTTP/3 mandates filling an absent Host. When the target
changes, the intermediary constructs the new target's Host in its own wire spec.
RFC 9110 section 5.5: a field value excludes surrounding whitespace, so the
duty covers every :authority value a Host field can carry (`trim a = a`). One with
surrounding whitespace is malformed (RFC 9113 sections 8.1.1 and 8.2.1; RFC 9114
section 4.1.2, invalid pseudo-header value) and is never forwarded. -/
def HostFromAuthority (v : Version) (fs out : List Field) (targetChanged : Bool) : Prop :=
  targetChanged = false → ∀ a, evaluatedValues fs (ascii ":authority") = [a] → trim a = a →
    (v = .http2 ∨ evaluatedValues fs (ascii "host") = [] →
      evaluatedValues out (ascii "host") = [a])
/-- RFC 9113 section 8.3.1; RFC 9114 section 4.3.1: how request control data
was obtained. Method-specific HTTP/1 translation is not the same as direct creation. -/
inductive RequestSource where
  | direct | forwarded | http1MethodSpecific
  deriving DecidableEq, Repr
/-- RFC 9110 sections 6.2 and 7.1: target control data, supplied by the URI
owner. `authority` is the effective target URI authority. `source` records whether
the original HTTP/1 request-target had a method-specific form without an authority
component; in that case Host, not :authority, conveys the effective authority.
Empty paths and their required spelling are distinguished. -/
structure TargetControl where
  method : Bytes
  scheme : Bytes
  authority : Option Bytes
  pathQuery : Bytes
  source : RequestSource
  deriving DecidableEq, Repr
/-- RFC 9113 section 8.3.1; RFC 9114 section 4.3.1: required target path spelling. -/
def targetPath (target : TargetControl) : Bytes :=
  if (splitFirst (Wire.byte 63) target.pathQuery).1.isEmpty && httpScheme target.scheme then
    if target.method == ascii "OPTIONS" then ascii "*" else ascii "/" ++ target.pathQuery
  else target.pathQuery
/-- RFC 9114 section 4.3.1: absence of authority in the actual target URI,
including schemes with optional authority, forbids both authority fields. The
presence of Host alone does not imply that the target URI lacked authority. -/
def TargetAuthorityOmitted (v : Version) (original : Option Bytes) (fs : List Field) : Prop :=
  v = .http3 → original = none →
    evaluatedValues fs (ascii ":authority") = [] ∧ evaluatedValues fs (ascii "host") = []
/-- RFC 9113 section 8.3.1; RFC 9114 sections 4.3.1 and 4.4: control fields
are generated from source control data, never invented from a competing Host.
HTTP/3 direct authority use is SHOULD, and remains a choice. For HTTP/2, a Host
that identifies the same normalized authority is not rejected merely for casing,
percent encoding, IPv6 compression or default-port spelling. The matching duty
applies to direct client generation; intermediaries may retain a different Host. -/
def RequestControlSent (v : Version) (otherMandatory : Bytes → Bool)
    (target : TargetControl) (fs : List Field) : Prop :=
  requestPseudo v otherMandatory fs = true ∧
  (httpScheme target.scheme = true →
    ∃ a, target.authority = some a ∧ authority a = true ∧ a.contains (Wire.byte 64) = false ∧
      (hostPort a).any (fun hp => !hp.1.isEmpty) = true) ∧
  evaluatedValues fs (ascii ":method") = [target.method] ∧
  (if target.method = ascii "CONNECT" then
    ∃ a, target.authority = some a ∧ evaluatedValues fs (ascii ":authority") = [a]
   else
    evaluatedValues fs (ascii ":scheme") = [target.scheme] ∧
    evaluatedValues fs (ascii ":path") = [targetPath target] ∧
    (v = .http2 → AuthorityConveyed
      (if target.source = .http1MethodSpecific then none else target.authority) fs) ∧
    (v = .http3 → target.source = .http1MethodSpecific →
      evaluatedValues fs (ascii ":authority") = []) ∧
    (v = .http3 → target.source ≠ .http1MethodSpecific →
      ∀ a ∈ evaluatedValues fs (ascii ":authority"), target.authority = some a) ∧
    TargetAuthorityOmitted v target.authority fs ∧
    (evaluatedValues fs (ascii ":authority") = [] →
      evaluatedValues fs (ascii "host") = target.authority.toList)) ∧
  (v = .http2 → target.source = .direct → ∀ a ∈ evaluatedValues fs (ascii ":authority"),
    ∀ h ∈ evaluatedValues fs (ascii "host"), SameAuthority target.scheme a h)

end HttpSemantics
