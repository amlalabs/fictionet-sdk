module

public import WirePrelude

@[expose] public section

/-!
# Shared domain names

MUST table. Rules without uppercase keywords in the original RFC are also
included when they constrain this interface.

| Source | Rule | Definition |
| --- | --- | --- |
| RFC 1035 sections 2.3.4, 3.1; RFC 2181 section 11 | Ordinary labels contain any octets, have length 1 through 63; the terminating root is empty; the expanded name occupies at most 255 octets | `labelValid`, `wireLength`, `nameValid`, `uncompressed` |
| RFC 1035 sections 2.3.1, 2.3.3, 3.1; RFC 4343 sections 2, 3 | Compare labels in order; only ASCII letter case is insignificant, independently of CLASS | `foldCase`, `caseEqual`, `sameName` |
| RFC 4343 sections 4, 4.1 | Direct output preserves case; compression can refer to a case-equivalent suffix | `uncompressed`, `OutputCase` |
| RFC 4343 section 4.2 | Preserve new input labels; existing nodes may retain old or new case or separate copies | `InputCase` |
| RFC 1035 section 2.3.1 | Preferred labels start with a letter, end with a letter or digit, contain only letters, digits and hyphens; space is the grammar's empty alternative | `preferredLabel`, `preferredName` |
| RFC 1123 section 2.1 | Host software accepts a digit as a label's first character and supports valid hostnames through at least 63 characters; DNS wire limits still apply | `hostLabel`, `hostName` |
| RFC 1123 section 2.1 | Check a host string for the dotted-decimal form before looking it up in the DNS; a string of that form is never looked up as a name | `dottedDecimalForm`, `hostIdentity`, `hostIdentity_name_not_dotted`, `hostIdentity_address` |
| RFC 6066 section 3 | HostName is a nonempty ASCII DNS hostname, without trailing dot or literal IPv4/IPv6; A-labels are accepted | `sniHostName` |
| RFC 6066 section 3 | Name payloads have a two-octet length, HostName is nonempty, list occupies 1 through 65535 octets, types do not repeat | `ServerName`, `sniListValid` |
| RFC 5280 section 4.2.1.6 | A DNS identity is stored as dNSName, IA5String preferred syntax updated by RFC 1123; space and DNS-encoded mailboxes are forbidden | `DnsIdentity`, `SanEncoding`, `certificateDnsName` |
| RFC 5280 section 4.2.1.6 | Wildcard semantics belong to the application | `StarExpansion`, `certificateDnsName` |
| RFC 6125 sections 6.4, 6.4.1 | Every reference label matches by case-insensitive ASCII comparison | `dnsIdMatch` |
| RFC 6125 section 6.4.2; RFC 5280 section 7.2 | Convert U-labels before this ASCII interface; compare A-labels case-insensitively | `AsciiBoundary`, `dnsIdMatch` |
| RFC 6125 section 6.4.3 | Wildcards and partial wildcards are optional; positional and A-label recommendations are explicit choices | `WildcardPolicy`, `WildcardPosition`, `dnsIdMatch` |
| RFC 6125 section 6.4.4 | Never use CN fallback when any DNS-ID, SRV-ID or URI-ID is present, or a supported application-specific identifier is present; otherwise fallback is optional and uses the same matching rules | `PresentedIdentifiers`, `prohibitsCommonNameFallback`, `commonNameMatch` |
| RFC 9110 sections 4.1, 7.2; RFC 3986 sections 3.2.2, 3.2.3 | Host is uri-host with optional colon and decimal port; no userinfo; reg-name is broader than a DNS hostname | `regName`, `uriHost`, `httpHost` |
| RFC 9110 sections 4.2.1, 4.2.2 | An http/https URI cannot have an empty host | `httpUriHost` |
| RFC 3986 sections 3.2.2, 6.2.2 | Host case is insignificant; optional percent normalization decodes only unreserved octets | `RegNameComparison`, `sameRegName` |

INTERFACE. Labels are `Wire.Bytes`, names are lists of labels in wire order,
and the root is implicit. DNS compression decoding precedes this interface.
Textual hostnames use literal ASCII dots; DNS master-file escaping is outside
this interface. A label containing an octet 46 is still one DNS wire label.
IDNA conversion and validation are an upstream obligation, not Unicode case
folding here. `AsciiBoundary` states the boundary without supplying an IDNA
algorithm or an axiom. A caller must not treat ASCII LDH syntax as proof that
an A-label is valid Punycode.

`Inputs` supplies the actual translated argument types and conversion-only
views. Obligations quantify over every such input, including malformed
protocol data; they do not require a machine slice for an unrepresentable
unbounded mathematical list. The closing proof must instantiate these types
with the real translated types and audit the views as structural conversions.
An empty surrogate input type or a view that validates, normalizes, parses or
discards input is not a conversion and cannot establish refinement.
`Implementation` exposes total observations as `Option`: `none` represents
failure, including panic or divergence in a translated implementation.
`Conforms` at the end requires `some` with the specified result on every
input, including malformed inputs, for the implementation's selected
`Choices`. Optional RFC features are policy selections, not a requirement to
implement every selectable policy. Conversion from a translation must only
convert bytes, lists, options and booleans. No Rust implementation or proof
over a translation is supplied by this spec package.

TLS handshake behavior, extension placement and alerts, HTTP field counts,
Host forwarding/routing, origin/default-port equivalence, certificate paths,
mailbox syntax, SRV/URI service-type checks, and DNS wildcard synthesis belong
to their owning specs. `commonNameMatch` is only the DNS-shaped CN fallback.
Its `PresentedIdentifiers` argument records DNS-ID, SRV-ID and URI-ID presence
regardless of client support or a successful match. Only application-specific
identifiers are filtered by client support. The certificate owner supplies
these presence facts; absence of a supported match does not imply absence
of a presented identifier.
`httpHost` specifies a field value after field whitespace has been removed;
`httpUriHost` adds the URI rule, so an empty Host value remains expressible.
The requested certificate profile is RFC 6125, not its later replacement.
-/

namespace DomainNames

open Wire

/-- RFC 1035 section 2.3.2: the shared wire octet. -/
abbrev Byte := Wire.Byte

/-- RFC 1035 section 3.1: an ordinary label is an octet string. -/
abbrev Label := Bytes

/-- RFC 1035 section 3.1: labels in order, with the final root implicit. -/
abbrev Name := List Label

/-- RFC 1035 sections 2.3.4 and 3.1: non-root label length. -/
def labelValid (l : Label) : Bool := 1 ≤ l.length && l.length ≤ 63

/-- RFC 1035 section 3.1: length octets and the final zero count too. -/
def wireLength (n : Name) : Nat := (n.map (fun l => l.length + 1)).sum + 1

/-- RFC 1035 sections 2.3.4 and 3.1; RFC 2181 section 11: no content restriction. -/
def nameValid (n : Name) : Bool := n.all labelValid && wireLength n ≤ 255

/-- RFC 1035 section 3.1; RFC 4343 section 4.1: direct output keeps every octet.
Only valid names are encodable; invalid names never silently truncate lengths. -/
def uncompressed (n : Name) : Option Bytes :=
  if nameValid n then
    some ((n.map (fun l => byte l.length :: l)).flatten ++ [byte 0])
  else none

/-- RFC 4343 sections 2 and 3.1: fold only the ASCII uppercase letters. -/
def foldCase (b : Byte) : Byte :=
  if 65 ≤ b.val ∧ b.val ≤ 90 then byte (b.val + 32) else b

/-- RFC 4343 section 3.1: comparison key, never a replacement for stored case. -/
def canonical (s : Bytes) : Bytes := s.map foldCase

/-- RFC 4343 sections 2 and 3.1: nonletters, including high octets, match exactly. -/
def caseEqual (a b : Bytes) : Bool := canonical a == canonical b

/-- RFC 1035 section 3.1: compare every label, preserving label boundaries. -/
def sameName (a b : Name) : Bool := a.map canonical == b.map canonical

/-- RFC 4343 section 4.1: direct labels keep case; a compressed tail can differ.
The compression owner proves its pointer resolves to `emitted.drop direct`. -/
def OutputCase (direct : Nat) (stored emitted : Name) : Prop :=
  direct ≤ stored.length ∧ direct ≤ emitted.length ∧
    stored.take direct = emitted.take direct ∧
    sameName (stored.drop direct) (emitted.drop direct) = true

/-- RFC 4343 section 4.2: a new node keeps input case; an existing node may
keep its old spelling, its incoming spelling, or both as separate copies. -/
def InputCase (old : Option Label) (incoming : Label) (stored : List Label) : Prop :=
  match old with
  | none => stored = [incoming]
  | some previous => caseEqual previous incoming = true ∧
      (stored = [previous] ∨ stored = [incoming] ∨ stored = [previous, incoming])

/-- RFC 1035 section 2.3.1: ASCII letters. -/
def letter (b : Byte) : Bool :=
  (65 ≤ b.val && b.val ≤ 90) || (97 ≤ b.val && b.val ≤ 122)

/-- RFC 1035 section 2.3.1: ASCII digits. -/
def digit (b : Byte) : Bool := 48 ≤ b.val && b.val ≤ 57

/-- RFC 1035 section 2.3.1: letters and digits. -/
def alnum (b : Byte) : Bool := letter b || digit b

/-- RFC 1123 section 2.1: preferred host label with a digit permitted first. -/
def hostLabel (l : Label) : Bool :=
  labelValid l && l.all (fun b => alnum b || b.val == 45) &&
    l.head?.any alnum && l.getLast?.any alnum

/-- RFC 1035 section 2.3.1: the original preferred label starts with a letter. -/
def preferredLabel (l : Label) : Bool := hostLabel l && l.head?.any letter

/-- RFC 1035 section 2.3.1: dots separate labels, including empty pieces. -/
def labels (s : Bytes) : Name :=
  s.foldr (fun b acc =>
    if b.val == 46 then [] :: acc else
      match acc with
      | [] => [[b]]
      | l :: ls => (b :: l) :: ls) [[]]

/-- RFC 1035 section 2.3.1: nonempty preferred subdomain plus the space alternative. -/
def preferredName (s : Bytes) : Bool :=
  s == [byte 32] || (nameValid (labels s) && (labels s).all preferredLabel)

/-- RFC 1123 section 2.1; RFC 1035 section 3.1: ASCII dotted hostname without root dot. -/
def hostName (s : Bytes) : Bool :=
  nameValid (labels s) && (labels s).all hostLabel

/-- RFC 1034 section 3.1: one final dot is the absolute-name marker. -/
def absoluteHostName (s : Bytes) : Bool :=
  hostName (if s.getLast? == some (byte 46) then s.dropLast else s)

/-- RFC 6066 section 3; RFC 1123 section 2.1: dotted decimal literal.
Leading zeros are accepted for excluding address spellings from SNI. -/
def dottedIPv4 (s : Bytes) : Bool :=
  let parts := labels s
  parts.length == 4 && parts.all (fun p =>
    !p.isEmpty && p.all digit &&
      p.foldl (fun acc b => acc * 10 + (b.val - 48)) 0 ≤ 255)

/-- RFC 6066 section 3: ASCII DNS hostname, no final dot or IP literal.
IPv6 colons and brackets are already excluded by `hostName`. -/
def sniHostName (s : Bytes) : Bool := hostName s && !dottedIPv4 s

/-- RFC 1123 section 2.1: the dotted-decimal form "#.#.#.#": four numbers
separated by dots, whatever their values. -/
def dottedDecimalForm (s : Bytes) : Bool :=
  let parts := labels s
  parts.length == 4 && parts.all (fun p => !p.isEmpty && p.all digit)

/-- RFC 1123 section 2.1: what the string a user entered for a host is. -/
inductive HostIdentity where
  /-- "(2) an IP address in dotted-decimal ("#.#.#.#") form". -/
  | address
  /-- "(1) a host domain name", to look up in the Domain Name System. -/
  | name
  /-- Neither: no address and no host name. -/
  | neither
  deriving DecidableEq, Repr

/-- RFC 1034 section 3.1: the name before the final dot of an absolute name. -/
def withoutRootDot (s : Bytes) : Bytes :=
  if s.getLast? == some (byte 46) then s.dropLast else s

/-- RFC 1123 section 2.1: "Whenever a user inputs the identity of an Internet
host, it SHOULD be possible to enter either (1) a host domain name or (2) an
IP address in dotted-decimal ("#.#.#.#") form. The host SHOULD check the
string syntactically for a dotted-decimal number before looking it up in
the Domain Name System." The check comes first and is on the form alone, "a
full syntactic check ... because a segment of a host domain name is now
allowed to begin with a digit and could legally be entirely numeric": a
string of the form #.#.#.# is an address when each number is at most 255
and nothing otherwise, and is never looked up, since "a valid host name can
never have the dotted-decimal form #.#.#.#". Any other string is a name to
look up when it is a host name, with or without the final dot of an
absolute name (RFC 1034 section 3.1); the name before that dot does not
have the dotted-decimal form either. -/
def hostIdentity (s : Bytes) : HostIdentity :=
  if dottedDecimalForm s then (if dottedIPv4 s then .address else .neither)
  else
    let host := withoutRootDot s
    if hostName host && !dottedDecimalForm host then .name else .neither

/-- RFC 1123 section 2.1: no string of the dotted-decimal form, with or
without the final dot of an absolute name, is looked up in the Domain Name
System, and what is looked up is a host name. -/
theorem hostIdentity_name_not_dotted {s : Bytes} (h : hostIdentity s = .name) :
    dottedDecimalForm s = false ∧ absoluteHostName s = true ∧
    dottedDecimalForm (withoutRootDot s) = false := by
  cases hform : dottedDecimalForm s with
  | true =>
    cases h4 : dottedIPv4 s <;> simp [hostIdentity, hform, h4] at h
  | false =>
    cases hhost : hostName (withoutRootDot s) with
    | false => simp [hostIdentity, hform, hhost] at h
    | true =>
      cases hdot : dottedDecimalForm (withoutRootDot s) with
      | true => simp [hostIdentity, hform, hhost, hdot] at h
      | false => exact ⟨rfl, hhost, rfl⟩

/-- RFC 1123 section 2.1: every dotted-decimal address is recognized as one
before any lookup. -/
theorem hostIdentity_address {s : Bytes} (h : dottedIPv4 s = true) :
    hostIdentity s = .address := by
  have hf : dottedDecimalForm s = true := by
    simp only [dottedIPv4, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    simp only [dottedDecimalForm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact ⟨h.1, fun p hp => (h.2 p hp).1⟩
  simp [hostIdentity, hf, h]

/-- RFC 6066 section 3: every name type has a two-octet length-prefixed payload. -/
structure ServerName where
  nameType : Byte
  payload : Bytes

/-- RFC 6066 section 3: future name types remain opaque; only host_name has
hostname syntax. TLS framing remains in the TLS protocol spec. -/
def sniListValid (ns : List ServerName) : Bool :=
  let size := (ns.map (fun n => 3 + n.payload.length)).sum
  1 ≤ size && size ≤ 65535 && (ns.map (fun n => n.nameType)).eraseDups.length == ns.length &&
    ns.all (fun n => n.payload.length ≤ 65535 &&
      (n.nameType.val != 0 || sniHostName n.payload))

/-- RFC 5280 section 4.2.1.6: the identity's meaning cannot be inferred
from its bytes; mailbox identities must not masquerade as DNS identities. -/
inductive DnsIdentity where
  | host
  | mailbox
  deriving DecidableEq

/-- RFC 5280 section 4.2.1.6: DNS identities use dNSName, never rfc822Name. -/
inductive SanEncoding where
  | dnsName
  | rfc822Name
  | other
  deriving DecidableEq

/-- RFC 5280 section 4.2.1.6: wildcard meaning is unspecified by PKIX.
This expansion relation is application vocabulary, not certificate matching. -/
inductive StarExpansion : Bytes → Bytes → Prop
  | nil : StarExpansion [] []
  | literal {c ps ns} : c ≠ byte 42 → StarExpansion ps ns →
      StarExpansion (c :: ps) (c :: ns)
  | star {ps ns run} : StarExpansion ps ns → StarExpansion (byte 42 :: ps) (run ++ ns)

/-- RFC 5280 section 4.2.1.6: an optional application-defined wildcard
pattern must have a hostname expansion; PKIX does not pick TLS matching rules. -/
def certificateDnsName (allowWildcard : Bool) (identity : DnsIdentity)
    (encoding : SanEncoding) (s : Bytes) : Prop :=
  identity = .host ∧ encoding = .dnsName ∧
    (hostName s = true ∨ (allowWildcard = true ∧ byte 42 ∈ s ∧
      ∃ expanded, StarExpansion s expanded ∧ hostName expanded = true))

/-- RFC 6125 section 6.4.2; RFC 5280 section 7.2: the IDNA owner supplies
the conversion relation and proves conversion before entering this package.
This interface neither interprets UTF-8 nor certifies an arbitrary LDH A-label. -/
def AsciiBoundary (converted : Bytes) : Prop := ∀ b ∈ converted, b.val < 128

/-- RFC 6125 section 6.4.3: MAY choices and exceptions to SHOULD restrictions.
False on the last three fields follows the RFC's recommendations. -/
structure WildcardPolicy where
  enabled : Bool
  partialLabel : Bool
  outsideLeftmost : Bool
  spanLabels : Bool
  insideALabel : Bool

/-- RFC 6125 section 6.4.3: a recommended whole-leftmost-label policy. -/
def wholeLeftmost : WildcardPolicy := ⟨true, false, false, false, false⟩

/-- RFC 6125 section 6.4.3: recognize an A-label prefix without decoding it. -/
def aLabel (l : Label) : Bool := canonical (l.take 4) == [byte 120, byte 110, byte 45, byte 45]

/-- RFC 6125 section 6.4.3: explicit placement, partial-label and IDNA choices.
`spanLabels` is applied by `dnsIdMatch`, not by expanding a wire DNS label. -/
def WildcardPosition (p : WildcardPolicy) (ls : Name) : Bool :=
  ls.zipIdx.all (fun (l, i) => !(l.contains (byte 42)) ||
    (p.enabled && (p.outsideLeftmost || i == 0) &&
      (p.partialLabel || l == [byte 42]) && (p.insideALabel || !aLabel l)))

/-- RFC 6125 sections 6.4.1 through 6.4.3: DNS identity matching on ASCII
names. Ordinary expansion stays in a label. The explicit span exception
allows a whole leftmost star to consume several nonempty reference labels.
Reference syntax excludes wildcards, empty labels, Unicode and root dots. -/
def dnsIdMatch (p : WildcardPolicy) (presented reference : Bytes) : Prop :=
  hostName reference = true ∧
    ((hostName presented = true ∧ caseEqual presented reference = true) ∨
      (nameValid (labels presented) = true ∧
        WildcardPosition p (labels presented) = true ∧ byte 42 ∈ presented ∧
        ((labels presented).Forall₂ (fun pat ref =>
          StarExpansion (canonical pat) (canonical ref)) (labels reference) ∨
          (p.enabled = true ∧ p.spanLabels = true ∧
            ∃ suffix leading, labels presented = [byte 42] :: suffix ∧
              leading ≠ [] ∧
              (labels reference).map canonical = leading.map canonical ++ suffix.map canonical))))

/-- RFC 6125 section 6.4.4: DNS, SRV and URI presence is independent of client
support. The final field records presence of any application-specific
identifier whose type the client supports, independently of a match. -/
structure PresentedIdentifiers where
  dnsId : Bool
  srvId : Bool
  uriId : Bool
  supportedApplicationId : Bool

/-- RFC 6125 section 6.4.4: any standard identifier or supported
application-specific identifier prohibits Common Name fallback. -/
def prohibitsCommonNameFallback (ids : PresentedIdentifiers) : Bool :=
  ids.dnsId || ids.srvId || ids.uriId || ids.supportedApplicationId

/-- RFC 6125 section 6.4.4: presence prohibits fallback even if none matches
or the standard identifier type is unsupported; otherwise fallback is optional
and the CN uses the identical DNS matcher. -/
def commonNameMatch (p : WildcardPolicy) (allowFallback : Bool) (ids : PresentedIdentifiers)
    (commonName reference : Bytes) : Prop :=
  allowFallback = true ∧ prohibitsCommonNameFallback ids = false ∧
    dnsIdMatch p commonName reference

/-- RFC 3986 section 2.1: hexadecimal digits. -/
def hex (b : Byte) : Bool := digit b ||
  (65 ≤ b.val && b.val ≤ 70) || (97 ≤ b.val && b.val ≤ 102)

/-- RFC 3986 section 2.3: unreserved URI octets. -/
def unreserved (b : Byte) : Bool := alnum b || [45, 46, 95, 126].contains b.val

/-- RFC 3986 section 2.2: URI sub-delimiters. -/
def subDelimiter (b : Byte) : Bool := [33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61].contains b.val

/-- RFC 3986 sections 2.1 and 3.2.2: reg-name allows percent triplets,
sub-delimiters and unreserved octets, with no DNS label or length restriction. -/
def regName : Bytes → Bool
  | [] => true
  | b :: rest =>
    if b.val == 37 then
      match rest with
      | a :: c :: tail => hex a && hex c && regName tail
      | _ => false
    else (unreserved b || subDelimiter b) && regName rest

/-- RFC 3986 section 3.2.2: URI decimal address octets exclude leading zeros. -/
def decOctet (s : Bytes) : Bool :=
  !s.isEmpty && s.length ≤ 3 && s.all digit &&
    (s.length == 1 || s.head? != some (byte 48)) &&
    s.foldl (fun n b => 10 * n + (b.val - 48)) 0 ≤ 255

/-- RFC 3986 section 3.2.2: dotted IPv4address. -/
def ipv4 (s : Bytes) : Bool := (labels s).length == 4 && (labels s).all decOctet

/-- RFC 3986 section 3.2.2: split a URI address at a delimiter. -/
def split (delimiter : Byte) (s : Bytes) : List Bytes :=
  s.foldr (fun b acc => if b == delimiter then [] :: acc else
    match acc with | [] => [[b]] | x :: xs => (b :: x) :: xs) [[]]

/-- RFC 3986 section 3.2.2: h16 is one through four hexadecimal digits. -/
def h16 (s : Bytes) : Bool := 1 ≤ s.length && s.length ≤ 4 && s.all hex

/-- RFC 3986 section 3.2.2: count h16 pieces, allowing a final IPv4 tail. -/
def ipv6Pieces (s : Bytes) (allowV4 : Bool) : Option Nat :=
  if s.isEmpty then some 0 else
    let gs := split (byte 58) s
    if allowV4 && gs.getLast?.any ipv4 && gs.dropLast.all h16 then some (gs.length + 1)
    else if gs.all h16 then some gs.length else none

/-- RFC 3986 section 3.2.2: locate the first double colon. -/
def doubleColon : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: rest =>
    match rest with
    | c :: tail =>
      if b.val == 58 && c.val == 58 then some ([], tail)
      else (doubleColon rest).map (fun lr => (b :: lr.1, lr.2))
    | [] => none

/-- RFC 3986 section 3.2.2: eight words, or one compression of at least one word. -/
def ipv6 (s : Bytes) : Bool :=
  match doubleColon s with
  | none => ipv6Pieces s true == some 8
  | some (l, r) =>
    match ipv6Pieces l false, ipv6Pieces r true with
    | some a, some b => a + b ≤ 7
    | _, _ => false

/-- RFC 3986 section 3.2.2: IPvFuture has a hexadecimal version and a nonempty tail. -/
def ipvFuture (s : Bytes) : Bool :=
  match s with
  | v :: rest =>
    let version := rest.takeWhile (fun b => b.val != 46)
    let tail := rest.drop (version.length + 1)
    (v.val == 86 || v.val == 118) && !version.isEmpty && version.all hex &&
      !tail.isEmpty && tail.all (fun b => unreserved b || subDelimiter b || b.val == 58)
  | [] => false

/-- RFC 3986 section 3.2.2: IP-literal is bracketed IPv6 or IPvFuture. -/
def ipLiteral (s : Bytes) : Bool :=
  s.head? == some (byte 91) && s.getLast? == some (byte 93) &&
    (ipv6 (s.drop 1).dropLast || ipvFuture (s.drop 1).dropLast)

/-- RFC 3986 section 3.2.2: every IPv4 spelling is also syntactically a reg-name.
Address interpretation uses first-match-wins in the address/URI owner. -/
def uriHost (s : Bytes) : Bool := regName s || ipLiteral s

/-- RFC 9110 section 7.2: Host = uri-host [ colon port ]; no userinfo. -/
def httpHost (s : Bytes) : Bool :=
  let host := if s.head? == some (byte 91) then
      s.takeWhile (fun b => b.val != 93) ++ [byte 93]
    else s.takeWhile (fun b => b.val != 58)
  let afterHost := s.drop host.length
  uriHost host && (afterHost.isEmpty ||
    (afterHost.head? == some (byte 58) && (afterHost.drop 1).all digit)) &&
    host.length ≤ s.length

/-- RFC 9110 sections 4.2.1 and 4.2.2: empty hosts are invalid in http/https URIs. -/
def httpUriHost (s : Bytes) : Bool := !s.isEmpty && uriHost s

/-- RFC 3986 section 6.2.2.2: percent normalization is optional. -/
inductive RegNameComparison where
  | caseOnly
  | percentNormalized

/-- RFC 3986 section 2.1: the value of a validated hexadecimal digit. -/
def hexValue (b : Byte) : Nat :=
  if digit b then b.val - 48 else (foldCase b).val - 87

/-- RFC 3986 section 6.2.2.2: decode unreserved octets only. Reserved
escapes keep their percent sign; their hex digits compare without case. -/
def percentKey : Bytes → Bytes
  | b :: a :: c :: tail =>
    if b.val == 37 && hex a && hex c then
      let decoded := byte (16 * hexValue a + hexValue c)
      if unreserved decoded then foldCase decoded :: percentKey tail
      else byte 37 :: foldCase a :: foldCase c :: percentKey tail
    else foldCase b :: percentKey (a :: c :: tail)
  | s => canonical s

/-- RFC 3986 sections 3.2.2 and 6.2.2: reg-name comparison, not DNS
resolution, address equivalence, port equivalence or trailing-dot removal. -/
def sameRegName (choice : RegNameComparison) (a b : Bytes) : Bool :=
  regName a && regName b &&
    match choice with
    | .caseOnly => caseEqual a b
    | .percentNormalized => percentKey a == percentKey b

/-! RFC examples and boundary checks. `text` is only a notation helper for
the ASCII examples; callers use `Wire.Bytes` directly. -/

/-- ASCII notation for the examples in RFC 1035 section 2.3.1 and RFC 6125 section 6.4. -/
def text (s : String) : Bytes := s.toList.map (fun c => byte c.toNat)

example : preferredName (text "A.ISI.EDU") = true ∧
    preferredName (text "XX.LCS.MIT.EDU") = true ∧
    preferredName (text "SRI-NIC.ARPA") = true := by decide +kernel

example : preferredLabel (text "3com") = false ∧ hostLabel (text "3com") = true ∧
    preferredName (text " ") = true ∧ hostName (text " ") = false := by decide +kernel

example : caseEqual (text "foo.example.net.") (text "Foo.ExamplE.net.") = true ∧
    caseEqual [byte 221] [byte 253] = false ∧
    sameName [[byte 97, byte 46, byte 98]] [[byte 97], [byte 98]] = false := by decide +kernel

example : nameValid [] = true ∧ uncompressed [] = some [byte 0] ∧
    labelValid [byte 0, byte 255] = true ∧ nameValid [[]] = false := by decide +kernel

example : labelValid (List.replicate 63 (byte 97)) = true ∧
    labelValid (List.replicate 64 (byte 97)) = false := by decide +kernel

example : hostName (List.replicate 63 (byte 97)) = true := by decide +kernel

example : nameValid [List.replicate 63 (byte 97), List.replicate 63 (byte 97),
      List.replicate 63 (byte 97), List.replicate 61 (byte 97)] = true ∧
    nameValid [List.replicate 63 (byte 97), List.replicate 63 (byte 97),
      List.replicate 63 (byte 97), List.replicate 62 (byte 97)] = false := by decide +kernel

example : sniHostName (text "example.com") = true ∧
    sniHostName (text "xn--bcher-kva.example") = true ∧
    sniHostName (text "example.com.") = false ∧ sniHostName (text "192.0.2.1") = false ∧
    sniHostName (text "[2001:db8::1]") = false ∧ sniHostName [] = false ∧
    sniHostName (text "-a.example") = false ∧ hostName (text "a..b") = false := by decide +kernel

example : sniListValid [⟨byte 0, text "example.com"⟩] = true ∧
    sniListValid [⟨byte 0, text "a"⟩, ⟨byte 0, text "b"⟩] = false ∧
    sniListValid [] = false := by decide +kernel

example : caseEqual (text "WWW.Example.Com") (text "www.example.com") = true := by decide +kernel

example : httpHost (text "www.example.org") = true ∧
    httpHost (text "[2001:db8::1]:443") = true ∧
    httpHost (text "a_b:80") = true ∧ httpHost (text "a%2Eb:") = true ∧
    httpHost [] = true ∧ httpUriHost [] = false ∧
    httpHost (text "user@example.org") = false ∧
    httpHost (text "example.org/path") = false ∧
    httpHost (text "[::1]junk") = false ∧ httpHost (text "[:::]") = false ∧
    regName (text "a%0") = false := by decide +kernel

example : ipv6 (text "::ffff:192.0.2.1") = true ∧
    ipv6 (text "192.0.2.1::") = false ∧
    ipLiteral (text "[v1.a:b]") = true ∧ ipLiteral (text "[v1.%41]") = false := by decide +kernel

example : sameRegName .percentNormalized (text "%65XAMPLE.org") (text "example.org") = true ∧
    sameRegName .percentNormalized (text "a%2Fb") (text "a/b") = false ∧
    sameRegName .caseOnly (text "%65xample.org") (text "example.org") = false := by decide +kernel

/-! Spec facts. These import no translation and do not claim implementation
refinement. A later implementation must discharge `Conforms` over Aeneas. -/

theorem caseEqual_refl (s : Bytes) : caseEqual s s = true := by
  simp [caseEqual]

theorem sameName_refl (n : Name) : sameName n n = true := by
  simp [sameName]

theorem StarExpansion.identity (s : Bytes) (h : byte 42 ∉ s) : StarExpansion s s := by
  induction s with
  | nil => exact .nil
  | cons c rest ih =>
    have hc : c ≠ byte 42 := by intro he; subst c; exact h (by simp)
    have hr : byte 42 ∉ rest := by intro hm; exact h (by simp [hm])
    exact .literal hc (ih hr)

/-- RFC 6125 section 6.4.3: the wildcard can consume an empty or nonempty
run, while the enclosing hostname check forbids empty reference labels. -/
theorem StarExpansion.single (leading suffix run : Bytes)
    (hp : byte 42 ∉ leading) (hs : byte 42 ∉ suffix) :
    StarExpansion (leading ++ byte 42 :: suffix) (leading ++ run ++ suffix) := by
  induction leading with
  | nil => exact .star (StarExpansion.identity suffix hs)
  | cons c rest ih =>
    have hc : c ≠ byte 42 := by intro he; subst c; exact hp (by simp)
    have hr : byte 42 ∉ rest := by intro hm; exact hp (by simp [hm])
    simpa only [List.cons_append] using StarExpansion.literal hc (ih hr)

example : WildcardPosition wholeLeftmost (labels (text "*.example.com")) = true ∧
    WildcardPosition wholeLeftmost (labels (text "bar.*.example.net")) = false ∧
    WildcardPosition wholeLeftmost (labels (text "baz*.example.net")) = false ∧
    WildcardPosition { wholeLeftmost with partialLabel := true }
      (labels (text "baz*.example.net")) = true ∧
    WildcardPosition { wholeLeftmost with partialLabel := true }
      (labels (text "xn--b*.example.net")) = false := by decide +kernel

example : StarExpansion (text "baz*") (text "baz1") :=
  StarExpansion.single (text "baz") [] (text "1") (by decide +kernel) (by decide +kernel)

example : StarExpansion (text "*baz") (text "foobaz") :=
  StarExpansion.single [] (text "baz") (text "foo") (by decide +kernel) (by decide +kernel)

example : StarExpansion (text "b*z") (text "buzz") :=
  StarExpansion.single (text "b") (text "z") (text "uz") (by decide +kernel) (by decide +kernel)

theorem wildcard_dnsId_example :
    dnsIdMatch wholeLeftmost (text "*.example.com") (text "foo.example.com") := by
  refine ⟨by decide +kernel,
    Or.inr ⟨by decide +kernel, by decide +kernel, by decide +kernel, Or.inl ?_⟩⟩
  have hp : labels (text "*.example.com") = [[byte 42], text "example", text "com"] := by
    decide +kernel
  have hr : labels (text "foo.example.com") = [text "foo", text "example", text "com"] := by
    decide +kernel
  rw [hp, hr]
  apply List.Forall₂.cons
  · have hs : canonical [byte 42] = [byte 42] := by decide +kernel
    rw [hs]
    simpa using (StarExpansion.star (run := canonical (text "foo")) .nil)
  · exact .cons (StarExpansion.identity _ (by decide +kernel))
      (.cons (StarExpansion.identity _ (by decide +kernel)) .nil)

theorem wildcard_does_not_span_labels :
    ¬ dnsIdMatch wholeLeftmost (text "*.example.com") (text "bar.foo.example.com") := by
  rintro ⟨_, h | ⟨_, _, _, h | h⟩⟩
  · have hf : hostName (text "*.example.com") = false := by decide +kernel
    rw [hf] at h
    simp at h
  · have hn := List.Forall₂.length_eq h
    have hf : (labels (text "*.example.com")).length = 3 ∧
        (labels (text "bar.foo.example.com")).length = 4 := by decide +kernel
    omega
  · have hf : wholeLeftmost.spanLabels = false := rfl
    simp [hf] at h

theorem oversized_wildcard_rejected (p : WildcardPolicy) (reference : Bytes) :
    ¬ dnsIdMatch p (List.replicate 64 (byte 42)) reference := by
  have hh : hostName (List.replicate 64 (byte 42)) = false := by decide +kernel
  have hn : nameValid (labels (List.replicate 64 (byte 42))) = false := by decide +kernel
  rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
  · exact Bool.false_ne_true (hh.symm.trans h)
  · exact Bool.false_ne_true (hn.symm.trans h)

theorem wildcard_does_not_match_parent :
    ¬ dnsIdMatch wholeLeftmost (text "*.example.com") (text "example.com") := by
  rintro ⟨_, h | ⟨_, _, _, h | h⟩⟩
  · have hf : hostName (text "*.example.com") = false := by decide +kernel
    rw [hf] at h
    simp at h
  · have hn := List.Forall₂.length_eq h
    have hf : (labels (text "*.example.com")).length = 3 ∧
        (labels (text "example.com")).length = 2 := by decide +kernel
    omega
  · have hf : wholeLeftmost.spanLabels = false := rfl
    simp [hf] at h

theorem no_commonName_with_dnsId (p : WildcardPolicy) (cn reference : Bytes)
    (allow srv uri app : Bool) :
    ¬ commonNameMatch p allow ⟨true, srv, uri, app⟩ cn reference := by
  simp [commonNameMatch, prohibitsCommonNameFallback]

theorem no_commonName_with_srvId (p : WildcardPolicy) (cn reference : Bytes)
    (allow dns uri app : Bool) :
    ¬ commonNameMatch p allow ⟨dns, true, uri, app⟩ cn reference := by
  simp [commonNameMatch, prohibitsCommonNameFallback]

theorem no_commonName_with_uriId (p : WildcardPolicy) (cn reference : Bytes)
    (allow dns srv app : Bool) :
    ¬ commonNameMatch p allow ⟨dns, srv, true, app⟩ cn reference := by
  simp [commonNameMatch, prohibitsCommonNameFallback]

theorem no_commonName_with_supported_applicationId (p : WildcardPolicy) (cn reference : Bytes)
    (allow dns srv uri : Bool) :
    ¬ commonNameMatch p allow ⟨dns, srv, uri, true⟩ cn reference := by
  simp [commonNameMatch, prohibitsCommonNameFallback]

theorem exact_dnsId_example :
    dnsIdMatch wholeLeftmost (text "WWW.Example.Com") (text "www.example.com") := by
  apply And.intro (by decide +kernel)
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩

/-- RFC 6125 section 6.4.4: even an unsupported SRV identifier blocks a
matching CN; no supported application-specific identifier is needed. -/
example : dnsIdMatch wholeLeftmost (text "WWW.Example.Com") (text "www.example.com") ∧
    ¬ commonNameMatch wholeLeftmost true ⟨false, true, false, false⟩
      (text "WWW.Example.Com") (text "www.example.com") := by
  exact ⟨exact_dnsId_example, no_commonName_with_srvId _ _ _ _ _ _ _⟩

/-- RFC 6125 section 6.4.4: absence of blocking identifiers permits the
configured fallback, including when only unsupported application types exist. -/
example : commonNameMatch wholeLeftmost true ⟨false, false, false, false⟩
    (text "WWW.Example.Com") (text "www.example.com") := by
  exact ⟨rfl, rfl, exact_dnsId_example⟩

example : ¬ commonNameMatch wholeLeftmost false ⟨false, false, false, false⟩
    (text "WWW.Example.Com") (text "www.example.com") := by
  simp [commonNameMatch]

#print axioms caseEqual_refl
#print axioms sameName_refl
#print axioms StarExpansion.identity
#print axioms StarExpansion.single
#print axioms wildcard_dnsId_example
#print axioms wildcard_does_not_span_labels
#print axioms oversized_wildcard_rejected
#print axioms wildcard_does_not_match_parent
#print axioms no_commonName_with_dnsId
#print axioms no_commonName_with_srvId
#print axioms no_commonName_with_uriId
#print axioms no_commonName_with_supported_applicationId
#print axioms exact_dnsId_example

/-! The implementation boundary. Each function returns `some` even when its
answer is false. Invalid inputs must not be represented as evaluation failure.
Returned names and bytes are converted values, never a second implementation. -/

/-- RFC 5280 section 4.2.1.6; RFC 6125 sections 6.4.3 and 6.4.4;
RFC 3986 section 6.2.2.2: the policy selected by a configured implementation.
The closing proof identifies these choices with the actual configuration. -/
structure Choices where
  wildcard : WildcardPolicy
  certificateWildcard : Bool
  commonNameFallback : Bool
  regNameComparison : RegNameComparison

/-- Representation boundary for the RFC rules in the MUST table. The views
only project stored octets, label boundaries and fields from actual translated
arguments. The implementation proof supplies these conversions explicitly. -/
structure Inputs where
  Octets : Type
  Names : Type
  ServerNames : Type
  octets : Octets → Bytes
  names : Names → Name
  serverNames : ServerNames → List ServerName

/-- RFC rules in the table: observations of the future translated helper. -/
structure Implementation (input : Inputs) where
  labelValid : input.Octets → Option Bool
  nameValid : input.Names → Option Bool
  uncompressed : input.Names → Option (Option Bytes)
  foldCase : Byte → Option Byte
  caseEqual : input.Octets → input.Octets → Option Bool
  sameName : input.Names → input.Names → Option Bool
  preferredLabel : input.Octets → Option Bool
  preferredName : input.Octets → Option Bool
  hostLabel : input.Octets → Option Bool
  hostName : input.Octets → Option Bool
  absoluteHostName : input.Octets → Option Bool
  sniHostName : input.Octets → Option Bool
  sniListValid : input.ServerNames → Option Bool
  certificateDnsName : DnsIdentity → SanEncoding → input.Octets → Option Bool
  dnsIdMatch : input.Octets → input.Octets → Option Bool
  commonNameMatch : PresentedIdentifiers → input.Octets → input.Octets → Option Bool
  regName : input.Octets → Option Bool
  uriHost : input.Octets → Option Bool
  httpHost : input.Octets → Option Bool
  httpUriHost : input.Octets → Option Bool
  sameRegName : input.Octets → input.Octets → Option Bool

/-- Every obligation is unconditional in its input. No validity or soundness
hypothesis hides protocol logic in conversion. Relational predicates require
both acceptance and rejection; a function that always rejects cannot conform.
RFC sources and scope for every field are given by the MUST table above. -/
structure Conforms (input : Inputs) (choices : Choices) (impl : Implementation input) : Prop where
  labelSyntax : ∀ l, impl.labelValid l = some (labelValid (input.octets l))
  nameSyntax : ∀ n, impl.nameValid n = some (nameValid (input.names n))
  directEncoding : ∀ n, impl.uncompressed n = some (uncompressed (input.names n))
  octetCase : ∀ b, impl.foldCase b = some (foldCase b)
  byteComparison : ∀ a b, impl.caseEqual a b = some (caseEqual (input.octets a) (input.octets b))
  labelComparison : ∀ a b, impl.sameName a b = some (sameName (input.names a) (input.names b))
  originalLabel : ∀ l, impl.preferredLabel l = some (preferredLabel (input.octets l))
  originalName : ∀ s, impl.preferredName s = some (preferredName (input.octets s))
  hostLabelSyntax : ∀ l, impl.hostLabel l = some (hostLabel (input.octets l))
  hostNameSyntax : ∀ s, impl.hostName s = some (hostName (input.octets s))
  absoluteNameSyntax : ∀ s, impl.absoluteHostName s = some (absoluteHostName (input.octets s))
  sniSyntax : ∀ s, impl.sniHostName s = some (sniHostName (input.octets s))
  sniListSyntax : ∀ ns, impl.sniListValid ns = some (sniListValid (input.serverNames ns))
  certificateSyntax : ∀ identity encoding s,
    ∃ answer, impl.certificateDnsName identity encoding s = some answer ∧
      (answer = true ↔ certificateDnsName choices.certificateWildcard identity encoding (input.octets s))
  certificateMatching : ∀ presented reference,
    ∃ answer, impl.dnsIdMatch presented reference = some answer ∧
      (answer = true ↔ dnsIdMatch choices.wildcard (input.octets presented) (input.octets reference))
  commonNameFallback : ∀ ids cn reference,
    ∃ answer, impl.commonNameMatch ids cn reference = some answer ∧
      (answer = true ↔ commonNameMatch choices.wildcard choices.commonNameFallback ids
        (input.octets cn) (input.octets reference))
  regNameSyntax : ∀ s, impl.regName s = some (regName (input.octets s))
  uriHostSyntax : ∀ s, impl.uriHost s = some (uriHost (input.octets s))
  hostFieldSyntax : ∀ s, impl.httpHost s = some (httpHost (input.octets s))
  httpUriSyntax : ∀ s, impl.httpUriHost s = some (httpUriHost (input.octets s))
  regNameComparison : ∀ a b,
    impl.sameRegName a b = some (sameRegName choices.regNameComparison (input.octets a) (input.octets b))

end DomainNames
