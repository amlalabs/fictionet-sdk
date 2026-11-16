/-
# DNS wire format: specification from the RFCs

Written from the RFC text alone, with no reference to any implementation.

Sources:
* RFC 1035 sections 2.3.2-2.3.4, 3 and 4 (message format, names, RR formats,
  compression, UDP and TCP transport).
* RFC 2181 (clarifications: reply addressing, RRSets, TTLs, TC bit, SOA
  placement, CNAME rules, name syntax).
* RFC 3596 (AAAA and IP6.ARPA).
* RFC 6891 (EDNS(0): the OPT pseudo-RR).
* RFC 7766 (DNS over TCP: framing, connection reuse, matching).

## How the spec is organised

1. `decode` is the format. It is a total function from a byte string to either
   the decoded `Message` (every field) or the `DecodeError` naming the first
   rule, left to right, that the input breaks. A byte string is a valid
   message exactly when `decode` returns `.ok`.
2. Compression (RFC 1035 4.1.4) is stated through a table of the earlier
   name occurrences in the message: a pointer is valid only if its offset is
   the start of a label sequence, root octet or pointer that an earlier,
   completed name field wrote in line. That is "a pointer to a prior
   occurrence of the same name"; loops and forward pointers are therefore
   not valid.
3. `Encodes m b` is what an encoder may send for `m`: any `b` that decodes to
   exactly `m` and that meets the rules binding senders only (`SenderRules`).
   Compression is an allowed choice, so `Encodes` is a relation, not a
   function.
4. Responder, requestor, transport and zone-data rules are stated as
   predicates over decoded messages.
5. `requiredRcode` maps each rejection to the response code the protocol
   gives it (FORMERR for every format error).

## Scope

All of RFC 1035 section 3 RR formats (A, NS, MD, MF, CNAME, SOA, MB, MG, MR,
NULL, WKS, PTR, HINFO, MINFO, MX, TXT), AAAA, OPT, and every other TYPE as
opaque RDATA. QTYPE and QCLASS values, header fields, RCODEs including the
EDNS extended RCODE and BADVERS, UDP size limits, TCP framing.

## Left out, with reasons

* RFC 1035 sections 5-7 (master files, name server and resolver algorithms):
  not in the requested sections. The rules they feed (additional section
  processing, RFC 3596 section 3's AAAA additional processing, SOA MINIMUM
  applied to response TTLs, RFC 2181 sections 5.1, 5.4, 5.4.1, 6 and 9's
  "an RRSet is required") relate a response to the server's zone data or a
  resolver's cache, which is state outside the message. They belong to the
  server and cache specs; this file states every rule decidable on the
  messages themselves.
* RDATA formats of SIG, NXT, KEY (RFC 2181 section 5.3), TSIG and SIG(0)
  (RFC 6891 6.1.1 placement rule): those records are defined in RFCs outside
  this scope. They decode as opaque RDATA; the CNAME rule still lets SIG, NXT
  and KEY sit beside a CNAME.
* Payload formats of individual EDNS options: defined in other RFCs. Options
  decode as (code, data) pairs, and unknown codes are ignored as required.
* IQUERY and STATUS content (RFC 1035 6.4, 4.1.1): their messages use the
  common format and decode as such; their processing is outside section 4.
* Zone transfer (AXFR) exceptions to "an RRSet appears once" (RFC 2181 5.5):
  AXFR is outside the stack's scope.
* RFC 7766 timing and resource advice (idle timeouts, connection counts,
  Fast Open): behaviour of a connection manager over time, not message rules;
  each of its MUSTs that concerns messages is stated below.
* Header bits 9 and 10 (later AD and CD, RFC 4035): RFC 1035 says Z must be
  zero when sent but never tells receivers to reject; Z is decoded and kept,
  and `SenderRules` requires zero.
-/

namespace Dns

abbrev Bytes := List UInt8

/-! ## Octets and integers (RFC 1035 2.3.2)

Octets are sent in order; multi-octet numbers are big-endian, most
significant bit first. -/

/-- The octet at offset `i` (offsets count from the first octet of the
message, RFC 1035 4.1.4). Callers check bounds before reading. -/
def octet (msg : Bytes) (i : Nat) : Nat := (msg.getD i 0).toNat

/-- `n` octets starting at offset `i`. -/
def slice (msg : Bytes) (i n : Nat) : Bytes := (msg.drop i).take n

/-- The big-endian number an octet string denotes (RFC 1035 2.3.2). -/
def beNat (bs : Bytes) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

def be16 (msg : Bytes) (i : Nat) : Nat := beNat (slice msg i 2)
def be32 (msg : Bytes) (i : Nat) : Nat := beNat (slice msg i 4)

/-- The `k`-octet big-endian encoding of `v` (RFC 1035 2.3.2). -/
def beBytes : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, v => beBytes k (v / 256) ++ [(v % 256).toUInt8]

/-- A `k`-bit field holding `x` (callers pass values already in range). -/
def bits (k x : Nat) : Fin (2 ^ k) := ⟨x % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-! ## Labels and names (RFC 1035 2.3.3, 2.3.4, 3.1; RFC 2181 section 11) -/

/-- A label: any octets at all (RFC 2181 section 11: implementations must not
restrict label content). -/
abbrev Label := Bytes

/-- A domain name as its sequence of labels, root last and implicit. The root
name is the empty list. -/
abbrev Name := List Label

/-- RFC 2181 section 11: a label is 1 to 63 octets. -/
def Label.Valid (l : Label) : Prop := 1 ≤ l.length ∧ l.length ≤ 63

/-- Uncompressed length: label octets plus one length octet per label plus the
root's zero octet (RFC 1035 3.1). -/
def Name.wireLength (n : Name) : Nat := n.foldr (fun l acc => l.length + 1 + acc) 1

/-- RFC 1035 2.3.4, 3.1 and RFC 2181 section 11: labels 1..63 octets, the
whole name at most 255 octets. -/
def Name.Valid (n : Name) : Prop := (∀ l ∈ n, Label.Valid l) ∧ Name.wireLength n ≤ 255

/-- The uncompressed encoding of a name (RFC 1035 3.1). -/
def Name.flat (n : Name) : Bytes :=
  (n.map (fun l => l.length.toUInt8 :: l)).flatten ++ [0]

/-- ASCII case folding (RFC 1035 2.3.3, 3.1): only A-Z map to a-z; every
other octet must match exactly. -/
def foldCase (b : UInt8) : UInt8 := if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b + 32 else b

def Label.canon (l : Label) : Label := l.map foldCase
def Name.canon (n : Name) : Name := n.map Label.canon

/-- Name comparison is case-insensitive (RFC 1035 2.3.3, 3.1). -/
def Name.Equiv (a b : Name) : Prop := Name.canon a = Name.canon b

/-! ## Header (RFC 1035 4.1.1) -/

structure Header where
  id : Fin (2 ^ 16)
  /-- false: query, true: response. -/
  qr : Bool
  opcode : Fin (2 ^ 4)
  aa : Bool
  tc : Bool
  rd : Bool
  ra : Bool
  /-- The three reserved bits. -/
  z : Fin (2 ^ 3)
  /-- The low four bits of the response code. -/
  rcode : Fin (2 ^ 4)
deriving DecidableEq, Repr

namespace Opcode
/-- RFC 1035 4.1.1. Values 3-15 are reserved. -/
def query : Nat := 0
def iquery : Nat := 1
def status : Nat := 2
end Opcode

namespace Rcode
/-- RFC 1035 4.1.1 (0-5; 6-15 reserved) and RFC 6891 section 9 (BADVERS). -/
def noError : Nat := 0
def formErr : Nat := 1
def servFail : Nat := 2
def nxDomain : Nat := 3
def notImp : Nat := 4
def refused : Nat := 5
def badVers : Nat := 16
end Rcode

/-! ## TYPE, QTYPE, CLASS, QCLASS (RFC 1035 3.2.2-3.2.5, RFC 3596 2.1, RFC 6891 6.1.1) -/

namespace RRType
def a : Nat := 1
def ns : Nat := 2
def md : Nat := 3
def mf : Nat := 4
def cname : Nat := 5
def soa : Nat := 6
def mb : Nat := 7
def mg : Nat := 8
def mr : Nat := 9
def null : Nat := 10
def wks : Nat := 11
def ptr : Nat := 12
def hinfo : Nat := 13
def minfo : Nat := 14
def mx : Nat := 15
def txt : Nat := 16
def aaaa : Nat := 28
def opt : Nat := 41
/-- QTYPE-only values (RFC 1035 3.2.3): AXFR, MAILB, MAILA, `*`. -/
def axfr : Nat := 252
def mailb : Nat := 253
def maila : Nat := 254
def any : Nat := 255
/-- Codes that are QTYPEs but not TYPEs, so never the TYPE of an RR. -/
def isQueryOnly (t : Nat) : Bool := 252 ≤ t && t ≤ 255
end RRType

namespace RRClass
def inet : Nat := 1
def cs : Nat := 2
def ch : Nat := 3
def hs : Nat := 4
/-- QCLASS-only (RFC 1035 3.2.5): `*`, any class. -/
def any : Nat := 255
end RRClass

/-! ## RDATA (RFC 1035 3.3, 3.4; RFC 3596 2.2) -/

inductive RData where
  /-- 3.4.1, class IN: a 32-bit address. -/
  | a (address : Fin (2 ^ 32))
  /-- 3.3.11 -/
  | ns (nsdname : Name)
  /-- 3.3.4 (obsolete) -/
  | md (madname : Name)
  /-- 3.3.5 (obsolete) -/
  | mf (madname : Name)
  /-- 3.3.1 -/
  | cname (cname : Name)
  /-- 3.3.13 -/
  | soa (mname rname : Name) (serial refresh retry expire minimum : Fin (2 ^ 32))
  /-- 3.3.3 -/
  | mb (madname : Name)
  /-- 3.3.6 -/
  | mg (mgmname : Name)
  /-- 3.3.8 -/
  | mr (newname : Name)
  /-- 3.3.10: anything, up to 65535 octets. -/
  | null (data : Bytes)
  /-- 3.4.2, class IN: address, IP protocol, port bit map. -/
  | wks (address : Fin (2 ^ 32)) (protocol : Fin (2 ^ 8)) (bitmap : Bytes)
  /-- 3.3.12 -/
  | ptr (ptrdname : Name)
  /-- 3.3.2: two character-strings. -/
  | hinfo (cpu os : Bytes)
  /-- 3.3.7 -/
  | minfo (rmailbx emailbx : Name)
  /-- 3.3.9 -/
  | mx (preference : Fin (2 ^ 16)) (exchange : Name)
  /-- 3.3.14: one or more character-strings (each the octets after its
  length octet). -/
  | txt (strings : List Bytes)
  /-- RFC 3596 2.2, class IN: a 128-bit address, high-order octet first. -/
  | aaaa (address : Fin (2 ^ 128))
  /-- Any TYPE/CLASS whose format this scope does not define (RFC 1035
  3.2.1: the format varies by TYPE and CLASS). Kept as raw octets. -/
  | unknown (data : Bytes)
deriving DecidableEq, Repr

/-- Which RDATA format applies to a TYPE in a CLASS. RFC 1035 3.3: the
standard RRs have the same format in all classes. 3.4 and RFC 3596 2.1: A,
WKS and AAAA are specific to class IN. -/
inductive RDataFormat where
  | a | ns | md | mf | cname | soa | mb | mg | mr | null | wks | ptr | hinfo
  | minfo | mx | txt | aaaa | unknown
deriving DecidableEq, Repr

def rdataFormat (type cls : Nat) : RDataFormat :=
  if type = RRType.a then (if cls = RRClass.inet then .a else .unknown)
  else if type = RRType.ns then .ns
  else if type = RRType.md then .md
  else if type = RRType.mf then .mf
  else if type = RRType.cname then .cname
  else if type = RRType.soa then .soa
  else if type = RRType.mb then .mb
  else if type = RRType.mg then .mg
  else if type = RRType.mr then .mr
  else if type = RRType.null then .null
  else if type = RRType.wks then (if cls = RRClass.inet then .wks else .unknown)
  else if type = RRType.ptr then .ptr
  else if type = RRType.hinfo then .hinfo
  else if type = RRType.minfo then .minfo
  else if type = RRType.mx then .mx
  else if type = RRType.txt then .txt
  else if type = RRType.aaaa then (if cls = RRClass.inet then .aaaa else .unknown)
  else .unknown

/-! ## Records, questions, OPT, messages (RFC 1035 4.1.2, 4.1.3; RFC 6891 6.1) -/

structure Question where
  qname : Name
  qtype : Fin (2 ^ 16)
  qclass : Fin (2 ^ 16)
deriving DecidableEq, Repr

structure RR where
  name : Name
  type : Fin (2 ^ 16)
  rclass : Fin (2 ^ 16)
  /-- The TTL field as sent. Its meaning is `RR.ttl`. -/
  ttlRaw : Fin (2 ^ 32)
  rdata : RData
deriving DecidableEq, Repr

/-- RFC 2181 section 8: a TTL received with the most significant bit set is
treated as zero. Otherwise it is the value, 0 .. 2^31-1 seconds. -/
def RR.ttl (r : RR) : Nat := if r.ttlRaw.val < 2 ^ 31 then r.ttlRaw.val else 0

/-- RFC 6891 6.1.2: one {attribute, value} pair. -/
structure EdnsOption where
  code : Fin (2 ^ 16)
  data : Bytes
deriving DecidableEq, Repr

/-- RFC 6891 6.1.2-6.1.4: the OPT pseudo-RR. Its NAME is root, its CLASS is
the requestor's UDP payload size and its TTL holds the extended RCODE,
VERSION, DO and Z. -/
structure Opt where
  udpPayloadSize : Fin (2 ^ 16)
  extendedRcode : Fin (2 ^ 8)
  version : Fin (2 ^ 8)
  dnssecOk : Bool
  z : Fin (2 ^ 15)
  options : List EdnsOption
deriving DecidableEq, Repr

/-- An entry of the additional section: an RR or the OPT pseudo-RR. -/
inductive AdditionalRecord where
  | rr (r : RR)
  | opt (o : Opt)
deriving DecidableEq, Repr

/-- RFC 1035 4.1: header and four sections. The counts are the section
lengths. -/
structure Message where
  header : Header
  question : List Question
  answer : List RR
  authority : List RR
  additional : List AdditionalRecord
deriving DecidableEq, Repr

def Message.opt? (m : Message) : Option Opt :=
  m.additional.findSome? fun
    | .opt o => some o
    | .rr _ => none

def Message.additionalRRs (m : Message) : List RR :=
  m.additional.filterMap fun
    | .rr r => some r
    | .opt _ => none

/-- Every RR of the message (OPT excluded). -/
def Message.records (m : Message) : List RR := m.answer ++ m.authority ++ m.additionalRRs

/-- RFC 6891 6.1.3: the full 12-bit RCODE. Without OPT, the 4-bit header
RCODE. -/
def Message.rcode (m : Message) : Nat :=
  match m.opt? with
  | some o => o.extendedRcode.val * 16 + m.header.rcode.val
  | none => m.header.rcode.val

/-! ## Decoding -/

/-- Why a byte string is not a valid DNS message. -/
inductive DecodeError where
  /-- Fewer than the 12 header octets (RFC 1035 4.1.1). -/
  | headerTooShort
  /-- A label or pointer runs past the end of the message, or past the end of
  the RDATA the name sits in (RFC 1035 3.1, 4.1.4). -/
  | nameOutOfBounds
  /-- A length octet whose top two bits are 01 or 10 (RFC 1035 4.1.4:
  reserved; RFC 6891 section 5: binary labels deprecated, no extended label
  type is defined for use). -/
  | reservedLabelType
  /-- A pointer whose offset is not the start of a prior occurrence of a name
  (RFC 1035 4.1.4). -/
  | pointerNotPrior
  /-- The name exceeds 255 octets uncompressed (RFC 1035 2.3.4, 3.1). -/
  | nameTooLong
  /-- The question ends before QTYPE and QCLASS (RFC 1035 4.1.2). -/
  | questionTruncated
  /-- An RR ends before TYPE, CLASS, TTL and RDLENGTH (RFC 1035 4.1.3). -/
  | recordTruncated
  /-- RDLENGTH runs past the end of the message (RFC 1035 4.1.3). -/
  | rdataPastEnd
  /-- The RDATA of a known format does not fill RDLENGTH exactly
  (RFC 1035 3.3, 3.4, RFC 3596 2.2, RFC 1035 4.1.4 last rule on lengths). -/
  | rdataLengthMismatch
  /-- A character-string runs past the RDATA (RFC 1035 3.3). -/
  | characterStringPastEnd
  /-- TXT RDATA with no character-string (RFC 1035 3.3.14: one or more). -/
  | txtWithoutStrings
  /-- An RR whose TYPE is a QTYPE-only code (RFC 1035 3.2.2, 3.2.3). -/
  | queryOnlyTypeInRecord
  /-- An RR whose CLASS is the QCLASS-only code 255 (RFC 1035 3.2.4, 3.2.5). -/
  | queryOnlyClassInRecord
  /-- OPT NAME is not the single zero octet (RFC 6891 6.1.2: MUST be 0). -/
  | optNameNotRoot
  /-- An EDNS option runs past the OPT RDATA (RFC 6891 6.1.2, section 7). -/
  | optionPastEnd
  /-- OPT in the answer or authority section (RFC 6891 6.1.1: it belongs to
  the additional data section). -/
  | optOutsideAdditional
  /-- More than one OPT RR (RFC 6891 6.1.1). -/
  | multipleOpt
  /-- Octets after the last section entry (RFC 1035 4.1: a message is the
  header and the counted entries). -/
  | trailingOctets
deriving DecidableEq, Repr

/-- Errors in processing the OPT record itself (RFC 6891 section 7). -/
def DecodeError.isOptProblem : DecodeError → Bool
  | .optNameNotRoot | .optionPastEnd | .optOutsideAdditional | .multipleOpt => true
  | _ => false

/-- Earlier name occurrences: each entry maps an offset where a completed
name field wrote a label, the root octet or a pointer in line, to the name
(suffix) that starts there. -/
abbrev Table := List (Nat × Name)

/-- Walk the in-line part of a name field starting at `pos`, inside
`[pos, limit)`. Returns the in-line labels with their offsets, the offset of
the terminator (zero octet or pointer), the name the terminator stands for
(root, or the earlier name the pointer targets) and the offset after the
field. RFC 1035 3.1, 4.1.4. -/
def readLabels (msg : Bytes) (tbl : Table) (limit pos : Nat) :
    Except DecodeError (List (Nat × Label) × Nat × Name × Nat) :=
  if _h : pos < limit then
    let b := octet msg pos
    if b = 0 then .ok ([], pos, [], pos + 1)
    else if b < 64 then
      if pos + 1 + b ≤ limit then
        match readLabels msg tbl limit (pos + 1 + b) with
        | .ok (ls, tpos, tail, e) => .ok ((pos, slice msg (pos + 1) b) :: ls, tpos, tail, e)
        | .error err => .error err
      else .error .nameOutOfBounds
    else if 192 ≤ b then
      if pos + 2 ≤ limit then
        match List.lookup ((b - 192) * 256 + octet msg (pos + 1)) tbl with
        | some tail => .ok ([], pos, tail, pos + 2)
        | none => .error .pointerNotPrior
      else .error .nameOutOfBounds
    else .error .reservedLabelType
  else .error .nameOutOfBounds
termination_by limit - pos
decreasing_by omega

/-- The table entries a completed name field adds: one per in-line label,
each mapping to the suffix of the name from that label on. -/
def suffixEntries : List (Nat × Label) → Name → Table
  | [], _ => []
  | (p, l) :: rest, tail => (p, l :: (rest.map Prod.snd ++ tail)) :: suffixEntries rest tail

/-- Decode a domain name field at `pos` whose in-line octets must lie in
`[pos, limit)`. Returns the name, the offset after the field, and the table
extended with this field's occurrences. RFC 1035 3.1, 4.1.4. -/
def decodeName (msg : Bytes) (tbl : Table) (limit pos : Nat) :
    Except DecodeError (Name × Nat × Table) := do
  let (ls, tpos, tail, e) ← readLabels msg tbl limit pos
  let name := ls.map Prod.snd ++ tail
  if Name.wireLength name > 255 then throw .nameTooLong
  pure (name, e, suffixEntries ls tail ++ (tpos, tail) :: tbl)

/-- RFC 1035 4.1.2. -/
def decodeQuestion (msg : Bytes) (tbl : Table) (pos : Nat) :
    Except DecodeError (Question × Nat × Table) := do
  let (n, e, tbl) ← decodeName msg tbl msg.length pos
  if e + 4 > msg.length then throw .questionTruncated
  pure ({ qname := n, qtype := bits 16 (be16 msg e), qclass := bits 16 (be16 msg (e + 2)) },
        e + 4, tbl)

def decodeQuestions (msg : Bytes) : Nat → Table → Nat →
    Except DecodeError (List Question × Nat × Table)
  | 0, tbl, pos => pure ([], pos, tbl)
  | k + 1, tbl, pos => do
    let (q, pos, tbl) ← decodeQuestion msg tbl pos
    let (qs, pos, tbl) ← decodeQuestions msg k tbl pos
    pure (q :: qs, pos, tbl)

/-- One `<character-string>` at `p` inside `[p, limit)`: a length octet and
that many octets (RFC 1035 3.3). -/
def decodeCharString (msg : Bytes) (limit p : Nat) : Except DecodeError (Bytes × Nat) :=
  if p < limit ∧ p + 1 + octet msg p ≤ limit then
    .ok (slice msg (p + 1) (octet msg p), p + 1 + octet msg p)
  else .error .characterStringPastEnd

/-- Character-strings filling `[p, limit)` exactly (RFC 1035 3.3.14). -/
def decodeCharStrings (msg : Bytes) (limit p : Nat) : Except DecodeError (List Bytes) :=
  if _h : p < limit then
    if p + 1 + octet msg p ≤ limit then
      match decodeCharStrings msg limit (p + 1 + octet msg p) with
      | .ok rest => .ok (slice msg (p + 1) (octet msg p) :: rest)
      | .error err => .error err
    else .error .characterStringPastEnd
  else .ok []
termination_by limit - p
decreasing_by omega

/-- Fail unless the RDATA was consumed exactly. -/
def expectEnd (p e : Nat) : Except DecodeError Unit :=
  if p = e then pure () else throw .rdataLengthMismatch

/-- Decode RDATA of the given format occupying `[s, e)`. Names in the
standard RRs may be compressed (RFC 1035 3.3) and their in-line octets count
toward RDLENGTH (RFC 1035 4.1.4). -/
def decodeRData (msg : Bytes) (tbl : Table) (fmt : RDataFormat) (s e : Nat) :
    Except DecodeError (RData × Table) := do
  let oneName (mk : Name → RData) : Except DecodeError (RData × Table) := do
    let (n, p, tbl) ← decodeName msg tbl e s
    expectEnd p e
    pure (mk n, tbl)
  match fmt with
  | .a =>
    expectEnd (s + 4) e
    pure (.a (bits 32 (be32 msg s)), tbl)
  | .ns => oneName .ns
  | .md => oneName .md
  | .mf => oneName .mf
  | .cname => oneName .cname
  | .mb => oneName .mb
  | .mg => oneName .mg
  | .mr => oneName .mr
  | .ptr => oneName .ptr
  | .soa =>
    let (mname, p, tbl) ← decodeName msg tbl e s
    let (rname, p, tbl) ← decodeName msg tbl e p
    expectEnd (p + 20) e
    pure (.soa mname rname (bits 32 (be32 msg p)) (bits 32 (be32 msg (p + 4)))
      (bits 32 (be32 msg (p + 8))) (bits 32 (be32 msg (p + 12))) (bits 32 (be32 msg (p + 16))),
      tbl)
  | .minfo =>
    let (r, p, tbl) ← decodeName msg tbl e s
    let (em, p, tbl) ← decodeName msg tbl e p
    expectEnd p e
    pure (.minfo r em, tbl)
  | .mx =>
    if s + 2 > e then throw .rdataLengthMismatch
    let (x, p, tbl) ← decodeName msg tbl e (s + 2)
    expectEnd p e
    pure (.mx (bits 16 (be16 msg s)) x, tbl)
  | .hinfo =>
    let (cpu, p) ← decodeCharString msg e s
    let (os, p) ← decodeCharString msg e p
    expectEnd p e
    pure (.hinfo cpu os, tbl)
  | .txt =>
    if s = e then throw .txtWithoutStrings
    let strs ← decodeCharStrings msg e s
    pure (.txt strs, tbl)
  | .wks =>
    if s + 5 > e then throw .rdataLengthMismatch
    pure (.wks (bits 32 (be32 msg s)) (bits 8 (octet msg (s + 4))) (slice msg (s + 5) (e - (s + 5))),
      tbl)
  | .aaaa =>
    expectEnd (s + 16) e
    pure (.aaaa (bits 128 (beNat (slice msg s 16))), tbl)
  | .null => pure (.null (slice msg s (e - s)), tbl)
  | .unknown => pure (.unknown (slice msg s (e - s)), tbl)

/-- EDNS options filling `[p, limit)` exactly (RFC 6891 6.1.2). -/
def decodeOptions (msg : Bytes) (limit p : Nat) : Except DecodeError (List EdnsOption) :=
  if _h : p < limit then
    if p + 4 + be16 msg (p + 2) ≤ limit then
      match decodeOptions msg limit (p + 4 + be16 msg (p + 2)) with
      | .ok rest =>
        .ok ({ code := bits 16 (be16 msg p), data := slice msg (p + 4) (be16 msg (p + 2)) } :: rest)
      | .error err => .error err
    else .error .optionPastEnd
  else .ok []
termination_by limit - p
decreasing_by omega

/-- One resource record or OPT pseudo-RR at `pos` (RFC 1035 4.1.3,
RFC 6891 6.1.2-6.1.4). -/
def decodeRecord (msg : Bytes) (tbl : Table) (pos : Nat) :
    Except DecodeError (AdditionalRecord × Nat × Table) := do
  let (n, e, tbl) ← decodeName msg tbl msg.length pos
  if e + 10 > msg.length then throw .recordTruncated
  let type := be16 msg e
  let cls := be16 msg (e + 2)
  let ttl := be32 msg (e + 4)
  let s := e + 10
  let rend := s + be16 msg (e + 8)
  if rend > msg.length then throw .rdataPastEnd
  if type = RRType.opt then
    if octet msg pos ≠ 0 then throw .optNameNotRoot
    let options ← decodeOptions msg rend s
    pure (.opt { udpPayloadSize := bits 16 cls
                 extendedRcode := bits 8 (ttl / 2 ^ 24)
                 version := bits 8 (ttl / 2 ^ 16)
                 dnssecOk := ttl / 2 ^ 15 % 2 == 1
                 z := bits 15 ttl
                 options := options }, rend, tbl)
  else
    if RRType.isQueryOnly type then throw .queryOnlyTypeInRecord
    if cls = RRClass.any then throw .queryOnlyClassInRecord
    let (rd, tbl) ← decodeRData msg tbl (rdataFormat type cls) s rend
    pure (.rr { name := n, type := bits 16 type, rclass := bits 16 cls,
                ttlRaw := bits 32 ttl, rdata := rd }, rend, tbl)

def decodeRecords (msg : Bytes) : Nat → Table → Nat →
    Except DecodeError (List AdditionalRecord × Nat × Table)
  | 0, tbl, pos => pure ([], pos, tbl)
  | k + 1, tbl, pos => do
    let (r, pos, tbl) ← decodeRecord msg tbl pos
    let (rs, pos, tbl) ← decodeRecords msg k tbl pos
    pure (r :: rs, pos, tbl)

/-- Answer and authority entries must be ordinary RRs. -/
def plainRRs : List AdditionalRecord → Except DecodeError (List RR)
  | [] => pure []
  | .rr r :: rest => do pure (r :: (← plainRRs rest))
  | .opt _ :: _ => throw .optOutsideAdditional

def optCount (rs : List AdditionalRecord) : Nat :=
  (rs.filter fun | .opt _ => true | .rr _ => false).length

/-- The header fields from octets 2 and 3 (RFC 1035 4.1.1). -/
def decodeHeader (msg : Bytes) : Header :=
  let b2 := octet msg 2
  let b3 := octet msg 3
  { id := bits 16 (be16 msg 0)
    qr := b2 / 128 % 2 == 1
    opcode := bits 4 (b2 / 8)
    aa := b2 / 4 % 2 == 1
    tc := b2 / 2 % 2 == 1
    rd := b2 % 2 == 1
    ra := b3 / 128 % 2 == 1
    z := bits 3 (b3 / 16)
    rcode := bits 4 b3 }

/-- The DNS message format: header, QDCOUNT questions, ANCOUNT answer RRs,
NSCOUNT authority RRs, ARCOUNT additional entries, nothing after
(RFC 1035 4.1; RFC 6891 6.1.1). -/
def decode (msg : Bytes) : Except DecodeError Message := do
  if msg.length < 12 then throw .headerTooShort
  let (qs, p, tbl) ← decodeQuestions msg (be16 msg 4) [] 12
  let (an, p, tbl) ← decodeRecords msg (be16 msg 6) tbl p
  let an ← plainRRs an
  let (ns, p, tbl) ← decodeRecords msg (be16 msg 8) tbl p
  let ns ← plainRRs ns
  let (ar, p, _) ← decodeRecords msg (be16 msg 10) tbl p
  if optCount ar > 1 then throw .multipleOpt
  if p ≠ msg.length then throw .trailingOctets
  pure { header := decodeHeader msg, question := qs, answer := an, authority := ns,
         additional := ar }

/-- A byte string is a DNS message exactly when it decodes. -/
def Valid (msg : Bytes) : Prop := ∃ m, decode msg = .ok m

/-! ## Meaning of fields -/

/-- RFC 6891 6.2.3, 6.2.5: payload sizes below 512 are treated as 512. -/
def Opt.payloadSize (o : Opt) : Nat := max 512 o.udpPayloadSize.val

/-- RFC 6891 6.1.2: option codes not understood MUST be ignored. Given the
codes an agent understands, the options that may affect it. Order carries no
meaning: processing must give the same result for any permutation. -/
def Opt.understood (o : Opt) (known : Nat → Bool) : List EdnsOption :=
  o.options.filter fun op => known op.code.val

/-- RFC 6891 6.1.2: "The order of appearance of option tuples is not
defined": two OPT records that differ only in option order mean the same. -/
def Opt.SameMeaning (o o' : Opt) : Prop :=
  o.udpPayloadSize = o'.udpPayloadSize ∧ o.extendedRcode = o'.extendedRcode ∧
  o.version = o'.version ∧ o.dnssecOk = o'.dnssecOk ∧ o.options.Perm o'.options

/-- RFC 1035 3.4.2: bit `port` of the map (bit 0 is the high bit of the first
octet); bits beyond the map are zero. -/
def wksServes (bitmap : Bytes) (port : Nat) : Bool :=
  (octet bitmap (port / 8) / 2 ^ (7 - port % 8)) % 2 == 1 && decide (port / 8 < bitmap.length)

/-- RFC 1035 3.3.13 (sequence space arithmetic for SERIAL): `s1` is before
`s2`. -/
def serialLt (s1 s2 : Fin (2 ^ 32)) : Prop :=
  (s1.val < s2.val ∧ s2.val - s1.val < 2 ^ 31) ∨ (s1.val > s2.val ∧ s1.val - s2.val > 2 ^ 31)

/-- Decimal digits as octets, leading zeros omitted, zero as "0". -/
def decimalLabel (n : Nat) : Label := (Nat.toDigits 10 n).map fun c => c.toNat.toUInt8

def asciiLabel (s : String) : Label := s.toList.map fun c => c.toNat.toUInt8

/-- RFC 1035 3.5: the IN-ADDR.ARPA name of a host address: its four octets in
reverse order, in decimal, then IN-ADDR.ARPA. Compared case-insensitively. -/
def inAddrArpaName (addr : Fin (2 ^ 32)) : Name :=
  [decimalLabel (addr.val % 256), decimalLabel (addr.val / 2 ^ 8 % 256),
   decimalLabel (addr.val / 2 ^ 16 % 256), decimalLabel (addr.val / 2 ^ 24 % 256),
   asciiLabel "in-addr", asciiLabel "arpa"]

def hexDigit (n : Nat) : UInt8 := (Nat.digitChar n).toNat.toUInt8

/-- RFC 3596 2.5: the IP6.ARPA name: 32 nibbles, low-order first, each a
hexadecimal digit, then IP6.ARPA. Compared case-insensitively. -/
def ip6ArpaName (addr : Fin (2 ^ 128)) : Name :=
  (List.range 32).map (fun i => [hexDigit (addr.val / 16 ^ i % 16)]) ++
    [asciiLabel "ip6", asciiLabel "arpa"]

/-! ## Encoding -/

/-- Sender-only rules: what every sent message must also satisfy. -/
def SenderRules (m : Message) : Prop :=
  -- RFC 1035 4.1.1: Z must be zero in all queries and responses.
  m.header.z.val = 0 ∧
  -- RFC 1035 4.1.1: opcodes 3-15 are reserved.
  m.header.opcode.val ≤ Opcode.status ∧
  -- RFC 1035 4.1.1 (0-5, 6-15 reserved), RFC 6891 section 9 (BADVERS), which
  -- needs an OPT record to carry it.
  (m.rcode ≤ Rcode.refused ∨ (m.rcode = Rcode.badVers ∧ m.opt?.isSome)) ∧
  -- RFC 2181 section 8: TTLs are sent in the low 31 bits, sign bit zero.
  (∀ r ∈ m.records, r.ttlRaw.val < 2 ^ 31) ∧
  -- RFC 6891 6.1.4: Z set to zero by senders. Section 9: option code 65535 is
  -- reserved.
  (∀ o, m.opt? = some o → o.z.val = 0 ∧ ∀ op ∈ o.options, op.code.val ≠ 65535)

/-- What an encoder may send for `m`: any octet string that decodes to
exactly `m`, under the sender rules. Whether and where to compress is the
encoder's choice (RFC 1035 4.1.4: "Programs are free to avoid using
pointers"); pointers may only target prior name occurrences, OPT NAME is the
zero octet, no binary labels are generated (RFC 6891 section 5), and RDLENGTH
counts compressed lengths, all because `decode` must accept the result. -/
def Encodes (m : Message) (b : Bytes) : Prop := decode b = .ok m ∧ SenderRules m

/-! ## RRSets (RFC 2181 section 5) -/

/-- RDATA with every domain name case-folded, for comparisons
(RFC 1035 2.3.3). -/
def RData.canon : RData → RData
  | .ns n => .ns (Name.canon n)
  | .md n => .md (Name.canon n)
  | .mf n => .mf (Name.canon n)
  | .cname n => .cname (Name.canon n)
  | .soa mn rn s r t e mi => .soa (Name.canon mn) (Name.canon rn) s r t e mi
  | .mb n => .mb (Name.canon n)
  | .mg n => .mg (Name.canon n)
  | .mr n => .mr (Name.canon n)
  | .ptr n => .ptr (Name.canon n)
  | .minfo r e => .minfo (Name.canon r) (Name.canon e)
  | .mx p x => .mx p (Name.canon x)
  | d => d

/-- Same label, class and type (RFC 2181 section 5). -/
def SameRRSet (a b : RR) : Prop := Name.Equiv a.name b.name ∧ a.rclass = b.rclass ∧ a.type = b.type

/-- Same label, class, type and data (RFC 2181 section 5). -/
def SameRR (a b : RR) : Prop := SameRRSet a b ∧ a.rdata.canon = b.rdata.canon

/-- RFC 2181 5, 5.2, 5.5 and 7.1, rules on a sent response:
* no two RRs with label, class, type and data all equal;
* all RRs of an RRSet carry the same TTL ("In no case may a server send an
  RRSet with TTLs not all equal");
* an RRSet is included in one section only;
* SOA records are placed in the authority section, never the additional. -/
def ResponseRRSetRules (m : Message) : Prop :=
  m.records.Pairwise (fun a b => ¬ SameRR a b) ∧
  (∀ a ∈ m.records, ∀ b ∈ m.records, SameRRSet a b → a.ttlRaw = b.ttlRaw) ∧
  (∀ a ∈ m.answer, ∀ b ∈ m.authority ++ m.additionalRRs, ¬ SameRRSet a b) ∧
  (∀ a ∈ m.authority, ∀ b ∈ m.additionalRRs, ¬ SameRRSet a b) ∧
  (∀ r ∈ m.additionalRRs, r.type.val ≠ RRType.soa)

/-- RFC 2181 5.2, a receiver of an RRSet with differing TTLs: from an
authoritative answer (AA set) every RR is treated as having the lowest TTL in
the RRSet; otherwise the RRSet is ignored (`none`). With equal TTLs, that
TTL. Receivers may also cap any TTL (RFC 2181 section 8), an allowed choice
left to the caller. -/
def receivedRRSetTtl (m : Message) (a : RR) : Option Nat :=
  let set := m.records.filter fun b =>
    decide (Name.canon a.name = Name.canon b.name) && a.rclass == b.rclass && a.type == b.type
  let ttls := set.map RR.ttl
  let lo := ttls.foldl min a.ttl
  if ttls.all (· == lo) then some lo
  else if m.header.aa then some lo
  else none

/-! ## Zone data rules (RFC 2181 section 10)

Stated over a set of RRs a server holds; responses carry data from such sets.
-/

def isAlias (rs : List RR) (n : Name) (cls : Fin (2 ^ 16)) : Prop :=
  ∃ c ∈ rs, c.type.val = RRType.cname ∧ Name.Equiv c.name n ∧ c.rclass = cls

/-- RFC 2181 10.1: a name with a CNAME has exactly one CNAME and no other
data except SIG (24), NXT (30) and KEY (25). -/
def CnameExclusive (rs : List RR) : Prop :=
  ∀ a ∈ rs, a.type.val = RRType.cname → ∀ b ∈ rs, Name.Equiv b.name a.name → b.rclass = a.rclass →
    b.type.val = 24 ∨ b.type.val = 25 ∨ b.type.val = 30 ∨
    (b.type.val = RRType.cname ∧ b.rdata.canon = a.rdata.canon)

/-- RFC 2181 10.2, 10.3: the value of a PTR, NS or MX must not be an alias. -/
def TargetsNotAliases (rs : List RR) : Prop :=
  ∀ a ∈ rs,
    (∀ n, a.rdata = .ns n → ¬ isAlias rs n a.rclass) ∧
    (∀ n, a.rdata = .ptr n → ¬ isAlias rs n a.rclass) ∧
    (∀ p n, a.rdata = .mx p n → ¬ isAlias rs n a.rclass)

/-- RFC 2181 5.2: the TTLs of all RRs in an RRSet must be the same. -/
def ZoneTtlsUniform (rs : List RR) : Prop :=
  ∀ a ∈ rs, ∀ b ∈ rs, SameRRSet a b → a.ttlRaw = b.ttlRaw

/-! ## Responder rules -/

/-- RFC 6891 7: the UDP response size limit for a query: 512 without OPT
(RFC 1035 2.3.4, 4.2.1), else the requestor's payload size. -/
def udpResponseLimit (q : Message) : Nat :=
  match q.opt? with
  | some o => o.payloadSize
  | none => 512

/-- RFC 1035 4.1.1, RFC 6891 6.1.1, 6.1.3, section 7: a response `r` to a
decoded query `q` from a responder that implements EDNS version 0. -/
def ResponseTo (q r : Message) : Prop :=
  -- 4.1.1: response bit, ID copied, OPCODE copied, RD copied.
  r.header.qr = true ∧ r.header.id = q.header.id ∧
  r.header.opcode = q.header.opcode ∧ r.header.rd = q.header.rd ∧
  -- RFC 6891 7: no OPT in the request means no OPT in the response.
  (q.opt? = none → r.opt? = none) ∧
  -- RFC 6891 6.1.1: OPT in the request means OPT in the response; 6.1.3:
  -- responses are limited to the request's VERSION level and carry the
  -- responder's highest level (0 here); an unimplemented VERSION gets
  -- BADVERS; 7: the response holds at least the header, the question
  -- section and the OPT record, also when truncated.
  (∀ o, q.opt? = some o →
    (∃ o', r.opt? = some o' ∧ o'.version.val = 0) ∧
    r.question = q.question ∧
    (o.version.val ≠ 0 ↔ r.rcode = Rcode.badVers)) ∧
  -- RFC 2181 5 and 7.1.
  ResponseRRSetRules r ∧
  SenderRules r

/-- RFC 1035 4.2.1, RFC 6891 6.2.3-6.2.5 and RFC 7766 4: a UDP response's
octets fit the limit. -/
def UdpResponseFits (q : Message) (rb : Bytes) : Prop := rb.length ≤ udpResponseLimit q

/-- RFC 1035 4.1.1 (FORMERR), RFC 6891 7: the reply to a query `b` that does
not decode with error `err`. ID and OPCODE are copied from the received
header; RCODE is FORMERR; if the problem is in the OPT record itself the
response MUST include an OPT record. -/
def FormErrReply (b : Bytes) (err : DecodeError) (r : Message) : Prop :=
  r.header.qr = true ∧ r.header.id.val = be16 b 0 ∧ r.header.opcode.val = octet b 2 / 8 % 16 ∧
  r.rcode = Rcode.formErr ∧ (err.isOptProblem = true → r.opt?.isSome) ∧ SenderRules r

/-- RFC 6891 6.1.1 and 7: a FORMERR MUST be returned for a query with more
than one OPT RR or a badly formatted OPT record. For other format errors a
FORMERR reply is allowed (RFC 1035 4.1.1) and so is no reply. A reply needs
the 12 header octets to copy the ID from, and is only for queries (QR 0). -/
def MustReplyFormErr (b : Bytes) (err : DecodeError) : Prop :=
  12 ≤ b.length ∧ octet b 2 / 128 = 0 ∧ err.isOptProblem = true

/-- The response code for each rejection (RFC 1035 4.1.1: "Format error -
The name server was unable to interpret the query"). -/
def requiredRcode (_err : DecodeError) : Nat := Rcode.formErr

/-- RFC 1035 4.1.1: a responder that does not support a kind of query
(reserved or unimplemented OPCODE) answers NOTIMP. -/
def NotImpResponse (q r : Message) : Prop := ResponseTo q r ∧ r.rcode = Rcode.notImp

/-- RFC 6891 7: a responder that does not implement EDNS answers a query with
an OPT record with FORMERR and no OPT record. Stated so the two responder
kinds are both defined. -/
def NonEdnsResponse (q r : Message) : Prop :=
  q.opt?.isSome ∧ r.header.qr = true ∧ r.header.id = q.header.id ∧
  r.rcode = Rcode.formErr ∧ r.opt? = none

/-- RFC 2181 section 9: a client receiving a reply with TC set ignores it and
queries again over a transport that permits larger replies (such as TCP).
A client may use the data of a reply only when TC is clear. -/
def MayUseReply (r : Message) : Prop := r.header.tc = false

/-! ## Requestor rules -/

/-- Two lists related entry by entry, with equal lengths. -/
def Pairwise₂ {α : Type} (R : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Pairwise₂ R as bs
  | _, _ => False

def QuestionMatches (a b : Question) : Prop :=
  Name.Equiv a.qname b.qname ∧ a.qtype = b.qtype ∧ a.qclass = b.qclass

/-- RFC 1035 4.1.1 and RFC 7766 7: a response belongs to a query when its ID
matches and, if it has a question section, QNAME, QCLASS and QTYPE match. -/
def ResponseMatches (q r : Message) : Prop :=
  r.header.qr = true ∧ r.header.id = q.header.id ∧
  (r.question ≠ [] → Pairwise₂ QuestionMatches q.question r.question)

/-- RFC 7766 6.2.1: on one TCP connection a client MUST NOT reuse the ID of a
query still in flight. -/
def MayIssueOnConnection (inFlight : List Message) (q : Message) : Prop :=
  ∀ p ∈ inFlight, p.header.id ≠ q.header.id

/-- RFC 7766 7: responses may arrive in any order; the client matches each to
an in-flight query on the same connection by ID and question. -/
def MatchOnConnection (inFlight : List Message) (r : Message) (q : Message) : Prop :=
  q ∈ inFlight ∧ ResponseMatches q r

/-- RFC 6891 7: an OPT record in a request says the requestor implements EDNS;
no OPT means it implements none of it. RFC 6891 6.1.1, 6.2.1: OPT records are
never cached; only ordinary RRs may be. -/
def Cacheable : AdditionalRecord → Bool
  | .rr _ => true
  | .opt _ => false

/-! ## Transport -/

structure Endpoint where
  addr : Bytes
  port : Fin (2 ^ 16)
deriving DecidableEq, Repr

/-- RFC 2181 4.1, 4.2: a UDP reply goes to the query's source address and
port, from the address the query was sent to (or, if that address may not be
used, any address of the server), and from the port it was sent to. -/
def UdpReplyAddressing (permitted : Bytes → Prop) (serverAddrs : List Bytes)
    (qSrc qDst rSrc rDst : Endpoint) : Prop :=
  rDst = qSrc ∧ rSrc.port = qDst.port ∧
  (rSrc.addr = qDst.addr ∨ (¬ permitted qDst.addr ∧ rSrc.addr ∈ serverAddrs))

/-- RFC 1035 4.2.1: a UDP message without EDNS is at most 512 octets.
RFC 6891 6.2.4: a requestor may exceed it up to a responder payload size it
has learned. -/
def UdpRequestFits (knownResponderPayload : Option Nat) (b : Bytes) : Prop :=
  b.length ≤ 512 ∨ ∃ n, knownResponderPayload = some n ∧ b.length ≤ n

/-- RFC 1035 4.2.2, RFC 7766 8: on TCP each message is preceded by a two-octet
big-endian length that excludes itself. -/
def tcpFrame (b : Bytes) : Bytes := beBytes 2 b.length ++ b

/-- What a TCP sender may write for `m`: a framed encoding. The message must
fit the 16-bit length. -/
def TcpEncodes (m : Message) (s : Bytes) : Prop :=
  ∃ b, Encodes m b ∧ b.length < 2 ^ 16 ∧ s = tcpFrame b

/-- Split a received TCP byte stream into the complete messages it holds and
the incomplete rest still awaited (RFC 1035 4.2.2). RFC 7766 8: a partial
message is no reason to close; it stays buffered until complete. -/
def deframe (s : Bytes) : List Bytes × Bytes :=
  if _h : 2 ≤ s.length ∧ 2 + be16 s 0 ≤ s.length then
    let (ms, rest) := deframe (s.drop (2 + be16 s 0))
    (slice s 2 (be16 s 0) :: ms, rest)
  else ([], s)
termination_by s.length
decreasing_by simp only [List.length_drop]; omega

/-- RFC 7766 5: responses use the transport, and for TCP the connection, the
query arrived on. RFC 7766 6.2.4: once the client has closed the connection,
the server MUST NOT send the pending responses. -/
inductive Transport where
  | udp
  | tcp (connection : Nat)
deriving DecidableEq, Repr

def ResponseTransportOk (queryOn responseOn : Transport) (clientClosed : Bool) : Prop :=
  responseOn = queryOn ∧ (∀ c, queryOn = .tcp c → clientClosed = false)

end Dns
