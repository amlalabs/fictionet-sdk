import Dns.Spec.Encode

section

/-!
# The DNS wire format reads back, and means one thing

* One meaning: the octets of a message decode to one message, and two
  messages encoded by the same octets are the same message up to the case
  a pointer may lose (`decode_one_meaning`, `encodes_one_meaning`).
* Reads back: every message of the RFC 1035 and RFC 3596 record formats,
  records of unknown type (RFC 3597), the parsed extension formats (SRV,
  RRSIG, NSEC, SVCB, TSIG and the others `decodeExtension` reads, within
  their RFCs' layouts, `ExtFits`), and the OPT pseudo-RR of RFC 6891, that
  meets the RFCs' field limits (`MessageFits`) is written by
  `Encode.message` to octets both receiver profiles decode to exactly that
  message (`decode_message`).
* What decodes is well formed: every name field the decoder reads, through
  pointers too, is a valid name (RFC 1035 2.3.4, `decodeName_valid`), so
  every question name of a decoded message is (`decode_question_names`).
-/

namespace Dns.Wire

open Dns.Encode
/-! ## Octets at a position -/

/-- The octets `x` sit at offset `p` of `msg`. -/
def At (msg : Bytes) (p : Nat) (x : Bytes) : Prop := ∃ post, msg.drop p = x ++ post

/-! ## The parsed extension formats (RFC 3597 4 and the RFCs `extensionLayout` cites) -/

/-- RFC 1035 3.3 `<character-string>`: a length octet, then that many octets. -/
def charString (x : Bytes) : Bytes := x.length.toUInt8 :: x

/-- The fixed octets before the name fields of an extension format, and the
number of name fields, as `extensionLayout` reads them: RP has two names
(RFC 1183 2.2); AFSDB, RT and KX a 16-bit field and one name (RFC 1183 1 and
3.3, RFC 2230 3.1); PX a 16-bit preference and two names (RFC 2163 4); SIG
and RRSIG 18 octets and the signer's name (RFC 2535 4.1, RFC 4034 3.1); NXT,
NSEC, DNAME and TSIG one name first (RFC 2535 5.2, RFC 4034 4.1, RFC 6672
2.1, RFC 8945 4.2); SRV priority, weight and port and the target (RFC 2782);
SVCB SvcPriority and TargetName (RFC 9460 2.2); KEY, DNSKEY, CDNSKEY, DS and
CDS four fixed octets and no name (RFC 2535 3.1, RFC 4034 2.1 and 5.1, RFC
7344 3.1 and 3.2); CAA flags, a tag length of at least 1 and the tag (RFC
8659 4.1); A6 a prefix length of at most 128, the address suffix, and a
prefix name only when the prefix length is not zero (RFC 2874 3.1.1); NAPTR
order, preference, flags, services and regexp, then the replacement (RFC
3403 4.1). -/
def ExtLayout : RDataFormat → Bytes → Nat → Prop
  | .rp, f, k => f = [] ∧ k = 2
  | .afsdb, f, k | .rt, f, k | .kx, f, k => f.length = 2 ∧ k = 1
  | .px, f, k => f.length = 2 ∧ k = 2
  | .sig, f, k | .rrsig, f, k => f.length = 18 ∧ k = 1
  | .nxt, f, k | .nsec, f, k | .dname, f, k | .tsig, f, k => f = [] ∧ k = 1
  | .srv, f, k => f.length = 6 ∧ k = 1
  | .svcb, f, k => f.length = 2 ∧ k = 1
  | .key, f, k | .ds, f, k => f.length = 4 ∧ k = 0
  | .caa, f, k => 2 ≤ f.length ∧ octet f 1 ≠ 0 ∧ f.length = 2 + octet f 1 ∧ k = 0
  | .a6, f, k => f ≠ [] ∧ octet f 0 ≤ 128 ∧ f.length = 1 + (128 - octet f 0 + 7) / 8 ∧
      k = (if octet f 0 = 0 then 0 else 1)
  | .naptr, f, k => ∃ head a b c, head.length = 4 ∧ a.length < 256 ∧ b.length < 256 ∧
      c.length < 256 ∧ f = head ++ charString a ++ charString b ++ charString c ∧ k = 1
  | _, _, _ => False

/-- What follows the names of an extension format, as `decodeExtension`
checks it: nothing for the formats that end with their names; the type bit
maps of NSEC (RFC 4034 4.1.2) and NXT (RFC 2535 5.2); the SvcParams of SVCB
(RFC 9460 2.2); the MAC and Other Data lengths of TSIG (RFC 8945 4.2); a CAA
tag of letters and digits (RFC 8659 4.1); and any octets after the signer's
name or the key and digest fields. -/
def ExtTail : RDataFormat → Bytes → Bytes → Prop
  | .sig, _, _ | .rrsig, _, _ | .key, _, _ | .ds, _, _ => True
  | .nxt, _, t => t ≠ [] ∧ (octet t 0 < 128 → 4 ≤ t.length ∧ t.length ≤ 16 ∧
      octet t (t.length - 1) ≠ 0 ∧ octet t 3 / 2 % 2 = 1)
  | .nsec, _, t => t ≠ [] ∧ typeBitmaps t t.length 0 = true
  | .svcb, _, t => svcParams t t.length 0 = true
  | .tsig, _, t => 10 ≤ t.length ∧ 10 + be16 t 8 + 6 ≤ t.length ∧
      10 + be16 t 8 + 6 + be16 t (10 + be16 t 8 + 4) = t.length
  | .caa, f, _ => (slice f 2 (f.length - 2)).all (fun b =>
      (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
      (97 ≤ b.toNat && b.toNat ≤ 122)) = true
  | _, _, t => t = []

/-- Parsed extension RDATA within its RFC's layout: valid names (RFC 1035
2.3.4), the layout of `ExtLayout` and the tail of `ExtTail`. -/
def ExtFits (fmt : RDataFormat) (f : Bytes) (ns : List Name) (t : Bytes) : Prop :=
  (∀ n ∈ ns, n.Valid) ∧ ExtLayout fmt f ns.length ∧ ExtTail fmt f t

/-- RDATA of the format its TYPE and CLASS select, within the RFCs' field
limits: names valid (RFC 1035 2.3.4), character-strings at most 255 octets
and TXT at least one (RFC 1035 3.3, 3.3.14). The RFC 1035 and RFC 3596
formats, opaque RDATA of unknown types (RFC 3597), and the parsed extension
formats within their RFCs' layouts (`ExtFits`). -/
def RData.Fits : RDataFormat → RData → Prop
  | .a, .a _ => True
  | .ns, .ns n => n.Valid
  | .md, .md n => n.Valid
  | .mf, .mf n => n.Valid
  | .cname, .cname n => n.Valid
  | .mb, .mb n => n.Valid
  | .mg, .mg n => n.Valid
  | .mr, .mr n => n.Valid
  | .ptr, .ptr n => n.Valid
  | .soa, .soa mn rn _ _ _ _ _ => mn.Valid ∧ rn.Valid
  | .minfo, .minfo a b => a.Valid ∧ b.Valid
  | .mx, .mx _ n => n.Valid
  | .hinfo, .hinfo c o => c.length < 256 ∧ o.length < 256
  | .txt, .txt ss => ss ≠ [] ∧ ∀ x ∈ ss, x.length < 256
  | .wks, .wks _ _ _ => True
  | .aaaa, .aaaa _ => True
  | .null, .null _ => True
  | .unknown, .unknown _ => True
  | fmt, .fields f ns t => ExtFits fmt f ns t
  | _, _ => False

/-! ## Records (RFC 1035 4.1.3; RFC 6891 6.1.2, 6.1.3) -/

/-- An RR within the RFCs' limits: a valid owner (RFC 1035 2.3.4), not TYPE
41 (that is the OPT pseudo-RR, RFC 6891 6.1.1), RDATA of the format its TYPE
and CLASS select (`RData.Fits`), and RDLENGTH fits sixteen bits (RFC 1035
4.1.3). -/
def RRFits (r : RR) : Prop :=
  r.name.Valid ∧ r.type.val ≠ RRType.opt ∧
  RData.Fits (rdataFormat r.type.val r.rclass.val) r.rdata ∧ (flatRData r.rdata).length < 2 ^ 16

/-- An OPT record whose options and RDATA fit their sixteen-bit lengths
(RFC 6891 6.1.2). -/
def OptFits (o : Opt) : Prop :=
  (∀ op ∈ o.options, op.data.length < 2 ^ 16) ∧ (o.options.flatMap option).length < 2 ^ 16

/-- An entry of the additional section within the RFCs' limits. -/
def AddFits : AdditionalRecord → Prop
  | .rr r => RRFits r
  | .opt o => OptFits o

/-- A message within the RFCs' limits: valid question names, records and
OPT records that fit (`RRFits`, `OptFits`), at most one OPT record (RFC 6891
6.1.1), each section count within sixteen bits (RFC 1035 4.1.1,
`CountsFit`). -/
def MessageFits (m : Message) : Prop :=
  (∀ q ∈ m.question, q.qname.Valid) ∧ (∀ r ∈ m.answer, RRFits r) ∧
  (∀ r ∈ m.authority, RRFits r) ∧ (∀ a ∈ m.additional, AddFits a) ∧
  optCount m.additional ≤ 1 ∧ CountsFit m

/-! ## What decodes is well formed (RFC 1035 2.3.4) -/

/-- Every name a table holds has labels of 1 to 63 octets. -/
def TableValid (tbl : Table) : Prop := ∀ e ∈ tbl, ∀ l ∈ e.2, Label.Valid l

end Dns.Wire

end
