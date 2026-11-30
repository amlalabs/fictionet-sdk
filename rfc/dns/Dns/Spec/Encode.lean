import Dns.Spec.ProtoSpec

section

/-!
# An uncompressed writer for DNS messages

`Encodes` (in `DnsProtoSpec`) says which octet strings may be sent for a
message; it is a relation, because where to compress is the sender's choice
(RFC 1035 4.1.4: "Programs are free to avoid using pointers"). This file
writes one member of it: every name in full, every field in network order
(RFC 1035 2.3.2), RDATA as `flatRData` lays it out, and the OPT pseudo-RR as
RFC 6891 6.1.2 and 6.1.3 lay it out. It adds no rule; `DnsWire` proves what
it writes decodes back, and `DnsSatisfiable` uses it to build the octets of
a run.
-/

namespace Dns.Encode

/-- A flag as one bit. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- The twelve header octets (RFC 1035 4.1.1): ID, the flag word, and the
four section counts. -/
def header (h : Header) (qd an ns ar : Nat) : Bytes :=
  beBytes 2 h.id.val ++
  [(bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd).toUInt8,
   (bit h.ra * 128 + h.z.val * 16 + h.rcode.val).toUInt8] ++
  beBytes 2 qd ++ beBytes 2 an ++ beBytes 2 ns ++ beBytes 2 ar

/-- A question (RFC 1035 4.1.2). -/
def question (q : Question) : Bytes :=
  q.qname.flat ++ beBytes 2 q.qtype.val ++ beBytes 2 q.qclass.val

/-- A resource record (RFC 1035 4.1.3): owner, TYPE, CLASS, TTL, RDLENGTH and
RDATA. -/
def rr (r : RR) : Bytes :=
  let d := flatRData r.rdata
  r.name.flat ++ beBytes 2 r.type.val ++ beBytes 2 r.rclass.val ++ beBytes 4 r.ttlRaw.val ++
    beBytes 2 d.length ++ d

/-- One EDNS option (RFC 6891 6.1.2): code, length, data. -/
def option (o : EdnsOption) : Bytes :=
  beBytes 2 o.code.val ++ beBytes 2 o.data.length ++ o.data

/-- The OPT pseudo-RR (RFC 6891 6.1.2, 6.1.3; RFC 3225 3): root owner, TYPE
41, CLASS the UDP payload size, TTL the extended RCODE, VERSION, DO and Z,
and the options as RDATA. -/
def opt (o : Opt) : Bytes :=
  let d := o.options.flatMap option
  [0] ++ beBytes 2 RRType.opt ++ beBytes 2 o.udpPayloadSize.val ++
    beBytes 4 (o.extendedRcode.val * 2 ^ 24 + o.version.val * 2 ^ 16 +
      bit o.dnssecOk * 2 ^ 15 + o.z.val) ++
    beBytes 2 d.length ++ d

/-- An entry of the additional section. -/
def additional : AdditionalRecord → Bytes
  | .rr r => rr r
  | .opt o => opt o

/-- The whole message, uncompressed. -/
def message (m : Message) : Bytes :=
  header m.header m.question.length m.answer.length m.authority.length m.additional.length ++
    m.question.flatMap question ++ m.answer.flatMap rr ++ m.authority.flatMap rr ++
    m.additional.flatMap additional

end Dns.Encode

end
