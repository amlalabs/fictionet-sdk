import DnsEngine.Top.Loaded.Calls
import Dns.Spec.Encode

/-! # An address that was loaded is answered, octet for octet

A program loads a zone of class IN and records into a server. Then a query comes over UDP: a standard query with one question, for the
addresses (TYPE A) of a name that has some. The call returns, and the reply is, to the last octet, the message that RFC 1034 4.3.2
describes: the header and the question of the query, marked as an authoritative answer without error, and as its answer the addresses that
the program loaded for the name, with the TTL it gave them (`AnswersWhatWasLoaded`).

What RFC 1034 leaves open and the statement fixes: the records are in the order in which they were loaded, an owner has the letters it was
loaded with, and no name is compressed.

That a call which loads a zone or a record returns is a statement of its own, `ReturnsFromEveryLoad`.

Not said, and so open:
* a server that accepts no zone or record, and a program that goes on after a zone or a record was refused;
* a query with an OPT record, for another TYPE, over TCP, or of a class other than IN;
* a reply of more than 512 octets, or of more records than the server was made for;
* a name that has no address of its own: an alias, a name that a wildcard stands for, one that does not exist;
* a name in a part of the zone that was delegated, two zones in one server, and blocked names. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-! ## What the program loaded -/

/-- The four octets of an address, given as an address or as the data of an A record. -/
def addressOf : records.Data → Option Dns.Bytes
  | .A address => some (wireOf address.octets.val)
  | .Other kind octets => if kind.val = Dns.RRType.a then some (wireOf octets.val) else none
  | _ => none

/-- The record as RFC 1035 3.2.1 and 3.4.1 write it, if it is an A record. -/
def addressRecord (record : records.Record) : Option Dns.RR :=
  (addressOf record.data).map fun octets =>
    { «name» := nameOf record.owner
      type := Dns.bits 16 Dns.RRType.a
      rclass := Dns.bits 16 Dns.RRClass.inet
      ttlRaw := fin32 record.ttl_s
      rdata := .a (Dns.bits 32 (Dns.beNat octets)) }

/-- A record that is there already is not added again: "it is meaningless for two records to ever have label, class, type and data all
equal" (RFC 2181 5). -/
def addOnce (held : List Dns.RR) (record : Dns.RR) : List Dns.RR :=
  if record.rdata ∈ held.map (·.rdata) then held else held ++ [record]

open Classical in
/-- The addresses that were loaded for the name `n`, each once. Letters of either case are the same in a name (RFC 4343 3). -/
noncomputable def addressesAt (n : Dns.Name) (records : List records.Record) : List Dns.RR :=
  ((records.filterMap addressRecord).filter fun record => Dns.Name.Equiv record.name n).foldl addOnce []

/-- Whether the data is that of an NS record. -/
def IsNs : records.Data → Prop
  | .Ns _ => True
  | .Other kind _ => kind.val = Dns.RRType.ns
  | _ => False

/-- An NS record below the origin gives the names at and below its owner to other servers (RFC 1034 4.2.1). -/
def Delegated (zone : responder.store.Zone) (records : List records.Record) (n : Dns.Name) : Prop :=
  ∃ record ∈ records, IsNs record.data ∧ ¬ Dns.Name.Equiv (nameOf record.owner) (nameOf zone.origin) ∧
    Dns.Name.AtOrBelow n (nameOf record.owner)

/-! ## The query and its reply -/

/-- `q` is a standard query for the addresses of `n`, and nothing else is in it. -/
structure AsksAddress (q : Dns.Message) (n : Dns.Name) : Prop where
  query : q.header.qr = false
  opcode : q.header.opcode.val = Dns.Opcode.query
  question : q.question = [{ qname := n, qtype := Dns.bits 16 Dns.RRType.a, qclass := Dns.bits 16 Dns.RRClass.inet }]
  answer : q.answer = []
  authority : q.authority = []
  additional : q.additional = []

/-- The authoritative answer to `q`. The ID and RD are those of the query (RFC 1035 4.1.1), and so is CD. On CD the RFC disagrees with itself:
"a security-aware name server MUST copy the CD bit from a query into the corresponding response" (RFC 4035 3), and "A security-aware name
server SHOULD clear the CD bit when composing an authoritative response" (RFC 4035 3.1.6). The MUST is followed, as in `Dns.CdCopied`. RA is
clear, as the server does not recurse, and so is AD, as it vouches for nothing. -/
def replyTo (q : Dns.Message) (answer : List Dns.RR) : Dns.Message where
  header := { q.header with
    qr := true
    aa := true
    tc := false
    ra := false
    z := Dns.bits 3 (Dns.Encode.bit q.header.cd)
    rcode := Dns.bits 4 Dns.Rcode.noError }
  question := q.question
  answer := answer
  authority := []
  additional := []

/-- A UDP message without EDNS has at most 512 octets (RFC 1035 4.2.1). -/
def udpOctets : Nat := 512

/-- The query for a name with addresses is answered: the call returns, and the reply has the addresses that were loaded and is nothing but
those octets. -/
def AnswersWhatWasLoaded {S : Type} (server : Calls S) : Prop :=
  ∀ {most : Nat} {zone : responder.store.Zone} {handle : responder.ZoneId} {records : List records.Record} {s : S},
    Loaded server most zone handle records s → zone.class = 1#u16 →
  ∀ {query out : Slice U8} {ask : responder.Ask} {q : Dns.Message} {n : Dns.Name},
    RustSlice query → RustSlice out → Dns.decodeLenient (wireOf query.val) = .ok q → AsksAddress q n →
    addressesAt n records ≠ [] → (addressesAt n records).length ≤ most → ¬ Delegated zone records n →
    let reply := Dns.Encode.message (replyTo q (addressesAt n records))
    reply.length ≤ udpOctets → reply.length ≤ out.length →
    ∃ length s' out', server.answer s .Udp query out ask = ok (.Reply length, s', out') ∧ wireOf (out'.val.take length.val) = reply

end DnsLoaded
