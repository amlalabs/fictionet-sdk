import DnsEngine.Effect.Responder.Store.WriteData
import DnsEngine.Inv.Responder.Allowed
import DnsEngine.Inv.Responder.RecordRR
import DnsEngine.Top.Loaded.Calls

/-! # Every reply comes from what the program loaded

The RFCs say what a server must answer from the zones it serves (`Dns.Run.ResponderFullOk`). Which data that is, the program decides with its
calls. So each reply is judged here by the zones and records that the program loaded, of every TYPE and in as many zones as it likes
(`AnswersFromWhatWasLoaded`), and not by what the server says that it holds. A server that loses a record, puts it in another zone or
changes its TTL breaks the statement, even if its replies agree with its own tables.

A reply also says nothing that was not loaded or that the query does not lead to (`OnlyTells`), and one that fits is not cut
(`Allowed.uncut`). Over UDP a reply fits when it is no longer than the program allowed when it made the server, nor than the OPT record of the
query allows, or 512 octets without one (RFC 6891, section 6.2.3).

`Given` says what the program did. A zone or a record that was refused leaves the list of loads as it was, so no part of it may show in a
later reply. `RefusedForAReason` says when a load is refused, and that a handle which names no zone gets no record. A record that was loaded
twice is one record (`Serves.once`), and names that differ in the case of their letters are one name (RFC 4343, section 3).

Not said, and so open:
* which queries get SERVFAIL or REFUSED;
* the replies of `serve` and `answer_truncated`, but for what other statements say of them. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsEffect.Responder.Store

set_option autoImplicit false

namespace DnsLoaded

/-! ## What the program loaded -/

/-- The zones that were accepted, each with its handle, the records, each with the zone whose handle it came with, and the names to block. -/
structure Loads where
  zones : List (responder.ZoneId × responder.store.Zone)
  records : List (responder.store.Zone × records.Record)
  blocked : List names.Name

/-- The program made the server `s` and called it in any way. It chose the `limits` of the tables and that a reply over UDP has room for `udp`
octets. `loads` is what was accepted. -/
inductive Given {S : Type} (server : Calls S) (limits : responder.Limits) (udp : Nat) : Loads → S → Prop
  | made {s : S} (made : server.New limits udp s) : Given server limits udp ⟨[], [], []⟩ s
  | zone {loads : Loads} {s s' : S} {zone : responder.store.Zone} {handle : responder.ZoneId} (before : Given server limits udp loads s)
      (origin : NameOk zone.origin) (call : server.addZone s zone = ok (.Ok handle, s')) :
      Given server limits udp { loads with zones := loads.zones ++ [(handle, zone)] } s'
  | record {loads : Loads} {s s' : S} {zone : responder.store.Zone} {handle : responder.ZoneId} {record : records.Record}
      (before : Given server limits udp loads s) (isZone : (handle, zone) ∈ loads.zones) (owner : NameOk record.owner)
      (call : server.addRecord s handle record = ok (.Ok (), s')) :
      Given server limits udp { loads with records := loads.records ++ [(zone, record)] } s'
  | zoneRefused {loads : Loads} {s s' : S} {zone : responder.store.Zone} {why : responder.Refusal} (before : Given server limits udp loads s)
      (origin : NameOk zone.origin) (call : server.addZone s zone = ok (.Err why, s')) : Given server limits udp loads s'
  | recordRefused {loads : Loads} {s s' : S} {handle : responder.ZoneId} {record : records.Record} {why : responder.Refusal}
      (before : Given server limits udp loads s) (owner : NameOk record.owner) (call : server.addRecord s handle record = ok (.Err why, s')) :
      Given server limits udp loads s'
  | blocked {loads : Loads} {s s' : S} {blocked : names.Name} (before : Given server limits udp loads s) (isName : NameOk blocked)
      (call : server.block s blocked = ok (.Ok (), s')) : Given server limits udp { loads with blocked := loads.blocked ++ [blocked] } s'
  | blockRefused {loads : Loads} {s s' : S} {blocked : names.Name} {why : responder.Refusal} (before : Given server limits udp loads s)
      (isName : NameOk blocked) (call : server.block s blocked = ok (.Err why, s')) : Given server limits udp loads s'
  | answered {loads : Loads} {s s' : S} {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask}
      {outcome : responder.Outcome} (before : Given server limits udp loads s) (call : server.answer s on query out ask = ok (outcome, s', out')) :
      Given server limits udp loads s'
  | truncated {loads : Loads} {s s' : S} {query out out' : Slice U8} {ask : responder.Ask} {outcome : responder.Outcome}
      (before : Given server limits udp loads s) (call : server.answerTruncated s query out ask = ok (outcome, s', out')) :
      Given server limits udp loads s'
  | served {loads : Loads} {s s' : S} {stream out buffer out' buffer' : Slice U8} {ask : responder.Ask} {served : responder.stream.Served}
      (before : Given server limits udp loads s) (call : server.serve s stream out buffer ask = ok (served, s', out', buffer')) :
      Given server limits udp loads s'

/-- The TYPE of a record with this data. -/
def typeOf : records.Data → U16
  | .A _ => 1#u16
  | .Ns _ => 2#u16
  | .Cname _ => 5#u16
  | .Ptr _ => 12#u16
  | .Mx _ _ => 15#u16
  | .Txt _ => 16#u16
  | .Aaaa _ => 28#u16
  | .Srv _ _ _ _ => 33#u16
  | .Other kind _ => kind

/-- The program gave the RR `r`: with a zone, which brings its SOA and one NS record, or as a record. The class is that of the zone. -/
inductive Loads.Gives (loads : Loads) (r : Dns.RR) : Prop
  | soa {handle : responder.ZoneId} {zone : responder.store.Zone} (mem : (handle, zone) ∈ loads.zones)
      (is : RecordRR (fin16 zone.class) (nameOf zone.origin) 6#u16 zone.soa_ttl_s (wireOf (soaOctets zone.soa)) r)
  | nameServer {handle : responder.ZoneId} {zone : responder.store.Zone} (mem : (handle, zone) ∈ loads.zones)
      (is : RecordRR (fin16 zone.class) (nameOf zone.origin) 2#u16 zone.name_server_ttl_s (wireOf (dataOctets (.Ns zone.name_server))) r)
  | record {zone : responder.store.Zone} {record : records.Record} (mem : (zone, record) ∈ loads.records)
      (is : RecordRR (fin16 zone.class) (nameOf record.owner) (typeOf record.data) record.ttl_s (wireOf (dataOctets record.data)) r)

/-! ## The zone that an RR is in -/

/-- The origin and the class of a zone. -/
abbrev Apex := Dns.Name × Fin (2 ^ 16)

/-- Of the zones of its class that have the name `n` under them, `z` is the lowest. -/
def Lowest (Under : Dns.Name → Dns.Name → Prop) (zones : List Apex) (z : Apex) (n : Dns.Name) : Prop :=
  Under n z.1 ∧ ∀ other ∈ zones, other.2 = z.2 → Under n other.1 → Dns.Name.AtOrBelow z.1 other.1

/-- `n` is below `origin`, and is another name. -/
def Below (n origin : Dns.Name) : Prop := Dns.Name.AtOrBelow n origin ∧ ¬ Dns.Name.Equiv n origin

/-- The RR `r` is one of the zone `z`, whichever handle it was loaded with. An RR is in the lowest zone that has its owner. Two TYPEs are special
where one zone ends and the next begins. The NS records "that indicate a zone cut are the property of the child zone created" (RFC 2181,
section 6.1) and are in the zone above too, where they make the cut. DS records are in the zone above alone: "The DS resource record type is
unusual in that it appears only on the parent zone's side of a zone cut" (RFC 4035, section 3.1.4.1). -/
def IsIn (zones : List Apex) (z : Apex) (r : Dns.RR) : Prop :=
  r.rclass = z.2 ∧
    (r.type.val ≠ 43 ∧ Lowest Dns.Name.AtOrBelow zones z r.name ∨
      (r.type.val = Dns.RRType.ns ∨ r.type.val = 43) ∧ Lowest Below zones z r.name)

/-- The zones of `data` are the ones that were loaded, in this order, and each has the RRs that were given for it, and no others. Its blocked names
are the ones that were given. -/
structure Serves (loads : Loads) (data : Dns.Run.ServedData) : Prop where
  apexes : data.zones.map (fun z => (z.1.origin, z.2.1)) = loads.zones.map fun z => (nameOf z.2.origin, fin16 z.2.class)
  /-- A zone is cut at the owners of its NS records below its origin. -/
  cuts : ∀ z ∈ data.zones, z.1.cuts = cutsOf z.1.origin z.2.2
  given : ∀ z ∈ data.zones, ∀ r ∈ z.2.2, loads.Gives r ∧ IsIn (data.zones.map fun z => (z.1.origin, z.2.1)) (z.1.origin, z.2.1) r
  /-- Only an NS record below a cut may be missing. A query for a name at or below it is then answered with the NS records of that cut, as it is
  when the record is there: the search for a name goes down from the origin and ends at the first cut (RFC 1034, section 4.3.2, step 3b). So
  the program sees no difference, and the RFCs say nothing of it. -/
  all : ∀ z ∈ data.zones, ∀ r, loads.Gives r → IsIn (data.zones.map fun z => (z.1.origin, z.2.1)) (z.1.origin, z.2.1) r →
    (∃ same ∈ z.2.2, Dns.SameRR same r ∧ same.ttlRaw = r.ttlRaw) ∨ r.type.val = Dns.RRType.ns ∧ ∃ cut ∈ z.1.cuts, Below r.name cut
  /-- RFC 2181, section 5: "It is meaningless for two records to ever have label, class, type and data all equal". -/
  once : ∀ z ∈ data.zones, z.2.2.Pairwise fun a b => ¬ Dns.SameRR a b
  held : ∀ r, r ∈ data.held ↔ ∃ z ∈ data.zones, r ∈ z.2.2
  blocked : data.blocked = loads.blocked.map nameOf

/-! ## The replies -/

/-- A server that has these zones, vouches for no data that it did not check, does not recurse, and sends at most `udp` octets over UDP. It
answers QTYPE ANY over UDP with one RRset (RFC 8482, section 4.1). -/
def authority (data : Dns.Run.ServedData) (udp : Nat) : Dns.Run.Responder where
  opq := true
  authentic := fun _ => False
  permitted := fun _ => True
  addresses := []
  zones := data.zones
  held := data.held
  blocked := data.blocked
  udpPayload := udp
  minimalAnyOnUdp := true

/-- The transport on which a query came, with the number of its connection. -/
def transportOf : responder.Transport → Dns.Transport
  | .Udp => .udp
  | .Tcp => .tcp 0

/-- Whatever was loaded, each reply to a query that decodes is one that the RFCs allow a server with these zones: some reply `full` meets their
rules, and `reply` is all of it or, when it does not fit, what RFC 2181, section 9 leaves of it. -/
def AnswersFromWhatWasLoaded {S : Type} (server : Calls S) : Prop :=
  ∀ {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}, Given server limits udp loads s →
  ∀ {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask} {length : Usize} {s' : S} {q : Dns.Message},
    RustSlice query → RustSlice out → server.answer s on query out ask = ok (.Reply length, s', out') →
    Dns.decodeLenient (wireOf query.val) = .ok q →
    ∃ data full reply, Serves loads data ∧
      Allowed (authority data udp) (transportOf on) q full reply (wireOf (out'.val.take length.val))

end DnsLoaded
