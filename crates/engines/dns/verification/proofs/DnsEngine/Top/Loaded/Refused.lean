import DnsEngine.Top.Loaded.Given

/-! # A load is refused only for a reason

A program that loads a zone, a record or a name to block may be told that the server does not take it, and why. The reason must be true of what
the program did (`RefusedForAReason`): it is one of `ZoneFault`, `RecordFault` and `BlockFault`, which speak of the load and of what was
accepted before. A load that is accepted has none of these faults, so a server may not take what breaks a rule of the RFCs either.

"No room" needs no fault. The program chose the size of the tables, and `Fits` says in numbers that it can count what the loads take. A server
that has no room although they fit is wrong.

When more than one reason is true, the server names any of them. What a refused load changes is not said here but in `Given`, where it leaves
the list of loads as it was: nothing.

`data` is again what the server serves (`Serves`), which the loads fix but for one thing: an NS record below a cut may be missing from its
zone. So the server need not know such a record when it looks for a fault. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsEffect.Responder.Store

set_option autoImplicit false

namespace DnsLoaded

/-! ## The room that the loads take -/

/-- The octets that a zone takes: its origin twice, once for each of its two records, and the data of both. -/
def zoneOctets (zone : responder.store.Zone) : Nat :=
  2 * zone.origin.len.val + (soaOctets zone.soa).length + (dataOctets (.Ns zone.name_server)).length

/-- The octets that a record takes. -/
def recordOctets (record : records.Record) : Nat := record.owner.len.val + (dataOctets record.data).length

/-- The rows that a record takes. An NS record may stand on both sides of a cut, once in each zone. -/
def recordRows (record : records.Record) : Nat := if typeOf record.data = 2#u16 then 2 else 1

/-- These loads fit in tables with these limits. A zone takes three rows: its SOA record, and its NS record on both sides of the cut. -/
structure Fits (limits : responder.Limits) (zones : List responder.store.Zone) (records : List records.Record) (blocked : List names.Name) :
    Prop where
  forZones : zones.length ≤ limits.zones.val
  forRows : 3 * zones.length + (records.map recordRows).sum ≤ limits.records.val
  forBlocked : blocked.length ≤ limits.blocked.val
  forOctets : (zones.map zoneOctets).sum + (records.map recordOctets).sum + (blocked.map fun n => n.len.val).sum ≤ limits.octets.val

/-! ## What may be loaded -/

/-- A TYPE that a record may have. Type 0 is reserved, OPT (41), TKEY (249) and TSIG (250) belong to one message, and 251 to 255 are for
questions alone (RFC 6895, section 3.1). The SOA record (6) comes with the zone, which has only one (RFC 2181, section 6.1). -/
def RecordType (kind : Nat) : Prop := kind ∉ [0, 6, 41, 249, 250] ∧ ¬ (251 ≤ kind ∧ kind ≤ 255)

/-- A TTL has 31 bits (RFC 2181, section 8). -/
def IsTtl (ttl : U32) : Prop := ttl.val < 2 ^ 31

/-- In a zone of the class `cls` the record is an RR: its TYPE is one that a zone holds and its data has the format of this TYPE. No text of it
is longer than 255 octets (RFC 1035, section 3.3), and all of the data is not longer than 65,535 (section 3.2.1). -/
structure IsRR (cls : Fin (2 ^ 16)) (record : records.Record) : Prop where
  type : RecordType (typeOf record.data).val
  ttl : IsTtl record.ttl_s
  texts : ∀ texts, record.data = .Txt texts → ∀ text ∈ texts.val, text.length ≤ 255
  short : (dataOctets record.data).length < 2 ^ 16
  read : ∃ r, RecordRR cls (nameOf record.owner) (typeOf record.data) record.ttl_s (wireOf (dataOctets record.data)) r

/-- The zone is one that a server can serve. Its class is one of data: not 0 or 65535, which are reserved, nor NONE (254) or ANY (255), which
only a query or an update names (RFC 6895, section 3.2). -/
structure IsZone (zone : responder.store.Zone) : Prop where
  rclass : zone.class.val ∉ [0, 254, 255, 65535]
  soaTtl : IsTtl zone.soa_ttl_s
  serverTtl : IsTtl zone.name_server_ttl_s
  soa : ∃ r, RecordRR (fin16 zone.class) (nameOf zone.origin) 6#u16 zone.soa_ttl_s (wireOf (soaOctets zone.soa)) r
  nameServer : ∃ r, RecordRR (fin16 zone.class) (nameOf zone.origin) 2#u16 zone.name_server_ttl_s (wireOf (dataOctets (.Ns zone.name_server))) r

/-! ## The faults of a record -/

/-- `r` stands for the record when it is compared with others. It is the RR of the record. If the data has not the format of its TYPE there is
no such RR. The server may see another fault first, so then an RR with any data stands for the record. -/
structure StandsFor (cls : Fin (2 ^ 16)) (record : records.Record) (r : Dns.RR) : Prop where
  owner : r.name = nameOf record.owner
  type : r.type = fin16 (typeOf record.data)
  rclass : r.rclass = cls
  ttlRaw : r.ttlRaw = fin32 record.ttl_s
  read : ∀ x, RecordRR cls (nameOf record.owner) (typeOf record.data) record.ttl_s (wireOf (dataOctets record.data)) x → r = x

/-- Two RRs that are not the same RR cannot both be in a zone with this origin. -/
inductive Clash (origin : Dns.Name) (a b : Dns.RR) : Prop
  /-- "If a CNAME RR is present at a node, no other data should be present" (RFC 1034, section 3.6.2). KEY, SIG, NXT, RRSIG and NSEC records
  may be (RFC 2181, section 10.1, and RFC 4035, section 2.5). -/
  | cname (isCname : a.type.val = Dns.RRType.cname) (owner : Dns.Name.Equiv b.name a.name) (other : ¬ Dns.BesideCnameType b.type.val)
  /-- A name has one NXT record (RFC 2181, section 5.3.2). -/
  | nxt (isNxt : a.type.val = 30) (other : b.type.val = 30) (owner : Dns.Name.Equiv b.name a.name)
  /-- A name has one DNAME record (RFC 6672, section 2.4). -/
  | dname (isDname : a.type.val = 39) (other : b.type.val = 39) (owner : Dns.Name.Equiv b.name a.name)
  /-- "Resource records MUST NOT exist at any subdomain of the owner of a DNAME RR" (RFC 6672, section 2.4). -/
  | belowDname (isDname : a.type.val = 39) (below : Below b.name a.name)
  /-- "DNAME RRs MUST NOT appear at the same owner name as an NS RR unless the owner name is the zone apex" (RFC 6672, section 2.3). -/
  | dnameAtCut (isNs : a.type.val = Dns.RRType.ns) (cut : Below a.name origin) (isDname : b.type.val = 39) (owner : Dns.Name.Equiv b.name a.name)
  /-- A DS record is at a cut and not below one (RFC 4034, section 5). -/
  | dsBelowCut (isNs : a.type.val = Dns.RRType.ns) (cut : Below a.name origin) (isDs : b.type.val = 43) (below : Below b.name a.name)

/-- The zone `z` of `data` is the one that the program loaded and that `handle` names. -/
structure Named (loads : Loads) (data : Dns.Run.ServedData) (handle : responder.ZoneId) (z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) : Prop where
  mem : z ∈ data.zones
  loaded : ∃ zone, (handle, zone) ∈ loads.zones ∧ nameOf zone.origin = z.1.origin ∧ fin16 zone.class = z.2.1

/-- What is wrong with a record, and the reason that the server gives for it. -/
inductive RecordFault (loads : Loads) (data : Dns.Run.ServedData) (handle : responder.ZoneId) (record : records.Record) : responder.Refusal → Prop
  /-- No zone was loaded that has this handle. -/
  | noZone (none : ∀ zone, (handle, zone) ∉ loads.zones) : RecordFault loads data handle record .Zone
  /-- The record is no RR of the class of its zone. Without a zone, it is no RR of any class. -/
  | noRR (wrong : ∀ cls, (∀ zone, (handle, zone) ∈ loads.zones → fin16 zone.class = cls) → ¬ IsRR cls record) :
      RecordFault loads data handle record .Data
  /-- The owner is a blocked name or below one. -/
  | blocked {n : names.Name} (mem : n ∈ loads.blocked) (below : Dns.Name.AtOrBelow (nameOf record.owner) (nameOf n)) :
      RecordFault loads data handle record .Blocked
  /-- The record is not one of this zone, but of no zone or of another. -/
  | outside {z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {r : Dns.RR} (zone : Named loads data handle z) (is : StandsFor z.2.1 record r)
      (out : ¬ IsIn (data.zones.map fun z => (z.1.origin, z.2.1)) (z.1.origin, z.2.1) r) : RecordFault loads data handle record .Outside
  /-- A DS record is at a cut, so the NS records are loaded before it: "A DS RRset SHOULD be present at a delegation point when the
  child zone is signed" (RFC 4035, section 2.4). -/
  | noCut {z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {r : Dns.RR} (zone : Named loads data handle z) (is : StandsFor z.2.1 record r)
      (isDs : r.type.val = 43) (none : ∀ cut ∈ z.1.cuts, ¬ Dns.Name.Equiv r.name cut) : RecordFault loads data handle record .Outside
  /-- The owner is the origin of another zone, and this zone does not delegate that zone itself: its cut is higher up. An NS record that was
  there before the cut may be loaded again. -/
  | notDelegated {z inner : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {r : Dns.RR} {cut : Dns.Name} (zone : Named loads data handle z)
      (is : StandsFor z.2.1 record r) (isNs : r.type.val = Dns.RRType.ns) (isInner : inner ∈ data.zones) (rclass : inner.2.1 = z.2.1)
      (origin : Dns.Name.Equiv r.name inner.1.origin) (isCut : cut ∈ z.1.cuts) (higher : Below r.name cut)
      (none : ∀ x ∈ z.2.2, x.type.val = Dns.RRType.ns → ¬ Dns.Name.Equiv x.name r.name) : RecordFault loads data handle record .Outside
  /-- The zone has another RR that rules this one out. -/
  | conflict {z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {r x : Dns.RR} (zone : Named loads data handle z) (is : StandsFor z.2.1 record r)
      (mem : x ∈ z.2.2) (other : ¬ Dns.SameRR x r) (clash : Clash z.1.origin x r ∨ Clash z.1.origin r x) :
      RecordFault loads data handle record .Conflict
  /-- All RRs of an RRset have one TTL (RFC 2181, section 5.2). -/
  | ttl {z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {r x : Dns.RR} (zone : Named loads data handle z) (is : StandsFor z.2.1 record r)
      (mem : x ∈ data.held) (same : Dns.SameRRSet x r) (other : x.ttlRaw ≠ r.ttlRaw) : RecordFault loads data handle record .Ttl

/-! ## The faults of a zone -/

/-- What is wrong with a zone, and the reason that the server gives for it. -/
inductive ZoneFault (loads : Loads) (data : Dns.Run.ServedData) (zone : responder.store.Zone) : responder.Refusal → Prop
  | noZone (wrong : ¬ IsZone zone) : ZoneFault loads data zone .Data
  /-- The origin is a blocked name or below one. -/
  | blocked {n : names.Name} (mem : n ∈ loads.blocked) (below : Dns.Name.AtOrBelow (nameOf zone.origin) (nameOf n)) :
      ZoneFault loads data zone .Blocked
  /-- There is a zone with this origin and class already. -/
  | twice {z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} (mem : z ∈ data.zones) (rclass : z.2.1 = fin16 zone.class)
      (origin : Dns.Name.Equiv (nameOf zone.origin) z.1.origin) : ZoneFault loads data zone .Conflict
  /-- The origin is a name of the zone above, which has no cut there. "Zones are delimited by 'zone cuts'" (RFC 2181, section 6), so the NS
  records in the zone above are loaded first. -/
  | notDelegated {z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} (mem : z ∈ data.zones) (rclass : z.2.1 = fin16 zone.class)
      (above : Lowest Below (data.zones.map fun z => (z.1.origin, z.2.1)) (z.1.origin, z.2.1) (nameOf zone.origin))
      (none : ∀ cut ∈ z.1.cuts, ¬ Dns.Name.AtOrBelow (nameOf zone.origin) cut) : ZoneFault loads data zone .Outside
  /-- A zone above has data that would be the new zone's. Only NS records and the DS records at the cut can be on its side. -/
  | taken {z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {x : Dns.RR} (mem : z ∈ data.zones) (rclass : z.2.1 = fin16 zone.class)
      (above : ¬ Dns.Name.AtOrBelow z.1.origin (nameOf zone.origin)) (inZone : x ∈ z.2.2) (below : Dns.Name.AtOrBelow x.name (nameOf zone.origin))
      (notNs : x.type.val ≠ Dns.RRType.ns) (notDs : ¬ (x.type.val = 43 ∧ Dns.Name.Equiv x.name (nameOf zone.origin))) :
      ZoneFault loads data zone .Outside
  /-- The NS record of the zone is one of an RRset, whose RRs have one TTL (RFC 2181, section 5.2). -/
  | ttl {x : Dns.RR} (mem : x ∈ data.held) (rclass : x.rclass = fin16 zone.class) (isNs : x.type.val = Dns.RRType.ns)
      (owner : Dns.Name.Equiv x.name (nameOf zone.origin)) (other : x.ttlRaw ≠ fin32 zone.name_server_ttl_s) : ZoneFault loads data zone .Ttl

/-- What is wrong with a name to block: there is data at or below it. -/
inductive BlockFault (data : Dns.Run.ServedData) (blocked : names.Name) : responder.Refusal → Prop
  | hasData {x : Dns.RR} (mem : x ∈ data.held) (below : Dns.Name.AtOrBelow x.name (nameOf blocked)) : BlockFault data blocked .Blocked

/-! ## The statement -/

/-- What a call says of a load. If it took the load, there is no fault. If not, it says which fault there is, or that there is no room for what
does not fit. -/
def Explained {T : Type} (fits : Prop) (Fault : responder.Refusal → Prop) : core.result.Result T responder.Refusal → Prop
  | .Ok _ => ∀ why, ¬ Fault why
  | .Err .NoRoom => ¬ fits
  | .Err why => Fault why

/-- Whatever a program did before, a load is refused only for a reason that is true, and accepted only if there is none. -/
structure RefusedForAReason {S : Type} (server : Calls S) : Prop where
  zone {limits : responder.Limits} {udp : Nat} {loads : Loads} {s s' : S} (before : Given server limits udp loads s) {zone : responder.store.Zone}
    (origin : NameOk zone.origin) {result : core.result.Result responder.ZoneId responder.Refusal}
    (call : server.addZone s zone = ok (result, s')) :
    ∃ data, Serves loads data ∧
      Explained (Fits limits (loads.zones.map Prod.snd ++ [zone]) (loads.records.map Prod.snd) loads.blocked) (ZoneFault loads data zone) result
  record {limits : responder.Limits} {udp : Nat} {loads : Loads} {s s' : S} (before : Given server limits udp loads s)
    (handle : responder.ZoneId) {record : records.Record} (owner : NameOk record.owner) {result : core.result.Result Unit responder.Refusal}
    (call : server.addRecord s handle record = ok (result, s')) :
    ∃ data, Serves loads data ∧
      Explained (Fits limits (loads.zones.map Prod.snd) (loads.records.map Prod.snd ++ [record]) loads.blocked)
        (RecordFault loads data handle record) result
  block {limits : responder.Limits} {udp : Nat} {loads : Loads} {s s' : S} (before : Given server limits udp loads s) {blocked : names.Name}
    (isName : NameOk blocked) {result : core.result.Result Unit responder.Refusal} (call : server.block s blocked = ok (result, s')) :
    ∃ data, Serves loads data ∧
      Explained (Fits limits (loads.zones.map Prod.snd) (loads.records.map Prod.snd) (loads.blocked ++ [blocked])) (BlockFault data blocked) result

end DnsLoaded
