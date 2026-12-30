import DnsEngine.Lemmas.Resolver.QueryMessage
import DnsEngine.Top.Resolver.Run

/-! # What a resolver holds

`TablesOf mem r t`: `t` are the tables of the resolver `r`, whatever memory they
are in. The statements on one call read a resolver by them. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type}

/-- The tables of a resolver. -/
structure Tables where
  lookups : Slice lookup.LookupRow
  servers : Slice lookup.ServerRow
  attempts : Slice lookup.Attempt
  connections : Slice connections.ConnectionRow
  roundTrips : Slice round_trips.RoundTrip
  addresses : Slice fictionet_core.addresses.Address
  ports : Slice U16

/-- `t` are the tables that `r` keeps in its memory. -/
structure TablesOf (mem : resolver.Memory M L S T C R D P)
    (r : resolver.Resolver M L S T C R D P) (t : Tables) : Prop where
  lookups : mem.coreconvertAsRefSelf_LookupsSliceLookupRowInst.as_ref r.lookups = ok t.lookups
  servers : mem.coreconvertAsRefSelf_ServersSliceServerRowInst.as_ref r.servers = ok t.servers
  attempts : mem.coreconvertAsRefSelf_AttemptsSliceAttemptInst.as_ref r.attempts = ok t.attempts
  connections : mem.coreconvertAsRefSelf_ConnectionsSliceConnectionRowInst.as_ref r.connections =
    ok t.connections
  roundTrips : mem.coreconvertAsRefSelf_RoundTripsSliceRoundTripInst.as_ref r.round_trips =
    ok t.roundTrips
  addresses : mem.coreconvertAsRefSelf_AddressesSliceAddressInst.as_ref r.addresses =
    ok t.addresses
  ports : mem.coreconvertAsRefSelf_PortsSliceU16Inst.as_ref r.ports = ok t.ports

namespace Tables

variable (t : Tables) (set : resolver.Settings) (slot : Usize) (row : lookup.LookupRow)

/-- `row`, at `slot`, is a lookup that goes on. -/
def Going : Prop := t.lookups.val[slot.val]? = some row ∧ row.state = .Live

/-- The servers of the lookup `row` at `slot`. -/
def serversOf : List lookup.ServerRow :=
  (t.servers.val.drop (slot.val * set.servers.val)).take row.servers.val

/-- Its queries in flight, the oldest first. -/
def attemptsOf : List lookup.Attempt :=
  (t.attempts.val.drop (slot.val * set.work.val)).take row.attempts.val

end Tables

/-- A native way as the run's. -/
def wayOf : fictionet_engine_dns.Route → Route
  | .Udp host server => .udp epOf(host) epOf(server)
  | .Tcp key => .tcp key.val

/-- `s` is the query `a` for `q`: the name in the case that its draw gave. -/
def SentBy (q : Question) (a : lookup.Attempt) (s : Sent) : Prop :=
  ∃ cased, names.Name.with_case q.name a.draw.case = ok cased ∧
    s = ⟨a.draw.id, DnsQueryWire.nameOf { q with «name» := cased }, q.qtype, q.qclass, a.opt⟩

/-- `m` is what the native message `msg` was read from, `octets`. -/
def ReadFrom (octets : Slice U8) (msg : message.Message) (m : Dns.Message) : Prop :=
  (∃ rows left, message.Message.read octets rows = ok (.Ok msg, left)) ∧
    Dns.decodeLenient wire(octets.val) = .ok m

end DnsResolver
