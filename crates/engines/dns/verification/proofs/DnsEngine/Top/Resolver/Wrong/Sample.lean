import DnsEngine.Effect.Names.WithCase
import DnsEngine.Record.Resolver.OwnMemory
import DnsEngine.Record.Resolver.Shape
import DnsEngine.Top.Loaded.Witness

/-! # A resolver for the wrong versions of its steps

It has slices for its tables. A lookup for the addresses of `a.` goes on, with one query in flight
to its one server, 192.0.2.53, and work for one more. The resolver has run for 3 seconds, and the
query went out after the first. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsLoaded.Witness (table)

set_option autoImplicit false

namespace DnsResolver.Wrong

abbrev Sample := resolver.Resolver Unit (Slice lookup.LookupRow) (Slice lookup.ServerRow)
  (Slice lookup.Attempt) (Slice connections.ConnectionRow) (Slice round_trips.RoundTrip)
  (Slice fictionet_core.addresses.Address) (Slice U16)

/-- Its tables, as its memory shows them. -/
def Sample.tables (r : Sample) : Tables :=
  ⟨r.lookups, r.servers, r.attempts, r.connections, r.round_trips, r.addresses, r.ports⟩

theorem Sample.tables_of (r : Sample) : TablesOf sliceMemory r r.tables :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every row of a table, changed by `change`. -/
def each {Row : Type} (change : Row → Row) (rows : Slice Row) : Slice Row :=
  .from (rows.val.map change) (by simp)

theorem each_table {Row : Type} (change : Row → Row) (row : Row) (length : Usize) :
    each change (table row length) = table (change row) length :=
  Slice.ext _ _ (by simp [each, table])

/-- The IPv4 address 192.0.2.`last`. -/
def address (last : U8) : fictionet_core.addresses.Address :=
  .V4 (Array.make 4#usize [192#u8, 0#u8, 2#u8, last])

def server : lookup.ServerRow where
  remote := ⟨address 53#u8, 53#u16⟩
  «local» := address 1#u8
  removed := false
  tried := false
  udp_sends := 0#u32
  tcp_sends := 0#u32
  next := 0#u64

/-- The lookup, with EDNS as `mode` says, over TCP or UDP. -/
def row (mode : EdnsMode) (tcp : Bool) (qtype : U16 := 1#u16) : lookup.LookupRow where
  state := .Live
  handle := 1#u64
  question := { «name» := DnsLoaded.Example.origin, qtype, qclass := 1#u16 }
  deadline := 10000#u64
  mode := mode
  tcp_first := false
  servers := 1#usize
  attempts := 1#usize
  next := 0#u64
  remaining := 1#usize
  tcp := tcp
  edns := true
  udp_bytes := 1232#u16
  middle_size_tried := false
  preferred := none

def draw (id port : U16) : Draw := { id, port, case := Array.repeat 32#usize 0#u8 }

/-- The query in flight. -/
def query (id : U16) (route : fictionet_engine_dns.Route) : lookup.Attempt where
  route := route
  draw := draw id 4096#u16
  opt := some 1232#u16
  sent := 1000#u64
  server := 0#usize

/-- One over UDP, with the ID 30. -/
def udp : lookup.Attempt := query 30#u16 (.Udp ⟨address 1#u8, 4096#u16⟩ server.remote)

def settings : resolver.Settings where
  servers := 1#usize
  work := 2#usize
  udp_reply_bytes := 1232#u16
  retry_least_ms := 2000#u64
  first_round_trip_ms := 5000#u64
  sends_per_server := 2#u32
  tcp_wait_ms := 5000#u64

/-- A connection to the server. -/
def connection : connections.ConnectionRow where
  link := .Open 1#u64
  «local» := address 1#u8
  remote := server.remote

/-- The resolver. It has one connection open, and it may not send from port 5000. -/
def sample (row : lookup.LookupRow) (flight : lookup.Attempt) : Sample where
  opened := 0#u64
  now := 3000#u64
  draw := none
  oldest := 0#usize
  settings := settings
  lookups := table row 1#usize
  servers := table server 1#usize
  attempts := table flight 2#usize
  connections := table connection 1#usize
  round_trips := table .EMPTY round_trips.ROUND_TRIPS
  addresses := table (address 1#u8) 1#usize
  ports := table 5000#u16 1#usize

variable {mode : EdnsMode} {tcp : Bool} {qtype : U16}

theorem going {flight : lookup.Attempt} : (sample (row mode tcp qtype) flight).tables.Going 0#usize
    (row mode tcp qtype) := ⟨rfl, rfl⟩

theorem connections_are {r : lookup.LookupRow} {flight : lookup.Attempt} :
    (sample r flight).tables.connections.val = [connection] := rfl

theorem row_is {r row' : lookup.LookupRow} {slot : Usize}
    (at_ : (table r 1#usize).val[slot.val]? = some row') : slot = 0#usize ∧ row' = r := by
  simp only [table, Slice.from_val, List.getElem?_replicate] at at_
  split at at_ <;> cases at_
  exact ⟨UScalar.eq_of_val_eq (by scalar_tac), rfl⟩

theorem going_is {r row' : lookup.LookupRow} {flight : lookup.Attempt} {slot : Usize}
    (going : (sample r flight).tables.Going slot row') : slot = 0#usize ∧ row' = r :=
  row_is going.1

theorem servers_are (r : Sample) (rows : r.servers = table server 1#usize) :
    r.tables.serversOf settings 0#usize (row mode tcp qtype) = [server] := by
  simp [Tables.serversOf, Sample.tables, rows, table, row]

theorem attempts_are {flight : lookup.Attempt} (r : Sample)
    (rows : r.attempts = table flight 2#usize) :
    r.tables.attemptsOf settings 0#usize (row mode tcp qtype) = [flight] := by
  simp [Tables.attemptsOf, Sample.tables, rows, table, row]

/-- Its lookup asks each server once. -/
theorem apart (r : Sample) (rows : r.servers = table server 1#usize) :
    (endpoints (r.tables.serversOf settings 0#usize (row mode tcp qtype))).Nodup := by
  simp [servers_are r rows, endpoints]

/-- The name it asks for is one. -/
theorem named : ∃ n, Dns.Name.Valid n ∧
    DnsQueryWire.nameOf (row mode tcp qtype).question = Dns.Name.flat n :=
  ⟨_, DnsLoaded.Example.origin_named.valid, DnsQueryWire.nameOf_eq DnsLoaded.Example.origin_named⟩

/-- Its query asks for `a.`, in the case that the draw gives. -/
theorem cased : ∃ cased, names.Name.with_case DnsLoaded.Example.origin (Array.repeat 32#usize 0#u8) =
    ok cased ∧ DnsQueryWire.nameOf ⟨cased, qtype, 1#u16⟩ = Dns.Name.flat [[97]] :=
  ⟨_, DnsEffect.Names.with_case_eq _ _, by simp only [DnsQueryWire.nameOf]; decide +kernel⟩

/-- Its tables have their shape, so its calls return. -/
theorem shape {id : U16} {route : fictionet_engine_dns.Route} :
    Shape (sample (row mode tcp qtype) (query id route))
      (sample (row mode tcp qtype) (query id route)).tables where
  settings := by constructor <;> simp [sample, settings]
  now := by change 3000 ≤ 2 ^ 61 ∧ 0 + 3000 ≤ U64.max / 1000; scalar_tac
  servers := by simp [sample, Sample.tables, table, settings]
  attempts := by simp [sample, Sample.tables, table, settings]
  oldest := by
    simp only [Sample.tables, sample, table, Slice.from_val, List.length_replicate]
    simp [round_trips.ROUND_TRIPS]
  means pair member := by
    simp only [Sample.tables, sample, table, Slice.from_val, List.mem_replicate] at member
    simp [member.2, round_trips.RoundTrip.EMPTY]
  rows slot row' at_ := by
    obtain ⟨rfl, rfl⟩ := row_is at_
    rw [show (sample _ (query _ _)).settings = settings from rfl,
      show (sample _ (query _ _)).now = 3000#u64 from rfl, servers_are _ rfl, attempts_are _ rfl]
    exact {
      apart := by simp [endpoints]
      servers := by simp [row, settings]
      asks := by simp [row]
      work := by simp [row, settings]
      preferred := by simp [row]
      attempts := by simp [row, query]
      named := fun _ => named }

end DnsResolver.Wrong
