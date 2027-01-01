import DnsEngine.Record.Resolver.OwnMemory
import DnsEngine.Top.Loaded.Witness
import DnsEngine.Top.Resolver.BuildReturns
import DnsEngine.Top.Resolver.Calls
import DnsEngine.Top.Resolver.Lookup
import Millis

/-! # A resolver that runs

A program makes a resolver with slices for its tables, and asks it for the addresses of `a.`. The
resolver takes the lookup in. So `resolver_rfc` says something of a run that can be made. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib
open DnsEngineNotation
open DnsLoaded.Witness (table table_len)

set_option autoImplicit false

namespace DnsResolver.Witness

/-- The IPv4 address 192.0.2.`last`. -/
def address (last : U8) : fictionet_core.addresses.Address :=
  .V4 (Array.make 4#usize [192#u8, 0#u8, 2#u8, last])

def builder : builder.Builder Unit where
  limits := { lookups := 1#usize, servers := 2#usize, work := 3#usize, connections := 2#usize }
  addresses := table (address 1#u8) 1#usize
  udp_reply_bytes := 1232#u16
  retry_least_ms := 2000#u64
  first_round_trip_ms := 5000#u64
  sends_per_server := 1#u32
  tcp_wait_ms := 5000#u64
  excluded_ports := table 53#u16 1#usize
  allocator := ()

theorem sound : SettingsOk builder := by
  refine ⟨by simp [builder], by simp [builder], by simp [builder], by simp [builder],
    by simp [builder, table], ?_, by simp [builder], by simp [builder], ?_, ?_, by simp [builder]⟩
  · simp [builder, table, address, Unicast]; decide
  · simp [builder, Dns.Resolver.MinIntervalOk, TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond]
  · simp [builder, Dns.Resolver.NoHistoryRttOk, TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond]

def tables : resolver.Arenas Unit (Slice lookup.LookupRow) (Slice lookup.ServerRow)
    (Slice lookup.Attempt) (Slice connections.ConnectionRow) (Slice round_trips.RoundTrip)
    (Slice fictionet_core.addresses.Address) (Slice U16) where
  lookups := table .EMPTY 1#usize
  servers := table .EMPTY 2#usize
  attempts := table .EMPTY 3#usize
  connections := table .EMPTY 2#usize
  round_trips := table .EMPTY round_trips.ROUND_TRIPS
  addresses := table (address 1#u8) 1#usize
  ports := table 53#u16 1#usize

/-- Its limits have a layout. -/
theorem laid : ∃ n, builder.layout = ok (.Ok n) ∧ Sized builder n := by
  obtain ⟨unfit, -⟩ | ⟨-, few, -⟩ | ⟨-, laid⟩ := layout_answers builder
  · exact absurd (by simp [LimitsFit, builder, table]; scalar_tac) unfit
  · simp [builder, table] at few
  · exact laid

theorem made : ∃ r, builder.Builder.build_in sliceMemory builder (Machines.moment 0#u64) tables = ok (.Ok r) := by
  obtain ⟨answer, run, -, takes⟩ := build_in_returns sliceMemory_lawful builder (Machines.moment 0#u64) tables
  obtain ⟨n, layout, sized⟩ := laid
  obtain ⟨r, rfl⟩ := takes sound (by simp [builder]) (by simp [builder]) ⟨n, layout, by
    obtain ⟨lookups, servers, attempts, connections, trips, own, ports, -⟩ := sized
    constructor <;> intro _ is_ <;> cases ok_inj is_ <;>
      exact (table_len ..).trans (UScalar.eq_of_val_eq (by simp_all [builder, table]))⟩
  exact ⟨r, run⟩

/-- The server 192.0.2.`last`. -/
def serverAt (last : U8) : Server := { remote := ⟨address last, 53#u16⟩, «local» := none }

/-- The address of the host asks each server. -/
theorem reaches (last : U8) :
    ∃ own, resolver.local_for (table (address 1#u8) 1#usize) (serverAt last) = ok (some own) := by
  obtain ⟨own, call, fits⟩ := local_rfc (table (address 1#u8) 1#usize) (serverAt last)
  cases own with
  | some own => exact ⟨own, call⟩
  | none =>
    refine absurd ⟨fun port => ?_, nofun⟩ (fits (address 1#u8) (by simp [table]))
    exact (DnsEngineConfig.same_family_iff ⟨address 1#u8, port⟩ ⟨address last, 53#u16⟩).2 rfl

/-- The program asks the server 192.0.2.53 for the addresses of `a.`. -/
def asked : fictionet_engine_dns.Lookup where
  handle := 1#u64
  question := { «name» := DnsLoaded.Example.origin, qtype := 1#u16, qclass := 1#u16 }
  servers := table (serverAt 53#u8) 1#usize
  deadline := (Machines.moment 10000000#u64)
  edns := .Optional
  tcp_first := false

/-- The program asks two servers, over TCP. -/
def askedBoth : fictionet_engine_dns.Lookup :=
  { asked with
    servers := (Array.make 2#usize [serverAt 53#u8, serverAt 54#u8]).to_slice, tcp_first := true }

/-- A new resolver takes the lookup in. -/
theorem taken {r} {asked : fictionet_engine_dns.Lookup}
    (which : asked = Witness.asked ∨ asked = askedBoth)
    (run : builder.Builder.build_in sliceMemory builder (Machines.moment 0#u64) tables = ok (.Ok r)) :
    ∃ r', resolver.Resolver.take_above sliceMemory r (.Lookup asked) = ok (.Consumed, r') := by
  have shaped := build_in_shaped sliceMemory_lawful _ _ _ run
  obtain ⟨-, -, -, t, tables, many, -, -, -, -, free⟩ := built_ok sliceMemory_lawful run
  obtain ⟨answer, r', call, t', tables', -⟩ := take_above_returns sliceMemory_lawful shaped
    (.Lookup asked) fun _ is_ => by
      cases is_; rcases which with rfl | rfl <;> exact DnsLoaded.Example.origin_ok
  obtain ⟨refused, busy, -⟩ := lookup_rfc _ sliceMemory_lawful r r' t t' tables tables' asked answer call
  have settings := (built_rfc _ _ _ _ _ run).2
  have askable : Askable r.settings asked := by
    rw [settings]
    rcases which with rfl | rfl <;>
      refine ⟨fun _ _ _ _ transfer => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [askedBoth, asked, table, builder, serverAt, address, Dns.Endpoint.Valid,
        DnsQueryWire.queryMessage, DnsQueryWire.u16Fin, Dns.RRType.axfr]
    decide
  have empty : ∀ row ∈ t.lookups.val, row.state = .Free := fun row mem => by
    obtain ⟨slot, at_⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨below, -⟩ := List.getElem?_eq_some_iff.1 at_
    obtain ⟨slot, rfl⟩ := usize_of_le (m := t.lookups.len) (by simpa using below.le)
    exact free slot _ (by simp only [Tables.held, at_]; rfl)
  cases answer with
  | Consumed => exact ⟨r', call⟩
  | Refused =>
    exact ((refused.1 rfl).elim (· askable) fun ⟨row, mem, used, _⟩ => used (empty row mem)).elim
  | Busy =>
    obtain ⟨-, -, full⟩ := busy.1 rfl
    have some_ : t.lookups.val ≠ [] := fun none_ => by
      have := congrArg UScalar.val many
      simp [none_, builder] at this
    obtain ⟨row, mem⟩ := List.exists_mem_of_ne_nil _ some_
    exact absurd (empty row mem) (full row mem)

theorem ran : ∃ r, Ran sliceMemory builder [.built (Machines.moment 0#u64), .above (.Lookup asked) .Consumed] r := by
  obtain ⟨r, run⟩ := made
  obtain ⟨r', call⟩ := taken (.inl rfl) run
  exact ⟨r', .call _ _ _ _ (.built _ _ _ run) (.above _ _ call)⟩

/-- Its run is one of `resolver_rfc`, and holds the lookup. -/
theorem kept : ∃ r run, Ran sliceMemory builder [.built (Machines.moment 0#u64), .above (.Lookup asked) .Consumed] r ∧
    SendsOk (hostOf builder) run ∧ LookupsOk (settingsOf builder sound) run ∧
    ∃ request, .asked 1 request ∈ run := by
  obtain ⟨r, ran⟩ := ran
  obtain ⟨run, shows_, sends, lookups, -⟩ := resolver_rfc sliceMemory sliceMemory_lawful builder sound _
    r ran fun _ _ mem => by simp at mem; rw [mem.1]; exact DnsLoaded.Example.origin_ok
  refine ⟨r, run, ran, sends, lookups, ?_⟩
  generalize is_ : [Did.built (Machines.moment 0#u64), .above (.Lookup asked) .Consumed] = did at shows_
  change [Did.built (Machines.moment 0#u64)] ++ [.above (.Lookup asked) .Consumed] = did at is_
  cases shows_ with
  | built => cases is_
  | above _ before _ _ _ _ shows_ =>
    cases (List.append_inj' is_ rfl).2
    obtain ⟨request, -, rfl⟩ := shows_
    exact ⟨request, by simp [asked]⟩
  | _ => cases (List.append_inj' is_ rfl).2

end DnsResolver.Witness
