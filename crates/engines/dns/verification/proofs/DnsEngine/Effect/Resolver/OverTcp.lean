import DnsEngine.Effect.Resolver.Again
import DnsEngine.Effect.Resolver.Links
import DnsEngine.Effect.Route.IsTcp

/-! # What a query over TCP looks for, and how a connection is asked for -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- `way_to`: an open connection that it gives is one to `remote`. -/
theorem way_to_ok {rows : Slice connections.ConnectionRow}
    {remote : fictionet_core.addresses.Endpoint} {key : U64} {way : connections.Way} (i : Usize)
    (other : way ≠ .Open key)
    (run : connections.way_to_loop rows remote way i = ok (.Open key)) :
    ∃ conn ∈ rows.val, conn.link = .Open key ∧ conn.remote = remote := by
  rw [connections.way_to_loop.eq_def] at run
  by_cases below : i.val < rows.val.length
  · simp only [show i < Slice.len rows by simpa using below, ↓reduceIte, bind_ok,
      index_eq rows i below, AddressSame.endpoint_eq] at run
    have after {way : connections.Way} (other : way ≠ .Open key)
        (run : (do let next ← i + 1#usize; connections.way_to_loop rows remote way next) =
          ok (.Open key)) : ∃ conn ∈ rows.val, conn.link = .Open key ∧ conn.remote = remote := by
      obtain ⟨next, step, run⟩ := bind_ok_inv run
      have step : next.val = i.val + 1 := by simpa using add_val step
      exact way_to_ok next other run
    split at run <;> rename_i same
    · cases link : (rows.val[i.val]).link <;> simp only [link] at run
      case Open own =>
        cases ok_inj run
        exact ⟨_, List.getElem_mem below, link, by simpa using same⟩
      case Opening => exact after (by simp) run
      all_goals exact after other run
    · exact after other run
  · simp only [show ¬ i < Slice.len rows by simpa using below, ↓reduceIte] at run
    exact absurd (ok_inj run) other
termination_by rows.val.length - i.val
decreasing_by omega

/-- `with_id`: a query on the connection has this ID. -/
theorem with_id_ok {attempts : Slice lookup.Attempt} {key : U64} {id : U16} {b : Bool}
    (run : lookup.with_id attempts key id = ok b) :
    b = true ↔ ∃ a ∈ attempts.val, a.route = .Tcp key ∧ a.draw.id = id := by
  rw [← exists_mem]
  refine any_row (rows := attempts) (loop := lookup.with_id_loop attempts key id)
    (Fits := fun _ (a : lookup.Attempt) => a.route = .Tcp key ∧ a.draw.id = id)
    (fun i below r run => ?_) (fun i r past run => ?_) run <;>
    rw [lookup.with_id_loop.eq_def] at run
  · simp only [show i < Slice.len attempts by simpa using below, ↓reduceIte, bind_ok,
      index_eq attempts i below, route_is_tcp_eq] at run
    exact turn_ok (by rw [Bool.and_eq_true, routeIsTcp_iff, decide_eq_true_iff]) run
  · simpa [past, eq_comm] using run

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t : Tables}

/-- `id_taken`: a lookup that goes on has a query on the connection with this ID. -/
theorem id_taken_ok (tables : TablesOf mem r t) {key : U64} {id : U16} {b : Bool}
    (run : resolver.Resolver.id_taken mem r key id = ok b) :
    b = true ↔ ∃ slot row, t.Going slot row ∧ ∃ a ∈ t.attemptsOf r.settings slot row,
      a.route = .Tcp key ∧ a.draw.id = id := by
  simp only [resolver.Resolver.id_taken, tables.lookups, bind_ok] at run
  simp only [Tables.Going, and_assoc]
  refine any_row (rows := t.lookups)
    (loop := resolver.Resolver.id_taken_loop mem r.opened r.now r.draw r.oldest r.settings
      r.lookups r.servers r.attempts r.connections r.round_trips r.addresses r.ports key id
      t.lookups)
    (Fits := fun slot row => row.state = .Live ∧ ∃ a ∈ t.attemptsOf r.settings slot row,
      a.route = .Tcp key ∧ a.draw.id = id)
    (fun i below b run => ?_) (fun i b past run => ?_) run <;>
    rw [resolver.Resolver.id_taken_loop.eq_def] at run
  · simp only [show i < Slice.len t.lookups by simpa using below, ↓reduceIte, bind_ok,
      index_eq t.lookups i below] at run
    have at_ := List.getElem?_eq_getElem below
    generalize t.lookups.val[i.val] = row at run at_ ⊢
    cases state : row.state <;>
      simp only [state, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    case Live =>
      obtain ⟨attempts, gives, run⟩ := bind_ok_inv run
      obtain ⟨has, asks, run⟩ := bind_ok_inv run
      refine turn_ok ?_ run
      rw [with_id_ok asks, attempts_of_val (r := r) tables at_ gives]
      simp
    all_goals exact .inr ⟨by simp, bind_ok_inv run⟩
  · simpa [past, eq_comm] using run

/-- `connect`: a place of the connection table is for the new connection, which costs the
lookup one unit of work. -/
theorem connect_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t) {slot : Usize}
    {row : lookup.LookupRow} (here : t.lookups.val[slot.val]? = some row) {server place : Usize}
    {out : Output}
    (run : resolver.Resolver.connect mem r slot server place = ok (out, r')) :
    ∃ (links : C) (conns : Slice connections.ConnectionRow) (t' : Tables) (left : Usize),
      left.val = row.remaining.val - 1 ∧ (∃ host remote, out = .Connect row.handle host remote) ∧
      Changes mem { r with connections := links } r' { t with connections := conns } t' slot row
        { row with remaining := left } ∧ t'.servers = t.servers ∧ t'.attempts = t.attempts ∧
      ∀ conn ∈ conns.val, conn ∈ t.connections.val ∨ ∃ deadline, conn.link = .Opening deadline := by
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨conns, puts, run⟩ := bind_ok_inv run
  obtain ⟨_, spends, run⟩ := bind_ok_inv run
  obtain ⟨-, stored, set⟩ := written lawful.connections tables.connections takes puts
  obtain ⟨t', left, less, c, servers, attempts⟩ := spend_ok
    (r := { r with connections := back conns }) (t := { t with connections := conns })
    lawful { tables with connections := stored } here spends
  simp only [c.tables.lookups, bind_ok, (slice_index_iff _ _ _).2 c.at_] at run
  cases ok_inj run
  refine ⟨_, conns, t', left, less, ⟨_, _, rfl⟩, c, servers, attempts, fun conn member => ?_⟩
  rw [set] at member
  exact (List.mem_or_eq_of_mem_set member).imp_right fun is_ => ⟨_, by rw [is_]⟩

end DnsResolver
