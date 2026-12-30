import DnsEngine.Effect.Resolver.Again
import DnsEngine.Effect.Resolver.Links
import DnsEngine.Effect.Route.IsTcp
import DnsEngine.Record.Resolver.Blocked

/-! # What a query over TCP looks for, and how a connection is asked for -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- `way_to`, from place `i` on. -/
theorem way_to_ok {rows : Slice connections.ConnectionRow}
    {remote : fictionet_core.addresses.Endpoint} {found way : connections.Way} (i : Usize)
    (before : WayTo remote (rows.val.take i.val) way) (shut : ∀ key, way ≠ .Open key)
    (run : connections.way_to_loop rows remote way i = ok found) : WayTo remote rows.val found := by
  rw [connections.way_to_loop.eq_def] at run
  by_cases below : i.val < rows.val.length
  · simp only [show i < Slice.len rows by simpa using below, ↓reduceIte, bind_ok,
      index_eq rows i below, AddressSame.endpoint_eq] at run
    have more := List.take_succ_eq_append_getElem below
    have after {way' : connections.Way} (now : WayTo remote (rows.val.take (i.val + 1)) way')
        (shut : ∀ key, way' ≠ .Open key)
        (run : (do let next ← i + 1#usize; connections.way_to_loop rows remote way' next) =
          ok found) : WayTo remote rows.val found := by
      obtain ⟨next, step, run⟩ := bind_ok_inv run
      have step : next.val = i.val + 1 := by simpa using add_val step
      exact way_to_ok next (step ▸ now) shut run
    -- The connection at `i` is no way to `remote`.
    have stays (other : (rows.val[i.val]).remote = remote →
        (∀ key, (rows.val[i.val]).link ≠ .Open key) ∧
          ∀ deadline, (rows.val[i.val]).link ≠ .Opening deadline) :
        WayTo remote (rows.val.take (i.val + 1)) way := by
      rw [more]
      cases way with
      | Open key => exact absurd rfl (shut key)
      | Opening =>
        obtain ⟨none_, conn, member, is_⟩ := before
        exact ⟨List.forall_mem_append.2 ⟨none_, fun conn mem same => by
            cases List.mem_singleton.1 mem; exact (other same).1⟩,
          conn, List.mem_append_left _ member, is_⟩
      | None => exact List.forall_mem_append.2 ⟨before, fun conn mem => by
          cases List.mem_singleton.1 mem; exact other⟩
    split at run <;> rename_i same
    · cases link : (rows.val[i.val]).link <;> simp only [link] at run
      case Open own =>
        cases ok_inj run
        exact ⟨_, List.getElem_mem below, link, by simpa using same⟩
      case Opening deadline =>
        refine after (way' := .Opening) ?_ (by simp) run
        rw [more]
        refine ⟨List.forall_mem_append.2 ⟨fun conn member is_ => ?_, fun conn mem _ => by
            cases List.mem_singleton.1 mem; simp [link]⟩,
          _, List.mem_append_right _ (List.mem_singleton_self _), by simpa using same, deadline, link⟩
        cases way with
        | Open key => exact absurd rfl (shut key)
        | Opening => exact before.1 conn member is_
        | None => exact (before conn member is_).1
      all_goals exact after (stays (by simp [link])) shut run
    · exact after (stays fun is_ => absurd is_ (by simpa using same)) shut run
  · simp only [show ¬ i < Slice.len rows by simpa using below, ↓reduceIte] at run
    rw [List.take_of_length_le (Nat.not_lt.1 below)] at before
    exact ok_inj run ▸ before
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

/-- `connect`: a place of the connection table is for the new connection to the server, which costs
the lookup one unit of work. -/
theorem connect_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t) {slot : Usize}
    {row : lookup.LookupRow} (here : t.lookups.val[slot.val]? = some row) {server place : Usize}
    {s : lookup.ServerRow} (there : (t.serversOf r.settings slot row)[server.val]? = some s)
    {out : Output}
    (run : resolver.Resolver.connect mem r slot server place = ok (out, r')) :
    ∃ (links : C) (conns : Slice connections.ConnectionRow) (t' : Tables) (left : Usize),
      left.val = row.remaining.val - 1 ∧ out = .Connect row.handle s.local s.remote ∧
      Changes mem { r with connections := links } r' { t with connections := conns } t' slot row
        { row with remaining := left } ∧ t'.servers = t.servers ∧ t'.attempts = t.attempts ∧
      ∀ conn ∈ conns.val, conn ∈ t.connections.val ∨ ∃ deadline, conn.link = .Opening deadline ∧
        deadline.val = r.now.val + r.settings.tcp_wait_ms.val := by
  obtain ⟨_, gives, run⟩ := bind_ok_inv run
  obtain ⟨_, reads, run⟩ := bind_ok_inv run
  obtain ⟨_, plus, run⟩ := bind_ok_inv run
  rw [slice_index_iff, servers_of_val tables here gives, there] at reads
  cases reads
  obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨conns, puts, run⟩ := bind_ok_inv run
  obtain ⟨_, spends, run⟩ := bind_ok_inv run
  obtain ⟨-, stored, set⟩ := written lawful.connections tables.connections takes puts
  obtain ⟨t', left, less, c, servers, attempts⟩ := spend_ok
    (r := { r with connections := back conns }) (t := { t with connections := conns })
    lawful { tables with connections := stored } here spends
  simp only [c.tables.lookups, bind_ok, (slice_index_iff _ _ _).2 c.at_] at run
  cases ok_inj run
  refine ⟨_, conns, t', left, less, rfl, c, servers, attempts, fun conn member => ?_⟩
  rw [set] at member
  exact (List.mem_or_eq_of_mem_set member).imp_right fun is_ => ⟨_, by rw [is_], add_val plus⟩

end DnsResolver
