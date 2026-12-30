import DnsEngine.Effect.Lib.Search
import DnsEngine.Effect.Resolver.Slots

/-! # Which ports a query cannot go from -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables}

/-- `holds`: the port is in the list. -/
theorem holds_ok {ports : Slice U16} {port : U16} {b : Bool}
    (run : resolver.holds ports port = ok b) : b = true ↔ port ∈ ports.val := by
  rw [show port ∈ ports.val ↔ ∃ own ∈ ports.val, own = port by simp, ← exists_mem]
  refine any_row (rows := ports) (loop := resolver.holds_loop ports port)
    (Fits := fun _ own => own = port) (fun i below r run => ?_) (fun i r past run => ?_) run <;>
    rw [resolver.holds_loop.eq_def] at run
  · simp only [show i < Slice.len ports by simpa using below, ↓reduceIte, bind_ok,
      index_eq ports i below] at run
    split at run
    · exact .inl ⟨by assumption, (ok_inj run).symm⟩
    · exact .inr ⟨by assumption, bind_ok_inv run⟩
  · simpa [past, eq_comm] using run

/-- `from_port`: a query went from this port. -/
theorem from_port_ok {attempts : Slice lookup.Attempt} {port : U16} {b : Bool}
    (run : lookup.from_port attempts port = ok b) :
    b = true ↔ ∃ a ∈ attempts.val, ∃ host server,
      a.route = .Udp host server ∧ host.port = port := by
  rw [← exists_mem]
  refine any_row (rows := attempts) (loop := lookup.from_port_loop attempts port)
    (Fits := fun _ (a : lookup.Attempt) =>
      ∃ host server, a.route = .Udp host server ∧ host.port = port)
    (fun i below r run => ?_) (fun i r past run => ?_) run <;>
    rw [lookup.from_port_loop.eq_def] at run
  · simp only [show i < Slice.len attempts by simpa using below, ↓reduceIte, bind_ok,
      index_eq attempts i below] at run
    cases way : (attempts.val[i.val]).route <;> simp only [way] at run
    · split at run
      · exact .inl ⟨⟨_, _, rfl, by assumption⟩, (ok_inj run).symm⟩
      · refine .inr ⟨?_, bind_ok_inv run⟩
        rintro ⟨_, _, same, port⟩; cases same; contradiction
    · exact .inr ⟨by simp, bind_ok_inv run⟩
  · simpa [past, eq_comm] using run

/-- `port_taken`: a lookup that goes on has a query in flight from this port. -/
theorem port_taken_ok (tables : TablesOf mem r t) {port : U16} {b : Bool}
    (run : resolver.Resolver.port_taken mem r port = ok b) :
    b = true ↔ ∃ slot row, t.Going slot row ∧ ∃ a ∈ t.attemptsOf r.settings slot row,
      ∃ host server, a.route = .Udp host server ∧ host.port = port := by
  simp only [resolver.Resolver.port_taken, tables.lookups, bind_ok] at run
  simp only [Tables.Going, and_assoc]
  refine any_row (rows := t.lookups)
    (loop := resolver.Resolver.port_taken_loop mem r.opened r.now r.draw r.oldest r.settings
      r.lookups r.servers r.attempts r.connections r.round_trips r.addresses r.ports port t.lookups)
    (Fits := fun slot row => row.state = .Live ∧ ∃ a ∈ t.attemptsOf r.settings slot row,
      ∃ host server, a.route = .Udp host server ∧ host.port = port)
    (fun i below b run => ?_) (fun i b past run => ?_) run <;>
    rw [resolver.Resolver.port_taken_loop.eq_def] at run
  · simp only [show i < Slice.len t.lookups by simpa using below, ↓reduceIte, bind_ok,
      index_eq t.lookups i below] at run
    have at_ := List.getElem?_eq_getElem below
    generalize t.lookups.val[i.val] = row at run at_ ⊢
    cases state : row.state <;>
      simp only [state, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    case Live =>
      obtain ⟨attempts, gives, run⟩ := bind_ok_inv run
      obtain ⟨from_, asks, run⟩ := bind_ok_inv run
      refine turn_ok ?_ run
      rw [from_port_ok asks, attempts_of_val (r := r) tables at_ gives]
      simp
    all_goals exact .inr ⟨by simp, bind_ok_inv run⟩
  · simpa [past, eq_comm] using run

end DnsResolver
