import CoreProofs.Lemmas.AddressSame
import DnsEngine.Effect.Lib.Search
import DnsEngine.Record.Resolver.Memory

/-! # The connections of a resolver, and what the program says of them -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- `with_key` finds a connection that has the key, open or to be closed. -/
theorem with_key_ok {rows : Slice connections.ConnectionRow} {key : U64} {found : Option Usize}
    (run : connections.with_key rows key = ok found) :
    (∃ place conn, found = some place ∧ rows.val[place.val]? = some conn ∧
        (conn.link = .Open key ∨ conn.link = .Closing key)) ∨
      found = none ∧ ∀ conn ∈ rows.val, ¬ (conn.link = .Open key ∨ conn.link = .Closing key) := by
  refine first_row (rows := rows)
    (Fits := fun conn : connections.ConnectionRow =>
      conn.link = .Open key ∨ conn.link = .Closing key)
    (loop := connections.with_key_loop rows key)
    (fun i below r run => ?_) (fun i r past run => ?_) run <;>
    rw [connections.with_key_loop.eq_def] at run
  · simp only [show i < Slice.len rows by simpa using below, ↓reduceIte, bind_ok,
      index_eq rows i below, connections.ConnectionRow.key] at run
    cases link : (rows.val[i.val]).link <;> simp only [link, bind_ok] at run ⊢
    case Free | Opening => exact .inr ⟨by simp, bind_ok_inv run⟩
    all_goals
      split at run <;> rename_i same
      · exact .inl ⟨by simp [same], (ok_inj run).symm⟩
      · exact .inr ⟨by simp [same], bind_ok_inv run⟩
  · simpa [past, eq_comm] using run

/-- `being_opened` finds a connection that the program is opening to `remote`. -/
theorem being_opened_ok {rows : Slice connections.ConnectionRow}
    {host : fictionet_core.addresses.Address} {remote : fictionet_core.addresses.Endpoint}
    {place : Usize} (run : connections.being_opened rows host remote = ok (some place)) :
    ∃ conn, rows.val[place.val]? = some conn ∧ conn.remote = remote := by
  have := first_row (rows := rows) (found := some place)
    (Fits := fun conn : connections.ConnectionRow =>
      (∃ deadline, conn.link = .Opening deadline) ∧ conn.local = host ∧ conn.remote = remote)
    (loop := connections.being_opened_loop rows host remote)
    (fun i below r run => by
      rw [connections.being_opened_loop.eq_def] at run
      simp only [show i < Slice.len rows by simpa using below, ↓reduceIte, bind_ok,
        index_eq rows i below, AddressSame.address_eq, AddressSame.endpoint_eq] at run
      cases link : (rows.val[i.val]).link <;> simp only [link] at run ⊢
      case Opening =>
        split at run <;> rename_i same
        · exact .inl ⟨by simpa using same, (ok_inj run).symm⟩
        · exact .inr ⟨by simpa using same, bind_ok_inv run⟩
      all_goals exact .inr ⟨by simp, bind_ok_inv run⟩)
    (fun i r past run => by
      rw [connections.being_opened_loop.eq_def] at run
      simpa [past, eq_comm] using run) run
  obtain ⟨_, conn, same, at_, -, -, is_⟩ | ⟨none_, -⟩ := this
  · cases same; exact ⟨conn, at_, is_⟩
  · simp at none_

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t : Tables}

/-- `opened_or_not`: a connection that was being opened to `remote` has the link `link`. -/
theorem opened_or_not_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    {host : fictionet_core.addresses.Address} {remote : fictionet_core.addresses.Endpoint}
    {link : connections.Link} {answer : Answer}
    (run : resolver.Resolver.opened_or_not mem r host remote link = ok (answer, r')) :
    answer = .Refused ∧ r' = r ∨ answer = .Consumed ∧
      ∃ links conns, ∃ conn : connections.ConnectionRow,
      r' = { r with connections := links } ∧
      TablesOf mem r' { t with connections := conns } ∧ conn.remote = remote ∧
      ∀ other ∈ conns.val, other ∈ t.connections.val ∨ other = { conn with link } := by
  simp only [resolver.Resolver.opened_or_not, tables.connections, bind_ok] at run
  obtain ⟨found, finds, run⟩ := bind_ok_inv run
  cases found with
  | none => cases ok_inj run; exact .inl ⟨rfl, rfl⟩
  | some place =>
    obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
    obtain ⟨⟨conn, puts⟩, there, run⟩ := bind_ok_inv run
    cases ok_inj run
    obtain ⟨at_, writes⟩ := row_put lawful.connections tables.connections takes there
    obtain ⟨_, at_', is_⟩ := being_opened_ok finds
    obtain rfl := Option.some.inj (at_.symm.trans at_')
    refine .inr ⟨rfl, _, puts { conn with link }, conn, rfl,
      { tables with connections := (writes _).1 }, is_, fun other member => ?_⟩
    rw [(writes _).2] at member
    exact List.mem_or_eq_of_mem_set member

end DnsResolver
