import DnsEngine.Effect.Resolver.Rows
import DnsEngine.Record.Resolver.Memory

/-! # The connection that `next_close` closes -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t : Tables}

/-- What `next_close` makes of one connection: the key to close, if any. -/
def Closes (mem : resolver.Memory M L S T C R D P) (r : resolver.Resolver M L S T C R D P)
    (conn : connections.ConnectionRow) : Option U64 → Prop
  | some key => conn.link = .Closing key ∨
      conn.link = .Open key ∧ resolver.Resolver.serves mem r key conn.remote = ok false
  | none => (∀ key, conn.link ≠ .Closing key) ∧
      ∀ key, conn.link = .Open key → resolver.Resolver.serves mem r key conn.remote = ok true

/-- The loop from place `i` on. -/
private theorem next_close_loop_ok (tables : TablesOf mem r t) {out : Option Output} (i : Usize)
    (run : resolver.Resolver.next_close_loop mem r i = ok (out, r'.opened, r'.now, r'.draw,
      r'.oldest, r'.settings, r'.lookups, r'.servers, r'.attempts, r'.connections, r'.round_trips,
      r'.addresses, r'.ports)) :
    (∃ key, ∃ conn ∈ t.connections.val, out = some (.Close key) ∧ Closes mem r conn (some key) ∧
      (MemoryLawful mem → ∃ links conns, r' = { r with connections := links } ∧
        TablesOf mem r' { t with connections := conns } ∧
        ∀ other ∈ conns.val, other ∈ t.connections.val ∨ other.link = .Free)) ∨
    out = none ∧ r' = r ∧ ∀ j conn, i.val ≤ j → t.connections.val[j]? = some conn →
      Closes mem r conn none := by
  rw [resolver.Resolver.next_close_loop.eq_def] at run
  by_cases below : i.val < t.connections.val.length
  · have at_ := List.getElem?_eq_getElem below
    simp only [tables.connections, show i < Slice.len t.connections by simpa using below,
      ↓reduceIte, bind_ok, index_eq t.connections i below] at run
    have member := List.getElem_mem below
    generalize t.connections.val[i.val] = conn at run at_ member
    obtain ⟨close, is_, run⟩ := bind_ok_inv run
    have here : Closes mem r conn close := by
      cases link : conn.link <;> simp only [link] at is_
      case Open key =>
        obtain ⟨used, uses, is_⟩ := bind_ok_inv is_
        cases used <;> obtain rfl := ok_inj is_ <;> simp [Closes, link, uses]
      all_goals obtain rfl := ok_inj is_; simp [Closes, link]
    cases close with
    | some key =>
      obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
      obtain ⟨⟨conn', puts⟩, place, run⟩ := bind_ok_inv run
      obtain ⟨⟩ := r'
      cases ok_inj run
      refine .inl ⟨key, conn, member, rfl, here, fun lawful => ?_⟩
      obtain ⟨-, writes⟩ := row_put lawful.connections tables.connections takes place
      refine ⟨_, puts { conn' with link := .Free }, rfl,
        { tables with connections := (writes _).1 }, fun other member => ?_⟩
      rw [(writes _).2] at member
      exact (List.mem_or_eq_of_mem_set member).imp_right fun is_ => by rw [is_]
    | none =>
      obtain ⟨next, step, run⟩ := bind_ok_inv run
      have step : next.val = i.val + 1 := by simpa using add_val step
      refine (next_close_loop_ok tables next run).imp_right
        fun ⟨none_, same, all⟩ => ⟨none_, same, ?_⟩
      intro j other low there
      rcases Nat.eq_or_lt_of_le low with rfl | low
      · exact Option.some.inj (at_.symm.trans there) ▸ here
      · exact all j other (by omega) there
  · simp only [tables.connections, show ¬ i < Slice.len t.connections by simpa using below,
      ↓reduceIte, bind_ok] at run
    obtain ⟨⟩ := r'
    cases ok_inj run
    refine .inr ⟨rfl, rfl, fun j conn low at_ => ?_⟩
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
termination_by t.connections.val.length - i.val
decreasing_by omega

/-- `next_close`: the place of the first connection to close is free. When there is none,
nothing changes. -/
theorem next_close_ok (tables : TablesOf mem r t) {out : Option Output}
    (run : resolver.Resolver.next_close mem r = ok (out, r')) :
    (∃ key, ∃ conn ∈ t.connections.val, out = some (.Close key) ∧ Closes mem r conn (some key) ∧
      (MemoryLawful mem → ∃ links conns, r' = { r with connections := links } ∧
        TablesOf mem r' { t with connections := conns } ∧
        ∀ other ∈ conns.val, other ∈ t.connections.val ∨ other.link = .Free)) ∨
    out = none ∧ r' = r ∧ ∀ conn ∈ t.connections.val, Closes mem r conn none := by
  obtain ⟨_, loops, run⟩ := bind_ok_inv run
  cases ok_inj run
  refine (next_close_loop_ok tables _ loops).imp_right
    fun ⟨none_, same, all⟩ => ⟨none_, same, fun conn member => ?_⟩
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.1 member
  exact all j conn (by simp) at_

end DnsResolver
