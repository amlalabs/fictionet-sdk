import DnsEngine.Effect.Resolver.Acts
import DnsEngine.Effect.Resolver.Closes
import DnsEngine.Effect.Resolver.Ends

/-! # What the resolver gives, and what that changes -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}

/-- No lookup is over. -/
def NoneOver (r : resolver.Resolver M L S T C R D P) (t : Tables) : Prop :=
  ∀ slot x, t.held r.settings slot = some x → x.row.state = .Free ∨
    x.row.state = .Live ∧ x.Goes r.now

/-- Lookups that are due and have nothing to do yet wait on, and then the resolver gives
`out`. -/
def GaveAfter (mem : resolver.Memory M L S T C R D P) (r r' : resolver.Resolver M L S T C R D P)
    (t t' : Tables) (out : Option Output) : Prop :=
  ∃ r₁ t₁, TablesOf mem r₁ t₁ ∧ Shape r₁ t₁ ∧ Waits r r₁ t t₁ ∧ Keeps r₁ r' t₁ t' ∧ r'.now = r₁.now ∧
    match out with
    | none => r' = r₁
    | some out => Gave r₁ r' t₁ t' out

/-- The loop of `give` over the lookups from place `i` on. -/
private theorem give_loop_ok {r r' : resolver.Resolver M L S T C R D P} {t : Tables}
    (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    {out : Option Output} (i : Usize)
    (run : resolver.Resolver.give_loop mem r i = ok (out, r')) :
    ∃ t', TablesOf mem r' t' ∧ GaveAfter mem r r' t t' out := by
  rw [resolver.Resolver.give_loop.eq_def] at run
  simp only [tables.lookups, bind_ok] at run
  by_cases below : i.val < t.lookups.val.length
  · simp only [show i < Slice.len t.lookups by simpa using below, ↓reduceIte, bind_ok,
      index_eq t.lookups i below] at run
    have at_ := List.getElem?_eq_getElem below
    generalize t.lookups.val[i.val] = row at run at_
    obtain ⟨live, lives, run⟩ := bind_ok_inv run
    split at run <;> rename_i acts
    · obtain ⟨state, due⟩ : row.state = .Live ∧ row.next.val ≤ r.now.val := by
        cases state : row.state <;> rw [state] at lives <;> cases ok_inj lives <;>
          simp_all [UScalar.le_equiv]
      obtain ⟨⟨given, r₁⟩, act, run⟩ := bind_ok_inv run
      obtain ⟨t₁, tables₁, after⟩ := act_ok lawful tables shape ⟨at_, state⟩ due act
      cases given with
      | some given =>
        cases ok_inj run
        obtain ⟨keeps, now, gave⟩ := after
        exact ⟨t₁, tables₁, r, t, tables, shape, .refl, keeps, now, gave⟩
      | none =>
        obtain ⟨waited, shape₁, same⟩ := after
        obtain ⟨next, step, run⟩ := bind_ok_inv run
        have step : next.val = i.val + 1 := by simpa using add_val step
        obtain ⟨t', tables', r₂, t₂, tables₂, shape₂, waits, rest⟩ :=
          give_loop_ok lawful tables₁ shape₁ next run
        exact ⟨t', tables', r₂, t₂, tables₂, shape₂, waited.trans waits, rest⟩
    · obtain ⟨next, step, run⟩ := bind_ok_inv run
      have step : next.val = i.val + 1 := by simpa using add_val step
      exact give_loop_ok lawful tables shape next run
  · simp only [show ¬ i < Slice.len t.lookups by simpa using below, ↓reduceIte] at run
    obtain ⟨key, _, -, rfl, -, closes⟩ | ⟨rfl, rfl, -⟩ := next_close_ok tables run
    · obtain ⟨_, conns, rfl, tables', closed⟩ := closes lawful
      exact ⟨_, tables', r, t, tables, shape, .refl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl,
        fun conn member key link => (closed conn member).resolve_right (by simp [link]), .inl rfl⟩
    · exact ⟨t, tables, r', t, tables, shape, .refl, Waits.refl.toKeeps, rfl, rfl⟩
termination_by t.lookups.val.length - i.val
decreasing_by all_goals omega

/-- `give`: first the end of a lookup that is over. When none is, one lookup that is due
acts, after others that had to wait on. Then a connection is closed. -/
theorem give_ok {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables}
    (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (tables' : TablesOf mem r' t')
    (shape : Shape r t) {out : Option Output}
    (run : resolver.Resolver.give mem r = ok (out, r')) :
    (∃ slot x why, t.held r.settings slot = some x ∧ x.row.state ≠ .Free ∧
        (x.row.state = .Ended why ∨ x.row.state = .Live ∧ lookup.over x.row r.now = ok (some why)) ∧
        out = some (.Failed x.row.handle why) ∧ Keeps r r' t t' ∧ r'.now = r.now ∧
        r'.draw = r.draw ∧ t'.connections = t.connections ∧
        OnlyAt r.settings t t' slot (x.become .Free)) ∨
    NoneOver r t ∧ GaveAfter mem r r' t t' out := by
  obtain ⟨⟨ended, r₁⟩, ends, run⟩ := bind_ok_inv run
  obtain ⟨slot, row, why, t₁, over, rfl, c, servers, attempts⟩ | ⟨rfl, tables₁, r₁_, none_⟩ :=
    next_end_ok lawful tables ends
  · cases ok_inj run
    obtain rfl := c.tables.unique tables'
    obtain ⟨keeps, now, draw, connections⟩ := c.keeps
    refine .inl ⟨slot, ⟨row, t.serversOf r.settings slot row, t.attemptsOf r.settings slot row⟩,
      why, by rw [Tables.held, c.before]; rfl, ?_, over, rfl, keeps, now, draw, connections,
      c.onlyRow shape.rows servers attempts rfl⟩
    rcases over with is_ | ⟨is_, -⟩ <;> simp [is_]
  · refine .inr ⟨fun slot x held => ?_, ?_⟩
    · obtain ⟨row, at_, rfl⟩ := Option.map_eq_some_iff.1 held
      exact none_ row (List.mem_of_getElem? at_)
    · obtain ⟨t₂, tables₂, r₂, t₃, tables₃, shape₃, waits, rest⟩ :=
        give_loop_ok lawful tables₁ (by rw [r₁_]; exact { shape with }) _ run
      obtain rfl := tables₂.unique tables'
      rw [r₁_] at waits
      exact ⟨r₂, t₃, tables₃, shape₃, { waits with }, rest⟩

end DnsResolver
