import DnsEngine.Effect.Resolver.Acts
import DnsEngine.Effect.Resolver.Closes
import DnsEngine.Effect.Resolver.Ends
import DnsEngine.Lemmas.Resolver.Connections
import DnsEngine.Top.Resolver.Over

/-! # What the resolver gives, and what that changes -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}

/-- A lookup goes on until its deadline, or until it is due without work left. -/
theorem goes_iff {x : Held} {now : U64} (live : x.row.state = .Live) :
    x.Goes now ↔ now.val < x.row.deadline.val ∧
      (0 < x.row.remaining.val ∨ now.val < x.row.next.val) := by
  obtain ⟨why, is_, -, -, none_, -⟩ := over_rfc x.row now live
  rw [Held.Goes, is_, ok.injEq, none_]
  omega

/-- No lookup is over. -/
def NoneOver (r : resolver.Resolver M L S T C R D P) (t : Tables) : Prop :=
  ∀ slot x, t.held r.settings slot = some x → x.row.state = .Free ∨
    x.row.state = .Live ∧ x.Goes r.now

/-- Lookups that wait on do not run out of time or work. -/
theorem NoneOver.waits {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables}
    (none_ : NoneOver r t) (waits : Waits r r' t t') : NoneOver r' t' := by
  intro slot x at_
  rw [waits.settings] at at_
  obtain ⟨y, was, next, later, -, rfl⟩ := waits.held.back at_
  refine (none_ slot y was).imp id fun ⟨live, goes⟩ => ⟨live, ?_⟩
  rw [waits.now]
  exact (goes_iff (by exact live)).2
    (((goes_iff live).1 goes).imp_right (·.imp_right (·.trans_le later)))

/-- The resolver has nothing to do: each lookup rests, and no connection is one to close. -/
def Idles (r : resolver.Resolver M L S T C R D P) (t : Tables) : Prop :=
  (∀ slot, Rests r.settings t r.now r.draw slot) ∧ ∀ conn ∈ t.connections.val,
    (∀ key, conn.link ≠ .Closing key) ∧
      ∀ key, conn.link = .Open key → Serves r.settings t key conn.remote

/-- Lookups that are due and have nothing to do yet wait on, and then the resolver gives
`out`. -/
def GaveAfter (mem : resolver.Memory M L S T C R D P) (r r' : resolver.Resolver M L S T C R D P)
    (t t' : Tables) (out : Option Output) : Prop :=
  ∃ r₁ t₁, TablesOf mem r₁ t₁ ∧ Shape r₁ t₁ ∧ Waits r r₁ t t₁ ∧ Keeps r₁ r' t₁ t' ∧ r'.now = r₁.now ∧
    match out with
    | none => r' = r₁ ∧ Idles r₁ t₁
    | some out => Gave r₁ r' t₁ t' out

/-- `serves` answers whether the connection `Serves` a lookup. -/
theorem serves_iff {r : resolver.Resolver M L S T C R D P} {t : Tables} (tables : TablesOf mem r t)
    {key : U64} {remote : fictionet_core.addresses.Endpoint} {b : Bool}
    (run : resolver.Resolver.serves mem r key remote = ok b) :
    b = true ↔ Serves r.settings t key remote := by
  rw [serves_ok tables run]
  constructor
  · rintro ⟨slot, row, going, serves⟩
    exact ⟨slot, _, going.held, going.2, serves⟩
  · rintro ⟨slot, x, held, live, serves⟩
    obtain ⟨row, at_, rfl⟩ := Option.map_eq_some_iff.1 held
    exact ⟨slot, row, ⟨at_, live⟩, serves⟩

/-- A connection in use serves a lookup. -/
theorem InUse.serves {set : resolver.Settings} {t : Tables} {now key : U64}
    {remote : fictionet_core.addresses.Endpoint} (used : InUse set t now key remote) :
    Serves set t key remote := by
  obtain ⟨slot, x, held, live, tcp, way⟩ := used
  refine ⟨slot, x, held, live, tcp, way.imp ?_ fun ⟨a, member, route, _⟩ => ⟨a, member, route⟩⟩
  rintro ⟨k, s, next, same⟩
  have := (List.mem_filter.1 next.2.1).2
  exact ⟨s, List.mem_of_getElem? next.1, by simpa using (Bool.and_eq_true_iff.1 this).1, same⟩

/-- The loop of `give` over the lookups from place `i` on. Those before it rest. -/
private theorem give_loop_ok {r r' : resolver.Resolver M L S T C R D P} {t : Tables}
    (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    {out : Option Output} (i : Usize)
    (rests : ∀ slot : Usize, slot.val < i.val → Rests r.settings t r.now r.draw slot)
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
        obtain ⟨waited, shape₁, same, rested⟩ := after
        obtain ⟨next, step, run⟩ := bind_ok_inv run
        have step : next.val = i.val + 1 := by simpa using add_val step
        obtain ⟨t', tables', r₂, t₂, tables₂, shape₂, waits, rest⟩ :=
          give_loop_ok lawful tables₁ shape₁ next (fun slot low => by
            rcases Nat.lt_or_eq_of_le (show slot.val ≤ i.val by omega) with low | here
            · exact (rests slot low).waits waited
            · exact UScalar.eq_of_val_eq here ▸ rested) run
        exact ⟨t', tables', r₂, t₂, tables₂, shape₂, waited.trans waits, rest⟩
    · obtain ⟨next, step, run⟩ := bind_ok_inv run
      have step : next.val = i.val + 1 := by simpa using add_val step
      refine give_loop_ok lawful tables shape next (fun slot low => ?_) run
      rcases Nat.lt_or_eq_of_le (show slot.val ≤ i.val by omega) with low | here
      · exact rests slot low
      · intro x held state
        rw [Tables.held, here, at_] at held
        cases held
        rw [show row.state = .Live from state] at lives
        cases ok_inj lives
        exact .inl (by simpa [UScalar.le_equiv] using acts)
  · simp only [show ¬ i < Slice.len t.lookups by simpa using below, ↓reduceIte] at run
    obtain ⟨key, conn, member, rfl, why, closes⟩ | ⟨rfl, rfl, idle⟩ := next_close_ok tables run
    · obtain ⟨_, conns, rfl, tables', puts⟩ := closes lawful
      refine ⟨_, tables', r, t, tables, shape, .refl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl,
        fun _ => ⟨conn, why.symm.imp_left And.left, puts⟩, .inl rfl, conn, member,
        why.imp_right (.imp_right fun serves => ?_)⟩
      have unserved : ¬ Serves r.settings t key conn.remote := fun is_ =>
        nomatch (serves_iff tables serves).2 is_
      exact ⟨fun used => unserved used.serves, .inl unserved⟩
    · refine ⟨t, tables, r', t, tables, shape, .refl, Waits.refl.toKeeps, rfl, rfl,
        fun slot => ?_, fun conn member => (idle conn member).imp_right fun open_ key link =>
          (serves_iff tables (open_ key link)).1 rfl⟩
      rcases Nat.lt_or_ge slot.val i.val with low | past
      · exact rests slot low
      · intro x held _
        rw [Tables.held, List.getElem?_eq_none (by omega)] at held
        cases held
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
        give_loop_ok lawful tables₁ (by rw [r₁_]; exact { shape with }) _ (by simp) run
      obtain rfl := tables₂.unique tables'
      rw [r₁_] at waits
      exact ⟨r₂, t₃, tables₃, shape₃, { waits with }, rest⟩

end DnsResolver
