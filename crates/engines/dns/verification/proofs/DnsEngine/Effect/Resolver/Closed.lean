import DnsEngine.Effect.Resolver.Forget
import DnsEngine.Effect.Resolver.Links
import DnsEngine.Lemmas.Resolver.OnlyAt

/-! # A connection that is gone -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}

/-- The queries in flight of the lookup `row` at place `j`, in the table `all`. -/
private def queries (set : resolver.Settings) (all : Slice lookup.Attempt) (j : Nat)
    (row : lookup.LookupRow) : List lookup.Attempt :=
  (all.val.drop (j * set.work.val)).take row.attempts.val

/-- The loop of `closed`: each lookup from place `slot` on forgets the connection. -/
private theorem closed_loop_ok (lawful : MemoryLawful mem) {now key : U64}
    {set set' : resolver.Settings} {table table' : T} {all : Slice lookup.Attempt}
    (is_ : mem.coreconvertAsRefSelf_AttemptsSliceAttemptInst.as_ref table = ok all)
    {rows rows' : Slice lookup.LookupRow} (slot : Usize)
    (few : ∀ (j : Nat) row, rows.val[j]? = some row → row.attempts.val ≤ set.work.val)
    (run : resolver.Resolver.closed_loop mem now set table key rows slot =
      ok (set', table', rows')) :
    set' = set ∧ rows'.val.length = rows.val.length ∧ ∃ all',
      mem.coreconvertAsRefSelf_AttemptsSliceAttemptInst.as_ref table' = ok all' ∧
      ∀ (j : Nat) row, rows.val[j]? = some row → ∃ row', rows'.val[j]? = some row' ∧
        if slot.val ≤ j then ∀ servers, Held.Forgot now ⟨row, servers, queries set all j row⟩
          ⟨row', servers, queries set all' j row'⟩ key
        else row' = row ∧ queries set all' j row = queries set all j row := by
  rw [resolver.Resolver.closed_loop.eq_def] at run
  by_cases below : slot.val < rows.val.length
  · simp only [show slot < Slice.len rows by simpa using below, ↓reduceIte] at run
    obtain ⟨first, product, run⟩ := bind_ok_inv run
    obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
    obtain ⟨last, sum, run⟩ := bind_ok_inv run
    obtain ⟨⟨own, puts⟩, part, run⟩ := bind_ok_inv run
    obtain ⟨⟨row₀, puts'⟩, place, run⟩ := bind_ok_inv run
    obtain ⟨⟨row₁, own₁⟩, forgets, run⟩ := bind_ok_inv run
    obtain ⟨next, step, run⟩ := bind_ok_inv run
    have step : next.val = slot.val + 1 := by simpa using add_val step
    have long := (slice_range_mut_ok sum part).2.1
    obtain ⟨own_, writes⟩ := range_put lawful.attempts is_ takes sum part
    rw [mul_val product] at own_ writes
    obtain ⟨at_, set_⟩ := slice_index_mut_ok place
    have few₀ := few slot.val row₀ at_
    obtain ⟨same, less, forgot⟩ := forget_ok (by omega) forgets
    obtain ⟨stored, inside, outside⟩ := writes own₁ same
    obtain ⟨rfl, size, all', is', each⟩ := closed_loop_ok lawful stored next (fun j row at_j => by
      rw [set_, List.getElem?_set] at at_j
      split at at_j
      · have : row₁ = row := by simpa [show slot.val < rows.val.length from below] using at_j
        subst this; omega
      · exact few j row at_j) run
    refine ⟨rfl, by simpa [set_] using size, all', is', fun j row at_j => ?_⟩
    rcases eq_or_ne j slot.val with rfl | apart
    · obtain rfl := Option.some.inj (at_.symm.trans at_j)
      obtain ⟨_, now_, kept⟩ := each slot.val row₁ (by rw [set_, List.getElem?_set_self below])
      obtain ⟨rfl, kept⟩ := (ite_eq_right (by omega)).mp kept
      refine ⟨_, now_, (ite_eq_left le_rfl).mpr fun servers => ?_⟩
      rw [kept]
      have := forgot servers
      rwa [own_, ← inside, List.take_take, List.take_take, Nat.min_eq_left few₀,
        Nat.min_eq_left (by omega)] at this
    · obtain ⟨row', now_, kept⟩ := each j row (by rw [set_, List.getElem?_set_ne apart.symm, at_j])
      have same_ : queries set' (puts own₁) j row = queries set' all j row :=
        other_places outside apart (few j row at_j)
      rw [same_] at kept
      exact ⟨row', now_, by simpa [show next.val ≤ j ↔ slot.val ≤ j by omega] using kept⟩
  · simp only [show ¬ slot < Slice.len rows by simpa using below, ↓reduceIte] at run
    cases ok_inj run
    refine ⟨rfl, rfl, all, is_, fun j row at_ => ⟨row, at_, ?_⟩⟩
    have := (List.getElem?_eq_some_iff.mp at_).1
    exact (ite_eq_right (by omega)).mpr ⟨rfl, rfl⟩
termination_by rows.val.length - slot.val
decreasing_by simp [set_]; omega

variable {r r' : resolver.Resolver M L S T C R D P} {t : Tables}

/-- `closed`: the open connection `key` has the link `link`, and each lookup forgets it. -/
theorem closed_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    {key : U64} {link : connections.Link} {answer : Answer}
    (run : resolver.Resolver.closed mem r key link = ok (answer, r')) :
    (answer = .Refused ∧ r' = r ∧ ∀ conn ∈ t.connections.val, conn.link = .Open key →
        ∃ other ∈ t.connections.val, other.link = .Closing key) ∨
      answer = .Consumed ∧ ∃ t', TablesOf mem r' t' ∧
      Keeps r r' t t' ∧ r'.now = r.now ∧ r'.draw = r.draw ∧
      Each r.settings t t' (Held.Forgot r.now · · key) ∧
      ∃ conn, conn.link = .Open key ∧
        Puts t.connections.val t'.connections.val conn { conn with link } := by
  simp only [resolver.Resolver.closed, tables.connections, bind_ok] at run
  obtain ⟨found, finds, run⟩ := bind_ok_inv run
  rcases with_key_ok finds with ⟨place, conn', rfl, at_', has⟩ | ⟨rfl, none_⟩
  swap
  · cases ok_inj run
    exact .inl ⟨rfl, rfl, fun conn member link => absurd (.inl link) (none_ conn member)⟩
  · obtain ⟨_, reads, run⟩ := bind_ok_inv run
    cases (slice_index_iff _ _ _).1 reads |>.symm.trans at_'
    obtain ⟨_, opens, run⟩ := bind_ok_inv run
    rcases has with is_ | is_ <;> rw [connections.ConnectionRow.open, is_] at opens <;>
      cases ok_inj opens
    swap
    · cases ok_inj run
      exact .inl ⟨rfl, rfl, fun _ _ _ => ⟨conn', List.mem_of_getElem? at_', is_⟩⟩
    simp only [core.option.Option.is_none] at run
    obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
    obtain ⟨⟨conn, puts⟩, there, run⟩ := bind_ok_inv run
    obtain ⟨⟨_, back'⟩, takes', run⟩ := bind_ok_inv run
    obtain ⟨⟨_, attempts, rows⟩, loops, run⟩ := bind_ok_inv run
    cases ok_inj run
    obtain ⟨at_, writes⟩ := row_put lawful.connections tables.connections takes there
    cases at_.symm.trans at_'
    obtain ⟨rfl, stored⟩ := viewed lawful.lookups tables.lookups takes'
    obtain ⟨rfl, size, all, attempts_, each⟩ := closed_loop_ok lawful tables.attempts _
      (fun j row at_ => by
        obtain ⟨slot, rfl⟩ := usize_of_le (n := j) (m := Slice.len t.lookups)
          (by simpa using (List.getElem?_eq_some_iff.mp at_).1.le)
        have := (shape.rows slot row at_).work; omega) loops
    refine .inr ⟨rfl, { t with
        lookups := rows, attempts := all, connections := puts { conn' with link } },
      { tables with
        lookups := stored rows size, attempts := attempts_, connections := (writes _).1 },
      ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun slot => ?_, conn', is_, _, at_, (writes _).2⟩
    simp only [Tables.held]
    cases at_ : t.lookups.val[slot.val]? with
    | none =>
      have := List.getElem?_eq_none_iff.1 at_
      simp [show rows.val[slot.val]? = none from List.getElem?_eq_none (by omega)]
    | some row =>
      obtain ⟨row', now_, forgot⟩ := each slot.val row at_
      have forgot := (ite_eq_left (by simp)).mp forgot (t.serversOf r.settings slot row)
      refine ⟨_, by rw [now_]; rfl, ?_⟩
      obtain ⟨count, next, is_, -⟩ := id forgot
      have same : t.serversOf r.settings slot row' = t.serversOf r.settings slot row := by
        rw [Tables.serversOf, (Held.mk.inj is_).1]; rfl
      change Held.Forgot _ _ ⟨row', t.serversOf r.settings slot row', _⟩ _
      rw [same]
      exact forgot

end DnsResolver
