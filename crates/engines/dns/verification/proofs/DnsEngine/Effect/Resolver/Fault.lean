import DnsEngine.Effect.Resolver.Again

/-! # A server that a lookup is done with -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' r'' : resolver.Resolver M L S T C R D P} {t t' t'' : Tables} {slot : Usize}
  {row after last : lookup.LookupRow}

/-- The loop of `leave`: the queries from place `i` to `count` move down by one. -/
private theorem leave_loop_ok {attempts after : Slice lookup.Attempt} {count : Usize} (i : Usize)
    (pos : 0 < i.val) (run : lookup.leave_loop attempts count i = ok after) :
    (i.val < count.val → count.val ≤ attempts.val.length) ∧
    after.val.length = attempts.val.length ∧ ∀ j : Nat, after.val[j]? =
      if i.val ≤ j + 1 ∧ j + 1 < count.val then attempts.val[j + 1]? else attempts.val[j]? := by
  rw [lookup.leave_loop.eq_def] at run
  by_cases below : i.val < count.val
  · simp only [show i < count by simpa [UScalar.lt_equiv] using below, ↓reduceIte] at run
    obtain ⟨a, reads, run⟩ := bind_ok_inv run
    obtain ⟨prev, minus, run⟩ := bind_ok_inv run
    obtain ⟨moved, writes, run⟩ := bind_ok_inv run
    obtain ⟨next, step, run⟩ := bind_ok_inv run
    have at_ := (slice_index_iff _ _ _).1 reads
    have minus : i.val = prev.val + 1 := by simpa using sub_val minus
    have step : next.val = i.val + 1 := by simpa using add_val step
    have long := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨_, set⟩ := slice_update_ok writes
    obtain ⟨fits, same, all⟩ := leave_loop_ok next (by omega) run
    simp only [set, List.length_set] at fits same all
    refine ⟨fun _ => ?_, same, fun j => ?_⟩
    · rcases Nat.lt_or_ge next.val count.val with more | last
      · exact fits more
      · omega
    · rw [all j, List.getElem?_set, List.getElem?_set]
      grind
  · simp only [show ¬ i < count by simpa [UScalar.lt_equiv] using below, ↓reduceIte] at run
    obtain rfl := ok_inj run
    exact ⟨by omega, rfl, fun j => (ite_eq_right (by omega)).symm⟩
termination_by count.val - i.val
decreasing_by omega

/-- `leave`: the query at `gone` is in flight no more, and the others stay in their order. -/
theorem leave_ok {row row' : lookup.LookupRow} {attempts after : Slice lookup.Attempt}
    {gone : Usize} (run : lookup.leave row attempts gone = ok (row', after))
    (at_ : gone.val < row.attempts.val) :
    ∃ left : Usize, row.attempts.val = left.val + 1 ∧ row' = { row with attempts := left } ∧
      after.val.length = attempts.val.length ∧
      after.val.take left.val = (attempts.val.take row.attempts.val).eraseIdx gone.val := by
  obtain ⟨start, step, run⟩ := bind_ok_inv run
  obtain ⟨_, loops, run⟩ := bind_ok_inv run
  obtain ⟨left, minus, run⟩ := bind_ok_inv run
  cases ok_inj run
  have step : start.val = gone.val + 1 := by simpa using add_val step
  have minus : row.attempts.val = left.val + 1 := by simpa using sub_val minus
  obtain ⟨-, same, all⟩ := leave_loop_ok start (by omega) loops
  refine ⟨left, minus, rfl, same, List.ext_getElem? fun j => ?_⟩
  rw [List.getElem?_eraseIdx, List.getElem?_take, List.getElem?_take, List.getElem?_take, all]
  split <;> split <;> simp_all <;> grind

/-- `one_left`: some server is not removed. -/
theorem one_left_ok {servers : Slice lookup.ServerRow} {b : Bool}
    (run : lookup.one_left servers = ok b) : b = true ↔ ∃ s ∈ servers.val, s.removed = false := by
  rw [← exists_mem]
  refine any_row (rows := servers) (loop := lookup.one_left_loop servers)
    (Fits := fun _ (s : lookup.ServerRow) => s.removed = false)
    (fun i below b run => ?_) (fun i b past run => ?_) run <;>
    rw [lookup.one_left_loop.eq_def] at run
  · simp only [show i < Slice.len servers by simpa using below, ↓reduceIte, bind_ok,
      index_eq servers i below] at run
    split at run <;> rename_i gone
    · exact .inr ⟨by simpa using gone, bind_ok_inv run⟩
    · exact .inl ⟨by simpa using gone, (ok_inj run).symm⟩
  · simpa [past, eq_comm] using run

/-- `server_fault`: the server that sent the reply at place `place` is removed for this lookup.
With another server left the lookup goes on without that query, else it has ended. -/
theorem server_fault_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (before : t.lookups.val[slot.val]? = some row) {place : Usize} {a : lookup.Attempt}
    (asked : (t.attemptsOf r.settings slot row)[place.val]? = some a) {taken : Taken}
    {s : lookup.ServerRow} (from_ : (t.serversOf r.settings slot row)[a.server.val]? = some s)
    (run : resolver.Resolver.server_fault mem r slot place = ok (taken, r')) :
    ∃ t' after, Changes mem r r' t t' slot row after ∧
      t'.serversOf r.settings slot row = (t.serversOf r.settings slot row).set a.server.val
        { s with removed := true } ∧
      ((∀ s ∈ t'.serversOf r.settings slot row, s.removed = true) ∧ taken = .Ended ∧
          after = { row with state := .Ended .NoServers } ∧ t'.attempts = t.attempts ∨
        (∃ s ∈ t'.serversOf r.settings slot row, s.removed = false) ∧ taken = .Again ∧
          ∃ left count : Usize, left.val = row.remaining.val - 1 ∧
            row.attempts.val = count.val + 1 ∧
            after = { row with
              attempts := count, remaining := left, preferred := none
              next := if place.val + 1 = row.attempts.val then r.now else row.next } ∧
            (row.attempts.val ≤ r.settings.work.val → t'.attemptsOf r.settings slot after =
              (t.attemptsOf r.settings slot row).eraseIdx place.val)) := by
  obtain ⟨attempts, gives, run⟩ := bind_ok_inv run
  obtain ⟨a', reads, run⟩ := bind_ok_inv run
  obtain ⟨first, product, run⟩ := bind_ok_inv run
  obtain ⟨work, product', run⟩ := bind_ok_inv run
  obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨i, sum, run⟩ := bind_ok_inv run
  obtain ⟨⟨s', puts⟩, there, run⟩ := bind_ok_inv run
  obtain ⟨servers, gives', run⟩ := bind_ok_inv run
  obtain ⟨more, asks, run⟩ := bind_ok_inv run
  obtain rfl : a = a' := Option.some.inj (asked.symm.trans
    (attempts_of_val tables before gives ▸ (slice_index_iff _ _ _).1 reads))
  obtain ⟨at_, writes⟩ := row_put lawful.servers tables.servers takes there
  have sum := add_val sum
  rw [mul_val product] at sum
  have within : a.server.val < row.servers.val := by
    have := (List.getElem?_eq_some_iff.mp from_).1
    simp [Tables.serversOf] at this; omega
  obtain ⟨_, there_⟩ : _ ∧ s' = s := by
    simp only [Tables.serversOf, List.getElem?_take_of_lt within, List.getElem?_drop, ← sum, at_,
      Option.some.injEq] at from_
    exact ⟨trivial, from_⟩
  subst there_
  have one : Changes mem r { r with servers := back (puts { s' with removed := true }) } t
      { t with servers := puts { s' with removed := true } } slot row row := {
    tables := { tables with servers := (writes _).1 }
    rest := ⟨_, _, _, rfl⟩, tablesRest := ⟨_, _, _, rfl⟩, before
    lookups := by obtain ⟨_, at_⟩ := List.getElem?_eq_some_iff.1 before; simp [← at_]
    room := rfl
    servers := fun j out => by rw [(writes _).2, List.getElem?_set_ne (by omega)]
    attempts := fun _ _ => rfl }
  have set_ : ((puts { s' with removed := true }).val.drop (slot.val * r.settings.servers.val)).take
      row.servers.val = (t.serversOf r.settings slot row).set a.server.val
        { s' with removed := true } := by
    rw [(writes _).2, sum, Tables.serversOf, ← List.set_drop, List.take_set]
  have left_ := one_left_ok asks
  rw [servers_of_val one.tables before gives'] at left_
  cases more with
  | false =>
    obtain ⟨rfl, t', ended, same, same'⟩ := end_ok lawful one.tables before run
    refine ⟨t', _, one.trans ended, by simpa [Tables.serversOf, same] using set_,
      .inl ⟨?_, rfl, rfl, same'⟩⟩
    simpa [Tables.serversOf, same] using left_
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨_, back₁⟩, takes₁, run⟩ := bind_ok_inv run
    obtain ⟨⟨_, puts₁⟩, place₁, run⟩ := bind_ok_inv run
    obtain ⟨next, step, run⟩ := bind_ok_inv run
    obtain ⟨due, dues, run⟩ := bind_ok_inv run
    obtain ⟨⟨_, back₂⟩, takes₂, run⟩ := bind_ok_inv run
    obtain ⟨last, sum', run⟩ := bind_ok_inv run
    obtain ⟨⟨own, puts₂⟩, part, run⟩ := bind_ok_inv run
    obtain ⟨⟨row₁, own₁⟩, leaves, run⟩ := bind_ok_inv run
    obtain ⟨_, spends, run⟩ := bind_ok_inv run
    cases ok_inj run
    obtain ⟨before₁, writes₁⟩ := row_put lawful.lookups tables.lookups takes₁ place₁
    obtain rfl := Option.some.inj (before.symm.trans before₁)
    obtain ⟨own_, writes₂⟩ := range_put lawful.attempts tables.attempts takes₂ sum' part
    rw [mul_val product'] at own_ writes₂
    have «in» : place.val < row.attempts.val := by
      have := (List.getElem?_eq_some_iff.mp asked).1
      simp [Tables.attemptsOf] at this; omega
    obtain ⟨count, fewer, rfl, same, leaves_⟩ := leave_ok leaves «in»
    have fewer : row.attempts.val = count.val + 1 := fewer
    obtain ⟨stored, inside, outside⟩ := writes₂ own₁ same
    have due_ : due = if place.val + 1 = row.attempts.val then r.now else row.next := by
      have := add_val step
      split at dues <;> cases ok_inj dues <;> simp_all
    subst due_
    let after : lookup.LookupRow :=
      { row with
        attempts := count, preferred := none
        next := if place.val + 1 = row.attempts.val then r.now else row.next }
    have two : Changes mem r
        { r with
          lookups := back₁ (puts₁ after), servers := back (puts { s' with removed := true })
          attempts := back₂ (puts₂ own₁) } t
        { t with
          lookups := puts₁ after, servers := puts { s' with removed := true }
          attempts := puts₂ own₁ } slot row after := {
      tables := { one.tables with lookups := (writes₁ _).1, attempts := stored }
      rest := ⟨_, _, _, rfl⟩, tablesRest := ⟨_, _, _, rfl⟩, before, lookups := (writes₁ _).2
      room := rfl, servers := one.servers, attempts := outside }
    obtain ⟨t', left, less, three, same_, same'⟩ := spend_ok lawful two.tables two.at_ spends
    refine ⟨t', _, two.trans three, by simpa [Tables.serversOf, same_] using set_,
      .inr ⟨by simpa [Tables.serversOf, same_] using left_, rfl, left, count, less, fewer, rfl,
        fun fits => ?_⟩⟩
    simp only [Tables.attemptsOf, same']
    rw [own_, List.take_take, Nat.min_eq_left fits, ← inside, List.take_take,
      Nat.min_eq_left (by omega)] at leaves_
    exact leaves_

end DnsResolver
