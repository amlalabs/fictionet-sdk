import NetProofs.Acceptance.Heap
import NetProofs.Lemmas.Calls.TableSlices
import StackProofs.Lemmas.SameVec
import CoreProofs.Lemmas.Copies
import CoreProofs.Lemmas.RowsGrown

/-! # A table that grows, on a heap that may refuse

What the tables of TCP and of UDP share: steps on a heap that keeps no log, and one more value in two tables. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines.Storage NetAccept SameVec
open fictionet_block.table (Table)
open fictionet_net.iface.heap (OnHeap)

set_option autoImplicit false

namespace NetCalls

variable {A G T X Y Z : Type} {heap : fictionet_net.iface.heap.Heap G A} {refusals : G → Nat} {sure : Prop}

/-! ## Steps on a heap that may refuse -/

/-- `run`, on the heap in state `from_`, answers, and what it gives is `good`. When `refusals` counts, a refusal is
counted. When `sure`, it is no refusal, and the heap stays as it is. -/
def Offers (heap : fictionet_net.iface.heap.Heap G A) (refusals : G → Nat) (from_ : G)
    (run : Result (Option X × G)) (good : X → Prop) (sure : Prop) : Prop :=
  ∃ answer g, run = ok (answer, g) ∧ (∀ x, answer = some x → good x) ∧
    (CountsRefusals heap refusals → refusals from_ + (if answer.isNone then 1 else 0) ≤ refusals g) ∧
    (sure → answer.isSome ∧ g = from_)

theorem Offers.next {from_ : G} {run : Result (Option X × G)} {good : X → Prop} {good' : Z → Prop}
    {f : Option X × G → Result (Option Z × G)} (first : Offers heap refusals from_ run good sure)
    (left : ∀ g, f (none, g) = ok (none, g))
    (rest : ∀ {x g}, good x → Offers heap refusals g (f (some x, g)) good' sure) :
    Offers heap refusals from_ (do let answer ← run; f answer) good' sure := by
  obtain ⟨_ | x, g, ran, is, told, yes⟩ := first <;> rw [ran, bind_ok]
  · exact ⟨none, g, left g, nofun, told, fun is => nomatch (yes is).1⟩
  · obtain ⟨answer, g', ran', is', told', yes'⟩ := rest (is x rfl)
    exact ⟨answer, g', ran', is', fun counts => (Nat.add_le_add_right (told counts) _).trans (told' counts),
      fun is => (yes' is).imp_right (·.trans (yes is).2)⟩

/-- A step while `x` is held, which goes back when the step is refused. -/
theorem Offers.join (grows : Grows heap) {from_ : G} {x : X} {run : Result (Option Y × G)} {good : Y → Prop} {good' : Z → Prop}
    {f : Option (X × Y) × G → Result (Option Z × G)} (second : Offers heap refusals from_ run good sure)
    (left : ∀ g, f (none, g) = ok (none, g))
    (rest : ∀ {y g}, good y → Offers heap refusals g (f (some (x, y), g)) good' sure) :
    Offers heap refusals from_ (do
      let (y, g) ← run
      let both ← fictionet_net.iface.heap.with heap g x y
      f both) good' sure := by
  unfold fictionet_net.iface.heap.with
  obtain ⟨_ | y, g, ran, is, told, yes⟩ := second <;> rw [ran, bind_ok]
  · obtain ⟨last, back⟩ := grows.give_back g x
    exact ⟨none, last, thenOk (thenOk back rfl) (left last), nofun,
      fun counts => (told counts).trans (counts.give_back back).ge, fun is => nomatch (yes is).1⟩
  · obtain ⟨answer, g', ran', is', told', yes'⟩ := rest (is y rfl)
    exact ⟨answer, g', thenOk rfl ran', is', fun counts => (Nat.add_le_add_right (told counts) _).trans (told' counts),
      fun is => (yes' is).imp_right (·.trans (yes is).2)⟩

/-- With less promised. -/
theorem Offers.unsure {from_ : G} {run : Result (Option X × G)} {good : X → Prop} (offers : Offers heap refusals from_ run good sure)
    {less : Prop} (weaker : less → sure) : Offers heap refusals from_ run good less :=
  let ⟨answer, g, ran, is, told, yes⟩ := offers
  ⟨answer, g, ran, is, told, yes ∘ weaker⟩

theorem places_offers (grows : Grows heap) {clone : core.clone.Clone X} (copies : Copies clone) (g : G) (n : Usize)
    (value : X) :
    Offers heap refusals g (heap.places clone g n value) (· = same value n) (heap.LATER = ok true ∧ n = 0#usize) := by
  obtain ⟨answer, g', ran, is⟩ := grows.places clone copies g n value
  refine ⟨answer, g', ran, fun block some_ => alloc.vec.Vec.ext _ _ ((is block some_).trans (same_val value n).symm),
    fun counts => (counts.places ran).ge, ?_⟩
  rintro ⟨later, rfl⟩
  obtain ⟨_, gives⟩ := grows.nothing later clone copies g value
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans gives)
  exact ⟨rfl, rfl⟩

/-! ## Two tables -/

/-- **`more`**: with `true` there is a place after the values. With `false` the table is as it was, and the last thing
asked of the heap, which refused it, was one place more than the table has values; or no `usize` counts so many. -/
theorem heap_more (grows : Grows heap) (g : G) (table : Table T A) :
    ∃ more g' table', fictionet_net.iface.heap.more heap g table = ok (more, g', table') ∧
      table'.written = table.written ∧ (more = true → table.written.len < table'.size) ∧
      (more = false → table' = table ∧ (Usize.max ≤ table.written.len.val ∨ ∃ g₁ one,
        one.val = table.written.len.val + 1 ∧ heap.grow g₁ table one = ok (false, g', table))) ∧
      (CountsRefusals heap refusals → refusals g ≤ refusals g' ∧
        (more = false → Usize.max ≤ table.written.len.val ∨ refusals g < refusals g')) := by
  have length : Table.len table = ok table.written.len := rfl
  have full : Table.is_full table = ok (decide (table.written.len ≥ table.size)) := by
    unfold Table.is_full
    exact thenOk length (thenOk rfl rfl)
  obtain ⟨places, asked, enough⟩ : ∃ places, Table.more_places table = ok places ∧
      ∀ one : Usize, one.val = table.written.len.val + 1 → one ≤ places := by
    unfold Table.more_places
    rw [length, bind_ok]
    split
    next none_ => exact ⟨_, rfl, fun one is => by simp_all⟩
    next some_ =>
      refine ⟨_, rfl, fun one is => ?_⟩
      have sum := core.num.Usize.saturating_add_val_eq table.written.len table.written.len
      scalar_tac
  unfold fictionet_net.iface.heap.more
  rw [full, bind_ok]
  by_cases place : table.written.len < table.size
  · exact ⟨true, g, table, ite_eq_right (by simpa using place), rfl, fun _ => place, nofun, fun _ => ⟨le_rfl, nofun⟩⟩
  rw [ite_eq_left (by simpa using place), length, bind_ok]
  have sum := Usize.checked_add_bv_spec table.written.len 1#usize
  cases is : table.written.len.checked_add 1#usize with
  | none =>
    rw [is] at sum
    have most : Usize.max ≤ table.written.len.val := by scalar_tac
    exact ⟨false, g, table, by simp [lift], rfl, nofun, fun _ => ⟨rfl, .inl most⟩, fun _ => ⟨le_rfl, fun _ => .inl most⟩⟩
  | some one =>
    rw [is] at sum
    have one_ : one.val = table.written.len.val + 1 := by have := sum.2.1; scalar_tac
    simp only [lift, bind_ok, asked]
    obtain ⟨_ | _, g₁, table₁, ran, stays, has, kept⟩ := grows.grow g table places
    · obtain rfl := kept rfl
      obtain ⟨grown, g', table', ran', stays', has', kept'⟩ := grows.grow g₁ table₁ one
      refine ⟨grown, g', table', thenOk ran ran', stays', fun yes => by have := has' yes; scalar_tac,
        fun no => ⟨kept' no, .inr ⟨g₁, one, one_, ?_⟩⟩, fun counts => ?_⟩
      · rw [ran', no, kept' no]
      · have told := counts.grow ran
        have told' := counts.grow ran'
        simp only [Bool.false_eq_true, ite_false] at told
        exact ⟨by omega, fun _ => .inr (by omega)⟩
    · have := has rfl
      have := enough one one_
      exact ⟨true, g₁, table₁, thenOk ran rfl, stays, fun _ => by scalar_tac, nofun,
        fun counts => ⟨(counts.grow ran).ge, nofun⟩⟩

/-- **Two tables grow by one**, `rows` by what `make` gives and `entries` by `empty`, both added in `last`: with `true`
each has one more value, and with `false` they are what they were. Then the heap refused a request, or a table is as
long as a `usize` counts. -/
theorem tables_grow {R E : Type} (grows : Grows heap) {make : G → Result (Option R × G)} {row : R} {sure : Prop}
    (makes : ∀ g, Offers heap refusals g (make g) (· = row) sure) {empty : E}
    {last : Table R A → Table E A → Option R × G → Result (Bool × OnHeap R A G × Table E A)}
    (left : ∀ table entries g, last table entries (none, g) = ok (false, ⟨table, g⟩, entries))
    (both : ∀ {table table' entries entries'} g, Table.push table row = ok (.Ok (), table') →
      Table.push entries empty = ok (.Ok (), entries') →
        last table entries (some row, g) = ok (true, ⟨table', g⟩, entries'))
    (rows : OnHeap R A G) (entries : Table E A) :
    ∃ more rows' entries', (do
      let (b, heap1, table) ← fictionet_net.iface.heap.more heap rows.heap rows.table
      if b then
        let (b1, heap2, entries1) ← fictionet_net.iface.heap.more heap heap1 entries
        if b1 then
          let given ← make heap2
          last table entries1 given
        else ok (false, ⟨table, heap2⟩, entries1)
      else ok (false, (⟨table, heap1⟩ : OnHeap R A G), entries)) = ok (more, rows', entries') ∧
      rows'.table.written.slice.val = rows.table.written.slice.val ++ List.replicate more.toNat row ∧
      entries'.written.slice.val = entries.written.slice.val ++ List.replicate more.toNat empty ∧
      (CountsRefusals heap refusals → refusals rows.heap ≤ refusals rows'.heap ∧
        (more = false → Usize.max ≤ rows.table.written.len.val ∨
          Usize.max ≤ entries.written.len.val ∨ refusals rows.heap < refusals rows'.heap)) := by
  obtain ⟨_ | _, g, table, ran, stays, place, -, told⟩ := heap_more (refusals := refusals) grows rows.heap rows.table
  · exact ⟨false, _, _, thenOk ran rfl, by simp [stays], by simp,
      fun counts => ⟨(told counts).1, fun _ => ((told counts).2 rfl).imp_right .inr⟩⟩
  obtain ⟨_ | _, g', others, ran', stays', place', -, told'⟩ := heap_more (refusals := refusals) grows g entries
  · exact ⟨false, _, _, thenOk ran (thenOk ran' rfl), by simp [stays], by simp [stays'],
      fun counts => ⟨(told counts).1.trans (told' counts).1,
        fun _ => .inr (((told' counts).2 rfl).imp_right (told counts).1.trans_lt)⟩⟩
  obtain ⟨_ | row, g'', made, is, told'', -⟩ := makes g'
  · exact ⟨false, _, _, thenOk ran (thenOk ran' (thenOk made (left _ _ _))), by simp [stays], by simp [stays'],
      fun counts =>
        have more := ((told counts).1.trans (told' counts).1).trans_lt (told'' counts)
        ⟨more.le, fun _ => .inr (.inr more)⟩⟩
  obtain rfl := is row rfl
  obtain ⟨rows', pushed, one, -⟩ := table_push (stays ▸ place rfl) row
  obtain ⟨entries', pushed', one', -⟩ := table_push (stays' ▸ place' rfl) empty
  exact ⟨true, ⟨rows', g''⟩, entries', thenOk ran (thenOk ran' (thenOk made (both _ pushed pushed'))), by simp [one, stays], by simp [one', stays'],
      fun counts => ⟨((told counts).1.trans (told' counts).1).trans (told'' counts), nofun⟩⟩

/-- Rows read as slices, one of which goes on after the other. -/
theorem rows_grown {R S : Type} {r : core.convert.AsRef R (Slice S)} {m : core.convert.AsMut R (Slice S)}
    {before after : R} {old new : Slice S} {added : List S} (was : r.as_ref before = ok old)
    (now : r.as_ref after = ok new) (is : new.val = old.val ++ added) :
    Machines.Storage.RowsGrown (fictionet_core.layer.Rows.Blanket r m) before after added := by
  intro n count
  have length : n = old.len := Library.ok_inj (count.symm.trans (thenOk was rfl))
  refine ⟨new.len, thenOk now rfl, by simp [length, Slice.len, is], fun i => ?_⟩
  have read {t s} (run : r.as_ref t = ok s) :
      (fictionet_core.layer.Rows.Blanket r m).row t i = ok s.val[i.val]? := thenOk run rfl
  rw [read was, read now, is, length]
  split
  next below => rw [List.getElem?_append_left (by simpa [Slice.len] using below)]
  next past => rw [List.getElem?_append_right (by simpa [Slice.len] using past)]; simp [Slice.len]

end NetCalls
