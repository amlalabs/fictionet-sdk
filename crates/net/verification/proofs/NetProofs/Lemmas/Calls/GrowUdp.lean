import NetProofs.Acceptance.Heap
import NetProofs.Lemmas.Calls.OwnedMemory
import NetProofs.Lemmas.Calls.TableSlices
import StackProofs.Lemmas.OwnedUdpNew
import UdpLayer.Top.Clone
import UdpLayer.Top.QueueNew

/-! # `grow_udp`: one more UDP socket, or none

What `queue` and `udp_row` give on a heap that keeps no log. On the heap that a new network is made on they have more
to say, in `HeapUdpRows.lean`. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Storage NetAccept SameVec StackEffect StackGlue.Poll
open fictionet_block.table (Table)
open fictionet_net.iface.heap (OnHeap)

set_option autoImplicit false

namespace NetCalls

variable {A G T X Y Z : Type} {heap : fictionet_net.iface.heap.Heap G A} {refusals : G → Nat}

/-! ## Steps on a heap that may refuse -/

/-- `run`, on the heap in state `from_`, answers, and what it gives is `good`. When `refusals` counts, a refusal is
counted. -/
private def Offers (heap : fictionet_net.iface.heap.Heap G A) (refusals : G → Nat) (from_ : G)
    (run : Result (Option X × G)) (good : X → Prop) : Prop :=
  ∃ answer g, run = ok (answer, g) ∧ (∀ x, answer = some x → good x) ∧
    (CountsRefusals heap refusals → refusals from_ + (if answer.isNone then 1 else 0) ≤ refusals g)

private theorem Offers.next {from_ : G} {run : Result (Option X × G)} {good : X → Prop} {good' : Z → Prop}
    {f : Option X × G → Result (Option Z × G)} (first : Offers heap refusals from_ run good)
    (left : ∀ g, f (none, g) = ok (none, g))
    (rest : ∀ {x g}, good x → Offers heap refusals g (f (some x, g)) good') :
    Offers heap refusals from_ (do let answer ← run; f answer) good' := by
  obtain ⟨_ | x, g, ran, is, told⟩ := first <;> rw [ran, bind_ok]
  · exact ⟨none, g, left g, nofun, told⟩
  · obtain ⟨answer, g', ran', is', told'⟩ := rest (is x rfl)
    exact ⟨answer, g', ran', is', fun counts => (Nat.add_le_add_right (told counts) _).trans (told' counts)⟩

/-- A step while `x` is held, which goes back when the step is refused. -/
private theorem Offers.join (grows : Grows heap) {from_ : G} {x : X} {run : Result (Option Y × G)} {good : Y → Prop} {good' : Z → Prop}
    {f : Option (X × Y) × G → Result (Option Z × G)} (second : Offers heap refusals from_ run good)
    (left : ∀ g, f (none, g) = ok (none, g))
    (rest : ∀ {y g}, good y → Offers heap refusals g (f (some (x, y), g)) good') :
    Offers heap refusals from_ (do
      let (y, g) ← run
      let both ← fictionet_net.iface.heap.with heap g x y
      f both) good' := by
  unfold fictionet_net.iface.heap.with
  obtain ⟨_ | y, g, ran, is, told⟩ := second <;> rw [ran, bind_ok]
  · obtain ⟨last, back⟩ := grows.give_back g x
    exact ⟨none, last, thenOk (thenOk back rfl) (left last), nofun,
      fun counts => (told counts).trans (counts.give_back back).ge⟩
  · obtain ⟨answer, g', ran', is', told'⟩ := rest (is y rfl)
    exact ⟨answer, g', thenOk rfl ran', is', fun counts => (Nat.add_le_add_right (told counts) _).trans (told' counts)⟩

private theorem places_offers (grows : Grows heap) {clone : core.clone.Clone X} (copies : Copies clone) (g : G) (n : Usize)
    (value : X) : Offers heap refusals g (heap.places clone g n value) (· = same value n) := by
  obtain ⟨answer, g', ran, is⟩ := grows.places clone copies g n value
  exact ⟨answer, g', ran, fun block some_ => alloc.vec.Vec.ext _ _ ((is block some_).trans (same_val value n).symm),
    fun counts => (counts.places ran).ge⟩

private theorem queue_offers (grows : Grows heap) (cfg : fictionet_layer_udp.memory.Config) (g : G) :
    Offers heap refusals g (fictionet_net.iface.owned.queue heap g cfg) (· = emptyQueue cfg) := by
  unfold fictionet_net.iface.owned.queue
  refine (places_offers grows UdpClone.meta_copies g _ _).next (fun _ => rfl) ?_
  rintro _ g rfl
  refine .join grows (places_offers grows (fun _ => rfl) g _ _) (fun _ => rfl) ?_
  rintro _ g rfl
  exact ⟨_, g, thenOk (UdpLayerTop.queue_new_eq _ _ _ _ _ _) rfl, fun _ is => (Option.some.inj is).symm, fun _ => le_rfl⟩

private theorem udp_row_offers (grows : Grows heap) (cfg : fictionet_layer_udp.memory.Config) (g : G) :
    Offers heap refusals g (fictionet_net.iface.owned.udp_row heap g cfg) (· = emptySocket cfg) := by
  unfold fictionet_net.iface.owned.udp_row
  refine (queue_offers grows cfg g).next (fun _ => rfl) ?_
  rintro _ g rfl
  refine .join grows (queue_offers grows cfg g) (fun _ => rfl) ?_
  rintro _ g rfl
  have made : fictionet_net.iface.build.unbound (emptyQueue cfg) (emptyQueue cfg) = ok (emptySocket cfg) := by
    unfold fictionet_net.iface.build.unbound
    rfl
  exact ⟨_, g, thenOk made rfl, fun _ is => (Option.some.inj is).symm, fun _ => le_rfl⟩

/-! ## The two tables -/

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

/-- **`grow_udp`**: with `true` there is one more unbound socket and one more empty entry, and with `false` there is what
there was: then the heap refused a request, or a table is as long as a `usize` counts. -/
theorem grow_udp_run (grows : Grows heap) (rows : OnHeap HeapUdpRow A G) (entries : Table sockets.UdpEntry A)
    (cfg : fictionet_layer_udp.memory.Config) :
    ∃ more rows' entries', fictionet_net.iface.owned.grow_udp heap rows entries cfg = ok (more, rows', entries') ∧
      rows'.table.written.slice.val = rows.table.written.slice.val ++ List.replicate more.toNat (emptySocket cfg) ∧
      entries'.written.slice.val = entries.written.slice.val ++ List.replicate more.toNat sockets.UdpEntry.EMPTY ∧
      (CountsRefusals heap refusals → more = false → Usize.max ≤ rows.table.written.len.val ∨
        Usize.max ≤ entries.written.len.val ∨ refusals rows.heap < refusals rows'.heap) := by
  unfold fictionet_net.iface.owned.grow_udp
  obtain ⟨_ | _, g, table, ran, stays, place, -, told⟩ := heap_more (refusals := refusals) grows rows.heap rows.table
  · exact ⟨false, _, _, thenOk ran rfl, by simp [stays], by simp, fun counts _ => ((told counts).2 rfl).imp_right .inr⟩
  obtain ⟨_ | _, g', others, ran', stays', place', -, told'⟩ := heap_more (refusals := refusals) grows g entries
  · exact ⟨false, _, _, thenOk ran (thenOk ran' rfl), by simp [stays], by simp [stays'],
      fun counts _ => .inr (((told' counts).2 rfl).imp_right (told counts).1.trans_lt)⟩
  obtain ⟨_ | row, g'', made, is, told''⟩ := udp_row_offers (refusals := refusals) grows cfg g'
  · exact ⟨false, _, _, thenOk ran (thenOk ran' (thenOk made rfl)), by simp [stays], by simp [stays'],
      fun counts _ => .inr (.inr (((told counts).1.trans (told' counts).1).trans_lt (told'' counts)))⟩
  obtain rfl := is row rfl
  obtain ⟨rows', pushed, one⟩ := table_push (stays ▸ place rfl) (emptySocket cfg)
  obtain ⟨entries', pushed', one'⟩ := table_push (stays' ▸ place' rfl) sockets.UdpEntry.EMPTY
  exact ⟨true, ⟨rows', g''⟩, entries', thenOk ran (thenOk ran' (thenOk made (thenOk pushed (thenOk rfl
    (thenOk pushed' (thenOk rfl rfl)))))), by simp [one, stays], by simp [one', stays'], nofun⟩

/-- Rows read as slices, one of which goes on after the other. -/
private theorem rows_grown {R S : Type} {r : core.convert.AsRef R (Slice S)} {m : core.convert.AsMut R (Slice S)}
    {before after : R} {old new : Slice S} {added : List S} (was : r.as_ref before = ok old)
    (now : r.as_ref after = ok new) (is : new.val = old.val ++ added) :
    UdpLayerSim.RowsGrown (fictionet_core.layer.Rows.Blanket r m) before after added := by
  intro n count
  have length : n = old.len := Library.ok_inj (count.symm.trans (thenOk was rfl))
  refine ⟨new.len, thenOk now rfl, by simp [length, Slice.len, is], fun i => ?_⟩
  have read {t s} (run : r.as_ref t = ok s) :
      (fictionet_core.layer.Rows.Blanket r m).row t i = ok s.val[i.val]? := thenOk run rfl
  rw [read was, read now, is, length]
  split
  next below => rw [List.getElem?_append_left (by simpa [Slice.len] using below)]
  next past => rw [List.getElem?_append_right (by simpa [Slice.len] using past)]; simp [Slice.len]

/-- **The two tables of UDP grow, or stay as they were.** -/
theorem owned_udp_grows (grows : Grows heap) (acquire : Bool) : UdpGrowLawful (ownedUdp acquire heap) := by
  intro cfg rows entries
  obtain ⟨more, rows', entries', run, rowsAre, entriesAre, -⟩ := grow_udp_run (refusals := fun _ => 0) grows rows entries cfg
  refine ⟨more, rows', entries', run, ⟨_, List.length_replicate, rows_grown (on_heap_as_ref rows) (on_heap_as_ref rows')
    rowsAre, fun row mem => ?_⟩, fun old read => ?_⟩
  · obtain rfl := (List.mem_replicate.mp mem).2
    exact ⟨rfl, _, _, empty_socket_fits cfg (half := Usize.max) (by scalar_tac) (by scalar_tac)⟩
  · cases Library.ok_inj ((table_as_ref entries).symm.trans read)
    exact ⟨_, table_as_ref entries', entriesAre⟩

end NetCalls
