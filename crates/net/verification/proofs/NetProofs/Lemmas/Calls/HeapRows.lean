import NetProofs.Acceptance.NewMemory
import NetProofs.Lemmas.Calls.HeapCalls
import StackProofs.Lemmas.SliceWalk

/-! # A table filled with the rows of each group

`tcp_rows` and `udp_rows` are the same steps on rows of two types: ask for a table with a place for each socket, and make
the rows of one group after the other, until one is refused. `rows_give` is the law of both. -/

open Aeneas Aeneas.Std Result
open NetAccept SameVec
open SliceWalk (at_end at_next)
open fictionet_block.room (Room)
open fictionet_block.block (Filling)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event} {start h : H}
  {B T : Type} {n : Usize} {good : B → T → Prop} {each : B → ℕ∞} {asked : B} {done : List B} {room : Room T A}

/-! ## What a table of rows owns -/

/-- What `rows` in a block of `n` places own. -/
private def Rows (rows : List T) (n : Usize) (all : Multiset (Type × Usize)) : Prop :=
  ∃ each, List.Forall₂ Owns rows each ∧ (T, n) ::ₘ each.sum = all

private theorem Rows.in_room {a : Multiset (Type × Usize)} : Rows room.written.val room.size a → Owns room a := by
  rintro ⟨_, own, rfl⟩
  obtain ⟨len, own⟩ := List.forall₂_iff_zip.mp own
  exact .room len.symm fun _ => own

private theorem Rows.in_table {table : alloc.vec.Vec T} {a : Multiset (Type × Usize)} : Rows table.val table.len a → Owns table a := by
  rintro ⟨_, own, rfl⟩
  obtain ⟨len, own⟩ := List.forall₂_iff_zip.mp own
  exact .table len.symm fun _ => own

/-- One more row brings what it owns. -/
private theorem Rows.push {rows : List T} {row : T} {a b : Multiset (Type × Usize)} :
    Rows rows n a → Owns row b → Rows (rows ++ [row]) n (a + b) := by
  rintro ⟨each, own, rfl⟩ more
  exact ⟨each ++ [b], List.rel_append own (.cons more .nil), by simp [Multiset.cons_add]⟩

/-! ## Rows for the sockets, one after the other -/

/-- The octets of a table of `n` places, and of a row for each of `asked`. -/
noncomputable def rowsCost (T A : Type) (n : Usize) (each : B → ℕ∞) (asked : List B) : ℕ∞ :=
  costOf T A n + (asked.map each).sum

/-- `room` has `n` places and a good row for each of `done`, and every block since `start`. -/
private structure Filled (heap : fictionet_net.iface.heap.Heap H A) (log : H → List Event) (start : H) (n : Usize)
    (good : B → T → Prop) (each : B → ℕ∞) (done : List B) (h : H) (room : Room T A) : Prop where
  size : room.size = n
  rows : List.Forall₂ good done room.written.val
  held : Holding heap log start h (rowsCost T A n each done) room (Rows room.written.val n)

/-- `room` has a row for the first of `all`, and that for the next was refused. -/
private def Stuck (heap : fictionet_net.iface.heap.Heap H A) (log : H → List Event) (start : H) (n : Usize)
    (good : B → T → Prop) (each : B → ℕ∞) (all : List B) (h : H) (room : Room T A) : Prop :=
  ∃ done asked, done ++ [asked] <+: all ∧ ∃ mid, Filled heap log start n good each done mid room ∧
    GaveUp heap log mid h (each asked)

private theorem Filled.push {h' : H} {row : T} (filled : Filled heap log start n good each done h room) (is : good asked row)
    (held : Holding heap log h h' (each asked) row (Owns row)) (place : done.length < n.val) :
    ∃ room', Filling.push room row = ok (.Ok (), room') ∧ Filled heap log start n good each (done ++ [asked]) h' room' := by
  obtain ⟨rfl, rows, all⟩ := filled
  have some_ := rows.length_eq
  obtain ⟨written, run, value⟩ := Library.ok_of_spec (alloc.vec.Vec.push_spec room.written row (by scalar_tac))
  have pushed : room.push row = ok (.Ok (), { room with written }) := by
    unfold Room.push
    exact (ite_eq_left (by scalar_tac)).trans (thenOk run rfl)
  refine ⟨{ room with written }, thenOk pushed rfl, rfl, ?_, ?_⟩
  · exact value ▸ List.rel_append rows (.cons is .nil)
  · have cost : rowsCost T A room.size each (done ++ [asked]) = rowsCost T A room.size each done + each asked := by
      simp [rowsCost, add_assoc]
    rw [cost]
    exact all.both held (fun some_ one => value ▸ some_.push one) Rows.in_room

/-- The rows of one group: `count` more, unless one is refused. -/
private theorem push_rows {make : H → Result (Option T × H)} (makes : ∀ h, Gives heap log h (each asked) (make h) (good asked))
    {loop : H → Filling T A → Usize → Result (Bool × H × Filling T A)}
    (turn : ∀ h rows left, loop h rows left =
      if left > 0#usize then do
        let (row, h) ← make h
        match row with
        | none => ok (false, h, rows)
        | some row => do
          let (_, rows) ← Filling.push rows row
          let left ← left - 1#usize
          loop h rows left
      else ok (true, h, rows)) {count : Nat} : ∀ {left : Usize} {done h room}, left.val = count → done.length + count ≤ n.val →
      Filled heap log start n good each done h room → ∃ enough h' room', loop h room left = ok (enough, h', room') ∧
        if enough then Filled heap log start n good each (done ++ List.replicate count asked) h' room'
        else Stuck heap log start n good each (done ++ List.replicate count asked) h' room' := by
  induction count with
  | zero =>
    intro left done h room none_ _ filled
    exact ⟨true, h, room, (turn ..).trans (ite_eq_right (by scalar_tac)), by simpa using filled⟩
  | succ count ih =>
    intro left done h room some_ places filled
    rw [turn, ite_eq_left (by scalar_tac)]
    rcases makes h with ⟨row, h', ran, is, held⟩ | ⟨h', ran, gaveUp⟩ <;> rw [ran, bind_ok]
    · obtain ⟨room', pushed, filled⟩ := filled.push is held (by omega)
      obtain ⟨next, step, stepIs, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
      obtain ⟨enough, last, all, run, ends⟩ := ih (left := next) (by scalar_tac) (by simp; omega) filled
      rw [List.append_assoc, List.singleton_append, ← List.replicate_succ] at ends
      exact ⟨enough, last, all, thenOk pushed (thenOk step run), ends⟩
    · exact ⟨false, h', room, rfl, done, asked, by simp [List.replicate_succ], h, filled, gaveUp⟩

/-- `all`: the rows as a table when there is one in each place, or else they go back. -/
private theorem all_answers (room : Room T A) : fictionet_net.iface.owned.all heap h room =
    if room.written.len = room.size then ok (some room.written, h)
    else (do let h ← heap.give_back h room; ok (none, h)) := by
  have full : Filling.full room = ok (if room.written.len = room.size then .Ok room.written else .Err room) := by
    unfold Filling.full
    refine thenOk (a := room.written.len) rfl (thenOk (a := room.size) rfl ?_)
    split
    exacts [thenOk (a := room.written) (ite_eq_left ‹_›) rfl, rfl]
  unfold fictionet_net.iface.owned.all
  by_cases whole : room.written.len = room.size <;> simp only [whole, ↓reduceIte] at full ⊢ <;> rw [full, bind_ok]

variable {P : Type} {places : B → Result P} {placed : B → P} {make : P → H → Result (Option T × H)}
  {push : P → H → Filling T A → Usize → Result (Bool × H × Filling T A)} {groups : Slice (Usize × B)}
  {loop : H → Filling T A → Usize → Result (H × Filling T A)}
  {fill : H → Option (Filling T A) → Result (Option (alloc.vec.Vec T) × H)}

/-- **A table with a good row for each socket of the groups**, `each` with blocks of its own: `places` chooses their sizes,
`push` makes the rows of one group, `loop` those of all, and `fill` a table of them. -/
theorem rows_give (keeps : Keeps heap log) (chosen : ∀ asked, places asked = ok (placed asked))
    (makes : ∀ asked h, Gives heap log h (each asked) (make (placed asked) h) (good asked))
    (pushTurn : ∀ places h rows left, push places h rows left =
      if left > 0#usize then do
        let (row, h) ← make places h
        match row with
        | none => ok (false, h, rows)
        | some row => do
          let (_, rows) ← Filling.push rows row
          let left ← left - 1#usize
          push places h rows left
      else ok (true, h, rows))
    (turn : ∀ h rows i, loop h rows i =
      if i < Slice.len groups then do
        let group ← Slice.index_usize groups i
        let places ← places group.2
        let (enough, h, rows) ← push places h rows group.1
        if enough then do
          let next ← i + 1#usize
          loop h rows next
        else ok (h, rows)
      else ok (h, rows))
    (refused : ∀ h, fill h none = ok (none, h)) (filled : ∀ h rows, fill h (some rows) = do
      let (h, rows) ← loop h rows 0#usize
      fictionet_net.iface.owned.all heap h rows) (count : n.val = (eachOf groups).length) (start : H) :
    Gives heap log start (rowsCost T A n each (eachOf groups)) (do
      let (rows, h) ← heap.room start n
      fill h rows) fun table => List.Forall₂ good (eachOf groups) table.val := by
  have looped {left : List (Usize × B)} : ∀ {done h room} {i : Usize}, groups.val.drop i.val = left →
      done ++ left.flatMap (fun group => List.replicate group.1.val group.2) = eachOf groups →
      Filled heap log start n good each done h room → ∃ h' room', loop h room i = ok (h', room') ∧
        (Filled heap log start n good each (eachOf groups) h' room' ∨ Stuck heap log start n good each (eachOf groups) h' room') := by
    induction left with
    | nil =>
      intro done h room i left all filled
      rw [List.flatMap_nil, List.append_nil] at all
      exact ⟨h, room, (turn ..).trans (ite_eq_right (at_end left)), .inl (all ▸ filled)⟩
    | cons group rest ih =>
      intro done h room i left all filled
      obtain ⟨more, read, next, step, left⟩ := at_next left
      rw [List.flatMap_cons, ← List.append_assoc] at all
      have within := congrArg List.length all
      obtain ⟨enough, h', room', pushed, ends⟩ := push_rows (makes group.2) (pushTurn _) (left := group.1) rfl
        (by simp at within; omega) filled
      rw [turn, ite_eq_left more, read, bind_ok, chosen, bind_ok, pushed, bind_ok]
      cases enough with
      | true =>
        obtain ⟨last, room', run, ends⟩ := ih left all ends
        exact ⟨last, room', thenOk step run, ends⟩
      | false =>
        obtain ⟨done, asked, before, stuck⟩ := ends
        exact ⟨h', room', rfl, .inr ⟨done, asked, before.trans (all ▸ List.prefix_append _ _), stuck⟩⟩
  rcases keeps.room (T := T) start n with ⟨h, ran, did⟩ | ⟨h, ran, did⟩ <;> rw [ran, bind_ok]
  swap
  · exact .inr ⟨h, refused h, .one did ((room_cost ran).mono le_self_add)⟩
  obtain ⟨h', room, run, ends⟩ := looped (done := []) (i := 0#usize) rfl rfl
    ⟨rfl, .nil, .one did (by simpa [rowsCost] using room_cost ran) ⟨[], .nil, rfl⟩ (Rows.in_room (room := ⟨.new T, n⟩))⟩
  have answer := (filled h _).trans (thenOk run (all_answers room))
  rcases ends with ⟨rfl, rows, held⟩ | ⟨done, asked, ⟨rest, all⟩, mid, ⟨rfl, rows, held⟩, gaveUp⟩
  · have full : room.written.len = room.size := by have := rows.length_eq; scalar_tac
    exact .done (answer.trans (ite_eq_left full)) rows (held.as (full ▸ Rows.in_table))
  · have short : room.written.len ≠ room.size := by
      have := rows.length_eq
      have := congrArg List.length all
      simp at this
      scalar_tac
    obtain ⟨last, back, gone, few⟩ := held.given_back keeps gaveUp
    exact .inr ⟨last, answer.trans ((ite_eq_right short).trans (thenOk back rfl)), gone, few.mono (by simp [rowsCost, ← all, ← add_assoc])⟩

end NetCalls
