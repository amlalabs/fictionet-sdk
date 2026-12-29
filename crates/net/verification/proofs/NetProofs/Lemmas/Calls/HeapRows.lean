import NetProofs.Lemmas.Calls.HeapCalls

/-! # A table filled with rows

`tcp_rows` and `udp_rows` are the same steps on rows of two types: ask for a
table with `n` places, and make rows until it is full or one is refused. -/

open Aeneas Aeneas.Std Result
open NetAccept SameVec
open fictionet_block.room (Room)
open fictionet_block.block (Filling Block)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event} {T : Type}

/-- A table with `n` places, `k` of them written with `row`. -/
private abbrev filled (row : T) (k n : Usize) : Room T A := ⟨same row k, n⟩

private theorem len_filled (row : T) (k n : Usize) : Filling.len (filled (A := A) row k n) = ok k :=
  congrArg ok (same_len row k)

/-- What `k` such rows in a block of `n` places own. -/
private def Rows (row : T) (k n : Usize) (all : Multiset (Type × Usize)) : Prop :=
  ∃ each : List (Multiset (Type × Usize)), each.length = k.val ∧ (∀ a ∈ each, Owns row a) ∧ (T, n) ::ₘ each.sum = all

private theorem Rows.zip {row : T} {k : Usize} {each : List (Multiset (Type × Usize))} (own : ∀ a ∈ each, Owns row a) :
    ∀ one ∈ (same row k).val.zip each, Owns one.1 one.2 := by
  rintro ⟨r, a⟩ is
  obtain ⟨r_in, a_in⟩ := List.of_mem_zip is
  obtain ⟨-, rfl⟩ : _ ∧ r = row := by simpa [same] using r_in
  exact own a a_in

private theorem Rows.room {row : T} {k n : Usize} {a : Multiset (Type × Usize)} :
    Rows row k n a → Owns (filled row k n : Room T A) a := by
  rintro ⟨_, len, own, rfl⟩
  exact .room (by simp [len, same]) (zip own)

private theorem Rows.table {row : T} {n : Usize} {a : Multiset (Type × Usize)} : Rows row n n a → Owns (same row n) a := by
  rintro ⟨_, len, own, rfl⟩
  have owns := Owns.table (table := same row n) (by simp [len, same]) (zip own)
  rwa [show alloc.vec.Vec.len (same row n) = n from same_len row n] at owns

/-- One more row brings what it owns. -/
private theorem Rows.push {row : T} {k k' n : Usize} (one : k'.val = k.val + 1) {a b : Multiset (Type × Usize)} :
    Rows row k n a → Owns row b → Rows row k' n (a + b) := by
  rintro ⟨each, len, own, rfl⟩ more
  exact ⟨b :: each, by simp [len, one], by simpa using ⟨more, own⟩, by simp [← Multiset.singleton_add]; ac_rfl⟩

/-- It is full when `k` is `n`, and is given back otherwise. -/
private theorem full_filled (row : T) (k n : Usize) : Filling.full (filled (A := A) row k n) =
    ok (if k = n then .Ok (same row k) else .Err (filled row k n)) := by
  unfold Filling.full
  refine thenOk (len_filled row k n) (thenOk (a := n) rfl ?_)
  split
  next is => exact thenOk (a := same row k) (ite_eq_left ((same_len row k).trans is)) rfl
  next => rfl

/-- One more row, while there is a place. -/
private theorem push_filled {row : T} {k n : Usize} (more : k.val < n.val) :
    ∃ k' : Usize, k'.val = k.val + 1 ∧ (filled row k n : Room T A).push row = ok (.Ok (), filled row k' n) := by
  obtain ⟨k', -, one⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
  obtain ⟨pushed, run, vals⟩ := Library.ok_of_spec (alloc.vec.Vec.push_spec (same row k) row (by simp [same]; scalar_tac))
  obtain rfl : pushed = same row k' := alloc.vec.Vec.ext _ _ (by rw [vals]; simp [same, one, List.replicate_succ'])
  refine ⟨k', one, ?_⟩
  unfold Room.push
  exact (ite_eq_left (by simpa [same] using more)).trans (thenOk run rfl)

/-- The steps of `fill` and of its loop, which fill a table of `n` places with rows that `make` makes. -/
structure Fills (heap : fictionet_net.iface.heap.Heap H A) (make : H → Result (Option T × H)) (n : Usize)
    (loop : H → Filling T A → Result (H × Filling T A))
    (fill : H → Option (Filling T A) → Result (Option (Block T A) × H)) : Prop where
  done : ∀ {h rows}, Filling.len rows = ok n → loop h rows = ok (h, rows)
  stop : ∀ {h rows k h'}, Filling.len rows = ok k → k < n → make h = ok (none, h') → loop h rows = ok (h', rows)
  more : ∀ {h rows k row h' rows'}, Filling.len rows = ok k → k < n → make h = ok (some row, h') →
    Filling.push rows row = ok (.Ok (), rows') → loop h rows = loop h' rows'
  refused : ∀ {h}, fill h none = ok (none, h)
  full : ∀ {h rows h' rows' table}, loop h rows = ok (h', rows') → Filling.full rows' = ok (.Ok table) →
    fill h (some rows) = ok (some table, h')
  short : ∀ {h rows h' rows' last}, loop h rows = ok (h', rows') → Filling.full rows' = ok (.Err rows') →
    heap.give_back h' rows' = ok last → fill h (some rows) = ok (none, last)

variable {make : H → Result (Option T × H)} {n : Usize} {loop : H → Filling T A → Result (H × Filling T A)}
  {fill : H → Option (Filling T A) → Result (Option (Block T A) × H)} {row : T} {each : ℕ∞}

/-- The octets of a table of `k` rows in `n` places. -/
noncomputable def rowsCost (T A : Type) (n k : Usize) (each : ℕ∞) : ℕ∞ := costOf T A n + k.val • each

private theorem rowsCost.push {k k' n : Usize} {each : ℕ∞} (one : k'.val = k.val + 1) :
    rowsCost T A n k each + each = rowsCost T A n k' each := by
  rw [rowsCost, rowsCost, one, succ_nsmul, add_assoc]

/-- The loop fills the table, or stops at a row that was refused, short of full. -/
private theorem loop_fills (fills : Fills heap make n loop fill) (makes : ∀ h, Gives heap log h each (make h) (· = row)) {start : H}
    (left : Nat) : ∀ (k : Usize) (h : H), k.val + left = n.val → 
      Holding heap log start h (rowsCost T A n k each) (filled row k n : Room T A) (Rows row k n) →
      ∃ h' k', loop h (filled row k n) = ok (h', filled row k' n) ∧
        (k' = n ∧ Holding heap log start h' (rowsCost T A n n each) (filled row k' n : Room T A) (Rows row k' n) ∨
          k' ≠ n ∧ ∃ mid spent,
            Holding heap log start mid spent (filled row k' n : Room T A) (Rows row k' n) ∧ GaveUp heap log mid h' each ∧
              spent + each ≤ rowsCost T A n n each) := by
  induction left with
  | zero =>
    intro k h full held
    obtain rfl : k = n := UScalar.eq_of_val_eq full
    exact ⟨h, k, fills.done (len_filled row k k), .inl ⟨rfl, held⟩⟩
  | succ left ih =>
    intro k h some_left held
    have less : k < n := by scalar_tac
    rcases makes h with ⟨made, h', ran, is, own⟩ | ⟨h', ran, gaveUp⟩
    · rw [is] at ran own
      obtain ⟨k', one, pushed⟩ := push_filled (A := A) (row := row) less
      obtain ⟨last, count, looped, ends⟩ := ih k' h' (by omega) (rowsCost.push one ▸ held.both own (.push one) Rows.room)
      exact ⟨last, count, (fills.more (len_filled row k n) less ran (thenOk pushed rfl)).trans looped, ends⟩
    · exact ⟨h', k, fills.stop (len_filled row k n) less ran, .inr ⟨by rintro rfl; omega, h, _, held, gaveUp, by
        rw [rowsCost, add_assoc, ← succ_nsmul]
        exact add_le_add_right (nsmul_le_nsmul_left zero_le (by scalar_tac)) _⟩⟩

/-- **A table of `n` rows**, each on blocks of its own, for `each` octets. -/
theorem rows_give (keeps : Keeps heap log) (fills : Fills heap make n loop fill)
    (makes : ∀ h, Gives heap log h each (make h) (· = row)) (start : H) :
    Gives heap log start (rowsCost T A n n each) (do let (rows, h) ← heap.room start n; fill h rows) (· = same row n) := by
  rcases keeps.room (T := T) start n with ⟨h, ran, did⟩ | ⟨h, ran, did⟩
  swap
  · refine .inr ⟨h, thenOk ran fills.refused, .one did (Short.mono (room_cost ran) ?_)⟩
    exact le_self_add
  have none_yet : (⟨alloc.vec.Vec.new T, n⟩ : Room T A) = filled row 0#usize n :=
    congrArg (Room.mk · n) (alloc.vec.Vec.ext _ _ (by simp [same]))
  rw [none_yet] at ran
  obtain ⟨h', k, looped, ends⟩ := loop_fills fills makes n.val 0#usize h (by simp) 
    (.one did (by simpa [rowsCost] using room_cost ran) ⟨[], by simp⟩ Rows.room)
  have full := full_filled (A := A) row k n
  rcases ends with ⟨rfl, held⟩ | ⟨short, mid, _, held, gaveUp, part⟩
  · rw [ite_eq_left rfl] at full
    exact .done (thenOk ran (fills.full looped full)) rfl (held.as Rows.table)
  · rw [ite_eq_right short] at full
    obtain ⟨last, back, gone, few⟩ := held.given_back keeps gaveUp
    exact .inr ⟨last, thenOk ran (fills.short looped full back), gone, few.mono part⟩

end NetCalls
