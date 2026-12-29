import NetProofs.Acceptance.HeapOneBlock
import StackProofs.Lemmas.SameVec

/-! # A table whose rows are vectors of octets owns them

When a table owns its own block and one of `n` octets, its rows have `n` octets. As in `HeapOneBlock.lean`, Lean
cannot tell the type of a table from the other types that own two blocks, so the proof counts: a pair, a queue, a UDP
row and a room for a table's rows have more values than there are tables. -/

open Aeneas Aeneas.Std Result Function SameVec

set_option autoImplicit false

namespace NetAccept

abbrev Octets := alloc.vec.Vec U8

/-- Finitely many values are not as many as those with one more part. -/
private theorem not_onto {X Q : Type} [Finite X] [Nonempty X] [Nontrivial Q] {f : X → X × Q} : ¬ Surjective f := by
  intro onto
  have injective := Finite.injective_iff_surjective.mpr (Prod.fst_surjective.comp onto)
  obtain ⟨p, q, differ⟩ := exists_pair_ne Q
  obtain ⟨x, atP⟩ := onto (Classical.arbitrary X, p)
  obtain ⟨y, atQ⟩ := onto (Classical.arbitrary X, q)
  obtain rfl := injective (by simp [atP, atQ] : (Prod.fst ∘ f) x = (Prod.fst ∘ f) y)
  exact differ (congrArg Prod.snd (atP.symm.trans atQ))

/-- A room has every number of places for the same values. -/
private theorem written_onto {T A : Type} :
    Surjective fun r : fictionet_block.room.Room T A => ((r.written : alloc.vec.Vec T), r.size) :=
  fun ⟨written, size⟩ => ⟨⟨written, size⟩, rfl⟩

/-- What owns one block of `T` has as many values at least as there are vectors of `T`. -/
private theorem Owns.onto {X T : Type} {x : X} {n : Usize} (owns : Owns x {(T, n)}) :
    ∃ f : X → alloc.vec.Vec T, Surjective f := by
  rcases owns.one rfl with ⟨_, _, is⟩ | ⟨_, rfl⟩
  · cases type_eq_of_heq is
    exact ⟨id, surjective_id⟩
  · exact ⟨_, Prod.fst_surjective.comp written_onto⟩

/-- There is a vector of every length. -/
private theorem len_onto {T : Type} [Nonempty T] : Surjective fun v : alloc.vec.Vec T => v.len :=
  fun n => ⟨same (Classical.arbitrary T) n, same_len _ n⟩

/-- An octet owns no table: there are fewer octets than lengths. -/
private theorem octet_owns_no_table {o : U8} {n : Usize} : ¬ Owns o {(Octets, n)} := by
  intro owns
  obtain ⟨f, onto⟩ := owns.onto
  obtain ⟨octet, right⟩ := (len_onto.comp onto).hasRightInverse
  let short (i : Fin 257) : Fin 256 := ⟨(octet (Usize.ofNatCore i (by scalar_tac))).val, by scalar_tac⟩
  have injective : Injective short := fun i j same => by
    simpa [Fin.ext_iff] using congrArg (·.val) (right.injective (UScalar.eq_of_val_eq (congrArg Fin.val same)))
  simpa using Fintype.card_le_of_injective _ injective

private instance : Nontrivial Usize := ⟨0#usize, 1#usize, by simp⟩

private instance : Nontrivial Octets := len_onto.nontrivial

/-- A pair of blocks begins with one or with the other. -/
private theorem two_blocks {α : Type 1} {p c d : α} {rest : Multiset α} (two : p ::ₘ rest = {c, d}) :
    p = c ∧ rest = {d} ∨ p = d ∧ rest = {c} := by
  have mem : p ∈ ({c, d} : Multiset α) := two ▸ Multiset.mem_cons_self _ _
  rcases (by simpa using mem : p = c ∨ p = d) with rfl | rfl
  · exact .inl ⟨rfl, (Multiset.cons_inj_right _).mp two⟩
  · exact .inr ⟨rfl, (Multiset.cons_inj_right _).mp (two.trans (Multiset.cons_swap _ _ _))⟩

/-- What has a table's block in one part and octets in another has more values than there are tables. -/
private theorem not_two_parts {Y Z : Type} {y : Y} {z : Z} {a b : Multiset (Type × Usize)} {m n : Usize}
    {parts : alloc.vec.Vec Octets → Y × Z} (onto : Surjective parts) (first : Owns y a) (second : Owns z b)
    (two : a + b = {(Octets, m), (U8, n)}) : False := by
  have cards := congrArg Multiset.card two
  have := first.some
  have := second.some
  simp at cards
  obtain ⟨p, rfl⟩ := Multiset.card_eq_one.mp (show a.card = 1 by omega)
  obtain ⟨q, rfl⟩ := Multiset.card_eq_one.mp (show b.card = 1 by omega)
  rw [Multiset.singleton_add] at two
  rcases two_blocks two with ⟨rfl, is⟩ | ⟨rfl, is⟩ <;>
    obtain rfl := Multiset.singleton_inj.mp is <;>
    obtain ⟨_, left⟩ := first.onto <;>
    obtain ⟨_, right⟩ := second.onto
  · exact not_onto ((left.prodMap right).comp onto)
  · exact not_onto (Prod.swap_surjective.comp ((left.prodMap right).comp onto))

/-- The rows own one block between them: there is a row, and each owns that block. -/
private theorem rows_own {T : Type} {rows : List T} {each : List (Multiset (Type × Usize))} {block : Type × Usize}
    (count : each.length = rows.length) (own : ∀ row ∈ rows.zip each, Owns row.1 row.2) (one : each.sum = {block}) :
    (∃ row : T, Owns row {block}) ∧ ∀ row ∈ rows, Owns row {block} := by
  have all : ∀ row ∈ rows, Owns row {block} := by
    intro row mem
    rw [← List.map_fst_zip (l₂ := each) count.ge] at mem
    obtain ⟨pair, within, rfl⟩ := List.mem_map.mp mem
    have owns := own pair within
    have part := one ▸ List.single_le_sum (fun _ _ => Multiset.zero_le _) _ (List.of_mem_zip within).2
    rcases Multiset.le_singleton.mp part with is | is <;> rw [is] at owns
    · exact absurd owns.some (by simp)
    · exact owns
  cases rows with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp count
    cases Multiset.singleton_ne_zero _ one.symm
  | cons row _ => exact ⟨⟨row, all row (by simp)⟩, all⟩

/-- `Owns.rows`, for a value whose type is only equal to that of a table. -/
private theorem Owns.two {X : Type} {x : X} {a : Multiset (Type × Usize)} {m n : Usize} (owns : Owns x a)
    (two : a = {(Octets, m), (U8, n)}) (type : X = alloc.vec.Vec Octets) :
    ∃ table : alloc.vec.Vec Octets, HEq x table ∧ ∀ row ∈ table.slice.val, row.len = n := by
  have card := congrArg Multiset.card two
  have onto := (cast_bijective type.symm).surjective
  cases owns with
  | block => simp at card
  | table count own =>
    obtain ⟨is, sum⟩ | ⟨is, sum⟩ := two_blocks two
    · cases is
      exact ⟨_, .rfl, fun row mem => ((rows_own count own sum).2 row mem).octets⟩
    · cases is
      exact absurd (rows_own count own sum).1 fun ⟨_, owns⟩ => octet_owns_no_table owns
  | room count own =>
    obtain ⟨is, sum⟩ | ⟨is, sum⟩ := two_blocks two
    · cases is
      exact absurd (written_onto.comp onto) not_onto
    · cases is
      exact absurd (rows_own count own sum).1 fun ⟨_, owns⟩ => octet_owns_no_table owns
  | pair first second => exact (not_two_parts onto first second two).elim
  | queue first second =>
    have parts : Surjective fun queue : fictionet_layer_udp.Queue (alloc.vec.Vec fictionet_layer_udp.Meta) Octets =>
        (queue.meta, queue.payload) := fun ⟨entries, octets⟩ => ⟨⟨entries, octets, 0#usize, 0#usize, 0#usize⟩, rfl⟩
    exact (not_two_parts (parts.comp onto) first second two).elim
  | udpRow first second =>
    have parts : Surjective fun row : HeapUdpRow => (row.rx, row.tx) := fun ⟨rx, tx⟩ => ⟨unboundRow rx tx, rfl⟩
    exact (not_two_parts (parts.comp onto) first second two).elim
  | tcpRow a b c d e | memory a b c d e =>
    have := a.some; have := b.some; have := c.some; have := d.some; have := e.some
    simp at card
    omega
  | link a b c | ip a b c =>
    have := a.some; have := b.some; have := c.some
    simp at card
    omega

/-- Every row of a table that owns `n` octets beside its own block is a vector of `n` octets. -/
theorem Owns.rows {table : alloc.vec.Vec Octets} {m n : Usize} (owns : Owns table {(Octets, m), (U8, n)}) :
    ∀ row ∈ table.slice.val, row.len = n := by
  obtain ⟨_, is, rows⟩ := owns.two rfl rfl
  exact eq_of_heq is ▸ rows

end NetAccept
