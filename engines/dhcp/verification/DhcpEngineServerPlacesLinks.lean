import FictionetEngineDhcp

/-! # A places arena whose links stay in it

`places::mark` (`engines/dhcp/src/server/places.rs`) applied with one of the
clock's unmarks (`Unheld`, `Unlive`, `Undeclined`) returns on an arena whose
rows' links all point at rows of the arena (`Linked`), that holds a row for
every pool address before `heads` and two list heads per pool after them
(`places_mark_spec`), and leaves the arena linked and its length as it was:
`unlink`, `append` and `settle` write only links read from the arena or
rows they were given. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpServerPlacesLinks
open server.places

/-- Every row's links point at rows of the arena. -/
def Linked (pl : List Place) : Prop :=
  ∀ p ∈ pl, p.prev.val < pl.length ∧ p.next.val < pl.length

theorem linked_set {pl : Slice Place} (h : Linked pl.val) (i : Usize) (x : Place)
    (hx : x.prev.val < pl.length ∧ x.next.val < pl.length) : Linked (pl.set i x).val := by
  intro p hp
  rw [Slice.set_val_eq] at hp ⊢
  rw [List.length_set]
  rcases List.mem_or_eq_of_mem_set hp with hp | rfl
  · exact h p hp
  · exact hx

theorem linked_get {pl : Slice Place} (h : Linked pl.val) (i : Nat) (hi : i < pl.length) :
    pl.val[i].prev.val < pl.length ∧ pl.val[i].next.val < pl.length :=
  h _ (List.getElem_mem hi)

@[step] theorem unlink_spec (pl : Slice Place) (i : Usize) (hi : i.val < pl.length)
    (h : Linked pl.val) :
    unlink pl i ⦃ pl' => pl'.length = pl.length ∧ Linked pl'.val ⦄ := by
  unfold unlink
  have hp := linked_get h i.val hi
  step*
  all_goals try (subst_vars; simp only [Slice.set_length]; omega)
  rw [← p_post] at hp
  have b1 := linked_get h _ hp.1
  rw [← p1_post] at b1
  have L1 := linked_set h p.prev { p1 with next := p.next } ⟨b1.1, hp.2⟩
  have e1 := Slice.set_length pl p.prev { p1 with next := p.next }
  rw [← index_mut_back_post] at L1 e1
  have b2 := linked_get L1 _ (by omega : p.next.val < _)
  rw [← p2_post] at b2
  have L2 := linked_set L1 p.next { p2 with prev := p.prev } ⟨by dsimp only; omega, b2.2⟩
  have e2 := Slice.set_length (index_mut_back { p1 with next := p.next }) p.next
    { p2 with prev := p.prev }
  rw [← index_mut_back1_post] at L2 e2
  have b3 := linked_get L2 _ (by omega : i.val < _)
  rw [← p3_post] at b3
  have L3 := linked_set L2 i { p3 with prev := i } ⟨by dsimp only; omega, b3.2⟩
  have e3 := Slice.set_length (index_mut_back1 { p2 with prev := p.prev }) i { p3 with prev := i }
  rw [← index_mut_back2_post] at L3 e3
  have b4 := linked_get L3 _ (by omega : i.val < _)
  rw [← p4_post] at b4
  have L4 := linked_set L3 i { p4 with next := i } ⟨b4.1, by dsimp only; omega⟩
  have e4 := Slice.set_length (index_mut_back2 { p3 with prev := i }) i { p4 with next := i }
  rw [← index_mut_back3_post] at L4 e4
  exact ⟨by omega, L4⟩

@[step] theorem append_spec (pl : Slice Place) (head i : Usize) (hh : head.val < pl.length)
    (hi : i.val < pl.length)
    (h : Linked pl.val) :
    append pl head i ⦃ pl' => pl'.length = pl.length ∧ Linked pl'.val ⦄ := by
  unfold append
  have hp := linked_get h head.val hh
  step*
  all_goals try (subst_vars; simp only [Slice.set_length]; omega)
  rw [← p_post] at hp
  have b1 := linked_get h _ hi
  rw [← p1_post] at b1
  have L1 := linked_set h i { p1 with prev := p.prev } ⟨hp.1, b1.2⟩
  have e1 := Slice.set_length pl i { p1 with prev := p.prev }
  rw [← index_mut_back_post] at L1 e1
  have b2 := linked_get L1 _ (by omega : i.val < _)
  rw [← p2_post] at b2
  have L2 := linked_set L1 i { p2 with next := head } ⟨b2.1, by dsimp only; omega⟩
  have e2 := Slice.set_length (index_mut_back { p1 with prev := p.prev }) i { p2 with next := head }
  rw [← index_mut_back1_post] at L2 e2
  have b3 := linked_get L2 _ (by omega : p.prev.val < _)
  rw [← p3_post] at b3
  have L3 := linked_set L2 p.prev { p3 with next := i } ⟨b3.1, by dsimp only; omega⟩
  have e3 := Slice.set_length (index_mut_back1 { p2 with next := head }) p.prev
    { p3 with next := i }
  rw [← index_mut_back2_post] at L3 e3
  have b4 := linked_get L3 _ (by omega : head.val < _)
  rw [← p4_post] at b4
  have L4 := linked_set L3 head { p4 with prev := i } ⟨by dsimp only; omega, b4.2⟩
  have e4 := Slice.set_length (index_mut_back2 { p3 with next := i }) head { p4 with prev := i }
  rw [← index_mut_back3_post] at L4 e4
  exact ⟨by omega, L4⟩

/-- The marks the clock's unmarks apply. -/
def Unmark (m : Mark) : Prop := m = .Unheld ∨ m = .Unlive ∨ m = .Undeclined

@[step] theorem less_spec (n : Usize) : less n ⦃ _ => True ⦄ := by
  unfold less
  split
  · simp
  · have : n.val ≠ 0 := fun h => by simp_all [Usize.ofNat]
    step*

theorem bump_spec (pl : Slice Place) (i : Usize) (m : Mark) (hm : Unmark m) (hi : i.val < pl.length)
    (h : Linked pl.val) :
    bump pl i m ⦃ pl' => pl'.length = pl.length ∧ Linked pl'.val ⦄ := by
  have hp := linked_get h i.val hi
  rcases hm with rfl | rfl | rfl
  all_goals
    unfold bump
    step*
  all_goals
    subst_vars
    exact ⟨Slice.set_length _ _ _, linked_set h _ _ hp⟩

theorem iu_eq {α : Type} (pl : Slice α) (j : Usize) (hj : j.val < pl.length) :
    pl.index_usize j = ok pl.val[j.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem hj]

@[step] theorem fresh_head_spec (heads pool : Usize) (h : heads.val + 2 * pool.val ≤ Usize.max) :
    fresh_head heads pool ⦃ r => r.val = heads.val + 2 * pool.val ⦄ := by
  unfold fresh_head
  step*

@[step] theorem standing_of_spec (p : Place) : standing_of p ⦃ _ => True ⦄ := by
  unfold standing_of
  split
  · simp
  · split <;> simp

@[step] theorem same_standing_spec (a b : Standing) : same_standing a b ⦃ _ => True ⦄ := by
  unfold same_standing
  cases a <;> cases b <;> simp

theorem settle_spec (pl : Slice Place) (heads : Usize) (found : Found)
    (hr : found.row.val < pl.length) (hh : heads.val + 2 * found.pool.val + 1 < pl.length)
    (h : Linked pl.val) :
    settle pl heads found ⦃ pl' => pl'.length = pl.length ∧ Linked pl'.val ⦄ := by
  have hmax : pl.length ≤ Usize.max := pl.property
  unfold settle
  step*
  all_goals (cases hst : p.standing <;> cases want <;>
    simp only [↓reduceIte, bind_ok, Bool.false_eq_true])
  all_goals step*
  all_goals
    subst_vars
    refine ⟨by simp only [Slice.set_length]; try omega,
      linked_set (by assumption) _ _ (linked_get (by assumption) _ (by omega))⟩

/-- How many addresses pool `p` leases: `first` to `last`, none when `last < first`. -/
def poolSize (p : server.config.Pool) : Nat := p.last.val + 1 - p.first.val

/-- How many places the pools' addresses take, pool by pool. -/
def poolSum (pools : List server.config.Pool) : Nat := (pools.map poolSize).sum

theorem poolSum_take_succ (l : List server.config.Pool) (i : Nat) (hi : i < l.length) :
    poolSum (l.take (i + 1)) = poolSum (l.take i) + poolSize l[i] := by
  simp only [poolSum, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    Nat.add_zero]

theorem poolSum_take_le (l : List server.config.Pool) (i : Nat) :
    poolSum (l.take i) ≤ poolSum l := by
  unfold poolSum
  have e : (l.map poolSize).sum =
      ((l.take i).map poolSize).sum + ((l.drop i).map poolSize).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

theorem cast_usize_val (x : U32) : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  have : 32 ≤ UScalarTy.Usize.numBits := by
    simp [UScalarTy.numBits]
  have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) this
  simp_all [UScalarTy.numBits]; omega

theorem find_loop_spec (pools : Slice server.config.Pool) (a : U32)
    (hsum : poolSum pools.val ≤ Usize.max) :
    ∀ n (base i : Usize), pools.val.length - i.val = n → i.val ≤ pools.val.length →
      base.val = poolSum (pools.val.take i.val) →
      find_loop pools a base i ⦃ o => ∀ f, o = some f →
        f.row.val < poolSum pools.val ∧ f.pool.val < pools.val.length ⦄ := by
  intro n
  induction n with
  | zero =>
    intro base i hn hi hb
    rw [find_loop]
    have : ¬ (i < pools.len) := by scalar_tac
    simp [this]
  | succ n ih =>
    intro base i hn hi hb
    rw [find_loop]
    have hlt : i < pools.len := by scalar_tac
    have hil : i.val < pools.val.length := by omega
    have hs := poolSum_take_succ pools.val i.val hil
    have hle := poolSum_take_le pools.val (i.val + 1)
    simp only [hlt, ↓reduceIte]
    unfold poolSize at hs
    step*
    rw [i2_post, hs]
    scalar_tac

@[step] theorem find_spec (pools : Slice server.config.Pool) (a : U32)
    (hsum : poolSum pools.val ≤ Usize.max) :
    find pools a ⦃ o => ∀ f, o = some f →
      f.row.val < poolSum pools.val ∧ f.pool.val < pools.val.length ⦄ := by
  unfold find
  exact find_loop_spec pools a hsum _ 0#usize 0#usize rfl (by simp) (by simp [poolSum])

theorem places_mark_spec (pl : Slice Place) (pools : Slice server.config.Pool) (heads : Usize)
    (a : U32) (m : Mark) (hm : Unmark m) (h : Linked pl.val) (hsum : poolSum pools.val ≤ heads.val)
    (hlen : heads.val + 2 * pools.val.length ≤ pl.length) :
    server.places.mark pl pools heads a m ⦃ pl' => pl'.length = pl.length ∧ Linked pl'.val ⦄ := by
  have hmax : pl.length ≤ Usize.max := pl.property
  unfold server.places.mark
  step*
  obtain ⟨hr, hp⟩ := o_post found (by assumption)
  have b := bump_spec pl found.row m hm (by omega) h
  step*
  have := settle_spec places1 heads found (by omega) (by omega) places1_post1
  step*

end DhcpServerPlacesLinks
