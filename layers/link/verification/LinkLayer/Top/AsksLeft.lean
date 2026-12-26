import LinkLayer.Inv.State.Unheld

/-! # How many neighbors Link may still solicit at one time

RFC 4861 section 7.3.3: "Neighbor Solicitations are rate-limited on a per-neighbor basis." `can` says of the time from
which a neighbor's solicitations are spaced whether the next may go. `asksLeft` counts the neighbors for which it may,
with a row and without. A solicitation takes one away, and no change of the rows adds one: a neighbor that loses its row,
or gets one, keeps its time. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {can : When → Bool} {rows : List nd.Neighbour6} {u : unheld.Unheld} {i : Nat} {old new : nd.Neighbour6}

/-- The neighbors without a row that may be solicited. -/
def askable (can : When → Bool) (rows : List nd.Neighbour6) (u : unheld.Unheld) : Set U128 :=
  {a | a ≠ 0#u128 ∧ (∀ n ∈ rows, n.address ≠ a) ∧ can (lastAsked u (ip6Of a)) = true}

/-- Whether the neighbor of this row may be solicited. -/
def rowAskable (can : When → Bool) (n : nd.Neighbour6) : Bool :=
  decide (n.address ≠ 0#u128) && can n.ns_spaced_from

private theorem rowAskable_free {n : nd.Neighbour6} (free : n.address = 0#u128) : rowAskable can n = false := by
  simp [rowAskable, free]

/-- How many neighbors may be solicited. -/
noncomputable def asksLeft (can : When → Bool) (rows : List nd.Neighbour6) (u : unheld.Unheld) : Nat :=
  rows.countP (rowAskable can) + (askable can rows u).ncard

private instance : Finite U128 :=
  .of_injective (fun a : U128 => a.bv.toFin) fun _ _ same =>
    UScalar.eq_of_val_eq (congrArg Fin.val same)

private theorem countP_row (at_ : rows[i]? = some old) :
    (rows.set i new).countP (rowAskable can) + (if rowAskable can old then 1 else 0) =
      rows.countP (rowAskable can) + (if rowAskable can new then 1 else 0) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have some_ : (if rowAskable can rows[i] then 1 else 0) ≤ rows.countP (rowAskable can) := by
    split
    · exact List.countP_pos_iff.mpr ⟨_, List.getElem_mem inside, ‹_›⟩
    · exact Nat.zero_le _
  rw [List.countP_set inside]
  omega

private theorem unlisted (at_ : rows[i]? = some old) {a : U128} (other : new.address = old.address ∨ old.address ≠ a)
    (none_ : ∀ n ∈ rows.set i new, n.address ≠ a) : ∀ n ∈ rows, n.address ≠ a := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  intro n member
  obtain ⟨j, inJ, rfl⟩ := List.getElem_of_mem member
  by_cases same : j = i
  · subst same
    exact other.elim (fun eq => eq ▸ none_ new (List.mem_set inside new)) id
  · exact none_ _ (List.mem_of_getElem? (i := j) (by simp [Ne.symm same, inJ]))

private theorem askable_same (at_ : rows[i]? = some old) (same : new.address = old.address) :
    (askable can (rows.set i new) u).ncard ≤ (askable can rows u).ncard :=
  Set.ncard_le_ncard fun _ ⟨used, none_, may⟩ => ⟨used, unlisted at_ (.inl same) none_, may⟩

/-- A row of the same neighbor, solicited no earlier. -/
theorem asksLeft_same (at_ : rows[i]? = some old) (same : new.address = old.address)
    (later : can new.ns_spaced_from = true → can old.ns_spaced_from = true) :
    asksLeft can (rows.set i new) u ≤ asksLeft can rows u := by
  have rest := askable_same (can := can) (u := u) at_ same
  have count := countP_row (can := can) (new := new) at_
  have row : rowAskable can new = true → rowAskable can old = true := by
    simpa [rowAskable, same] using fun used may => ⟨used, later may⟩
  unfold asksLeft
  split_ifs at count <;> first | omega | exact absurd (row ‹_›) ‹_›

/-- A solicitation of the neighbor of a row. -/
theorem asksLeft_asked (at_ : rows[i]? = some old) (used : old.address ≠ 0#u128) (same : new.address = old.address)
    (may : can old.ns_spaced_from = true) (asked : can new.ns_spaced_from = false) :
    asksLeft can (rows.set i new) u < asksLeft can rows u := by
  have rest := askable_same (can := can) (u := u) at_ same
  have count := countP_row (can := can) (new := new) at_
  simp only [rowAskable, same, used, may, asked, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte] at count
  unfold asksLeft
  omega

/-- A neighbor loses its row. -/
theorem asksLeft_lost (early : ∀ {v w}, whenRank v ≤ whenRank w → can w = true → can v = true)
    (at_ : rows[i]? = some old) (used : old.address ≠ 0#u128) (free : new.address = 0#u128) :
    asksLeft can (rows.set i new) (noted u old) ≤ asksLeft can rows u := by
  have count := countP_row (can := can) (new := new) at_
  have kept : ∀ a ∈ askable can (rows.set i new) (noted u old),
      a ∈ askable can rows u ∨ a = old.address ∧ rowAskable can old = true := fun a ⟨some_, none_, may⟩ => by
    by_cases own : a = old.address
    · subst own
      exact .inr ⟨rfl, by simpa [rowAskable, used] using early (whenRank_noted_own u old) may⟩
    · exact .inl ⟨some_, unlisted at_ (.inr (Ne.symm own)) none_,
        early (whenRank_noted_other fun same => own (ip6Of_inj same)) may⟩
  rw [rowAskable_free free] at count
  unfold asksLeft
  cases may : rowAskable can old with
  | true =>
    have rest := (Set.ncard_le_ncard (t := insert old.address (askable can rows u)) fun a among =>
      (kept a among).symm.imp And.left id).trans (Set.ncard_insert_le _ _)
    simp only [may, Bool.false_eq_true, ↓reduceIte] at count
    omega
  | false =>
    have rest := Set.ncard_le_ncard (t := askable can rows u) fun a among => (kept a among).resolve_right (by simp [may])
    simp only [may, Bool.false_eq_true, ↓reduceIte] at count
    omega

/-- A neighbor without a row gets a free one, with the time Link has for it. -/
theorem asksLeft_new (at_ : rows[i]? = some old) (free : old.address = 0#u128)
    (none_ : new.address ≠ 0#u128 → ∀ n ∈ rows, n.address ≠ new.address) (spaced : new.ns_spaced_from = lastAsked u (ip6Of new.address)) :
    asksLeft can (rows.set i new) u ≤ asksLeft can rows u := by
  have count := countP_row (can := can) (new := new) at_
  rw [rowAskable_free free] at count
  unfold asksLeft
  cases may : rowAskable can new with
  | false =>
    have rest := Set.ncard_le_ncard (s := askable can (rows.set i new) u) (t := askable can rows u)
      fun _ ⟨some_, rest, may⟩ => ⟨some_, unlisted at_ (.inr fun same => some_ (same.symm.trans free)) rest, may⟩
    simp only [may, Bool.false_eq_true, ↓reduceIte] at count
    omega
  | true =>
    obtain ⟨used, asks⟩ : new.address ≠ 0#u128 ∧ can new.ns_spaced_from = true := by simpa [rowAskable] using may
    have rest := Set.ncard_le_ncard (s := askable can (rows.set i new) u) (t := askable can rows u \ {new.address})
      fun _ ⟨some_, rest, may⟩ => ⟨⟨some_, unlisted at_ (.inr fun same => some_ (same.symm.trans free)) rest, may⟩,
        fun same => rest new (List.mem_set (List.getElem?_eq_some_iff.mp at_).1 new) same.symm⟩
    have one := Set.ncard_sdiff_singleton_add_one
      (show new.address ∈ askable can rows u from ⟨used, none_ used, spaced ▸ asks⟩)
    simp only [may, Bool.false_eq_true, ↓reduceIte] at count
    omega

end LinkLayerTop
