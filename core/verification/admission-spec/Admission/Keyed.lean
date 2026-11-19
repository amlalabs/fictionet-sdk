module

public import Admission.Erase

@[expose] public section

/-!
# Keyed rows, bounded recency and expiring histories

Small storage operations several engine specifications repeat, with their
facts. None of them is a cache policy.

* `replaceKey`: the row with a key is replaced, the new row is the newest.
  Distinct keys stay distinct, the row count grows by at most one, and other
  keys keep their rows (link `putNeighbor`, IP reassembly slots and Path MTU
  rows, link cooldown histories).
* `keepRecent`: the newest `limit` items of a queue kept oldest first, the
  oldest dropped (HTTP/2's remembered PINGs, link's per-neighbor packet
  queue). This drops; core's `Queue::push` refuses when full. Which one a
  protocol may do is its own rule.
* `keepLive`: the rows whose deadline is still ahead of the clock (link's
  solicitation histories, IP's Identification and sent-packet histories).
  The deadline, and so the horizon a history must outlive, is each
  protocol's own.
* `length_le_of_keys_subset`: distinct keys drawn from a catalog bound the
  rows by the catalog's size.

How long a row must be kept, which rows may be collected and what a
refusal does stay with each protocol.
-/

namespace Admission

section

variable {α K : Type}

/-! ## Replacing the row with a key -/

/-- The rows without `x`'s key, then `x` as the newest row. -/
def replaceKey [BEq K] (key : α → K) (x : α) (xs : List α) : List α :=
  eraseKey key (key x) xs ++ [x]

theorem replaceKey_eq [BEq K] (key : α → K) (x : α) (xs : List α) :
    replaceKey key x xs = xs.filter (fun y => key y != key x) ++ [x] := rfl

theorem mem_replaceKey_self [BEq K] (key : α → K) (x : α) (xs : List α) :
    x ∈ replaceKey key x xs := by
  simp [replaceKey]

theorem mem_replaceKey [BEq K] [LawfulBEq K] {key : α → K} {x y : α} {xs : List α} :
    y ∈ replaceKey key x xs ↔ (y ∈ xs ∧ key y ≠ key x) ∨ y = x := by
  simp [replaceKey]

/-- Replacing grows the row count by at most one. -/
theorem length_replaceKey_le [BEq K] (key : α → K) (x : α) (xs : List α) :
    (replaceKey key x xs).length ≤ xs.length + 1 := by
  have := length_eraseKey_le key (key x) xs
  simp only [replaceKey, List.length_append, List.length_singleton]
  omega

/-- With distinct keys, replacing a present key keeps the row count. -/
theorem length_replaceKey_of_mem [BEq K] [LawfulBEq K] {key : α → K} {x y : α} {xs : List α}
    (distinct : (xs.map key).Nodup) (member : y ∈ xs) (keyed : key y = key x) :
    (replaceKey key x xs).length = xs.length := by
  have := length_eraseKey_add_one distinct member keyed
  simp only [replaceKey, List.length_append, List.length_singleton]
  omega

/-- Distinct keys stay distinct. -/
theorem nodup_keys_replaceKey [BEq K] [LawfulBEq K] {key : α → K} (x : α) {xs : List α}
    (distinct : (xs.map key).Nodup) : ((replaceKey key x xs).map key).Nodup := by
  simp only [replaceKey, List.map_append, List.map_cons, List.map_nil]
  refine List.nodup_append.mpr ⟨nodup_map_eraseKey key key (key x) distinct, by simp, ?_⟩
  intro a inErased b inNew
  simp only [List.mem_singleton] at inNew
  subst inNew
  obtain ⟨y, member, rfl⟩ := List.mem_map.mp inErased
  exact key_ne_of_mem_eraseKey member

/-- The keys after a replacement are the old keys and the new one. -/
theorem keys_replaceKey_subset [BEq K] [LawfulBEq K] (key : α → K) (x : α) (xs : List α) :
    (replaceKey key x xs).map key ⊆ key x :: xs.map key := by
  intro k member
  obtain ⟨y, inNew, rfl⟩ := List.mem_map.mp member
  rcases mem_replaceKey.mp inNew with ⟨old, _⟩ | rfl
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem old)
  · exact List.mem_cons_self

/-- The new row is the one found under its key. -/
theorem find?_replaceKey_self [BEq K] [LawfulBEq K] (key : α → K) (x : α) (xs : List α) :
    (replaceKey key x xs).find? (fun y => key y == key x) = some x := by
  simp only [replaceKey, List.find?_append]
  have none : (eraseKey key (key x) xs).find? (fun y => key y == key x) = none := by
    rw [List.find?_eq_none]
    intro y member
    simpa using key_ne_of_mem_eraseKey member
  simp [none]

/-- Other keys find what they found before. -/
theorem find?_replaceKey_of_ne [BEq K] [LawfulBEq K] {key : α → K} {k : K} (x : α) (xs : List α)
    (other : key x ≠ k) :
    (replaceKey key x xs).find? (fun y => key y == k) = xs.find? (fun y => key y == k) := by
  simp only [replaceKey, List.find?_append]
  have erased : (eraseKey key (key x) xs).find? (fun y => key y == k) =
      xs.find? (fun y => key y == k) := by
    induction xs with
    | nil => rfl
    | cons y rest ih =>
      unfold eraseKey at ih ⊢
      rw [List.filter_cons]
      by_cases h : key y = k
      · have keep : (key y != key x) = true := by
          simp only [bne_iff_ne, ne_eq]
          exact fun e => other (e.symm.trans h)
        rw [ite_eq_left keep, List.find?_cons_of_pos (by simp [h]),
          List.find?_cons_of_pos (by simp [h])]
      · rw [List.find?_cons_of_neg (by simp [h])]
        split
        · rw [List.find?_cons_of_neg (by simp [h]), ih]
        · exact ih
  rw [erased]
  cases xs.find? (fun y => key y == k) <;> simp [other]

/-! ## The newest items of a queue -/

/-- The newest `limit` items of a queue kept oldest first. -/
def keepRecent (limit : Nat) (xs : List α) : List α := xs.drop (xs.length - limit)

theorem length_keepRecent (limit : Nat) (xs : List α) :
    (keepRecent limit xs).length = min limit xs.length := by
  simp only [keepRecent, List.length_drop]
  omega

theorem length_keepRecent_le (limit : Nat) (xs : List α) : (keepRecent limit xs).length ≤ limit := by
  rw [length_keepRecent]
  exact Nat.min_le_left _ _

theorem keepRecent_suffix (limit : Nat) (xs : List α) : keepRecent limit xs <:+ xs :=
  List.drop_suffix _ _

theorem keepRecent_sublist (limit : Nat) (xs : List α) : (keepRecent limit xs).Sublist xs :=
  (keepRecent_suffix limit xs).sublist

/-- A queue within the limit is kept whole. -/
theorem keepRecent_of_length_le {limit : Nat} {xs : List α} (room : xs.length ≤ limit) :
    keepRecent limit xs = xs := by
  simp [keepRecent, Nat.sub_eq_zero_of_le room]

/-- With room for one item, the item just added is kept. -/
theorem mem_keepRecent_append {limit : Nat} (positive : 0 < limit) (xs : List α) (x : α) :
    x ∈ keepRecent limit (xs ++ [x]) := by
  simp only [keepRecent, List.length_append, List.length_singleton]
  rw [List.drop_append_of_le_length (by omega)]
  exact List.mem_append_right _ List.mem_cons_self

theorem charge_keepRecent_le (w : α → Nat) (limit : Nat) (xs : List α) :
    charge w (keepRecent limit xs) ≤ charge w xs :=
  charge_drop_le w _ xs

theorem keepRecent_map {β : Type} (f : α → β) (limit : Nat) (xs : List α) :
    keepRecent limit (xs.map f) = (keepRecent limit xs).map f := by
  simp [keepRecent, List.map_drop]

/-! ## Rows whose deadline has not come -/

/-- The rows whose deadline is still ahead of `now`. -/
def keepLive (deadline : α → Nat) (now : Nat) (xs : List α) : List α :=
  xs.filter fun x => decide (now < deadline x)

@[simp] theorem mem_keepLive {deadline : α → Nat} {now : Nat} {xs : List α} {x : α} :
    x ∈ keepLive deadline now xs ↔ x ∈ xs ∧ now < deadline x := by
  simp [keepLive]

theorem keepLive_sublist (deadline : α → Nat) (now : Nat) (xs : List α) :
    (keepLive deadline now xs).Sublist xs :=
  List.filter_sublist

theorem length_keepLive_le (deadline : α → Nat) (now : Nat) (xs : List α) :
    (keepLive deadline now xs).length ≤ xs.length :=
  (keepLive_sublist deadline now xs).length_le

theorem charge_keepLive_le (w : α → Nat) (deadline : α → Nat) (now : Nat) (xs : List α) :
    charge w (keepLive deadline now xs) ≤ charge w xs :=
  charge_filter_le w _ xs

/-- Distinct keys stay distinct. -/
theorem nodup_keys_keepLive {β : Type} (key : α → β) (deadline : α → Nat) (now : Nat)
    {xs : List α} (distinct : (xs.map key).Nodup) : ((keepLive deadline now xs).map key).Nodup :=
  distinct.sublist ((keepLive_sublist deadline now xs).map key)

/-- Pruning at a later time after an earlier one is pruning at the later
time. -/
theorem keepLive_keepLive (deadline : α → Nat) {earlier later : Nat} (order : earlier ≤ later)
    (xs : List α) :
    keepLive deadline later (keepLive deadline earlier xs) = keepLive deadline later xs := by
  simp only [keepLive, List.filter_filter]
  congr 1
  funext x
  by_cases h : later < deadline x
  · simp [h, Nat.lt_of_le_of_lt order h]
  · simp [h]

/-- A filter that keeps the first row a search finds still finds it first. -/
theorem find?_filter_of_find? {xs : List α} {select keep : α → Bool} {x : α}
    (found : xs.find? select = some x) (kept : keep x = true) :
    (xs.filter keep).find? select = some x := by
  induction xs with
  | nil => cases found
  | cons head tail ih =>
    by_cases selected : select head = true
    · have same : head = x := by simpa [selected] using found
      subst head
      simp [kept, selected]
    · have rest : tail.find? select = some x := by simpa [selected] using found
      cases keepHead : keep head <;> simp [keepHead, selected, ih rest]

/-! ## Catalog bounds -/

/-- Rows with distinct keys, every key from a catalog, are no more than the
catalog's entries. -/
theorem length_le_of_keys_subset {key : α → K} {xs : List α} {catalog : List K}
    (distinct : (xs.map key).Nodup) (within : ∀ x ∈ xs, key x ∈ catalog) :
    xs.length ≤ catalog.length := by
  have := distinct.length_le_of_subset (l₂ := catalog) (by
    intro k member
    obtain ⟨x, inRows, rfl⟩ := List.mem_map.mp member
    exact within x inRows)
  simpa using this

end

end Admission
