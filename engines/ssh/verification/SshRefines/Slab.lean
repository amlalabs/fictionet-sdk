import SshRefines.View

/-! # The engine's slabs

Theorems about the Aeneas translation of `Slab` in `engines/ssh/src/ring.rs`,
one per translated function, for every input. A slab `o` holds `xs` at the
distinct keys `ks` (`SlabHolds`): place `k` of its order names key `ks[k]`,
whose slot holds `xs[k]`, and every other slot is empty. `slotItem o key` is
what the slot keyed `key` holds; under `SlabHolds` it is `xs[k]` at
`key = ks[k]` (`slotItem_at`) and nothing at a key not in `ks`
(`slotItem_out`).

* `get` returns `slotItem o key`;
* `get_mut` returns it with a write-back that replaces that one slot and
  leaves the order: writing `y` over the item at place `k` holds
  `xs.set k y` at the same keys (`SlabHolds.write`);
* `key_at pos` returns `ks[pos]`;
* `position key` returns the first place of `key` in the order, or the count;
* `insert key item` with a free key and room appends `key` and `item`;
* `remove key` takes the item at the place of `key` out and keeps the order of
  the rest (`List.eraseIdx` of both lists), or returns nothing for a key not
  held. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

namespace SlabProofs

variable {T : Type}

/-- The item in the slot keyed `key`, if any. -/
def slotItem (o : ring.Slab T) (key : Nat) : Option T :=
  match o.slots.val[key]? with
  | some (some x) => some x
  | _ => none

/-- The slot keyed `ks[k]` holds `xs[k]`. -/
theorem slotItem_at {o : ring.Slab T} {ks : List Nat} {xs : List T} (h : SlabHolds o ks xs)
    (k : Nat) (hk : k < xs.length) (hk' : k < ks.length) : slotItem o ks[k] = some xs[k] := by
  unfold slotItem
  rw [(h.2.2.2.2.2.1 k hk hk').2]

/-- A key not in `ks` holds nothing. -/
theorem slotItem_out {o : ring.Slab T} {ks : List Nat} {xs : List T} (h : SlabHolds o ks xs)
    (key : Nat) (out : key ∉ ks) : slotItem o key = none := by
  unfold slotItem
  by_cases inside : key < o.slots.val.length
  · rw [h.2.2.2.2.2.2 key inside out]
  · rw [List.getElem?_eq_none (by omega)]

/-- A slot that holds an item is keyed by some `ks[k]`, and holds `xs[k]`. -/
theorem slotItem_some {o : ring.Slab T} {ks : List Nat} {xs : List T} (h : SlabHolds o ks xs)
    {key : Nat} {x : T} (held : slotItem o key = some x) :
    ∃ k, ∃ (hk : k < xs.length) (hk' : k < ks.length), ks[k] = key ∧ xs[k] = x := by
  by_cases inside : key ∈ ks
  · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem inside
    have hk : k < xs.length := by rw [← h.2.1]; exact hk'
    refine ⟨k, hk, hk', rfl, ?_⟩
    rw [slotItem_at h k hk hk'] at held
    exact Option.some.inj held
  · rw [slotItem_out h key inside] at held
    cases held

theorem get_spec (o : ring.Slab T) (key : Usize) : ring.Slab.get o key = ok (slotItem o key.val) := by
  unfold ring.Slab.get slotItem
  simp only [core.slice.Slice.get, alloc.vec.Vec.deref, core.slice.index.Usize.get, bind_ok]
  rcases hs : o.slots.val[key.val]? with _ | _ | x <;>
    simp_all [Slice.getElem?_Usize_eq, alloc.vec.Vec.val]

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (v : α) : l.set_opt i (some v) = l.set i v := by
  induction l generalizing i with
  | nil => rfl
  | cons hd tl ih =>
    unfold List.set_opt
    cases i with
    | zero => rfl
    | succ i => simp [ih]

/-- `get_mut` returns the item keyed `key`, with a write-back that replaces
that slot only. -/
theorem get_mut_spec (o : ring.Slab T) (key : Usize) :
    ∃ back, ring.Slab.get_mut o key = ok (slotItem o key.val, back) ∧
      ∀ x, slotItem o key.val = some x → ∀ y,
        (back (some y)).slots.val = o.slots.val.set key.val (some y) ∧
        (back (some y)).order = o.order ∧ (back (some y)).len = o.len := by
  unfold ring.Slab.get_mut slotItem
  simp only [alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
    lift, bind_ok]
  rcases hs : o.slots.val[key.val]? with _ | _ | x <;>
    simp_all [Slice.getElem?_Usize_eq, alloc.vec.Vec.val, set_opt_some]

/-- Writing `y` over the item at place `k` holds `xs.set k y` at the same keys. -/
theorem SlabHolds.write {o o' : ring.Slab T} {ks : List Nat} {xs : List T} (h : SlabHolds o ks xs)
    (k : Nat) (hk : k < xs.length) (hk' : k < ks.length) (y : T)
    (slots : o'.slots.val = o.slots.val.set ks[k] (some y)) (order : o'.order = o.order)
    (len : o'.len = o.len) : SlabHolds o' ks (xs.set k y) := by
  obtain ⟨hl, hks, hcap, hord, nodup, items, vacant⟩ := h
  refine ⟨by rw [len, hl, List.length_set], by rw [hks, List.length_set], ?_, ?_, nodup, ?_, ?_⟩
  · rw [slots, List.length_set, List.length_set]; exact hcap
  · rw [slots, order, List.length_set]; exact hord
  · intro j hj hj'
    have hj2 : j < xs.length := by simpa using hj
    refine ⟨by rw [order]; exact (items j hj2 hj').1, ?_⟩
    rw [slots]
    by_cases same : j = k
    · subst same
      have inside : ks[j] < o.slots.val.length := by
        have := (items j hj2 hj').2
        exact (List.getElem?_eq_some_iff.mp this).1
      rw [List.getElem?_set_self inside, List.getElem_set_self]
    · have different : ks[k] ≠ ks[j] := fun e => same ((List.Nodup.getElem_inj_iff nodup).mp e).symm
      rw [List.getElem?_set_ne different, (items j hj2 hj').2, List.getElem_set_ne (Ne.symm same)]
  · intro key inside out
    rw [slots] at inside ⊢
    rw [List.length_set] at inside
    have different : ks[k] ≠ key := fun e => out (e ▸ List.getElem_mem hk')
    rw [List.getElem?_set_ne different, vacant key inside out]

/-- `key_at pos` returns the key at place `pos` of the order. -/
theorem key_at_spec {o : ring.Slab T} {ks : List Nat} {xs : List T} (h : SlabHolds o ks xs)
    (pos : Usize) : ∃ r, ring.Slab.key_at o pos = ok r ∧ r.map (·.val) = ks[pos.val]? := by
  unfold ring.Slab.key_at
  by_cases past : pos >= o.len
  · have past' : xs.length ≤ pos.val := by rw [← h.1]; exact past
    refine ⟨none, by simp [past], ?_⟩
    rw [List.getElem?_eq_none (by rw [h.2.1]; exact past')]
    rfl
  · have inside : pos.val < xs.length := by rw [← h.1]; scalar_tac
    have hk' : pos.val < ks.length := by rw [h.2.1]; exact inside
    have order := (h.2.2.2.2.2.1 pos.val inside hk').1
    have hord : pos.val < o.order.val.length := by rw [h.2.2.2.1]; have := h.2.2.1; omega
    obtain ⟨key, hkey⟩ : ∃ key, o.order.val[pos.val]? = some key :=
      ⟨_, List.getElem?_eq_getElem hord⟩
    rw [hkey] at order
    refine ⟨some key, ?_, by rw [List.getElem?_eq_getElem hk']; exact order⟩
    simp [past, core.slice.Slice.get, alloc.vec.Vec.deref, core.slice.index.Usize.get,
      Slice.getElem?_Usize_eq, alloc.vec.Vec.val] at hkey ⊢
    simp [hkey]

theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec v i (by simpa using h))
  rw [hx, hxv]

theorem vec_index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨x, back⟩, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec v i (by simpa using h))
  rw [hx, hxv.1, hxv.2]

/-- `p` is the first place of `key` in `ks`, or the length when `key` is not
listed. -/
def FirstPlace (ks : List Nat) (key p : Nat) : Prop :=
  p ≤ ks.length ∧ (∀ j (hj : j < ks.length), j < p → ks[j] ≠ key) ∧
    ∀ hp : p < ks.length, ks[p] = key

/-- With distinct keys, the first place of `ks[k]` is `k`. -/
theorem FirstPlace.at {ks : List Nat} (nodup : ks.Nodup) {k p : Nat} (hk : k < ks.length)
    (first : FirstPlace ks ks[k] p) : p = k := by
  obtain ⟨le, before, at_⟩ := first
  by_cases lt : p < k
  · exact absurd (at_ (by omega)) fun e => absurd ((List.Nodup.getElem_inj_iff nodup).mp e) (by omega)
  · by_cases gt : k < p
    · exact absurd rfl (before k hk gt)
    · omega

/-- A key not listed has no place: its first place is the length. -/
theorem FirstPlace.out {ks : List Nat} {key p : Nat} (out : key ∉ ks) (first : FirstPlace ks key p) :
    p = ks.length := by
  obtain ⟨le, _, at_⟩ := first
  by_contra ne
  exact out (at_ (by omega) ▸ List.getElem_mem (by omega))

theorem position_loop_spec {o : ring.Slab T} {ks : List Nat} {xs : List T} (h : SlabHolds o ks xs)
    (key : Usize) : ∀ n (pos : Usize), o.len.val - pos.val = n → pos.val ≤ o.len.val →
      (∀ j (hj : j < ks.length), j < pos.val → ks[j] ≠ key.val) →
      ∃ p, ring.Slab.position_loop o key pos = ok p ∧ FirstPlace ks key.val p.val := by
  have eq : o.len.val = ks.length := by rw [h.1, h.2.1]
  intro n
  induction n with
  | zero =>
    intro pos hn hle before
    have stop : ¬ pos < o.len := by scalar_tac
    refine ⟨o.len, by rw [ring.Slab.position_loop]; simp [stop], ?_⟩
    exact ⟨by omega, fun j hj _ => before j hj (by omega), fun hp => by omega⟩
  | succ n ih =>
    intro pos hn hle before
    have go : pos < o.len := by scalar_tac
    have inside : pos.val < ks.length := by omega
    have hx : pos.val < xs.length := by rw [← h.2.1]; exact inside
    have order := (h.2.2.2.2.2.1 pos.val hx inside).1
    have hord : pos.val < o.order.val.length := by rw [h.2.2.2.1]; have := h.2.2.1; omega
    rw [List.getElem?_eq_getElem hord] at order
    simp only [Option.map_some, Option.some.injEq] at order
    rw [ring.Slab.position_loop]
    simp only [go, ↓reduceIte, vec_index_ok o.order pos hord, bind_ok]
    by_cases found : o.order.val[pos.val] = key
    · simp only [found, ↓reduceIte]
      refine ⟨pos, rfl, by omega, fun j hj lt => before j hj lt, fun _ => ?_⟩
      rw [← order, found]
    · have ne : ks[pos.val] ≠ key.val := by
        rw [← order]; intro e; exact found (by scalar_tac)
      obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have one : (1#usize).val = 1 := rfl
      rw [one] at hp1v
      simp only [found, ↓reduceIte, hp1, bind_ok]
      refine ih p1 (by omega) (by omega) fun j hj lt => ?_
      by_cases e : j = pos.val
      · subst e; exact ne
      · exact before j hj (by omega)

/-- `position key` is the first place of `key` in the order, or the count. -/
theorem position_spec {o : ring.Slab T} {ks : List Nat} {xs : List T} (h : SlabHolds o ks xs)
    (key : Usize) : ∃ p, ring.Slab.position o key = ok p ∧ FirstPlace ks key.val p.val :=
  position_loop_spec h key _ 0#usize rfl (by scalar_tac) fun _ _ lt => absurd lt (by simp)

/-- `insert key item` with a free key below the capacity and room in the order
appends `key` and `item`. -/
theorem insert_spec {o : ring.Slab T} {ks : List Nat} {xs : List T} (h : SlabHolds o ks xs)
    (key : Usize) (item : T) (room : xs.length < o.order.val.length)
    (inside : key.val < o.slots.val.length) (free : key.val ∉ ks) :
    ∃ o', ring.Slab.insert o key item = ok (true, o') ∧
      SlabHolds o' (ks ++ [key.val]) (xs ++ [item]) ∧ o'.slots.val.length = o.slots.val.length ∧
      o'.order.val.length = o.order.val.length := by
  obtain ⟨hl, hks, hcap, hord, nodup, items, vacant⟩ := h
  have empty := vacant key.val inside free
  have notFull : ¬ o.len >= alloc.vec.Vec.len o.order := by
    have : o.len.val < (alloc.vec.Vec.len o.order).val := by simp; omega
    scalar_tac
  have lenIn : o.len.val < o.order.val.length := by omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := o.len) (y := 1#usize) (by scalar_tac))
  have one : (1#usize).val = 1 := rfl
  rw [one] at hi1v
  refine ⟨{ slots := o.slots.set key (some item), order := o.order.set o.len key, len := i1 },
    ?_, ?_, by simp, by simp⟩
  · unfold ring.Slab.insert
    simp only [notFull, ↓reduceIte, core.slice.Slice.get, alloc.vec.Vec.deref,
      core.slice.index.Usize.get, bind_ok]
    have get : (alloc.vec.Vec.deref o.slots)[key]? = some none := by
      simpa [Slice.getElem?_Usize_eq, alloc.vec.Vec.val, alloc.vec.Vec.deref] using empty
    simp only [alloc.vec.Vec.deref] at get
    simp only [get, vec_index_mut_ok o.slots key inside, vec_index_mut_ok o.order o.len lenIn,
      hi1, bind_ok]
    rfl
  refine ⟨by rw [hi1v, hl]; simp, by simp [hks], by simp; omega, by simp [hord], ?_, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨nodup, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.mem_singleton] at hb
    exact free (hb ▸ e ▸ ha)
  · intro j hj hj'
    simp only [alloc.vec.Vec.set_val_eq]
    by_cases last : j = xs.length
    · subst last
      have kl : xs.length = ks.length := hks.symm
      have e1 : (ks ++ [key.val])[xs.length] = key.val := by simp [kl]
      have e2 : (xs ++ [item])[xs.length] = item := by simp
      rw [e1, e2]
      refine ⟨?_, ?_⟩
      · rw [← hl, List.getElem?_set_self lenIn]; rfl
      · rw [List.getElem?_set_self inside]
    · have hj2 : j < xs.length := by simp at hj; omega
      have hj3 : j < ks.length := by omega
      rw [List.getElem_append_left hj3, List.getElem_append_left hj2]
      have old := items j hj2 hj3
      have notLen : o.len.val ≠ j := by omega
      have notKey : key.val ≠ ks[j] := fun e => free (e ▸ List.getElem_mem hj3)
      exact ⟨by rw [List.getElem?_set_ne notLen]; exact old.1,
        by rw [List.getElem?_set_ne notKey]; exact old.2⟩
  · intro k inside' out
    simp only [alloc.vec.Vec.set_val_eq, List.length_set] at inside' ⊢
    have notKey : key.val ≠ k := fun e => out (by simp [e])
    rw [List.getElem?_set_ne notKey]
    exact vacant k inside' (fun m => out (List.mem_append_left _ m))

/-- The order after `remove_loop` from place `pos`: each place from `pos`
before the last takes the key of the next place; the others keep theirs. -/
theorem remove_loop_spec (u : alloc.vec.Vec Usize) (len pos : Usize) (hlen : len.val ≤ u.val.length) :
    ∀ n (v : alloc.vec.Vec Usize) (dest : Usize), len.val - dest.val = n → pos.val ≤ dest.val →
      dest.val < len.val → v.val.length = u.val.length →
      (∀ j (hj : j < u.val.length) (hj' : j < v.val.length),
        v.val[j] = if pos.val ≤ j ∧ j < dest.val then u.val[j + 1]! else u.val[j]) →
      ∃ w, ring.Slab.remove_loop v len dest = ok w ∧ w.val.length = u.val.length ∧
        ∀ j (hj : j < u.val.length) (hj' : j < w.val.length),
          w.val[j] = if pos.val ≤ j ∧ j + 1 < len.val then u.val[j + 1]! else u.val[j] := by
  intro n
  induction n with
  | zero => intro v dest hn _ lt; omega
  | succ n ih =>
    intro v dest hn le lt hv shifted
    obtain ⟨d1, hd1, hd1v⟩ := ok_of_spec (Usize.add_spec (x := dest) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hd1v
    rw [ring.Slab.remove_loop]
    simp only [hd1, bind_ok]
    by_cases more : d1 < len
    · have more' : d1.val < len.val := more
      have hd1in : d1.val < v.val.length := by omega
      have hdin : dest.val < v.val.length := by omega
      simp only [more, ↓reduceIte, vec_index_ok v d1 hd1in, vec_index_mut_ok v dest hdin, bind_ok]
      refine ih _ d1 (by omega) (by omega) more' (by simp [hv]) fun j hj hj' => ?_
      simp only [alloc.vec.Vec.set_val_eq]
      by_cases at_ : j = dest.val
      · subst at_
        rw [List.getElem_set_self, shifted d1.val (by omega) hd1in]
        have next : ¬ (pos.val ≤ d1.val ∧ d1.val < dest.val) := by omega
        have now : pos.val ≤ dest.val ∧ dest.val < d1.val := by omega
        simp only [eq_false next, eq_true now, ↓reduceIte]
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp only [hd1v, Option.getD_some]
      · rw [List.getElem_set_ne (Ne.symm at_), shifted j hj (by simpa using hj')]
        split_ifs <;> first | rfl | omega
    · have stop : ¬ d1.val < len.val := more
      simp only [more, ↓reduceIte]
      refine ⟨v, rfl, hv, fun j hj hj' => ?_⟩
      rw [shifted j hj hj']
      split_ifs <;> first | rfl | omega

/-- `remove key` takes out the item keyed `key` with the key's place in the
order; the rest keep their keys and their order. A key not held leaves the
slab. -/
theorem remove_spec {o : ring.Slab T} {ks : List Nat} {xs : List T} (h : SlabHolds o ks xs)
    (key : Usize) :
    ∃ o', ring.Slab.remove o key = ok (slotItem o key.val, o') ∧
      (key.val ∉ ks → o' = o) ∧
      ∀ k (hk : k < ks.length), ks[k] = key.val →
        SlabHolds o' (ks.eraseIdx k) (xs.eraseIdx k) ∧ o'.slots.val.length = o.slots.val.length ∧
          o'.order.val.length = o.order.val.length := by
  obtain ⟨p, hp, first⟩ := position_spec h key
  have hl := h.1
  have hks := h.2.1
  by_cases out : key.val ∈ ks
  · obtain ⟨k, hk, at_⟩ := List.getElem_of_mem out
    have pk : p.val = k := by have := first; rw [← at_] at this; exact this.at h.2.2.2.2.1 hk
    have hx : k < xs.length := by omega
    have held := slotItem_at h k hx hk
    rw [at_] at held
    have inside : key.val < o.slots.val.length := by
      have := (h.2.2.2.2.2.1 k hx hk).2
      rw [at_] at this
      exact (List.getElem?_eq_some_iff.mp this).1
    have slot : o.slots.val[key.val]? = some (some xs[k]) := by
      have := (h.2.2.2.2.2.1 k hx hk).2; rwa [at_] at this
    have go : ¬ p >= o.len := by have : p.val < o.len.val := by omega
                                 scalar_tac
    have hcap := h.2.2.1
    have hord := h.2.2.2.1
    obtain ⟨w, hw, hwl, hwv⟩ := remove_loop_spec o.order o.len p (by omega) _ o.order p rfl
      (le_refl _) (by omega) rfl (fun j hj hj' => by split_ifs <;> first | rfl | omega)
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := o.len) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hiv
    refine ⟨{ slots := o.slots.set key none, order := w, len := i }, ?_, fun no => absurd out no, ?_⟩
    · unfold ring.Slab.remove
      simp only [ring.Slab.position] at hp
      have slot' : (↑o.slots.slice : List (Option T))[key.val]? = some (some xs[k]) := slot
      simp only [hp, go, ↓reduceIte, hw, hi, bind_ok, alloc.vec.Vec.deref_mut, lift,
        core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq,
        core.option.Option.take, held]
      simp [alloc.vec.Vec.set, set_opt_some, Slice.set_opt, alloc.vec.Vec.val]
      rw [slot']
      rfl
    intro k' hk' at'
    have kk : k' = k := (List.Nodup.getElem_inj_iff h.2.2.2.2.1).mp (at'.trans at_.symm)
    subst kk
    obtain ⟨_, _, _, _, nodup, items, vacant⟩ := h
    have lenEq : o.len.val = ks.length := by omega
    refine ⟨⟨?_, ?_, ?_, ?_, nodup.sublist (List.eraseIdx_sublist _ _), ?_, ?_⟩, by simp,
      by simp [hwl]⟩
    · show i.val = (xs.eraseIdx k').length
      rw [List.length_eraseIdx_of_lt hx]; omega
    · rw [List.length_eraseIdx_of_lt hk, List.length_eraseIdx_of_lt hx]; omega
    · simp only [alloc.vec.Vec.set_val_eq, List.length_set]
      rw [List.length_eraseIdx_of_lt hx]; omega
    · simp [hwl, hord]
    · intro j hj hj'
      rw [List.length_eraseIdx_of_lt hx] at hj
      have hwj : j < w.val.length := by omega
      have shifted := hwv j (by omega) hwj
      have hj0 : j < ks.length := by omega
      simp only [alloc.vec.Vec.set_val_eq]
      by_cases before : j < k'
      · rw [List.getElem_eraseIdx_of_lt (by rw [List.length_eraseIdx_of_lt hk]; omega) before,
          List.getElem_eraseIdx_of_lt (by rw [List.length_eraseIdx_of_lt hx]; omega) before]
        simp only [eq_false (show ¬ (p.val ≤ j ∧ j + 1 < o.len.val) by omega), ↓reduceIte] at shifted
        have old := items j (by omega) hj0
        have ne : key.val ≠ ks[j] := fun e =>
          absurd ((List.Nodup.getElem_inj_iff nodup).mp (at_.trans e)) (by omega)
        refine ⟨?_, by rw [List.getElem?_set_ne ne]; exact old.2⟩
        rw [List.getElem?_eq_getElem hwj, shifted, ← old.1, List.getElem?_eq_getElem (by omega)]
      · have after : k' ≤ j := by omega
        rw [List.getElem_eraseIdx_of_ge (by rw [List.length_eraseIdx_of_lt hk]; omega) after,
          List.getElem_eraseIdx_of_ge (by rw [List.length_eraseIdx_of_lt hx]; omega) after]
        simp only [eq_true (show p.val ≤ j ∧ j + 1 < o.len.val by omega), ↓reduceIte] at shifted
        rw [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some] at shifted
        have old := items (j + 1) (by omega) (by omega)
        have ne : key.val ≠ ks[j + 1] := fun e =>
          absurd ((List.Nodup.getElem_inj_iff nodup).mp (at_.trans e)) (by omega)
        refine ⟨?_, by rw [List.getElem?_set_ne ne]; exact old.2⟩
        rw [List.getElem?_eq_getElem hwj, shifted, ← old.1, List.getElem?_eq_getElem (by omega)]
    · intro key' inside' out'
      simp only [alloc.vec.Vec.set_val_eq, List.length_set] at inside' ⊢
      by_cases same : key.val = key'
      · subst same
        rw [List.getElem?_set_self inside]
      · rw [List.getElem?_set_ne same]
        refine vacant key' inside' fun mem => out' ?_
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem mem
        have mk : m ≠ k' := fun e => same (by subst e; exact at_.symm)
        rw [List.mem_eraseIdx_iff_getElem]
        exact ⟨m, hm, mk, rfl⟩
  · have pl : p.val = ks.length := first.out out
    have stop : p >= o.len := by have : o.len.val ≤ p.val := by omega
                                 scalar_tac
    refine ⟨o, ?_, fun _ => rfl, fun k hk at_ => absurd (at_ ▸ List.getElem_mem hk) out⟩
    unfold ring.Slab.remove
    simp only [ring.Slab.position] at hp
    rw [slotItem_out h key.val out]
    have stop' : ¬ p.val < o.len.val := by omega
    simp [hp, stop']

end SlabProofs

end SshRefines
