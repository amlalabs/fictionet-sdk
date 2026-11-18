import Http3EngineRefines.Model

/-! # The row table as a map from stream identities

`lookup rows id` and `keysOf rows` against the row list of core's `Table`,
before and after each change the engine makes: a value written in place, an
entry put in a vacant row, a row made vacant. Every statement assumes the
keys are distinct (`TableProofs.Distinct`), which each change keeps. -/

open Aeneas Aeneas.Std Result
open TableProofs (keyOf valueOf hit Distinct putValue)

namespace Http3EngineRefines

variable {rows : Rows}

theorem hit_val (id : Nat) (o : Option (U64 × fictionet_engine_http3.Row)) :
    hit (fun k => decide (k.val = id)) o = ((keyOf o).any fun k => decide (k.val = id)) :=
  TableProofs.hit_eq _ o

theorem key_val_inj {k k' : U64} (h : k.val = k'.val) : k = k' := UScalar.eq_of_val_eq h

/-- The row a key is held in, when one is. -/
theorem lookup_some_iff (hd : Distinct rows) (id : Nat) (v : fictionet_engine_http3.Row) :
    lookup rows id = some v ↔
      ∃ i, ∃ hi : i < rows.length, ∃ k : U64, rows[i] = some (k, v) ∧ k.val = id := by
  constructor
  · intro h
    unfold lookup at h
    split at h
    · rename_i i hfind
      rw [List.findIdx?_eq_some_iff_getElem] at hfind
      obtain ⟨hi, hhit, _⟩ := hfind
      rw [List.getElem?_eq_getElem hi] at h
      cases he : rows[i] with
      | none => simp [he, valueOf] at h
      | some e =>
        rw [he] at hhit h
        obtain ⟨k, v'⟩ := e
        simp [valueOf] at h
        subst h
        simp [hit] at hhit
        exact ⟨i, hi, k, he, hhit⟩
    · simp at h
  · rintro ⟨i, hi, k, he, hk⟩
    have hfind : rows.findIdx? (hit (fun k' => decide (k'.val = id))) = some i := by
      have hp : (fun k' : U64 => decide (k'.val = id)) = (fun k' => decide (k' = k)) := by
        funext k'
        subst hk
        exact decide_eq_decide.mpr ⟨key_val_inj, fun e => by rw [e]⟩
      rw [hp]
      exact TableProofs.find_distinct rows hd k i hi (by rw [he]; rfl)
    simp [lookup, hfind, List.getElem?_eq_getElem hi, he, valueOf]

/-- No row holds the key. -/
theorem lookup_none_iff (hd : Distinct rows) (id : Nat) :
    lookup rows id = none ↔
      ∀ i (hi : i < rows.length) (k : U64) v, rows[i] = some (k, v) → k.val ≠ id := by
  constructor
  · intro h i hi k v he hk
    have := (lookup_some_iff hd id v).mpr ⟨i, hi, k, he, hk⟩
    rw [h] at this
    cases this
  · intro h
    cases hl : lookup rows id with
    | none => rfl
    | some v =>
      obtain ⟨i, hi, k, he, hk⟩ := (lookup_some_iff hd id v).mp hl
      exact absurd hk (h i hi k v he)

theorem mem_keysOf (id : Nat) :
    id ∈ keysOf rows ↔ ∃ i, ∃ hi : i < rows.length, ∃ k : U64, ∃ v, rows[i] = some (k, v) ∧ k.val = id := by
  unfold keysOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, hk⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem ho
    cases o with
    | none => simp [keyOf] at hk
    | some e =>
      obtain ⟨k, v⟩ := e
      simp [keyOf] at hk
      exact ⟨i, hi, k, v, he, hk⟩
  · rintro ⟨i, hi, k, v, he, hk⟩
    exact ⟨rows[i], List.getElem_mem hi, by rw [he]; simp [keyOf, hk]⟩

/-- A key is held exactly when the lookup finds a row. -/
theorem mem_keysOf_iff_lookup (hd : Distinct rows) (id : Nat) :
    id ∈ keysOf rows ↔ lookup rows id ≠ none := by
  rw [mem_keysOf]
  constructor
  · rintro ⟨i, hi, k, v, he, hk⟩ hn
    exact (lookup_none_iff hd id).mp hn i hi k v he hk
  · intro hn
    cases hl : lookup rows id with
    | none => exact absurd hl hn
    | some v =>
      obtain ⟨i, hi, k, he, hk⟩ := (lookup_some_iff hd id v).mp hl
      exact ⟨i, hi, k, v, he, hk⟩

/-- Distinct keys are listed once each. -/
theorem keysOf_nodup (hd : Distinct rows) : (keysOf rows).Nodup := by
  unfold keysOf
  induction rows with
  | nil => simp
  | cons o rest ih =>
    have hrest : Distinct rest := by
      intro i j hi hj k hki hkj
      have := hd (i + 1) (j + 1) (by simp; omega) (by simp; omega) k (by simpa using hki)
        (by simpa using hkj)
      omega
    cases o with
    | none => simpa [keyOf] using ih hrest
    | some e =>
      obtain ⟨k, v⟩ := e
      simp only [List.filterMap_cons, keyOf, Option.map_some]
      refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
      intro hm
      rw [List.mem_filterMap] at hm
      obtain ⟨o', ho', hk'⟩ := hm
      obtain ⟨j, hj, he'⟩ := List.getElem_of_mem ho'
      cases o' with
      | none => simp at hk'
      | some e' =>
        obtain ⟨k', v'⟩ := e'
        simp at hk'
        have hkk : k' = k := key_val_inj hk'
        subst hkk
        have := hd 0 (j + 1) (by simp) (by simp; omega) k' (by simp [keyOf])
          (by simp [he', keyOf])
        omega

/-! ## A value written in place -/

theorem keyOf_modify (i j : Nat) (x : Option fictionet_engine_http3.Row) (hj : j < rows.length) :
    keyOf ((rows.modify i (putValue x))[j]'(by simpa using hj)) = keyOf rows[j] := by
  rw [List.getElem_modify]
  split <;> simp [TableProofs.keyOf_putValue]

theorem keysOf_modify (i : Nat) (x : Option fictionet_engine_http3.Row) :
    keysOf (rows.modify i (putValue x)) = keysOf rows := by
  have h : ∀ (l : Rows) i, keysOf (l.modify i (putValue x)) = keysOf l := by
    intro l
    induction l with
    | nil => intro i; simp [keysOf]
    | cons o rest ih =>
      intro i
      cases i with
      | zero => cases o <;> simp [keysOf, List.modify_cons, putValue, keyOf]
      | succ i =>
        have := ih i
        simp only [keysOf] at this ⊢
        simp [List.filterMap_cons, this]
  exact h rows i

/-- Writing `v` at the row holding `w` changes that key's value only. -/
theorem lookup_modify (hd : Distinct rows) (i : Nat) (hi : i < rows.length) (w : U64)
    (old : fictionet_engine_http3.Row) (he : rows[i] = some (w, old))
    (v : fictionet_engine_http3.Row) (id : Nat) :
    lookup (rows.modify i (putValue (some v))) id = if id = w.val then some v else lookup rows id := by
  have hd' := TableProofs.distinct_modify rows hd i (some v)
  have hli : i < (rows.modify i (putValue (some v))).length := by simpa using hi
  have hnew : (rows.modify i (putValue (some v)))[i] = some (w, v) := by
    rw [List.getElem_modify]; simp [he, putValue]
  split
  · rename_i hid
    exact (lookup_some_iff hd' id v).mpr ⟨i, hli, w, hnew, hid.symm⟩
  · rename_i hid
    cases hl : lookup rows id with
    | none =>
      rw [lookup_none_iff hd'] at ⊢
      rw [lookup_none_iff hd] at hl
      intro j hj k u hju
      by_cases hji : j = i
      · subst hji
        rw [hnew] at hju
        simp at hju
        rw [← hju.1]
        exact fun e => hid e.symm
      · have hj' : j < rows.length := by simpa using hj
        rw [List.getElem_modify] at hju
        simp [Ne.symm hji] at hju
        exact hl j hj' k _ hju
    | some r =>
      obtain ⟨j, hj, k, hju, hk⟩ := (lookup_some_iff hd id r).mp hl
      have hji : j ≠ i := by
        intro e
        subst e
        rw [he] at hju
        simp at hju
        exact hid (by rw [← hk, hju.1])
      refine (lookup_some_iff hd' id r).mpr ⟨j, by simpa using hj, k, ?_, hk⟩
      rw [List.getElem_modify]
      simp [Ne.symm hji, hju]

/-! ## An entry put in a vacant row -/

theorem filterMap_set_none_perm {α β : Type} (f : Option α → Option β) (hf : f none = none) :
    ∀ (l : List (Option α)) (j : Nat) (hj : j < l.length), l[j] = none → ∀ x,
      ((l.set j (some x)).filterMap f).Perm (l.filterMap f ++ (f (some x)).toList) := by
  intro l
  induction l with
  | nil => intro j hj; simp at hj
  | cons o rest ih =>
    intro j hj hnone x
    cases j with
    | zero =>
      simp at hnone
      subst hnone
      simp only [List.set_cons_zero, List.filterMap_cons, hf]
      cases hx : f (some x) with
      | none => simp
      | some b => simpa using List.perm_append_singleton b (rest.filterMap f) |>.symm
    | succ j =>
      simp only [List.set_cons_succ, List.filterMap_cons]
      have := ih j (by simp at hj; omega) (by simpa using hnone) x
      cases f o with
      | none => simpa using this
      | some b => simpa using this.cons b

theorem keysOf_insert (j : Nat) (hj : j < rows.length) (hvacant : rows[j] = none) (k : U64)
    (v : fictionet_engine_http3.Row) :
    (keysOf (rows.set j (some (k, v)))).Perm (keysOf rows ++ [k.val]) := by
  unfold keysOf
  have := filterMap_set_none_perm (fun o : Option (U64 × fictionet_engine_http3.Row) =>
    (keyOf o).map (·.val)) (by simp [keyOf]) rows j hj hvacant (k, v)
  simpa [keyOf] using this

theorem lookup_insert (hd : Distinct rows) (j : Nat) (hj : j < rows.length)
    (hvacant : rows[j] = none) (w : U64) (habsent : lookup rows w.val = none)
    (v : fictionet_engine_http3.Row) (id : Nat) :
    lookup (rows.set j (some (w, v))) id = if id = w.val then some v else lookup rows id := by
  have habs : rows.findIdx? (hit (fun k' => decide (k' = w))) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro o ho
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem ho
    rw [TableProofs.hit_eq]
    cases o with
    | none => rfl
    | some e =>
      obtain ⟨k, u⟩ := e
      have := (lookup_none_iff hd w.val).mp habsent i hi k u he
      simp [keyOf]
      exact fun e => this (by rw [e])
  have hd' := TableProofs.distinct_insert rows hd w v habs j
  have hlj : j < (rows.set j (some (w, v))).length := by simpa using hj
  split
  · rename_i hid
    exact (lookup_some_iff hd' id v).mpr ⟨j, hlj, w, by simp, hid.symm⟩
  · rename_i hid
    cases hl : lookup rows id with
    | none =>
      rw [lookup_none_iff hd'] at ⊢
      rw [lookup_none_iff hd] at hl
      intro i hi k u hiu
      by_cases hij : i = j
      · subst hij
        simp at hiu
        rw [← hiu.1]
        exact fun e => hid e.symm
      · rw [List.getElem_set_ne (Ne.symm hij)] at hiu
        exact hl i (by simpa using hi) k u hiu
    | some r =>
      obtain ⟨i, hi, k, hiu, hk⟩ := (lookup_some_iff hd id r).mp hl
      have hij : i ≠ j := by
        intro e; subst e; rw [hvacant] at hiu; cases hiu
      exact (lookup_some_iff hd' id r).mpr
        ⟨i, by simpa using hi, k, by rw [List.getElem_set_ne (Ne.symm hij)]; exact hiu, hk⟩

theorem distinct_insert' (hd : Distinct rows) (w : U64) (habsent : lookup rows w.val = none)
    (v : fictionet_engine_http3.Row) (j : Nat) : Distinct (rows.set j (some (w, v))) := by
  apply TableProofs.distinct_insert rows hd w v
  rw [List.findIdx?_eq_none_iff]
  intro o ho
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ho
  rw [TableProofs.hit_eq]
  cases o with
  | none => rfl
  | some e =>
    obtain ⟨k, u⟩ := e
    have := (lookup_none_iff hd w.val).mp habsent i hi k u he
    simp [keyOf]
    exact fun e => this (by rw [e])

/-! ## A row made vacant -/

theorem filterMap_set_some_filter {α β : Type} [BEq β] [LawfulBEq β] (f : Option α → Option β)
    (hf : f none = none) (b : β) :
    ∀ (l : List (Option α)) (i : Nat) (hi : i < l.length), f l[i] = some b →
      (∀ j (hj : j < l.length), j ≠ i → f l[j] ≠ some b) →
      (l.set i none).filterMap f = (l.filterMap f).filter (· != b) := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons o rest ih =>
    intro i hi hb hothers
    cases i with
    | zero =>
      simp at hb
      simp only [List.set_cons_zero, List.filterMap_cons, hf, hb]
      simp only [bne_self_eq_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]
      symm
      rw [List.filter_eq_self]
      intro y hy
      rw [List.mem_filterMap] at hy
      obtain ⟨o', ho', hy⟩ := hy
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem ho'
      have := hothers (j + 1) (by simp; omega) (by omega)
      simp [he] at this
      simp
      intro e; subst e; exact this hy
    | succ i =>
      simp only [List.set_cons_succ, List.filterMap_cons]
      have hrest := ih i (by simp at hi; omega) (by simpa using hb)
        (fun j hj hji => by have := hothers (j + 1) (by simp; omega) (by omega); simpa using this)
      have ho := hothers 0 (by simp) (by omega)
      simp at ho
      cases hfo : f o with
      | none => simpa using hrest
      | some c =>
        have hc : c ≠ b := fun e => ho (by rw [hfo, e])
        simp [hrest, hc]

theorem keysOf_remove (hd : Distinct rows) (i : Nat) (hi : i < rows.length) (w : U64)
    (v : fictionet_engine_http3.Row) (he : rows[i] = some (w, v)) :
    keysOf (rows.set i none) = (keysOf rows).filter (· != w.val) := by
  unfold keysOf
  apply filterMap_set_some_filter (fun o : Option (U64 × fictionet_engine_http3.Row) =>
    (keyOf o).map (·.val)) (by simp [keyOf]) w.val rows i hi (by simp [he, keyOf])
  intro j hj hji hk
  cases hej : rows[j] with
  | none => simp [hej, keyOf] at hk
  | some e =>
    obtain ⟨k, u⟩ := e
    simp [hej, keyOf] at hk
    have hkw : k = w := key_val_inj hk
    subst hkw
    exact hji (hd j i hj hi k (by simp [hej, keyOf]) (by simp [he, keyOf]))

theorem lookup_remove (hd : Distinct rows) (i : Nat) (hi : i < rows.length) (w : U64)
    (v : fictionet_engine_http3.Row) (he : rows[i] = some (w, v)) (id : Nat) :
    lookup (rows.set i none) id = if id = w.val then none else lookup rows id := by
  have hd' := TableProofs.distinct_remove rows hd i
  split
  · rename_i hid
    rw [lookup_none_iff hd']
    intro j hj k u hju
    by_cases hji : j = i
    · subst hji; simp at hju
    · rw [List.getElem_set_ne (Ne.symm hji)] at hju
      intro hk
      have hkw : k = w := key_val_inj (by rw [hk, hid])
      subst hkw
      exact hji (hd j i (by simpa using hj) hi k (by simp [hju, keyOf]) (by simp [he, keyOf]))
  · rename_i hid
    cases hl : lookup rows id with
    | none =>
      rw [lookup_none_iff hd'] at ⊢
      rw [lookup_none_iff hd] at hl
      intro j hj k u hju
      by_cases hji : j = i
      · subst hji; simp at hju
      · rw [List.getElem_set_ne (Ne.symm hji)] at hju
        exact hl j (by simpa using hj) k u hju
    | some r =>
      obtain ⟨j, hj, k, hju, hk⟩ := (lookup_some_iff hd id r).mp hl
      have hji : j ≠ i := by
        intro e; subst e; rw [he] at hju; simp at hju; exact hid (by rw [← hk, hju.1])
      exact (lookup_some_iff hd' id r).mpr
        ⟨j, by simpa using hj, k, by rw [List.getElem_set_ne (Ne.symm hji)]; exact hju, hk⟩

end Http3EngineRefines
