import DnsEngine.Inv.Resolver
import DnsEngine.Lemmas.Resolver.Live
import DnsEngine.Effect.Slots.Slot
import DnsEngine.Effect.Slots.RemoveAt
import DnsEngine.Effect.Slots.TakeFree

/-! # The lookup table's slots

The lookups live in stable slots (`crates/engines/dns/src/slots.rs`): `order` names
every slot once, its first `count` entries the live ones in list order.
`SlotsOk` states that (each slot at most once, every slot named below `N`,
the count within `N`); `Dns::new` establishes it and `remove_at`,
`take_free` and row writes keep it. With it the live rows
(`DnsEngineCancel.live`) are read by list position, and a new lookup's slot
(`free`) is none of the live ones. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel


/-- The slot table is well formed: the order names each slot at most once,
every slot it names is a row, and the count fits. -/
structure SlotsOk {T : Type} {N : Usize} (sl : slots.Slots T N) : Prop where
  count_le : sl.count.val ≤ N.val
  nodup : (sl.order.val.map (·.val)).Nodup
  bound : ∀ o ∈ sl.order.val, o.val < N.val

/-- `SlotsOk` reads only the count and the order. -/
theorem SlotsOk.frame {T : Type} {N : Usize} {sl sl' : slots.Slots T N} (h : SlotsOk sl)
    (hc : sl'.count = sl.count) (ho : sl'.order = sl.order) : SlotsOk sl' :=
  { count_le := by rw [hc]; exact h.count_le, nodup := by rw [ho]; exact h.nodup,
    bound := by rw [ho]; exact h.bound }

theorem filterMap_getElem? {α β : Type} (f : α → Option β) :
    ∀ (os : List α), (∀ o ∈ os, (f o).isSome) → ∀ i : Nat,
      (os.filterMap f)[i]? = os[i]?.bind f := by
  intro os
  induction os with
  | nil => intro _ i; simp
  | cons a os ih =>
    intro h i
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (List.mem_cons_self))
    rw [List.filterMap_cons, hb]
    cases i with
    | zero => simp [hb]
    | succ i => simpa using ih (fun o ho => h o (List.mem_cons_of_mem _ ho)) i

theorem filterMap_length {α β : Type} (f : α → Option β) :
    ∀ (os : List α), (∀ o ∈ os, (f o).isSome) → (os.filterMap f).length = os.length := by
  intro os
  induction os with
  | nil => intro _; rfl
  | cons a os ih =>
    intro h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (List.mem_cons_self))
    rw [List.filterMap_cons, hb]
    simpa using ih (fun o ho => h o (List.mem_cons_of_mem _ ho))

theorem rows_isSome {T : Type} {N : Usize} (sl : slots.Slots T N) (h : SlotsOk sl) :
    ∀ o ∈ sl.order.val.take sl.count.val, (sl.rows.val[o.val]?).isSome := by
  intro o ho
  have := h.bound o (List.mem_of_mem_take ho)
  rw [List.getElem?_eq_getElem (by rw [sl.rows.property]; exact this)]
  rfl

/-- The live rows, read by list position. -/
theorem live_getElem? {T : Type} {N : Usize} (sl : slots.Slots T N) (h : SlotsOk sl) (i : Nat) :
    (live sl)[i]? = if i < sl.count.val then rowAt sl i else none := by
  unfold live
  rw [filterMap_getElem? _ _ (rows_isSome sl h)]
  unfold rowAt
  rw [List.getElem?_take]
  by_cases hi : i < sl.count.val
  · simp only [hi, ↓reduceIte]
    cases sl.order.val[i]? <;> rfl
  · simp [hi]

theorem live_length {T : Type} {N : Usize} (sl : slots.Slots T N) (h : SlotsOk sl) :
    (live sl).length = sl.count.val := by
  unfold live
  rw [filterMap_length _ _ (rows_isSome sl h), List.length_take, sl.order.property]
  exact Nat.min_eq_left h.count_le

/-- Where the row at list position `at_` lives: the order's entry there, which
is the slot `slot`, a row of the table. -/
structure SlotAt {T : Type} {N : Usize} (sl : slots.Slots T N) (at_ slot : Usize) : Prop where
  order : ∃ o, sl.order.val[at_.val]? = some o ∧ slot.val = o.val
  lt : slot.val < N.val
  row : rowAt sl at_.val = sl.rows.val[slot.val]?

/-- The row at list position `at_` lives in slot `slot` (`Slots::slot`). -/
theorem rowAt_slot {T : Type} {N : Usize} (inst : core.marker.Copy T) (sl : slots.Slots T N)
    (h : SlotsOk sl) (at_ slot : Usize) (hat : at_.val < sl.count.val)
    (hs : slots.Slots.slot inst sl at_ = ok slot) : SlotAt sl at_ slot := by
  have hN : at_.val < N.val := by have := h.count_le; omega
  have hol : at_.val < sl.order.val.length := by rw [sl.order.property]; exact hN
  have hlt := h.bound _ (List.getElem_mem hol)
  rw [DnsEffect.Slots.slot_eq, ok.injEq] at hs
  have hsv : slot.val = (sl.order.val[at_.val]'hol).val := by
    rw [← hs, DnsEffect.Slots.slotAt_val _ _ hN]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hol]
  have ho : sl.order.val[at_.val]? = some (sl.order.val[at_.val]'hol) := List.getElem?_eq_getElem hol
  exact {
    order := ⟨_, ho, hsv⟩
    lt := by omega
    row := by unfold rowAt; rw [ho, hsv] }

/-- Two positions of the order name the same slot only when they are one. -/
theorem order_inj {T : Type} {N : Usize} (sl : slots.Slots T N) (h : SlotsOk sl) {i j : Nat}
    {o o' : U16} (hi : sl.order.val[i]? = some o) (hj : sl.order.val[j]? = some o')
    (he : o.val = o'.val) : i = j := by
  have hil := (List.getElem?_eq_some_iff.mp hi).1
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hn := h.nodup
  rw [List.nodup_iff_injective_get] at hn
  have := @hn ⟨i, by simpa using hil⟩ ⟨j, by simpa using hjl⟩ (by
    simp only [List.get_eq_getElem, List.getElem_map]
    rw [(List.getElem?_eq_some_iff.mp hi).2, (List.getElem?_eq_some_iff.mp hj).2]
    exact he)
  simpa using this

/-- `remove_at` of a live position keeps the table well formed and leaves the
live rows without the one at that position. -/
theorem remove_at_live {T : Type} {N : Usize} (inst : core.marker.Copy T)
    (s s' : slots.Slots T N) (h : SlotsOk s) (at_ : Usize) (hat : at_.val < s.count.val)
    (hr : slots.Slots.remove_at inst s at_ = ok s') :
    SlotsOk s' ∧ live s' = (live s).eraseIdx at_.val := by
  have run := (DnsEffect.Slots.remove_at_effect inst s s' at_).mp hr
  have hrows := run.rows
  have hcnt : s'.count.val + 1 = s.count.val := by have := run.count_val hat h.count_le; omega
  have hord := run.order_getElem? hat h.count_le
  have hol : at_.val < s.order.val.length := by rw [s.order.property]; have := h.count_le; omega
  -- the new order is the old one with the slot at `at_` moved to the end of the live part
  have heq : s'.order.val = ((s.order.val.take s.count.val).eraseIdx at_.val ++
      [s.order.val[at_.val]'hol]) ++ s.order.val.drop s.count.val := by
    apply List.ext_getElem?
    intro idx
    rw [hord idx]
    have hlt : at_.val < (s.order.val.take s.count.val).length := by
      rw [List.length_take]; omega
    have hlen : ((s.order.val.take s.count.val).eraseIdx at_.val).length = s.count.val - 1 := by
      rw [List.length_eraseIdx_of_lt hlt, List.length_take, s.order.property]
      have := h.count_le; omega
    by_cases h1 : idx + 1 = s.count.val
    · simp only [h1, ↓reduceIte]
      rw [List.append_assoc, List.getElem?_append_right (by omega), hlen,
        show idx - (s.count.val - 1) = 0 by omega]
      simp [List.getElem?_eq_getElem hol]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : idx + 1 < s.count.val
      · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_eraseIdx]
        by_cases h3 : idx < at_.val
        · simp [h3, show ¬ (at_.val ≤ idx) by omega, show idx < s.count.val by omega]
        · simp [h3, show at_.val ≤ idx by omega, h2]
      · have h4 : ¬ (at_.val ≤ idx ∧ idx + 1 < s.count.val) := by omega
        simp only [h4, ↓reduceIte]
        rw [List.append_assoc, List.getElem?_append_right (by omega), hlen]
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
        congr 1
        simp
        omega
  have hperm : List.Perm (((s.order.val.take s.count.val).eraseIdx at_.val ++
      [s.order.val[at_.val]'hol]) ++ s.order.val.drop s.count.val) s.order.val := by
    have hA : List.Perm ((s.order.val.take s.count.val).eraseIdx at_.val ++
        [s.order.val[at_.val]'hol]) (s.order.val.take s.count.val) := by
      have hlt : at_.val < (s.order.val.take s.count.val).length := by
        rw [List.length_take]; omega
      have hx : (s.order.val.take s.count.val)[at_.val]'hlt = s.order.val[at_.val]'hol := by
        simp [List.getElem_take]
      rw [← hx, List.eraseIdx_eq_take_drop_succ]
      conv => rhs; rw [← List.take_append_drop at_.val (s.order.val.take s.count.val)]
      rw [List.drop_eq_getElem_cons hlt, List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_singleton _ _)
    have := List.Perm.append_right (s.order.val.drop s.count.val) hA
    rwa [List.take_append_drop] at this
  have hok : SlotsOk s' := by
    refine { count_le := by have := h.count_le; omega, nodup := ?_, bound := fun o ho => ?_ }
    · rw [heq]
      exact (List.Perm.map _ hperm).nodup_iff.mpr h.nodup
    · rw [heq] at ho
      exact h.bound o (hperm.subset ho)
  refine ⟨hok, List.ext_getElem? fun i => ?_⟩
  rw [live_getElem? s' hok, List.getElem?_eraseIdx]
  unfold rowAt
  rw [hrows, hord]
  by_cases hi : i < s'.count.val
  · simp only [hi, ↓reduceIte, show ¬ (i + 1 = s.count.val) by omega]
    by_cases h3 : i < at_.val
    · simp only [show ¬ (at_.val ≤ i ∧ i + 1 < s.count.val) by omega, ↓reduceIte, h3]
      rw [live_getElem? s h, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      rfl
    · simp only [show at_.val ≤ i ∧ i + 1 < s.count.val by omega, and_self, ↓reduceIte, h3]
      rw [live_getElem? s h, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      rfl
  · simp only [hi, ↓reduceIte]
    symm
    split
    · rw [live_getElem? s h, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · rw [live_getElem? s h, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- `take_free` appends the first free slot's row to the live rows. -/
structure TakeFreeLive {T : Type} {N : Usize} (s s' : slots.Slots T N) : Prop where
  slots_ok : SlotsOk s'
  rows_eq : s'.rows = s.rows
  order_eq : s'.order = s.order
  count_succ : s'.count.val = s.count.val + 1
  live_eq : live s' = live s ++ (rowAt s s.count.val).toList

theorem take_free_live {T : Type} {N : Usize} (inst : core.marker.Copy T)
    (s s' : slots.Slots T N) (h : SlotsOk s) (hc : s.count.val < N.val)
    (hr : slots.Slots.take_free inst s = ok s') :
    TakeFreeLive s s' := by
  match (DnsEffect.Slots.take_free_effect inst s s').mp hr with
  | .full (full := full) => omega
  | .taken (c := c1) (inc := hc1) .. =>
      have hc1v : c1.val = s.count.val + 1 := by
        have := UScalar.add_equiv s.count 1#usize
        rw [hc1] at this; simp at this; omega
      have hok : SlotsOk { s with count := c1 } :=
        { count_le := by simp only; omega, nodup := h.nodup, bound := h.bound }
      refine {
        slots_ok := hok, rows_eq := rfl, order_eq := rfl, count_succ := hc1v,
        live_eq := List.ext_getElem? fun i => ?_ }
      rw [live_getElem? _ hok]
      simp only [hc1v]
      have hol : s.count.val < s.order.val.length := by rw [s.order.property]; exact hc
      have hsome : ∃ v, rowAt s s.count.val = some v := by
        unfold rowAt
        rw [List.getElem?_eq_getElem hol]
        have := h.bound _ (List.getElem_mem hol)
        exact ⟨_, List.getElem?_eq_getElem (by rw [s.rows.property]; exact this)⟩
      obtain ⟨v, hv⟩ := hsome
      have hrow : rowAt { s with count := c1 } s.count.val = some v := hv
      rw [hv]
      by_cases hi : i < s.count.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
          List.getElem?_append_left (by rw [live_length s h]; exact hi),
          live_getElem? s h, ite_eq_left_of_eq_true _ _ (eq_true hi)]
        rfl
      · by_cases he : i = s.count.val
        · subst he
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hrow,
            List.getElem?_append_right (by rw [live_length s h]), live_length s h]
          simp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            List.getElem?_append_right (by rw [live_length s h]; omega), live_length s h]
          simp
          omega

/-- A row written into a live slot, at list position `i`, replaces that live
row; one written into the first free slot leaves the live rows as they are. -/
theorem set_live {T : Type} {N : Usize} (s : slots.Slots T N) (h : SlotsOk s) (k : Usize)
    (v : T) (j : Nat) (o : U16) (ho : s.order.val[j]? = some o) (hk : k.val = o.val) :
    live { s with rows := Aeneas.Std.Array.set s.rows k v } =
      if j < s.count.val then (live s).set j v else live s := by
  have hok : SlotsOk { s with rows := Aeneas.Std.Array.set s.rows k v } := h.frame rfl rfl
  have hkN : k.val < N.val := by rw [hk]; exact h.bound o (List.mem_of_getElem? ho)
  apply List.ext_getElem?
  intro i
  rw [live_getElem? _ hok]
  unfold rowAt
  simp only [Aeneas.Std.Array.set_val_eq]
  by_cases hi : i < s.count.val
  · simp only [hi, ↓reduceIte]
    cases hoi : s.order.val[i]? with
    | none =>
      have : i < s.order.val.length := by rw [s.order.property]; have := h.count_le; omega
      rw [List.getElem?_eq_getElem this] at hoi; cases hoi
    | some oi =>
      simp only
      rw [List.getElem?_set]
      by_cases hie : k.val = oi.val
      · have hij : i = j := order_inj s h hoi ho (by omega)
        subst hij
        simp only [hie, ↓reduceIte, hi, List.getElem?_set_self (by rw [live_length s h]; exact hi)]
        have : oi.val < s.rows.val.length := by rw [s.rows.property, ← hie]; exact hkN
        have : oi.val < N.val := by omega
        simp [this]
      · simp only [hie, ↓reduceIte]
        split
        · rename_i hjc
          by_cases hij : i = j
          · subst hij; rw [hoi] at ho; cases ho; exact absurd hk hie
          · rw [List.getElem?_set_ne (Ne.symm hij), live_getElem? s h, ite_eq_left_of_eq_true _ _ (eq_true hi)]
            unfold rowAt; rw [hoi]
        · rw [live_getElem? s h, ite_eq_left_of_eq_true _ _ (eq_true hi)]
          unfold rowAt; rw [hoi]
  · simp only [hi, ↓reduceIte]
    split
    · rw [List.getElem?_set]
      split
      · rename_i h1; subst h1; exact absurd (by assumption) hi
      · rw [live_getElem? s h, ite_eq_right_of_eq_false _ _ (eq_false hi)]
    · rw [live_getElem? s h, ite_eq_right_of_eq_false _ _ (eq_false hi)]

end DnsResolverLog
