import FictionetEngineHttp3
import Table

/-! # Stream rows in the spec's order

Theorems about the translation of `engines/http3/src/rows.rs`, one per
function. `Holds r xs` says the rows `r` hold the list `xs` of (identity,
value) pairs in order: the first `xs.length` entries of `order` name the
slots of the live rows, and `order` names each slot at most once, so a slot
taken from the free part never holds a live row. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3

set_option linter.unusedSimpArgs false

namespace Http3Rows

variable {V : Type} {N : Usize}

def Holds (r : rows.Rows V N) (xs : List (U64 × V)) : Prop :=
  r.live.val = xs.length ∧ xs.length ≤ N.val ∧
  (∀ (i j : Nat) (x : Usize), r.order.val[i]? = some x → r.order.val[j]? = some x → i = j) ∧
  (∀ (i : Nat) (x : Usize), r.order.val[i]? = some x → x.val < N.val) ∧
  ∀ (k : Nat) (hk : k < xs.length), ∃ x : Usize, r.order.val[k]? = some x ∧
    r.ids.val[x.val]? = some xs[k].1 ∧ r.values.val[x.val]? = some xs[k].2

theorem index_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (h : v.val[i.val]? = some x) : Array.index_usize v i = ok x := by
  simp only [Array.index_usize]
  have : v[i]? = v.val[i.val]? := rfl
  rw [this, h]

theorem update_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : Array.update v i x = ok (v.set i x) := by
  have hl : i.val < v.val.length := by rw [v.property]; exact h
  simp only [Array.update]
  have : v[i]? = v.val[i.val]? := rfl
  rw [this, List.getElem?_eq_getElem hl]
  rfl

theorem get_lt {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : i < l.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h

theorem length_of (r : rows.Rows V N) (xs : List (U64 × V)) (h : Holds r xs) :
    xs.length ≤ N.val := h.2.1

/-- The loop of `new`: every slot from `slot` on names itself. -/
theorem new_loop_spec (order : Array Usize N) :
    ∀ (k : Nat) (slot : Usize), N.val - slot.val = k → slot.val ≤ N.val →
      ∃ res, rows.Rows.new_loop order slot = ok res ∧
        ∀ i, (res.val[i]?).map (·.val) =
          if slot.val ≤ i ∧ i < N.val then some i else (order.val[i]?).map (·.val) := by
  intro k
  induction k generalizing order with
  | zero =>
    intro slot hk hle
    rw [rows.Rows.new_loop]
    have hn : ¬ slot < N := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hn, ↓reduceIte]
    refine ⟨order, rfl, fun i => ?_⟩
    split
    · omega
    · rfl
  | succ k ih =>
    intro slot hk hle
    rw [rows.Rows.new_loop]
    have hlt : slot.val < N.val := by omega
    have hlt' : slot < N := (UScalar.lt_equiv _ _).mpr hlt
    simp only [hlt', ↓reduceIte, update_ok order slot slot hlt, bind_ok]
    obtain ⟨s1, hs1, hs1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
    simp only [hs1, bind_ok]
    have h1 : (1#usize : Usize).val = 1 := rfl
    obtain ⟨res, hres, hv⟩ := ih (order.set slot slot) s1 (by omega) (by omega)
    refine ⟨res, hres, fun i => ?_⟩
    rw [hv i]
    have hlen : order.val.length = N.val := order.property
    by_cases hi : i = slot.val
    · subst hi
      simp [Array.set_val_eq, hs1v, h1, hlt, hlen]
    · simp only [Array.set_val_eq, List.getElem?_set_ne (Ne.symm hi), hs1v, h1]
      by_cases h2 : slot.val ≤ i ∧ i < N.val
      · have : slot.val + 1 ≤ i := by omega
        simp [this, h2.2, h2.1]
      · have : ¬ (slot.val + 1 ≤ i ∧ i < N.val) := by omega
        simp only [this, h2, ↓reduceIte]

theorem new_spec (N : Usize) (inst : core.marker.Copy V) (blank : V) :
    ∃ r, rows.Rows.new N inst blank = ok r ∧ Holds r [] := by
  unfold rows.Rows.new
  obtain ⟨res, hres, hv⟩ := new_loop_spec (Array.repeat N 0#usize) N.val 0#usize (by simp) (by simp)
  simp only [hres, bind_ok]
  refine ⟨_, rfl, rfl, by simp, ?_, ?_, fun k hk => by simp at hk⟩
  · intro i j x hi hj
    have ei := hv i; have ej := hv j
    rw [hi] at ei; rw [hj] at ej
    have hi' := get_lt hi; have hj' := get_lt hj
    rw [res.property] at hi' hj'
    have z : (0#usize : Usize).val = 0 := rfl
    simp only [z, Nat.zero_le, hi', hj', and_self, ↓reduceIte, Option.map_some,
      Option.some.injEq, true_and] at ei ej
    omega
  · intro i x hi
    have ei := hv i
    rw [hi] at ei
    have hi' := get_lt hi
    rw [res.property] at hi'
    have z : (0#usize : Usize).val = 0 := rfl
    simp only [z, Nat.zero_le, hi', and_self, ↓reduceIte, Option.map_some, Option.some.injEq] at ei
    omega

theorem len_spec (inst : core.marker.Copy V) (r : rows.Rows V N) :
    rows.Rows.len inst r = ok r.live := rfl

theorem id_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (k : Usize) (hk : k.val < xs.length) :
    rows.Rows.id inst r k = ok xs[k.val].1 := by
  obtain ⟨x, hx, hi, _⟩ := h.2.2.2.2 k.val hk
  unfold rows.Rows.id
  rw [index_ok _ _ _ hx, bind_ok, index_ok _ _ _ hi]

theorem get_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (k : Usize) (hk : k.val < xs.length) :
    rows.Rows.get inst r k = ok xs[k.val].2 := by
  obtain ⟨x, hx, _, hv⟩ := h.2.2.2.2 k.val hk
  unfold rows.Rows.get
  rw [index_ok _ _ _ hx, bind_ok, index_ok _ _ _ hv]

theorem set_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (k : Usize) (hk : k.val < xs.length) (v : V) :
    ∃ r', rows.Rows.set inst r k v = ok r' ∧ Holds r' (xs.set k.val (xs[k.val].1, v)) := by
  obtain ⟨hlive, hle, hinj, hbound, hrows⟩ := h
  obtain ⟨x, hx, _, _⟩ := hrows k.val hk
  unfold rows.Rows.set
  rw [index_ok _ _ _ hx, bind_ok, update_ok _ _ _ (hbound _ _ hx), bind_ok]
  refine ⟨_, rfl, by simpa using hlive, by simpa using hle, hinj, hbound, fun j hj => ?_⟩
  simp only [List.length_set] at hj
  obtain ⟨y, hy, hyi, hyv⟩ := hrows j hj
  refine ⟨y, hy, ?_, ?_⟩
  · rw [hyi, List.getElem_set]
    split
    · next e => subst e; rfl
    · rfl
  simp only [Array.set_val_eq]
  by_cases hjk : j = k.val
  · subst hjk
    have : y = x := by rw [hy] at hx; exact Option.some.inj hx
    subst this
    have := r.values.property
    rw [List.getElem?_set_self (by rw [this]; exact hbound _ _ hy)]
    simp
  · have hne : y.val ≠ x.val := fun e => hjk (hinj _ _ _ hy (by rw [hx]; congr 1; exact UScalar.eq_of_val_eq e.symm))
    rw [List.getElem?_set_ne (Ne.symm hne), hyv]
    simp [List.getElem_set, Ne.symm hjk]

/-- The loop of `find`: from position `at` on, the first live row holding
`id`. -/
theorem find_loop_spec (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (id : U64) :
    ∀ (k : Nat) (at_ : Usize), xs.length - at_.val = k → at_.val ≤ xs.length →
      (∀ j (hj : j < xs.length), j < at_.val → xs[j].1 ≠ id) →
      ∃ o, rows.Rows.find_loop r id at_ = ok o ∧
        o.map (·.val) = xs.findIdx? (fun p => p.1 == id) := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle hbefore
    rw [rows.Rows.find_loop]
    have hn : ¬ at_ < r.live := by
      intro hc; have := (UScalar.lt_equiv _ _).mp hc; rw [h.1] at this; omega
    simp only [hn, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    rw [Option.map_none, eq_comm, List.findIdx?_eq_none_iff]
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    simpa using hbefore j hj (by omega)
  | succ k ih =>
    intro at_ hk hle hbefore
    rw [rows.Rows.find_loop]
    have hlt : at_.val < xs.length := by omega
    have hlt' : at_ < r.live := (UScalar.lt_equiv _ _).mpr (by rw [h.1]; exact hlt)
    obtain ⟨x, hx, hi, _⟩ := h.2.2.2.2 at_.val hlt
    simp only [hlt', ↓reduceIte, index_ok _ _ _ hx, index_ok _ _ _ hi, bind_ok]
    by_cases he : xs[at_.val].1 = id
    · simp only [he, ↓reduceIte]
      refine ⟨some at_, rfl, ?_⟩
      rw [Option.map_some, eq_comm, List.findIdx?_eq_some_iff_getElem]
      exact ⟨hlt, by simp [he], fun j hj => by simpa using hbefore j (by omega) hj⟩
    · simp only [he, ↓reduceIte]
      obtain ⟨a1, ha1, ha1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by have := length_of r xs h; scalar_tac))
      have h1 : (1#usize : Usize).val = 1 := rfl
      rw [h1] at ha1v
      simp only [ha1, bind_ok]
      exact ih a1 (by omega) (by omega) (fun j hj hja => by
        by_cases hjj : j = at_.val
        · subst hjj; exact he
        · exact hbefore j hj (by omega))

theorem find_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (id : U64) :
    ∃ o, rows.Rows.find inst r id = ok o ∧ o.map (·.val) = xs.findIdx? (fun p => p.1 == id) := by
  unfold rows.Rows.find
  exact find_loop_spec r xs h id _ 0#usize rfl (by simp) (fun j _ hj => by simp at hj)

theorem push_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (id : U64) (v : V) (room : xs.length < N.val) :
    ∃ r', rows.Rows.push inst r id v = ok (true, r') ∧ Holds r' (xs ++ [(id, v)]) := by
  obtain ⟨hlive, hle, hinj, hbound, hrows⟩ := h
  unfold rows.Rows.push
  have hn : ¬ r.live ≥ N := by
    intro hc; have := (UScalar.le_equiv _ _).mp hc; omega
  have hol : r.order.val.length = N.val := r.order.property
  have hlt : r.live.val < r.order.val.length := by omega
  obtain ⟨slot, hslot⟩ : ∃ slot, r.order.val[r.live.val]? = some slot :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  have hsb := hbound _ _ hslot
  simp only [hn, ↓reduceIte, index_ok _ _ _ hslot, bind_ok, update_ok _ _ _ hsb]
  obtain ⟨l1, hl1, hl1v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := r.live) (y := 1#usize) (by scalar_tac))
  have h1 : (1#usize : Usize).val = 1 := rfl
  rw [h1] at hl1v
  simp only [hl1, bind_ok]
  refine ⟨_, rfl, by simp [hl1v, hlive], by simp; omega, hinj, hbound, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  have hil : slot.val < r.ids.val.length := by rw [r.ids.property]; exact hsb
  have hvl : slot.val < r.values.val.length := by rw [r.values.property]; exact hsb
  by_cases hkl : k = xs.length
  · subst hkl
    refine ⟨slot, by rw [← hlive]; exact hslot, ?_, ?_⟩
    · simp [Array.set_val_eq, List.getElem?_set_self hil]
    · simp [Array.set_val_eq, List.getElem?_set_self hvl]
  · have hk' : k < xs.length := by omega
    obtain ⟨y, hy, hyi, hyv⟩ := hrows k hk'
    have hne : y.val ≠ slot.val := by
      intro e
      have := hinj _ _ _ hy (by rw [hslot]; congr 1; exact UScalar.eq_of_val_eq e.symm)
      omega
    refine ⟨y, hy, ?_, ?_⟩
    · rw [Array.set_val_eq, List.getElem?_set_ne (Ne.symm hne), hyi, List.getElem_append_left hk']
    · rw [Array.set_val_eq, List.getElem?_set_ne (Ne.symm hne), hyv, List.getElem_append_left hk']

/-- A full table refuses the row and nothing changes. -/
theorem push_full_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (id : U64) (v : V) (full : N.val ≤ xs.length) :
    rows.Rows.push inst r id v = ok (false, r) := by
  unfold rows.Rows.push
  have hn : r.live ≥ N := (UScalar.le_equiv _ _).mpr (by rw [h.1]; exact full)
  simp [hn]

/-- `push` on both sides: it takes the row exactly when the table has room,
and a refusal changes nothing. -/
theorem push_iff (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (id : U64) (v : V) :
    ∃ took r', rows.Rows.push inst r id v = ok (took, r') ∧ (took = decide (xs.length < N.val)) ∧
      Holds r' (if took then xs ++ [(id, v)] else xs) := by
  by_cases room : xs.length < N.val
  · obtain ⟨r', hr', hh⟩ := push_spec inst r xs h id v room
    exact ⟨true, r', hr', by simp [room], by simpa using hh⟩
  · exact ⟨false, r, push_full_spec inst r xs h id v (by omega), by simp [room], by simpa using h⟩

/-- What `shift_down_loop` leaves: entries `next .. live - 2` move down
one place; everything else stays. -/
def shifted (o : List Usize) (next live : Nat) (i : Nat) : Option Usize :=
  if next ≤ i ∧ i + 1 < live then o[i + 1]? else o[i]?

theorem shift_loop_spec (live : Usize) (hlive : live.val ≤ N.val) :
    ∀ (k : Nat) (order : Array Usize N) (next : Usize), live.val - next.val = k →
      next.val < live.val →
      ∃ res, rows.shift_down_loop order live next = ok res ∧
        ∀ i, res.val[i]? = shifted order.val next.val live.val i := by
  intro k
  induction k with
  | zero => intro order next hk hlt; omega
  | succ k ih =>
    intro order next hk hlt
    rw [rows.shift_down_loop]
    obtain ⟨n1, hn1, hn1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    rw [h1] at hn1v
    simp only [hn1, bind_ok]
    have hol : order.val.length = N.val := order.property
    by_cases hc : n1.val < live.val
    · have hc' : n1 < live := (UScalar.lt_equiv _ _).mpr hc
      have hnl : n1.val < order.val.length := by omega
      simp only [hc', ↓reduceIte, index_ok _ _ _ (List.getElem?_eq_getElem hnl), bind_ok,
        update_ok _ _ _ (show next.val < N.val by omega)]
      obtain ⟨res, hres, hv⟩ := ih (order.set next order.val[n1.val]) n1 (by omega) hc
      refine ⟨res, hres, fun i => ?_⟩
      rw [hv i]
      unfold shifted
      simp only [Array.set_val_eq]
      by_cases hi : i = next.val
      · subst hi
        rw [ite_eq_right (by omega), ite_eq_left (by omega),
          List.getElem?_set_self (show next.val < order.val.length by omega)]
        rw [List.getElem?_eq_getElem (show next.val + 1 < order.val.length by omega)]
        simp only [hn1v]
      · rw [List.getElem?_set_ne (Ne.symm hi)]
        by_cases h2 : n1.val ≤ i ∧ i + 1 < live.val
        · have h3 : next.val ≤ i ∧ i + 1 < live.val := by omega
          have hi1 : i + 1 ≠ next.val := by omega
          rw [ite_eq_left h2, ite_eq_left h3, List.getElem?_set_ne (Ne.symm hi1)]
        · by_cases h3 : next.val ≤ i ∧ i + 1 < live.val
          · omega
          · rw [ite_eq_right h2, ite_eq_right h3]
    · have hc' : ¬ n1 < live := by intro x; exact hc ((UScalar.lt_equiv _ _).mp x)
      simp only [hc', ↓reduceIte]
      refine ⟨order, rfl, fun i => ?_⟩
      unfold shifted; split
      · omega
      · rfl


theorem remove_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (k : Usize) (hk : k.val < xs.length) :
    ∃ r', rows.Rows.remove inst r k = ok r' ∧ Holds r' (xs.eraseIdx k.val) := by
  obtain ⟨hlive, hle, hinj, hbound, hrows⟩ := h
  unfold rows.Rows.remove
  have hn : ¬ k ≥ r.live := by intro hc; have := (UScalar.le_equiv _ _).mp hc; omega
  obtain ⟨x, hx, _, _⟩ := hrows k.val hk
  have hol : r.order.val.length = N.val := r.order.property
  simp only [hn, ↓reduceIte, index_ok _ _ _ hx, bind_ok, rows.shift_down]
  obtain ⟨res, hres, hv⟩ := shift_loop_spec r.live (by omega) _ r.order k rfl (by omega)
  obtain ⟨l1, hl1, hl1v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := r.live) (y := 1#usize) (by have : (1#usize : Usize).val = 1 := rfl; omega))
  have h1 : (1#usize : Usize).val = 1 := rfl
  rw [h1] at hl1v
  have hl1N : l1.val < N.val := by omega
  simp only [hres, hl1, bind_ok, update_ok _ _ _ hl1N]
  -- The new order names position `j` of the old order as `src j`.
  let src (j : Nat) : Nat :=
    if j < k.val then j else if j + 1 < r.live.val then j + 1 else if j + 1 = r.live.val then k.val else j
  have hsrc : ∀ j, (res.set l1 x).val[j]? = r.order.val[src j]? := by
    intro j
    simp only [Array.set_val_eq]
    have hrl : res.val.length = N.val := res.property
    by_cases hj : j = l1.val
    · subst hj
      rw [List.getElem?_set_self (by omega)]
      have hs : src l1.val = k.val := by simp only [src]; split_ifs <;> omega
      rw [hs, hx]
    · rw [List.getElem?_set_ne (Ne.symm hj), hv j]
      unfold shifted
      simp only [src]
      by_cases a1 : j < k.val
      · have : ¬ (k.val ≤ j ∧ j + 1 < r.live.val) := by omega
        simp [a1, this]
      · by_cases a2 : j + 1 < r.live.val
        · have : k.val ≤ j ∧ j + 1 < r.live.val := by omega
          simp [a1, a2, this]
        · have a3 : ¬ j + 1 = r.live.val := by omega
          have : ¬ (k.val ≤ j ∧ j + 1 < r.live.val) := by omega
          simp [a1, a2, a3, this]
  have hlt : ∀ j, j < N.val → src j < N.val := by intro j hj; simp only [src]; split_ifs <;> omega
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show l1.val = (xs.eraseIdx k.val).length
    rw [List.length_eraseIdx_of_lt hk]; omega
  · rw [List.length_eraseIdx_of_lt hk]; omega
  · intro i j y hi hj
    rw [hsrc] at hi hj
    have := hinj _ _ _ hi hj
    have hi' := get_lt hi; have hj' := get_lt hj
    simp only [src] at this hi' hj'
    split_ifs at this <;> omega
  · intro i y hi
    rw [hsrc] at hi
    exact hbound _ _ hi
  · intro j hj
    rw [List.length_eraseIdx_of_lt hk] at hj
    rw [hsrc]
    have hjs : src j = if j < k.val then j else j + 1 := by
      simp only [src]; split_ifs <;> omega
    have hj2 : (if j < k.val then j else j + 1) < xs.length := by split <;> omega
    obtain ⟨y, hy, hyi, hyv⟩ := hrows _ hj2
    refine ⟨y, by rw [hjs]; exact hy, ?_, ?_⟩
    · rw [hyi, List.getElem_eraseIdx]
      split <;> simp_all
    · rw [hyv, List.getElem_eraseIdx]
      split <;> simp_all

/-- A position at or past the live rows: `remove` changes nothing. -/
theorem remove_past_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (k : Usize) (hk : xs.length ≤ k.val) :
    rows.Rows.remove inst r k = ok r := by
  unfold rows.Rows.remove
  have hn : k ≥ r.live := (UScalar.le_equiv _ _).mpr (by rw [h.1]; exact hk)
  simp [hn]

/-- `remove` on both sides: inside the live rows it erases that position,
past them it changes nothing. -/
theorem remove_iff (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (k : Usize) :
    ∃ r', rows.Rows.remove inst r k = ok r' ∧ Holds r' (xs.eraseIdx k.val) := by
  by_cases hk : k.val < xs.length
  · exact remove_spec inst r xs h k hk
  · refine ⟨r, remove_past_spec inst r xs h k (by omega), ?_⟩
    rw [List.eraseIdx_of_length_le (by omega)]
    exact h

/-- A table holds one list. -/
theorem holds_unique (r : rows.Rows V N) (xs ys : List (U64 × V)) (hx : Holds r xs) (hy : Holds r ys) :
    xs = ys := by
  have hl : xs.length = ys.length := by rw [← hx.1, ← hy.1]
  apply List.ext_getElem hl
  intro k h1 h2
  obtain ⟨x, hxo, hxi, hxv⟩ := hx.2.2.2.2 k h1
  obtain ⟨y, hyo, hyi, hyv⟩ := hy.2.2.2.2 k h2
  rw [hxo] at hyo
  cases hyo
  have e1 := hxi.symm.trans hyi
  have e2 := hxv.symm.trans hyv
  simp only [Option.some.injEq] at e1 e2
  exact Prod.ext e1 e2

theorem clear_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) : ∃ r', rows.Rows.clear inst r = ok r' ∧ Holds r' [] :=
  ⟨_, rfl, rfl, by simp, h.2.2.1, h.2.2.2.1, fun k hk => by simp at hk⟩

end Http3Rows
