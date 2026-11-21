module

public import NetRanked
public import NetHeap

@[expose] public section

/-! # Ranked heaps: reading and changing keys

Theorems about the Aeneas translation of `Ranked` in `network/src/heap.rs`
(`earlier`, `exchange`, `up`, `down`, `least`, `set`, `clear`), one per
translated function, for every input.

A `Ranked` stands for the key each id `0..n` has, if any (`keyOf`). Its
rows `order` hold the ids that have a key, in a heap by key (`ks` reads the
keys row by row), and `rows` gives each such id its row (`Links`). `least`
gives an id whose key no other key comes before; `set` and `clear` change
exactly one id's key.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetHeap

namespace NetRanked

variable {K : Type}

/-- The key of `id`, if it has one. -/
def keyOf (r : fictionet_network.heap.Ranked K) (id : Nat) : Option K := (r.keys.val[id]?).getD none

/-- The row of `id` in the heap, if it has one. -/
def rowOf (r : fictionet_network.heap.Ranked K) (id : Nat) : Option Nat := ((r.rows.val[id]?).getD none).map (·.val)

/-- The id in row `i`. -/
def ordAt (r : fictionet_network.heap.Ranked K) (i : Nat) : Nat := ((r.order.val[i]?).map (·.val)).getD 0

/-- The keys of the heap's rows, row by row. -/
def ks (r : fictionet_network.heap.Ranked K) : List (Option K) :=
  (List.range r.len.val).map (fun i => keyOf r (ordAt r i))

theorem ks_length (r : fictionet_network.heap.Ranked K) : (ks r).length = r.len.val := by simp [ks]

theorem get_ks (r : fictionet_network.heap.Ranked K) (i : Nat) :
    get (ks r) i = if i < r.len.val then keyOf r (ordAt r i) else none := by
  unfold NetHeap.get ks
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem list_ext_get {T : Type} {u v : List (Option T)} (hl : u.length = v.length)
    (h : ∀ i, get u i = get v i) : u = v := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i
  rwa [get_eq _ _ h1, get_eq _ _ h2] at this

/-- The rows, the ids' rows and the keys agree: each row's id has that row,
each id with a row is in it, and an id has a key exactly when it has a row.
The store of rows is no longer than the number of ids. -/
structure Links (r : fictionet_network.heap.Ranked K) (n : Nat) : Prop where
  rows_len : r.rows.val.length = n
  keys_len : r.keys.val.length = n
  le : r.len.val ≤ r.order.val.length
  cap : r.order.val.length ≤ n
  fwd : ∀ i, i < r.len.val → ordAt r i < n ∧ rowOf r (ordAt r i) = some i
  bwd : ∀ id i, rowOf r id = some i → i < r.len.val ∧ ordAt r i = id
  keyed : ∀ id, (keyOf r id).isSome = (rowOf r id).isSome

/-- A `Ranked` over the ids `0..n`, kept in a heap by `lt`. -/
structure RInv (lt : K → K → Bool) (r : fictionet_network.heap.Ranked K) (n : Nat) : Prop where
  links : Links r n
  heap : Heap lt (ks r) r.len.val

theorem Links.inj {r : fictionet_network.heap.Ranked K} {n : Nat} (h : Links r n) {i j : Nat} (hi : i < r.len.val)
    (hj : j < r.len.val) (e : ordAt r i = ordAt r j) : i = j := by
  have a := (h.fwd i hi).2
  have b := (h.fwd j hj).2
  rw [e] at a
  rw [a] at b
  cases b; rfl

theorem Links.key {r : fictionet_network.heap.Ranked K} {n : Nat} (h : Links r n) {i : Nat} (hi : i < r.len.val) :
    ∃ k, keyOf r (ordAt r i) = some k := by
  have := h.keyed (ordAt r i)
  rw [(h.fwd i hi).2] at this
  cases hk : keyOf r (ordAt r i) with
  | none => rw [hk] at this; cases this
  | some k => exact ⟨k, rfl⟩

theorem Links.full {r : fictionet_network.heap.Ranked K} {n : Nat} (h : Links r n) :
    ∀ i, i < r.len.val → (get (ks r) i).isSome := by
  intro i hi
  obtain ⟨k, hk⟩ := h.key hi
  rw [get_ks, iteT hi, hk]; rfl

theorem Links.n_le {r : fictionet_network.heap.Ranked K} {n : Nat} (h : Links r n) : n ≤ Usize.max := by
  have := r.rows.property
  rw [h.rows_len] at this
  exact this

/-- No id outside `0..n` has a key. -/
theorem Links.key_out {r : fictionet_network.heap.Ranked K} {n : Nat} (h : Links r n) {id : Nat} (hid : n ≤ id) :
    keyOf r id = none := by
  simp [keyOf, List.getElem?_eq_none (show r.keys.val.length ≤ id by rw [h.keys_len]; exact hid)]

/-- The heap holds at most one row per id. -/
theorem Links.len_le {r : fictionet_network.heap.Ranked K} {n : Nat} (h : Links r n) : r.len.val ≤ n := by
  have hinj : ∀ i, i < r.len.val → ordAt r i < n := fun i hi => (h.fwd i hi).1
  have : ((List.range r.len.val).map (ordAt r)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    exact h.inj hi hj e
  have hsub : ((List.range r.len.val).map (ordAt r)) ⊆ List.range n := by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp [hinj i hi]
  have := List.Subperm.length_le (List.subperm_of_subset this hsub)
  simpa using this

theorem keyOf_set (r : fictionet_network.heap.Ranked K) (id : Nat) (x : Option K) (hid : id < r.keys.val.length)
    (j : Nat) : ((r.keys.val.set id x)[j]?).getD none = if j = id then x else keyOf r j := by
  unfold keyOf
  rw [List.getElem?_set]
  by_cases h : j = id
  · subst h; simp [hid]
  · simp [Ne.symm h, h]

theorem rowOf_set (r : fictionet_network.heap.Ranked K) (id : Nat) (x : Option Usize) (hid : id < r.rows.val.length)
    (j : Nat) : (((r.rows.val.set id x)[j]?).getD none).map (·.val) =
      if j = id then x.map (·.val) else rowOf r j := by
  unfold rowOf
  rw [List.getElem?_set]
  by_cases h : j = id
  · subst h; simp [hid]
  · simp [Ne.symm h, h]

theorem ordAt_set (r : fictionet_network.heap.Ranked K) (i : Nat) (x : Usize) (hi : i < r.order.val.length) (j : Nat) :
    (((r.order.val.set i x)[j]?).map (·.val)).getD 0 = if j = i then x.val else ordAt r j := by
  unfold ordAt
  rw [List.getElem?_set]
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

theorem ordAt_eq (r : fictionet_network.heap.Ranked K) (i : Nat) (hi : i < r.order.val.length) :
    (r.order.val[i]).val = ordAt r i := by
  simp [ordAt, List.getElem?_eq_getElem hi]

theorem rowOf_eq (r : fictionet_network.heap.Ranked K) (id : Nat) (hid : id < r.rows.val.length) :
    (r.rows.val[id]).map (·.val) = rowOf r id := by
  simp [rowOf, List.getElem?_eq_getElem hid]

theorem keyOf_eq (r : fictionet_network.heap.Ranked K) (id : Nat) (hid : id < r.keys.val.length) :
    r.keys.val[id] = keyOf r id := by
  simp [keyOf, List.getElem?_eq_getElem hid]

/-! ## Comparing and exchanging rows -/

theorem earlier_spec (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (lt : K → K → Bool)
    (hp : PureB inst lt) (r : fictionet_network.heap.Ranked K) (n : Nat) (h : Links r n) (a b : Usize)
    (ha : a.val < r.len.val) (hb : b.val < r.len.val) (x y : K) (hx : get (ks r) a.val = some x)
    (hy : get (ks r) b.val = some y) :
    fictionet_network.heap.Ranked.earlier copy inst r a b ⦃ v => v = lt x y ⦄ := by
  unfold fictionet_network.heap.Ranked.earlier
  rw [get_ks, iteT ha] at hx
  rw [get_ks, iteT hb] at hy
  have hla := h.le
  have hka := (h.fwd a.val ha).1
  have hkb := (h.fwd b.val hb).1
  have hkl := h.keys_len
  step as ⟨i, hi⟩
  have hiv : i.val = ordAt r a.val := by rw [hi, ordAt_eq _ _ (by omega)]
  step as ⟨o, ho⟩
  rw [keyOf_eq _ _ (by omega), hiv, hx] at ho
  subst ho
  simp only
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = ordAt r b.val := by rw [hi1, ordAt_eq _ _ (by omega)]
  step as ⟨o1, ho1⟩
  rw [keyOf_eq _ _ (by omega), hi1v, hy] at ho1
  subst ho1
  show inst.before x y ⦃ v => v = lt x y ⦄
  rw [hp]
  simp

/-- The `Ranked` with rows `a` and `b` exchanged, as `exchange` leaves it. -/
def swapped (r : fictionet_network.heap.Ranked K) (a b first second : Usize) : fictionet_network.heap.Ranked K :=
  { order := (r.order.set a second).set b first, len := r.len,
    rows := (r.rows.set second (some a)).set first (some b), keys := r.keys }

/-- The rows after exchanging rows `a` and `b`. -/
theorem exchange_post (r : fictionet_network.heap.Ranked K) (n : Nat) (h : Links r n) (a b : Usize)
    (ha : a.val < r.len.val) (hb : b.val < r.len.val) (first second : Usize)
    (hf : first.val = ordAt r a.val) (hs : second.val = ordAt r b.val) :
    Links (swapped r a b first second) n ∧ (∀ j, keyOf (swapped r a b first second) j = keyOf r j) ∧
      ks (swapped r a b first second) = sw (ks r) a.val b.val := by
  have hla := h.le
  have hrl := h.rows_len
  have hfa := h.fwd a.val ha
  have hfb := h.fwd b.val hb
  have hfa1 := hfa.1
  have hfb1 := hfb.1
  have hko : ∀ j, keyOf (swapped r a b first second) j = keyOf r j := fun j => rfl
  have hord : ∀ j, ordAt (swapped r a b first second) j = if j = b.val then ordAt r a.val else if j = a.val then ordAt r b.val
      else ordAt r j := by
    intro j
    show ((((r.order.set a second).set b first).val[j]?).map (·.val)).getD 0 = _
    simp only [alloc.vec.Vec.set_val_eq]
    rw [List.getElem?_set, List.getElem?_set]
    by_cases h1 : j = b.val
    · subst h1; simp [hf, show b.val < r.order.val.length by omega]
    · by_cases h2 : j = a.val
      · subst h2; simp [Ne.symm h1, hs, show a.val < r.order.val.length by omega]; intro e; rw [e]
      · simp [Ne.symm h1, Ne.symm h2, h1, h2, ordAt]
  have hrow : ∀ id, rowOf (swapped r a b first second) id = if id = ordAt r a.val then some b.val
      else if id = ordAt r b.val then some a.val else rowOf r id := by
    intro id
    show ((((r.rows.set second (some a)).set first (some b)).val[id]?).getD none).map (·.val) = _
    simp only [alloc.vec.Vec.set_val_eq]
    rw [List.getElem?_set, List.getElem?_set, hf, hs]
    by_cases h1 : id = ordAt r a.val
    · subst h1; simp [show ordAt r a.val < r.rows.val.length by omega]
    · by_cases h2 : id = ordAt r b.val
      · subst h2; simp [Ne.symm h1, h1, show ordAt r b.val < r.rows.val.length by omega]
      · simp [Ne.symm h1, Ne.symm h2, h1, h2, rowOf]
  have hab : ordAt r a.val = ordAt r b.val → a.val = b.val := fun e => h.inj ha hb e
  refine ⟨⟨by simp [swapped, hrl], h.keys_len, by simp [swapped]; omega,
    by have := h.cap; simpa [swapped] using this, ?_, ?_, ?_⟩, hko, ?_⟩
  · intro i hi
    have hi' : i < r.len.val := hi
    rw [hord]
    by_cases h1 : i = b.val
    · subst h1; rw [iteT rfl, hrow, iteT rfl]; exact ⟨hfa.1, rfl⟩
    · rw [iteF h1]
      by_cases h2 : i = a.val
      · subst h2
        rw [iteT rfl, hrow, iteF (fun e => h1 (hab (Eq.symm e))), iteT rfl]
        exact ⟨hfb.1, rfl⟩
      · rw [iteF h2, hrow, iteF (fun e => h2 (h.inj hi' ha e)),
          iteF (fun e => h1 (h.inj hi' hb e))]
        exact h.fwd i hi'
  · intro id i e
    rw [hrow] at e
    show i < r.len.val ∧ _
    by_cases h1 : id = ordAt r a.val
    · rw [iteT h1] at e; cases e
      refine ⟨hb, ?_⟩
      rw [hord, iteT rfl, h1]
    · rw [iteF h1] at e
      by_cases h2 : id = ordAt r b.val
      · rw [iteT h2] at e; cases e
        refine ⟨ha, ?_⟩
        rw [hord]
        by_cases hab' : a.val = b.val
        · rw [iteT hab', h2, hab']
        · rw [iteF hab', iteT rfl, h2]
      · rw [iteF h2] at e
        obtain ⟨hi, ho⟩ := h.bwd id i e
        refine ⟨hi, ?_⟩
        rw [hord, iteF (fun e' => h2 (by rw [← ho, e'])), iteF (fun e' => h1 (by rw [← ho, e']))]
        exact ho
  · intro id
    rw [hko, hrow]
    by_cases h1 : id = ordAt r a.val
    · rw [iteT h1, h1, h.keyed, hfa.2]; rfl
    · rw [iteF h1]
      by_cases h2 : id = ordAt r b.val
      · rw [iteT h2, h2, h.keyed, hfb.2]; rfl
      · rw [iteF h2]; exact h.keyed id
  · apply list_ext_get (by rw [ks_length, length_sw, ks_length]; rfl)
    intro i
    rw [get_sw _ _ _ _ (by rw [ks_length]; exact ha) (by rw [ks_length]; exact hb)]
    rw [get_ks]
    show (if i < r.len.val then keyOf r (ordAt (swapped r a b first second) i) else none) = _
    rw [hord, get_ks, get_ks, get_ks, iteT ha, iteT hb]
    by_cases hi : i < r.len.val
    · rw [iteT hi, iteT hi]; split <;> (try split) <;> rfl
    · rw [iteF hi, iteF hi, iteF (by omega), iteF (by omega)]


/-- `exchange` swaps two rows of the heap and keeps every id's key. -/
theorem exchange_spec (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (r : fictionet_network.heap.Ranked K)
    (n : Nat) (h : Links r n) (a b : Usize) (ha : a.val < r.len.val) (hb : b.val < r.len.val) :
    fictionet_network.heap.Ranked.exchange copy inst r a b ⦃ r' => Links r' n ∧ r'.len = r.len ∧
      (∀ j, keyOf r' j = keyOf r j) ∧ ks r' = sw (ks r) a.val b.val ⦄ := by
  unfold fictionet_network.heap.Ranked.exchange
  have hla := h.le
  have hrl := h.rows_len
  have hfa := h.fwd a.val ha
  have hfb := h.fwd b.val hb
  have hfa1 := hfa.1
  have hfb1 := hfb.1
  step as ⟨first, hfirst⟩
  have hf : first.val = ordAt r a.val := by rw [hfirst, ordAt_eq _ _ (by omega)]
  step as ⟨second, hsecond⟩
  have hs : second.val = ordAt r b.val := by rw [hsecond, ordAt_eq _ _ (by omega)]
  step as ⟨_x, back, _hx, hback⟩
  step as ⟨_y, back1, _hy, hback1⟩
  · rw [hback]; simp; omega
  step as ⟨_z, back2, _hz, hback2⟩
  step as ⟨_w, back3, _hw, hback3⟩
  · rw [hback2]; simp; omega
  subst hback hback1 hback2 hback3
  all_goals exact exchange_post r n h a b ha hb first second hf hs


/-! ## Moving an id up and down -/

/-- A heap of `len` rows but for row `a`, whose item may come out before its
parent or after its children; its children do not come out before its
parent. -/
structure HoleInv (lt : T → T → Bool) (rows : List (Option T)) (len a : Nat) : Prop where
  le : len ≤ rows.length
  full : ∀ i, i < len → (get rows i).isSome
  vacant : ∀ i, len ≤ i → get rows i = none
  order : ∀ i, i < len → 0 < i → i ≠ a → par i ≠ a → Ge lt rows i (par i)
  grand : 0 < a → ∀ c, c < len → 0 < c → par c = a → Ge lt rows c (par a)
  alt : a < len

theorem hole_step {T : Type} {lt : T → T → Bool} (o : Order lt) {rows : List (Option T)} {len a : Nat}
    (inv : HoleInv lt rows len a) (ha : 0 < a) (y : T)
    (hy : get rows (par a) = some y) :
    HoleInv lt (sw rows a (par a)) len (par a) := by
  have hpa := par_lt a ha
  have hal := inv.alt
  have hla := inv.le
  have g := fun j => get_sw rows a (par a) j (by omega) (by omega)
  refine ⟨by rw [length_sw]; exact hla, ?_, ?_, ?_, ?_, by omega⟩
  · intro i hi
    rw [g]
    split
    · exact inv.full a hal
    · split
      · exact inv.full _ (by omega)
      · exact inv.full i hi
  · intro i hi
    rw [g, iteF (by omega), iteF (by omega)]
    exact inv.vacant i hi
  · intro i hi hi0 hip hpip
    rw [ge_iff, g, g, iteF hip, iteF hpip]
    by_cases hia : i = a
    · exact absurd (by rw [hia]) hpip
    · rw [iteF hia]
      by_cases hpa' : par i = a
      · rw [iteT hpa']
        have := inv.grand ha i hi hi0 hpa'
        exact this
      · rw [iteF hpa']
        exact inv.order i hi hi0 hia hpa'
  · intro hp0 c hc hc0 hpc
    have hpp := par_lt (par a) hp0
    have hcp := par_lt c hc0
    rw [hpc] at hcp
    rw [ge_iff, g c, g (par (par a)), iteF (show par (par a) ≠ par a by omega),
      iteF (show par (par a) ≠ a by omega), iteF (show c ≠ par a by omega)]
    have hpar := inv.order (par a) (by omega) hp0 (by omega) (by omega)
    by_cases hca : c = a
    · rw [iteT hca]
      exact hpar
    · rw [iteF hca]
      intro u v hu hv
      have h1 := inv.order c hc hc0 hca (by omega) u y hu (by rw [hpc]; exact hy)
      exact o.ntrans u y v h1 (hpar y v hy hv)

theorem hole_done {T : Type} {lt : T → T → Bool} {rows : List (Option T)} {len a : Nat}
    (inv : HoleInv lt rows len a) (h : a = 0 ∨ Ge lt rows a (par a)) : DownInv lt rows len a := by
  refine ⟨inv.le, inv.full, inv.vacant, fun i hi hi0 hpi => ?_, inv.grand⟩
  by_cases hia : i = a
  · subst hia
    rcases h with h | h
    · omega
    · exact h
  · exact inv.order i hi hi0 hia hpi

theorem up_loop_unfold (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (r : fictionet_network.heap.Ranked K)
    (at' : Usize) :
    fictionet_network.heap.Ranked.up_loop copy inst r at' = Std.bind (fictionet_network.heap.Ranked.up_loop.body copy inst r at') (fun x =>
      match x with
      | cont y => fictionet_network.heap.Ranked.up_loop copy inst y.1 y.2
      | done y => ok y) := by
  unfold fictionet_network.heap.Ranked.up_loop
  conv_lhs => rw [loop]
  congr 1
  funext x
  rcases x with ⟨a, b⟩ | y <;> rfl

theorem up_loop_spec (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (lt : K → K → Bool)
    (o : Order lt) (hp : PureB inst lt) (n : Nat) :
    ∀ (m : Nat) (r : fictionet_network.heap.Ranked K) (at' : Usize), at'.val = m → Links r n →
      HoleInv lt (ks r) r.len.val at'.val →
      fictionet_network.heap.Ranked.up_loop copy inst r at' ⦃ x => Links x.2 n ∧ x.2.len = r.len ∧
        (∀ j, keyOf x.2 j = keyOf r j) ∧ DownInv lt (ks x.2) r.len.val x.1.val ∧
        x.1.val < r.len.val ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r at' hm h inv
    have hal := inv.alt
    rw [up_loop_unfold]
    simp only [fictionet_network.heap.Ranked.up_loop.body]
    split
    · rename_i hpos
      have hpos' : 0 < at'.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨parent, hparent⟩
      have hpv : parent.val = par at'.val := by rw [hparent, hi]; rfl
      have hplt := par_lt at'.val hpos'
      obtain ⟨x, hx⟩ := some_of_full inv.full hal
      obtain ⟨y, hy⟩ := some_of_full inv.full (show par at'.val < r.len.val by omega)
      step with earlier_spec copy inst lt hp r n h at' parent hal (by omega) x y hx
        (by rw [hpv]; exact hy) as ⟨b, hb⟩
      split
      · rename_i hbt
        have hlt : lt x y = true := by rw [← hb]; exact hbt
        step with exchange_spec copy inst r n h at' parent hal (by omega) as ⟨r1, h1, hl1, hk1, hs1⟩
        have inv' := hole_step o inv hpos' y hy
        rw [← hpv, ← hs1, ← hl1] at inv'
        apply WP.spec_mono (ih parent.val (by omega) r1 parent rfl h1 inv')
        intro z ⟨z1, z2, z3, z4, z5⟩
        rw [hl1] at z2 z4 z5
        exact ⟨z1, z2, fun j => (z3 j).trans (hk1 j), z4, z5⟩
      · rename_i hbf
        have hge : lt x y = false := by rw [← hb]; simpa using hbf
        simp only [bind_ok]; rw [spec_ok]
        refine ⟨h, rfl, fun _ => rfl, hole_done inv (Or.inr ?_), hal⟩
        intro u v hu hv
        rw [hx] at hu; rw [hy] at hv
        cases hu; cases hv; exact hge
    · rename_i hz
      have hz' : at'.val = 0 := by scalar_tac
      simp only [bind_ok]; rw [spec_ok]
      exact ⟨h, rfl, fun _ => rfl, hole_done inv (Or.inl hz'), hal⟩

theorem down_loop_unfold (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (r : fictionet_network.heap.Ranked K)
    (at' : Usize) :
    fictionet_network.heap.Ranked.down_loop copy inst r at' = Std.bind (fictionet_network.heap.Ranked.down_loop.body copy inst r at')
      (fun x =>
      match x with
      | cont y => fictionet_network.heap.Ranked.down_loop copy inst y.1 y.2
      | done y => ok y) := by
  unfold fictionet_network.heap.Ranked.down_loop
  conv_lhs => rw [loop]
  congr 1
  funext x
  rcases x with ⟨a, b⟩ | y <;> rfl

/-- The `Ranked` a `down` loop returns. -/
def ofParts (x : alloc.vec.Vec Usize × Usize × alloc.vec.Vec (Option Usize) × alloc.vec.Vec (Option K)) :
    fictionet_network.heap.Ranked K := { order := x.1, len := x.2.1, rows := x.2.2.1, keys := x.2.2.2 }

theorem down_loop_spec (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (lt : K → K → Bool)
    (o : Order lt) (hp : PureB inst lt) (n : Nat) :
    ∀ (m : Nat) (r : fictionet_network.heap.Ranked K) (at' : Usize), r.len.val - at'.val = m → at'.val ≤ r.len.val →
      Links r n → DownInv lt (ks r) r.len.val at'.val →
      fictionet_network.heap.Ranked.down_loop copy inst r at' ⦃ x => RInv lt (ofParts x) n ∧ x.2.1 = r.len ∧
        ∀ j, keyOf (ofParts x) j = keyOf r j ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r at' hm hat h inv
    have hla := inv.le
    have hln := h.len_le
    rw [down_loop_unfold]
    simp only [fictionet_network.heap.Ranked.down_loop.body]
    have self : ofParts (r.order, r.len, r.rows, r.keys) = r := rfl
    have nochild : r.len.val ≤ 2 * at'.val + 1 → Heap lt (ks r) r.len.val := by
      intro hge
      apply down_done inv
      intro d hd hd0 hpd
      have := par_eq d at'.val hpd hd0
      rw [ks_length] at hla
      omega
    have fin : ∀ hh : Heap lt (ks r) r.len.val,
        (ok (done (r.order, r.len, r.rows, r.keys)) : Result (ControlFlow (fictionet_network.heap.Ranked K × Usize) _)) =
          ok (done (r.order, r.len, r.rows, r.keys)) := fun _ => rfl
    step as ⟨half, hhalf⟩
    by_cases hc : 2 * at'.val + 1 < r.len.val
    · rw [iteT (show at' < half by scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨left, hleft⟩
      step as ⟨i2, hi2⟩
      -- The child that comes out first, the left among equals.
      obtain ⟨xl, hxl⟩ := some_of_full inv.full (show left.val < r.len.val by omega)
      have hself : ∀ d, Ge lt (ks r) d d := by
        intro d u v hu hv; rw [hu] at hv; cases hv; exact o.irrefl u
      have hchild : (if i2 < r.len then do
            let b ← fictionet_network.heap.Ranked.earlier copy inst r i2 left
            if b = true then ok i2 else ok left
          else ok left) ⦃ c => (c.val = left.val ∨ c.val = left.val + 1) ∧ c.val < r.len.val ∧
            ∀ d, d < r.len.val → (d = left.val ∨ d = left.val + 1) → Ge lt (ks r) d c.val ⦄ := by
        split
        · rename_i hlt
          have hlt' : i2.val < r.len.val := by scalar_tac
          obtain ⟨xr, hxr⟩ := some_of_full inv.full hlt'
          step with earlier_spec copy inst lt hp r n h i2 left hlt' (by omega) xr xl hxr hxl as ⟨b, hb⟩
          split
          · rename_i hbt
            rw [spec_ok]
            refine ⟨Or.inr (by omega), hlt', fun d hd hd' => ?_⟩
            rcases hd' with rfl | rfl
            · intro u v hu hv
              rw [hxl] at hu; rw [hxr] at hv
              cases hu; cases hv
              exact o.asymm xr xl (by rw [← hb]; exact hbt)
            · rw [show left.val + 1 = i2.val by omega]; exact hself _
          · rename_i hbf
            rw [spec_ok]
            refine ⟨Or.inl rfl, by omega, fun d hd hd' => ?_⟩
            rcases hd' with rfl | rfl
            · exact hself _
            · rw [show left.val + 1 = i2.val by omega]
              intro u v hu hv
              rw [hxr] at hu; rw [hxl] at hv
              cases hu; cases hv
              rw [← hb]; simpa using hbf
        · rename_i hge
          rw [spec_ok]
          refine ⟨Or.inl rfl, by omega, fun d hd hd' => ?_⟩
          rcases hd' with rfl | rfl
          · exact hself _
          · have : r.len.val ≤ i2.val := by scalar_tac
            omega
      apply WP.spec_bind hchild
      intro child ⟨hch, hchl, hchg⟩
      have hpc : par child.val = at'.val := by
        have := par_of at'.val
        rcases hch with e | e <;> rw [e, hleft, hi] <;> simp [this]
      have hc0 : 0 < child.val := by omega
      obtain ⟨x, hx⟩ := some_of_full inv.full hchl
      obtain ⟨y, hy⟩ := some_of_full inv.full (show at'.val < r.len.val by omega)
      step with earlier_spec copy inst lt hp r n h child at' hchl (by omega) x y hx hy as ⟨b, hb⟩
      split
      · rename_i hbt
        have hlt : lt x y = true := by rw [← hb]; exact hbt
        step with exchange_spec copy inst r n h at' child (by omega) hchl as ⟨r1, h1, hl1, hk1, hs1⟩
        have inv' := down_step o inv hchl hc0 hpc x y hx hy hlt (by
          intro d hd hd0 hpd
          apply hchg d hd
          have := par_eq d at'.val hpd hd0
          rw [hleft, hi]; omega)
        rw [← hs1, ← hl1] at inv'
        apply WP.spec_mono (ih (r1.len.val - child.val) (by rw [hl1]; have := par_lt child.val hc0; omega)
          r1 child rfl (by rw [hl1]; omega) h1 inv')
        intro z ⟨z1, z2, z3⟩
        exact ⟨z1, z2.trans hl1, fun j => (z3 j).trans (hk1 j)⟩
      · rename_i hbf
        have hge : lt x y = false := by rw [← hb]; simpa using hbf
        simp only [bind_ok]; rw [spec_ok, self]
        refine ⟨⟨h, down_done inv ?_⟩, rfl, fun _ => rfl⟩
        intro d hd hd0 hpd u v hu hv
        rw [hy] at hv; cases hv
        have hdc := hchg d hd (by have := par_eq d at'.val hpd hd0; rw [hleft, hi]; omega) u x hu hx
        exact o.ntrans u x y hdc hge
    · rw [iteF (show ¬ at' < half by scalar_tac)]
      simp only [bind_ok]; rw [spec_ok, self]
      exact ⟨⟨h, nochild (by omega)⟩, rfl, fun _ => rfl⟩

/-- `down` restores the fictionet_network.heap. -/
theorem down_spec (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (lt : K → K → Bool)
    (o : Order lt) (hp : PureB inst lt) (n : Nat) (r : fictionet_network.heap.Ranked K)
    (at' : Usize) (hat : at'.val < r.len.val) (h : Links r n) (inv : DownInv lt (ks r) r.len.val at'.val) :
    fictionet_network.heap.Ranked.down copy inst r at' ⦃ r' => RInv lt r' n ∧ r'.len = r.len ∧
      ∀ j, keyOf r' j = keyOf r j ⦄ := by
  unfold fictionet_network.heap.Ranked.down
  step with down_loop_spec copy inst lt o hp n _ r at' rfl (by omega) h inv as ⟨v, i, v1, v2, hx1, hx2, hx3⟩
  exact ⟨hx1, hx2, hx3⟩

/-- `up` then `down` restore the heap after one row's key changed. -/
theorem up_down_spec (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (lt : K → K → Bool)
    (o : Order lt) (hp : PureB inst lt) (n : Nat) (r : fictionet_network.heap.Ranked K)
    (at' : Usize) (h : Links r n) (inv : HoleInv lt (ks r) r.len.val at'.val) :
    (do let (at1, r1) ← fictionet_network.heap.Ranked.up copy inst r at'; fictionet_network.heap.Ranked.down copy inst r1 at1)
      ⦃ r' => RInv lt r' n ∧ r'.len = r.len ∧ ∀ j, keyOf r' j = keyOf r j ⦄ := by
  step with up_loop_spec copy inst lt o hp n _ r at' rfl h inv as ⟨a1, x2, h1, hl1, hk1, hd1, ha1⟩
  rw [← hl1] at hd1 ha1
  apply WP.spec_mono (down_spec copy inst lt o hp n x2 a1 ha1 h1 hd1)
  intro z ⟨z1, z2, z3⟩
  exact ⟨z1, z2.trans hl1, fun j => (z3 j).trans (hk1 j)⟩


/-! ## Reading the least key, setting and clearing keys -/

/-- An id with no row leaves room in the heap for it. -/
theorem Links.len_lt {r : fictionet_network.heap.Ranked K} {n : Nat} (h : Links r n) {id : Nat} (hid : id < n)
    (hno : rowOf r id = none) : r.len.val < n := by
  have hinj : ∀ i, i < r.len.val → ordAt r i < n := fun i hi => (h.fwd i hi).1
  have hnd : ((List.range r.len.val).map (ordAt r)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    exact h.inj hi hj e
  have hsub : ((List.range r.len.val).map (ordAt r)) ⊆ (List.range n).erase id := by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_erase_of_ne]
    · simp [hinj i hi]
    · intro e
      have := (h.fwd i hi).2
      rw [e, hno] at this
      cases this
  have := List.Subperm.length_le (List.subperm_of_subset hnd hsub)
  rw [List.length_map, List.length_range, List.length_erase_of_mem (by simp [hid]),
    List.length_range] at this
  omega

/-- A heap with the item of row `a` replaced, and rows from `len'` on
dropped, is a heap but for row `a`. -/
theorem hole_of_change {T : Type} {lt : T → T → Bool} (o : Order lt) {rows rows' : List (Option T)}
    {len len' a : Nat} (h : Heap lt rows len) (hl : len' ≤ len) (hlen : len' ≤ rows'.length)
    (ha : a < len') (k : T) (hg : ∀ i, i < len' → get rows' i = if i = a then some k else get rows i)
    (hv : ∀ i, len' ≤ i → get rows' i = none) : HoleInv lt rows' len' a := by
  refine ⟨hlen, fun i hi => ?_, hv, fun i hi hi0 hia hpi => ?_, fun ha0 c hc hc0 hpc => ?_, ha⟩
  · rw [hg i hi]
    split
    · rfl
    · exact h.full i (by omega)
  · have := par_lt i hi0
    rw [ge_iff, hg i hi, hg (par i) (by omega), iteF hia, iteF hpi]
    exact h.order i (by omega) hi0
  · have hpa := par_lt a ha0
    have hcp := par_lt c hc0
    rw [hpc] at hcp
    rw [ge_iff, hg c hc, hg (par a) (by omega), iteF (by omega), iteF (by omega)]
    intro u v hu hv'
    obtain ⟨w, hw⟩ := some_of_full h.full (show a < len by omega)
    have h1 := h.order c (by omega) hc0 u w hu (by rw [hpc]; exact hw)
    have h2 := h.order a (by omega) ha0 w v hw hv'
    exact o.ntrans u w v h1 h2

/-- A heap with one item added in row `len` is a heap but for that row. -/
theorem hole_of_push {T : Type} {lt : T → T → Bool} {rows rows' : List (Option T)} {len : Nat}
    (h : Heap lt rows len) (hlen : len + 1 ≤ rows'.length) (k : T)
    (hg : ∀ i, i < len + 1 → get rows' i = if i = len then some k else get rows i)
    (hv : ∀ i, len + 1 ≤ i → get rows' i = none) : HoleInv lt rows' (len + 1) len := by
  refine ⟨hlen, fun i hi => ?_, hv, fun i hi hi0 hia hpi => ?_, fun _ c hc hc0 hpc => ?_, by omega⟩
  · rw [hg i hi]
    split
    · rfl
    · exact h.full i (by omega)
  · have := par_lt i hi0
    rw [ge_iff, hg i hi, hg (par i) (by omega), iteF hia, iteF (by omega)]
    exact h.order i (by omega) hi0
  · have := par_eq c len hpc hc0
    omega

/-- `least` gives an id whose key no other key comes before, and nothing
when no id has a key. -/
theorem least_spec (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (lt : K → K → Bool)
    (o : Order lt) (r : fictionet_network.heap.Ranked K) (n : Nat) (h : RInv lt r n) :
    fictionet_network.heap.Ranked.least copy inst r ⦃ x =>
      (x = none ↔ ∀ j, keyOf r j = none) ∧
      ∀ id k, x = some (id, k) → keyOf r id.val = some k ∧
        ∀ j k', keyOf r j = some k' → lt k' k = false ⦄ := by
  unfold fictionet_network.heap.Ranked.least
  have hl := h.links
  have hla := hl.le
  split
  · rename_i hz
    have hz' : r.len.val = 0 := by scalar_tac
    rw [spec_ok]
    refine ⟨⟨fun _ j => ?_, fun _ => rfl⟩, fun _ _ e => by cases e⟩
    cases hk : keyOf r j with
    | none => rfl
    | some k =>
      have := hl.keyed j
      rw [hk] at this
      cases hr : rowOf r j with
      | none => rw [hr] at this; cases this
      | some i => have := (hl.bwd j i hr).1; omega
  · rename_i hnz
    have hpos : 0 < r.len.val := by have : r.len.val ≠ 0 := fun e => hnz (by scalar_tac); omega
    have hf0 := (hl.fwd 0 hpos).1
    have hkl := hl.keys_len
    step as ⟨id, hid⟩
    have hidv : id.val = ordAt r 0 := by rw [hid, ordAt_eq _ _ (by omega)]
    step as ⟨o1, ho1⟩
    obtain ⟨k, hk⟩ := hl.key hpos
    rw [keyOf_eq _ _ (by omega), hidv, hk] at ho1
    subst ho1
    simp only [spec_ok]
    refine ⟨⟨fun e => (by cases e), fun hall => (by rw [hall] at hk; cases hk)⟩, fun id' k' e => ?_⟩
    cases e
    refine ⟨by rw [hidv]; exact hk, fun j k'' hj => ?_⟩
    have hrow := hl.keyed j
    rw [hj] at hrow
    cases hr : rowOf r j with
    | none => rw [hr] at hrow; cases hrow
    | some i =>
      obtain ⟨hi, hoi⟩ := hl.bwd j i hr
      have hgi : get (ks r) i = some k'' := by rw [get_ks, iteT hi, hoi, hj]
      have hg0 : get (ks r) 0 = some k := by rw [get_ks, iteT hpos, hk]
      exact heap_root o h.heap i hi k'' k hgi hg0

/-- `set` gives `id` the key `key` and leaves every other key. -/
theorem set_spec (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (lt : K → K → Bool)
    (o : Order lt) (hp : PureB inst lt) (r : fictionet_network.heap.Ranked K) (n : Nat)
    (h : RInv lt r n) (id : Usize) (key : K) (hid : id.val < n) :
    fictionet_network.heap.Ranked.set copy inst r id key ⦃ r' => RInv lt r' n ∧
      ∀ j, keyOf r' j = if j = id.val then some key else keyOf r j ⦄ := by
  unfold fictionet_network.heap.Ranked.set
  have hl := h.links
  have hla := hl.le
  have hkl := hl.keys_len
  have hrl := hl.rows_len
  have hln := hl.len_le
  step as ⟨_x, back, _hx, hback⟩
  step as ⟨o1, ho1⟩
  have hro : o1.map (·.val) = rowOf r id.val := by rw [ho1, rowOf_eq _ _ (by omega)]
  subst hback
  have hkey : ∀ j, ((r.keys.set id (some key)).val[j]?).getD none =
      if j = id.val then some key else keyOf r j := by
    intro j; rw [alloc.vec.Vec.set_val_eq]; exact keyOf_set r id.val (some key) (by omega) j
  cases o1 with
  | none =>
    have hno : rowOf r id.val = none := by rw [← hro]; rfl
    have hlt := hl.len_lt hid hno
    simp only
    -- The new row `len` holds `id`.
    have core : ∀ (order' : alloc.vec.Vec Usize), r.len.val + 1 ≤ order'.val.length →
        order'.val.length ≤ n →
        (∀ i, ((order'.val[i]?).map (·.val)).getD 0 = if i = r.len.val then id.val else ordAt r i) →
        ∀ (len1 : Usize), len1.val = r.len.val + 1 →
        (do let (at1, r1) ← fictionet_network.heap.Ranked.up copy inst
              { order := order', len := len1, rows := r.rows.set id (some r.len),
                keys := r.keys.set id (some key) } r.len
            fictionet_network.heap.Ranked.down copy inst r1 at1) ⦃ r' => RInv lt r' n ∧
          ∀ j, keyOf r' j = if j = id.val then some key else keyOf r j ⦄ := by
      intro order' hol hcap hord len1 hlen1
      set r1 : fictionet_network.heap.Ranked K := ⟨order', len1, r.rows.set id (some r.len),
        r.keys.set id (some key)⟩ with hr1
      have hk1 : ∀ j, keyOf r1 j = if j = id.val then some key else keyOf r j := hkey
      have ho1' : ∀ i, ordAt r1 i = if i = r.len.val then id.val else ordAt r i := hord
      have hrow1 : ∀ j, rowOf r1 j = if j = id.val then some r.len.val else rowOf r j := by
        intro j
        show (((r.rows.set id (some r.len)).val[j]?).getD none).map (·.val) = _
        rw [alloc.vec.Vec.set_val_eq]
        exact rowOf_set r id.val (some r.len) (by omega) j
      have hlinks : Links r1 n := by
        refine ⟨by simp [r1, hrl], by simp [r1, hkl], by simp [r1]; omega, hcap, fun i hi => ?_,
          fun j i e => ?_, fun j => ?_⟩
        · have hi' : i < r.len.val + 1 := by rw [← hlen1]; exact hi
          rw [ho1', hrow1]
          by_cases hil : i = r.len.val
          · rw [iteT hil, iteT rfl, hil]; exact ⟨hid, rfl⟩
          · rw [iteF hil]
            have hf := hl.fwd i (by omega)
            have hne : ordAt r i ≠ id.val := by
              intro e; rw [e, hno] at hf; exact absurd hf.2 (by simp)
            rw [iteF hne]; exact hf
        · rw [hrow1] at e
          show i < len1.val ∧ _
          rw [hlen1, ho1']
          by_cases hj : j = id.val
          · rw [iteT hj] at e; cases e; exact ⟨by omega, by rw [iteT rfl, hj]⟩
          · rw [iteF hj] at e
            obtain ⟨hi, hoi⟩ := hl.bwd j i e
            exact ⟨by omega, by rw [iteF (by omega), hoi]⟩
        · rw [hk1, hrow1]
          by_cases hj : j = id.val
          · rw [iteT hj, iteT hj]; rfl
          · rw [iteF hj, iteF hj]; exact hl.keyed j
      have hhole : HoleInv lt (ks r1) r1.len.val r.len.val := by
        show HoleInv lt (ks r1) len1.val r.len.val
        rw [hlen1]
        apply hole_of_push h.heap (by rw [ks_length]; show r.len.val + 1 ≤ len1.val; omega) key
        · intro i hi
          rw [get_ks, show r1.len.val = len1.val from rfl, iteT (by omega), ho1', hk1]
          by_cases hil : i = r.len.val
          · rw [iteT hil, iteT hil, iteT rfl]
          · have hf := hl.fwd i (by omega)
            have hne : ordAt r i ≠ id.val := by
              intro e; rw [e, hno] at hf; exact absurd hf.2 (by simp)
            rw [iteF hil, iteF hil, iteF hne, get_ks, iteT (show i < r.len.val by omega)]
        · intro i hi
          rw [get_ks, show r1.len.val = len1.val from rfl, iteF (by omega)]
      apply WP.spec_mono (up_down_spec copy inst lt o hp n r1 r.len hlinks hhole)
      intro z ⟨z1, _, z3⟩
      exact ⟨z1, fun j => (z3 j).trans (hk1 j)⟩
    split
    · rename_i hlo
      have hlo' : r.len.val < r.order.val.length := by scalar_tac
      step as ⟨p1, _hp1, hp1b⟩
      obtain ⟨_y1, back1⟩ := p1
      simp only at hp1b; subst hp1b
      step as ⟨p2, _hp2, hp2b⟩
      obtain ⟨_z2, back2⟩ := p2
      simp only at hp2b; subst hp2b
      step as ⟨len1, hlen1⟩
      simp only [alloc.vec.Vec.set_val_eq] at *
      apply core (r.order.set r.len id) (by simp; omega) (by have := hl.cap; simpa using this)
        (fun i => ?_) len1 hlen1
      rw [alloc.vec.Vec.set_val_eq]
      exact ordAt_set r r.len.val id hlo' i
    · rename_i hge
      have hge' : r.order.val.length ≤ r.len.val := by scalar_tac
      step as ⟨order1, ho1⟩
      step as ⟨p3, _hp3, hp3b⟩
      obtain ⟨_z3, back2⟩ := p3
      simp only at hp3b; subst hp3b
      step as ⟨len1, hlen1⟩
      apply core order1 (by rw [ho1]; simp; omega) (by rw [ho1]; simp; omega) (fun i => ?_) len1 hlen1
      rw [ho1, List.getElem?_append]
      by_cases hi : i < r.order.val.length
      · rw [iteT hi]
        have : i ≠ r.len.val := by omega
        rw [iteF this]; simp [ordAt, List.getElem?_eq_getElem hi]
      · rw [iteF hi]
        by_cases hil : i = r.len.val
        · subst hil; rw [iteT rfl, show r.len.val - r.order.val.length = 0 by omega]; simp
        · rw [iteF hil, show ordAt r i = 0 by simp [ordAt, List.getElem?_eq_none (show r.order.val.length ≤ i by omega)]]
          rw [List.getElem?_singleton, iteF (by omega)]; rfl
  | some at1 =>
    have hat : rowOf r id.val = some at1.val := by rw [← hro]; rfl
    obtain ⟨hat1, hoat⟩ := hl.bwd id.val at1.val hat
    simp only
    set r1 : fictionet_network.heap.Ranked K := { r with keys := r.keys.set id (some key) } with hr1
    have hk1 : ∀ j, keyOf r1 j = if j = id.val then some key else keyOf r j := hkey
    have hlinks : Links r1 n := by
      refine ⟨hrl, by simp [r1, hkl], hla, hl.cap, hl.fwd, hl.bwd, fun j => ?_⟩
      show (keyOf r1 j).isSome = (rowOf r j).isSome
      rw [hk1]
      by_cases hj : j = id.val
      · rw [iteT hj, hj, hat]; rfl
      · rw [iteF hj]; exact hl.keyed j
    have hhole : HoleInv lt (ks r1) r1.len.val at1.val := by
      apply hole_of_change o h.heap (le_refl _) (by rw [ks_length]) hat1 key
      · intro i hi
        rw [get_ks, get_ks, iteT hi, iteT hi]
        show keyOf r1 (ordAt r i) = _
        rw [hk1]
        by_cases hia : i = at1.val
        · rw [iteT hia, iteT (by rw [hia, hoat])]
        · rw [iteF hia, iteF (fun e => hia (hl.inj hi hat1 (by rw [e, hoat])))]
      · intro i hi
        rw [get_ks, iteF (by show ¬ i < r.len.val; omega)]
    simp only [bind_ok]
    apply WP.spec_mono (up_down_spec copy inst lt o hp n r1 at1 hlinks hhole)
    intro z ⟨z1, _, z3⟩
    exact ⟨z1, fun j => (z3 j).trans (hk1 j)⟩

/-- `clear` takes away the key of `id` and leaves every other key. -/
theorem clear_spec (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (lt : K → K → Bool)
    (o : Order lt) (hp : PureB inst lt) (r : fictionet_network.heap.Ranked K) (n : Nat)
    (h : RInv lt r n) (id : Usize) (hid : id.val < n) :
    fictionet_network.heap.Ranked.clear copy inst r id ⦃ r' => RInv lt r' n ∧
      ∀ j, keyOf r' j = if j = id.val then none else keyOf r j ⦄ := by
  unfold fictionet_network.heap.Ranked.clear
  have hl := h.links
  have hla := hl.le
  have hkl := hl.keys_len
  have hrl := hl.rows_len
  step as ⟨o1, ho1⟩
  have hro : o1.map (·.val) = rowOf r id.val := by rw [ho1, rowOf_eq _ _ (by omega)]
  cases o1 with
  | none =>
    have hno : rowOf r id.val = none := by rw [← hro]; rfl
    simp only [spec_ok]
    refine ⟨h, fun j => ?_⟩
    by_cases hj : j = id.val
    · rw [iteT hj, hj]
      have := hl.keyed id.val
      rw [hno] at this
      cases hk : keyOf r id.val with
      | none => rfl
      | some k => rw [hk] at this; cases this
    · rw [iteF hj]
  | some at1 =>
    have hat : rowOf r id.val = some at1.val := by rw [← hro]; rfl
    obtain ⟨hat1, hoat⟩ := hl.bwd id.val at1.val hat
    simp only
    step as ⟨_x, back, _hx, hback⟩
    step as ⟨_y, back1, _hy, hback1⟩
    subst hback hback1
    step as ⟨last, hlast⟩
    have hkey : ∀ j, ((r.keys.set id none).val[j]?).getD none = if j = id.val then none else keyOf r j := by
      intro j; rw [alloc.vec.Vec.set_val_eq]; exact keyOf_set r id.val none (by omega) j
    split
    · rename_i heq
      have heq' : at1.val = last.val := by rw [heq]
      simp only [spec_ok]
      set r1 : fictionet_network.heap.Ranked K := ⟨r.order, last, r.rows.set id none,
        r.keys.set id none⟩ with hr1
      have hk1 : ∀ j, keyOf r1 j = if j = id.val then none else keyOf r j := hkey
      have hrow1 : ∀ j, rowOf r1 j = if j = id.val then none else rowOf r j := by
        intro j
        show (((r.rows.set id none).val[j]?).getD none).map (·.val) = _
        rw [alloc.vec.Vec.set_val_eq, rowOf_set r id.val none (by omega) j]; rfl
      have hord1 : ∀ i, ordAt r1 i = ordAt r i := fun i => rfl
      have hks : ∀ i, get (ks r1) i = if i < last.val then get (ks r) i else none := by
        intro i
        rw [get_ks, get_ks, show r1.len = last from rfl, hord1]
        by_cases hi : i < last.val
        · rw [iteT hi, iteT hi, iteT (by omega), hk1]
          have : ordAt r i ≠ id.val := fun e => by
            have := hl.inj (show i < r.len.val by omega) hat1 (by rw [e, hoat]); omega
          rw [iteF this]
        · rw [iteF hi, iteF hi]
      refine ⟨⟨⟨by simp [r1, hrl], by simp [r1, hkl], by simp [r1]; omega, hl.cap, fun i hi => ?_,
        fun j i e => ?_, fun j => ?_⟩, ⟨by rw [ks_length], fun i hi => ?_, fun i hi => ?_,
        fun i hi hi0 => ?_⟩⟩, hk1⟩
      · have hi' : i < last.val := hi
        rw [hord1, hrow1]
        have hne : ordAt r i ≠ id.val := fun e => by
          have := hl.inj (show i < r.len.val by omega) hat1 (by rw [e, hoat]); omega
        rw [iteF hne]; exact hl.fwd i (by omega)
      · rw [hrow1] at e
        by_cases hj : j = id.val
        · rw [iteT hj] at e; cases e
        · rw [iteF hj] at e
          obtain ⟨hi, hoi⟩ := hl.bwd j i e
          have : i ≠ at1.val := fun e' => hj (by rw [← hoi, e', hoat])
          exact ⟨show i < last.val by omega, by rw [hord1]; exact hoi⟩
      · rw [hk1, hrow1]
        by_cases hj : j = id.val
        · rw [iteT hj, iteT hj]; simp
        · rw [iteF hj, iteF hj]; exact hl.keyed j
      · have hi' : i < last.val := hi
        rw [hks, iteT hi']; exact h.heap.full i (by omega)
      · rw [hks, iteF (by show ¬ i < last.val; exact Nat.not_lt.mpr hi)]
      · have := par_lt i hi0
        have hi' : i < last.val := hi
        rw [ge_iff, hks, hks, iteT hi', iteT (by omega)]
        exact h.heap.order i (by omega) hi0
    · rename_i hne
      have hne' : at1.val ≠ last.val := fun e => hne (by scalar_tac)
      step as ⟨moved, hmoved⟩
      have hmv : moved.val = ordAt r last.val := by rw [hmoved, ordAt_eq _ _ (by omega)]
      have hml := (hl.fwd last.val (by omega))
      have hml1 := hml.1
      step as ⟨_z, back2, _hz, hback2⟩
      step as ⟨_w, back3, _hw, hback3⟩
      subst hback2 hback3
      set r1 : fictionet_network.heap.Ranked K := ⟨r.order.set at1 moved, last,
        (r.rows.set id none).set moved (some at1), r.keys.set id none⟩ with hr1
      have hk1 : ∀ j, keyOf r1 j = if j = id.val then none else keyOf r j := hkey
      have hmid : moved.val ≠ id.val := fun e => hne' (hl.inj hat1 (by omega) (by rw [hoat, ← hmv, e]))
      have hrow1 : ∀ j, rowOf r1 j = if j = moved.val then some at1.val
          else if j = id.val then none else rowOf r j := by
        intro j
        show ((((r.rows.set id none).set moved (some at1)).val[j]?).getD none).map (·.val) = _
        simp only [alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set, List.getElem?_set]
        by_cases h1 : j = moved.val
        · subst h1; simp [show moved.val < r.rows.val.length by omega]
        · by_cases h2 : j = id.val
          · subst h2; simp [Ne.symm h1, show id.val < r.rows.val.length by omega]; exact h1
          · simp [Ne.symm h1, Ne.symm h2, h1, h2, rowOf]
      have hord1 : ∀ i, ordAt r1 i = if i = at1.val then moved.val else ordAt r i := by
        intro i
        show (((r.order.set at1 moved).val[i]?).map (·.val)).getD 0 = _
        rw [alloc.vec.Vec.set_val_eq]; exact ordAt_set r at1.val moved (by omega) i
      have hlinks : Links r1 n := by
        refine ⟨by simp [r1, hrl], by simp [r1, hkl], by simp [r1]; omega,
          by have := hl.cap; simpa [r1] using this, fun i hi => ?_,
          fun j i e => ?_, fun j => ?_⟩
        · have hi' : i < last.val := hi
          rw [hord1, hrow1]
          by_cases hia : i = at1.val
          · rw [iteT hia, iteT rfl, hia]; exact ⟨by omega, rfl⟩
          · rw [iteF hia]
            have h1 : ordAt r i ≠ moved.val := fun e => by
              have := hl.inj (show i < r.len.val by omega) (show last.val < r.len.val by omega)
                (by rw [e, hmv]); omega
            have h2 : ordAt r i ≠ id.val := fun e => hia (hl.inj (by omega) hat1 (by rw [e, hoat]))
            rw [iteF h1, iteF h2]; exact hl.fwd i (by omega)
        · rw [hrow1] at e
          show i < last.val ∧ _
          by_cases h1 : j = moved.val
          · rw [iteT h1] at e; cases e
            exact ⟨by omega, by rw [hord1, iteT rfl, h1]⟩
          · rw [iteF h1] at e
            by_cases h2 : j = id.val
            · rw [iteT h2] at e; cases e
            · rw [iteF h2] at e
              obtain ⟨hi, hoi⟩ := hl.bwd j i e
              have hil : i ≠ last.val := fun e' => h1 (by rw [← hoi, e', hmv])
              have hia : i ≠ at1.val := fun e' => h2 (by rw [← hoi, e', hoat])
              exact ⟨by omega, by rw [hord1, iteF hia]; exact hoi⟩
        · rw [hk1, hrow1]
          by_cases h1 : j = moved.val
          · rw [iteT h1, iteF (by rw [h1]; exact hmid), h1, hl.keyed, hmv, hml.2]; rfl
          · rw [iteF h1]
            by_cases h2 : j = id.val
            · rw [iteT h2, iteT h2]; simp
            · rw [iteF h2, iteF h2]; exact hl.keyed j
      obtain ⟨km, hkm⟩ := hl.key (show last.val < r.len.val by omega)
      have hhole : HoleInv lt (ks r1) r1.len.val at1.val := by
        apply hole_of_change o h.heap (show last.val ≤ r.len.val by omega) (by rw [ks_length]) (by
          show at1.val < last.val; omega) km
        · intro i hi
          have hi' : i < last.val := hi
          rw [get_ks, show r1.len = last from rfl, iteT hi', hord1, hk1]
          by_cases hia : i = at1.val
          · rw [iteT hia, iteT hia, iteF hmid, hmv, hkm]
          · have h2 : ordAt r i ≠ id.val := fun e => hia (hl.inj (by omega) hat1 (by rw [e, hoat]))
            rw [iteF hia, iteF hia, iteF h2, get_ks, iteT (show i < r.len.val by omega)]
        · intro i hi
          rw [get_ks, iteF (by show ¬ i < last.val; exact Nat.not_lt.mpr hi)]
      apply WP.spec_mono (up_down_spec copy inst lt o hp n r1 at1 hlinks hhole)
      intro z ⟨z1, _, z3⟩
      exact ⟨z1, fun j => (z3 j).trans (hk1 j)⟩

/-! ## The order of `u128` keys -/

/-- Earlier first, the order of the network's due times and window edges. -/
def u128Lt (a b : U128) : Bool := decide (a.val < b.val)

theorem u128_pure : PureB fictionet_network.U128.Insts.Fictionet_networkHeapBefore u128Lt := by
  intro a b
  simp [fictionet_network.U128.Insts.Fictionet_networkHeapBefore.before, u128Lt]

theorem u128_order : Order u128Lt := by
  refine ⟨fun a => by simp [u128Lt], fun a b c h1 h2 => ?_, fun a b c h1 h2 => ?_⟩ <;>
    simp only [u128Lt, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at * <;> omega

#print axioms u128_pure
#print axioms u128_order
#print axioms earlier_spec
#print axioms exchange_spec
#print axioms down_spec
#print axioms up_down_spec
#print axioms least_spec
#print axioms set_spec
#print axioms clear_spec

end NetRanked
