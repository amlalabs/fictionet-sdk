import FictionetEngineHttp3
import Table

/-! # Stream rows in the spec's order

Theorems about the translation of `engines/http3/src/rows.rs`, one per
function. `Holds r xs` says the rows `r` hold the list `xs` of (identity,
value) pairs in order. It has two parts:
- `Slots r xs`: the first `xs.length` entries of `order` name the slots of
  the live rows, and `order` names each slot at most once, so a slot taken
  from the free part never holds a live row.
- `Indexed r xs`: the first `xs.length` entries of `keys` ascend strictly,
  `places k` is the position in `xs` of the row whose identity is key `k`,
  and every position has a key. So the identities in `xs` are distinct, and
  `find` (a binary search over `keys`) gives the one position holding an
  identity. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3

set_option linter.unusedSimpArgs false

namespace Http3Rows

variable {V : Type} {N : Usize}

/-- The value of entry `i` of a list of machine integers, 0 past its end. -/
def sv {ty : UScalarTy} (l : List (UScalar ty)) (i : Nat) : Nat := ((l[i]?).map (·.val)).getD 0

def Slots (r : rows.Rows V N) (xs : List (U64 × V)) : Prop :=
  r.live.val = xs.length ∧ xs.length ≤ N.val ∧
  (∀ (i j : Nat) (x : Usize), r.order.val[i]? = some x → r.order.val[j]? = some x → i = j) ∧
  (∀ (i : Nat) (x : Usize), r.order.val[i]? = some x → x.val < N.val) ∧
  ∀ (k : Nat) (hk : k < xs.length), ∃ x : Usize, r.order.val[k]? = some x ∧
    r.ids.val[x.val]? = some xs[k].1 ∧ r.values.val[x.val]? = some xs[k].2

def Indexed (r : rows.Rows V N) (xs : List (U64 × V)) : Prop :=
  (∀ i j, i < j → j < xs.length → sv r.keys.val i < sv r.keys.val j) ∧
  (∀ k, k < xs.length → (xs[sv r.places.val k]?).map (·.1.val) = some (sv r.keys.val k)) ∧
  (∀ p, p < xs.length → ∃ k, k < xs.length ∧ sv r.places.val k = p)

def Holds (r : rows.Rows V N) (xs : List (U64 × V)) : Prop := Slots r xs ∧ Indexed r xs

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

theorem sv_get {ty : UScalarTy} {l : List (UScalar ty)} {i : Nat} (h : i < l.length) :
    sv l i = (l[i]).val := by
  simp [sv, List.getElem?_eq_getElem h]

theorem sv_of {ty : UScalarTy} {l : List (UScalar ty)} {i : Nat} {x : UScalar ty}
    (h : l[i]? = some x) : sv l i = x.val := by
  simp [sv, h]

theorem sv_set {ty : UScalarTy} (l : List (UScalar ty)) (i j : Nat) (x : UScalar ty) :
    sv (l.set i x) j = if i = j ∧ i < l.length then x.val else sv l j := by
  unfold sv
  by_cases e : i = j
  · subst e
    by_cases hl : i < l.length
    · simp [List.getElem?_set_self hl, hl]
    · simp [hl, List.getElem?_eq_none (show l.length ≤ i by omega)]
  · rw [List.getElem?_set_ne e]; simp [e]

/-- An array entry below the length, read, is the value `sv` names. -/
theorem index_sv {ty : UScalarTy} {n : Usize} (v : Array (UScalar ty) n) (i : Usize)
    (h : i.val < n.val) : ∃ x, Array.index_usize v i = ok x ∧ x.val = sv v.val i := by
  have hl : i.val < v.val.length := by rw [v.property]; exact h
  exact ⟨_, index_ok _ _ _ (List.getElem?_eq_getElem hl), (sv_get hl).symm⟩

theorem u_beq {ty : UScalarTy} (a b : UScalar ty) : (a == b) = decide (a.val = b.val) := by
  by_cases h : a.val = b.val
  · have : a = b := UScalar.eq_of_val_eq h
    subst this; simp
  · have : a ≠ b := fun e => h (by rw [e])
    simp [h, this]

theorem length_of (r : rows.Rows V N) (xs : List (U64 × V)) (h : Holds r xs) :
    xs.length ≤ N.val := h.1.2.1

/-- Two keys below the live count with one value are one key. -/
theorem key_inj (r : rows.Rows V N) (xs : List (U64 × V)) (h : Indexed r xs) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (e : sv r.keys.val i = sv r.keys.val j) : i = j := by
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := h.1 i j c hj; omega
  · exact c
  · have := h.1 j i c hi; omega

/-- The row at position `p` has key `k` exactly when `places k = p`. -/
theorem fst_of_place (r : rows.Rows V N) (xs : List (U64 × V)) (h : Indexed r xs) {k : Nat}
    (hk : k < xs.length) : ∃ hp : sv r.places.val k < xs.length,
      (xs[sv r.places.val k]).1.val = sv r.keys.val k := by
  have e := h.2.1 k hk
  cases hx : xs[sv r.places.val k]? with
  | none => rw [hx] at e; cases e
  | some x =>
    have hp := get_lt hx
    refine ⟨hp, ?_⟩
    rw [hx] at e
    simp only [Option.map_some, Option.some.injEq] at e
    rw [List.getElem?_eq_getElem hp] at hx
    rw [Option.some.inj hx]; exact e

/-- Every position's identity is some key's. -/
theorem key_of_pos (r : rows.Rows V N) (xs : List (U64 × V)) (h : Indexed r xs) {p : Nat}
    (hp : p < xs.length) : ∃ k, k < xs.length ∧ sv r.places.val k = p ∧
      (xs[p]).1.val = sv r.keys.val k := by
  obtain ⟨k, hk, e⟩ := h.2.2 p hp
  obtain ⟨_, hx⟩ := fst_of_place r xs h hk
  refine ⟨k, hk, e, ?_⟩
  subst e; exact hx

/-- The identities in a held list are distinct. -/
theorem fst_inj (r : rows.Rows V N) (xs : List (U64 × V)) (h : Indexed r xs) {p q : Nat}
    (hp : p < xs.length) (hq : q < xs.length) (e : (xs[p]).1.val = (xs[q]).1.val) : p = q := by
  obtain ⟨k, hk, hkp, hkx⟩ := key_of_pos r xs h hp
  obtain ⟨l, hl, hlq, hlx⟩ := key_of_pos r xs h hq
  have : k = l := key_inj r xs h hk hl (by omega)
  subst this; omega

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
  refine ⟨_, rfl, ⟨rfl, by simp, ?_, ?_, fun k hk => by simp at hk⟩,
    fun i j _ hj => by simp at hj, fun k hk => by simp at hk, fun p hp => by simp at hp⟩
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
  obtain ⟨x, hx, hi, _⟩ := h.1.2.2.2.2 k.val hk
  unfold rows.Rows.id
  rw [index_ok _ _ _ hx, bind_ok, index_ok _ _ _ hi]

theorem get_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (k : Usize) (hk : k.val < xs.length) :
    rows.Rows.get inst r k = ok xs[k.val].2 := by
  obtain ⟨x, hx, _, hv⟩ := h.1.2.2.2.2 k.val hk
  unfold rows.Rows.get
  rw [index_ok _ _ _ hx, bind_ok, index_ok _ _ _ hv]

/-- Replacing a value keeps every identity. -/
theorem fst_set (xs : List (U64 × V)) (k : Nat) (hk : k < xs.length) (v : V) (p : Nat) :
    ((xs.set k (xs[k].1, v))[p]?).map (·.1.val) = (xs[p]?).map (·.1.val) := by
  rw [List.getElem?_set]
  by_cases e : k = p
  · subst e; simp [hk, List.getElem?_eq_getElem hk]
  · simp [e]

theorem set_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (k : Usize) (hk : k.val < xs.length) (v : V) :
    ∃ r', rows.Rows.set inst r k v = ok r' ∧ Holds r' (xs.set k.val (xs[k.val].1, v)) := by
  obtain ⟨⟨hlive, hle, hinj, hbound, hrows⟩, sorted, fwd, bwd⟩ := h
  obtain ⟨x, hx, _, _⟩ := hrows k.val hk
  unfold rows.Rows.set
  rw [index_ok _ _ _ hx, bind_ok, update_ok _ _ _ (hbound _ _ hx), bind_ok]
  refine ⟨_, rfl, ⟨by simpa using hlive, by simpa using hle, hinj, hbound, fun j hj => ?_⟩,
    fun i j hij hj => sorted i j hij (by simpa using hj),
    fun k' hk' => by rw [fst_set xs k.val hk v]; exact fwd k' (by simpa using hk'),
    fun p hp => by simpa using bwd p (by simpa using hp)⟩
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

/-- The binary search of `lower_bound`: between `low` and `high` lies the
first of the `L` sorted keys not below `id`. -/
theorem lower_bound_loop_spec (keys : Array U64 N) (L : Nat) (hL : L ≤ N.val)
    (sorted : ∀ i j, i < j → j < L → sv keys.val i < sv keys.val j) (id : U64) :
    ∀ (n : Nat) (low high : Usize), high.val - low.val ≤ n → low.val ≤ high.val → high.val ≤ L →
      (∀ i, i < low.val → sv keys.val i < id.val) →
      (∀ i, high.val ≤ i → i < L → id.val ≤ sv keys.val i) →
      ∃ k : Usize, rows.Rows.lower_bound_loop keys id low high = ok k ∧ k.val ≤ L ∧
        (∀ i, i < k.val → sv keys.val i < id.val) ∧
        (∀ i, k.val ≤ i → i < L → id.val ≤ sv keys.val i) := by
  intro n
  induction n with
  | zero =>
    intro low high hn hlh hhL hlow hhigh
    rw [rows.Rows.lower_bound_loop]
    have hn' : ¬ low < high := by intro c; have := (UScalar.lt_equiv _ _).mp c; omega
    simp only [hn', ↓reduceIte]
    exact ⟨low, rfl, by omega, hlow, fun i hi hiL => hhigh i (by omega) hiL⟩
  | succ n ih =>
    intro low high hn hlh hhL hlow hhigh
    rw [rows.Rows.lower_bound_loop]
    by_cases hc : low.val < high.val
    · have hc' : low < high := (UScalar.lt_equiv _ _).mpr hc
      simp only [hc', ↓reduceIte]
      obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec
        (Usize.sub_spec (x := high) (y := low) (by omega))
      obtain ⟨h2, hh2, hh2v⟩ := UScalar.div_spec d (y := 2#usize) (by simp)
      have two : (2#usize : Usize).val = 2 := rfl
      rw [two] at hh2v
      obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := low) (y := h2) (by scalar_tac))
      have hmlt : m.val < high.val := by omega
      obtain ⟨km, hkm, hkmv⟩ := index_sv keys m (by omega)
      simp only [hd, hh2, hm, hkm, bind_ok]
      by_cases hlt : km < id
      · simp only [hlt, ↓reduceIte]
        have hlt' : km.val < id.val := (UScalar.lt_equiv _ _).mp hlt
        obtain ⟨m1, hm1, hm1v⟩ := TableProofs.ok_of_spec
          (Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac))
        have one : (1#usize : Usize).val = 1 := rfl
        rw [one] at hm1v
        simp only [hm1, bind_ok]
        refine ih m1 high (by omega) (by omega) hhL (fun i hi => ?_) hhigh
        by_cases him : i < low.val
        · exact hlow i him
        · rcases Nat.lt_or_ge i m.val with c | c
          · have := sorted i m.val c (by omega); omega
          · have : i = m.val := by omega
            subst this; omega
      · simp only [hlt, ↓reduceIte]
        have hge : id.val ≤ km.val := by
          have : ¬ km.val < id.val := fun c => hlt ((UScalar.lt_equiv _ _).mpr c)
          omega
        refine ih low m (by omega) (by omega) (by omega) hlow (fun i hi hiL => ?_)
        by_cases hih : high.val ≤ i
        · exact hhigh i hih hiL
        · rcases Nat.lt_or_ge m.val i with c | c
          · have := sorted m.val i c hiL; omega
          · have : i = m.val := by omega
            subst this; omega
    · have hc' : ¬ low < high := fun c => hc ((UScalar.lt_equiv _ _).mp c)
      simp only [hc', ↓reduceIte]
      exact ⟨low, rfl, by omega, hlow, fun i hi hiL => hhigh i (by omega) hiL⟩

theorem lower_bound_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (id : U64) :
    ∃ k : Usize, rows.Rows.lower_bound inst r id = ok k ∧ k.val ≤ xs.length ∧
      (∀ i, i < k.val → sv r.keys.val i < id.val) ∧
      (∀ i, k.val ≤ i → i < xs.length → id.val ≤ sv r.keys.val i) := by
  unfold rows.Rows.lower_bound
  have hl := h.1.1
  exact lower_bound_loop_spec r.keys xs.length h.1.2.1 h.2.1 id _ 0#usize r.live le_rfl
    (by simp) (by rw [hl]) (fun i hi => by simp at hi) (fun i hi hiL => by omega)

/-- The only position holding `id` is the first. -/
theorem findIdx_eq (xs : List (U64 × V)) (id : U64) (p : Nat)
    (hp : (xs[p]?).map (·.1.val) = some id.val)
    (uniq : ∀ q (hq : q < xs.length), (xs[q]).1.val = id.val → q = p) :
    xs.findIdx? (fun e => e.1 == id) = some p := by
  have hpl : p < xs.length := by
    cases h : xs[p]? with
    | none => rw [h] at hp; cases hp
    | some _ => exact get_lt h
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hpl, ?_, fun j hj => ?_⟩
  · rw [List.getElem?_eq_getElem hpl] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    rw [u_beq]; simp [hp]
  · rw [u_beq]; simp only [decide_eq_true_eq]
    intro e; have := uniq j (by omega) e; omega

/-- `find` names the first position holding `id`; the identities are
distinct, so it is the only one. -/
theorem find_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (id : U64) :
    ∃ o, rows.Rows.find inst r id = ok o ∧ o.map (·.val) = xs.findIdx? (fun p => p.1 == id) := by
  obtain ⟨k, hk, hkL, hbelow, habove⟩ := lower_bound_spec inst r xs h id
  unfold rows.Rows.find
  simp only [hk, bind_ok]
  have hlive := h.1.1
  have hN := h.1.2.1
  have hidx := h.2
  -- No position holds `id` unless key `k` is `id`.
  have none_of : (∀ q (hq : q < xs.length), (xs[q]).1.val ≠ id.val) →
      xs.findIdx? (fun p => p.1 == id) = none := by
    intro hne
    rw [List.findIdx?_eq_none_iff]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hp
    simp [u_beq, hne q hq]
  by_cases hkl : k.val < xs.length
  · have hk' : k < r.live := (UScalar.lt_equiv _ _).mpr (by rw [hlive]; exact hkl)
    obtain ⟨key, hkey, hkeyv⟩ := index_sv r.keys k (by omega)
    simp only [hk', ↓reduceIte, hkey, bind_ok]
    by_cases he : key = id
    · simp only [he, ↓reduceIte]
      obtain ⟨pl, hpl, hplv⟩ := index_sv r.places k (by omega)
      simp only [hpl, bind_ok]
      refine ⟨_, rfl, ?_⟩
      rw [Option.map_some, hplv, eq_comm]
      obtain ⟨hp, hpx⟩ := fst_of_place r xs hidx hkl
      apply findIdx_eq
      · rw [hidx.2.1 k.val hkl, ← hkeyv, he]
      · intro q hq e
        exact fst_inj r xs hidx hq hp (by rw [e, hpx, ← hkeyv, he])
    · simp only [he, ↓reduceIte]
      refine ⟨none, rfl, (none_of fun q hq e => ?_).symm⟩
      obtain ⟨l, hl, _, hlx⟩ := key_of_pos r xs hidx hq
      rcases Nat.lt_or_ge l k.val with c | c
      · have := hbelow l c; omega
      · rcases Nat.lt_or_ge k.val l with c' | c'
        · have h1 := hidx.1 k.val l c' hl
          have h2 := habove k.val le_rfl hkl
          omega
        · have : l = k.val := by omega
          subst this
          exact he (UScalar.eq_of_val_eq (by omega))
  · have hk' : ¬ k < r.live := fun c => hkl (by have := (UScalar.lt_equiv _ _).mp c; omega)
    simp only [hk', ↓reduceIte]
    refine ⟨none, rfl, (none_of fun q hq e => ?_).symm⟩
    obtain ⟨l, hl, _, hlx⟩ := key_of_pos r xs hidx hq
    have := hbelow l (by omega)
    omega

/-- What `shift_down_loop` leaves: entries `next .. live - 2` move down
one place; everything else stays. -/
def shifted {T : Type} (o : List T) (next live : Nat) (i : Nat) : Option T :=
  if next ≤ i ∧ i + 1 < live then o[i + 1]? else o[i]?

theorem shift_loop_spec {T : Type} (live : Usize) (hlive : live.val ≤ N.val) :
    ∀ (k : Nat) (order : Array T N) (next : Usize), live.val - next.val = k →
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

/-- `shift_down` from `at` below `live`. -/
theorem shift_down_spec {T : Type} (inst : core.marker.Copy T) (items : Array T N)
    (at_ live : Usize) (hlive : live.val ≤ N.val) (hat : at_.val < live.val) :
    ∃ res, rows.shift_down inst items at_ live = ok res ∧
      ∀ i, res.val[i]? = shifted items.val at_.val live.val i := by
  unfold rows.shift_down
  exact shift_loop_spec live hlive _ items at_ rfl hat

/-- What `shift_up_loop` leaves: entries `at .. next - 1` move up one
place; everything else stays. -/
def raised {T : Type} (o : List T) (at_ next : Nat) (i : Nat) : Option T :=
  if at_ < i ∧ i ≤ next then o[i - 1]? else o[i]?

theorem shift_up_loop_spec {T : Type} (at_ : Usize) :
    ∀ (k : Nat) (items : Array T N) (next : Usize), next.val - at_.val = k →
      next.val < N.val →
      ∃ res, rows.shift_up_loop items at_ next = ok res ∧
        ∀ i, res.val[i]? = raised items.val at_.val next.val i := by
  intro k
  induction k with
  | zero =>
    intro items next hk hlt
    rw [rows.shift_up_loop]
    have hn : ¬ next > at_ := by intro c; have := (UScalar.lt_equiv _ _).mp c; omega
    simp only [hn, ↓reduceIte]
    refine ⟨items, rfl, fun i => ?_⟩
    unfold raised; split
    · omega
    · rfl
  | succ k ih =>
    intro items next hk hlt
    rw [rows.shift_up_loop]
    have hgt : next > at_ := (UScalar.lt_equiv _ _).mpr (by omega)
    simp only [hgt, ↓reduceIte]
    obtain ⟨p, hp, hpv, -⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := next) (y := 1#usize) (by have : (1#usize : Usize).val = 1 := rfl; omega))
    have h1 : (1#usize : Usize).val = 1 := rfl
    rw [h1] at hpv
    have hil : items.val.length = N.val := items.property
    have hpl : p.val < items.val.length := by omega
    simp only [hp, bind_ok, index_ok _ _ _ (List.getElem?_eq_getElem hpl),
      update_ok _ _ _ hlt]
    obtain ⟨res, hres, hv⟩ := ih (items.set next items.val[p.val]) p (by omega) (by omega)
    refine ⟨res, hres, fun i => ?_⟩
    rw [hv i]
    unfold raised
    simp only [Array.set_val_eq]
    by_cases hi : i = next.val
    · subst hi
      rw [ite_eq_right (by omega), ite_eq_left (by omega),
        List.getElem?_set_self (show next.val < items.val.length by omega), ← hpv,
        List.getElem?_eq_getElem hpl]
    · rw [List.getElem?_set_ne (Ne.symm hi)]
      by_cases h2 : at_.val < i ∧ i ≤ p.val
      · have h3 : at_.val < i ∧ i ≤ next.val := by omega
        have hi1 : i - 1 ≠ next.val := by omega
        rw [ite_eq_left h2, ite_eq_left h3, List.getElem?_set_ne (Ne.symm hi1)]
      · by_cases h3 : at_.val < i ∧ i ≤ next.val
        · omega
        · rw [ite_eq_right h2, ite_eq_right h3]

/-- `shift_up` from `at` to `live`, `live` below `N`. -/
theorem shift_up_spec {T : Type} (inst : core.marker.Copy T) (items : Array T N)
    (at_ live : Usize) (hlive : live.val < N.val) :
    ∃ res, rows.shift_up inst items at_ live = ok res ∧
      ∀ i, res.val[i]? = raised items.val at_.val live.val i := by
  unfold rows.shift_up
  exact shift_up_loop_spec at_ _ items live rfl hlive

/-- The loop of `renumber`: from `next` on, the positions above `at` drop
by one. -/
theorem renumber_loop_spec (at_ live : Usize) (hlive : live.val ≤ N.val) :
    ∀ (k : Nat) (places : Array Usize N) (next : Usize), live.val - next.val = k →
      next.val ≤ live.val →
      ∃ res, rows.renumber_loop places at_ live next = ok res ∧
        ∀ i, sv res.val i = if next.val ≤ i ∧ i < live.val then
          (if at_.val < sv places.val i then sv places.val i - 1 else sv places.val i)
          else sv places.val i := by
  intro k
  induction k with
  | zero =>
    intro places next hk hle
    rw [rows.renumber_loop]
    have hn : ¬ next < live := by intro c; have := (UScalar.lt_equiv _ _).mp c; omega
    simp only [hn, ↓reduceIte]
    refine ⟨places, rfl, fun i => ?_⟩
    split
    · omega
    · rfl
  | succ k ih =>
    intro places next hk hle
    rw [rows.renumber_loop]
    have hlt : next < live := (UScalar.lt_equiv _ _).mpr (by omega)
    simp only [hlt, ↓reduceIte]
    obtain ⟨pl, hpl, hplv⟩ := index_sv places next (by omega)
    simp only [hpl, bind_ok]
    obtain ⟨n1, hn1, hn1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    rw [h1] at hn1v
    have hpll : places.val.length = N.val := places.property
    by_cases hgt : pl > at_
    · have hgt' : at_.val < pl.val := (UScalar.lt_equiv _ _).mp hgt
      simp only [hgt, ↓reduceIte]
      obtain ⟨q, hq, hqv, -⟩ := TableProofs.ok_of_spec
        (Usize.sub_spec (x := pl) (y := 1#usize) (by rw [h1]; omega))
      rw [h1] at hqv
      simp only [hq, bind_ok, update_ok _ _ _ (show next.val < N.val by omega), hn1]
      obtain ⟨res, hres, hv⟩ := ih (places.set next q) n1 (by omega) (by omega)
      refine ⟨res, hres, fun i => ?_⟩
      rw [hv i]
      by_cases hi : i = next.val
      · subst hi
        have hs : sv (places.set next q).val next.val = q.val := by
          rw [Array.set_val_eq, sv_set, ite_eq_left ⟨rfl, by omega⟩]
        rw [ite_eq_right (show ¬ (n1.val ≤ next.val ∧ next.val < live.val) by omega), hs,
          ite_eq_left (show next.val ≤ next.val ∧ next.val < live.val by omega), ← hplv, ite_eq_left hgt']
        exact hqv
      · have hs : sv (places.set next q).val i = sv places.val i := by
          rw [Array.set_val_eq, sv_set, ite_eq_right (fun c => hi c.1.symm)]
        rw [hs]
        by_cases h3 : next.val ≤ i ∧ i < live.val
        · rw [ite_eq_left (show n1.val ≤ i ∧ i < live.val by omega), ite_eq_left h3]
        · rw [ite_eq_right (show ¬ (n1.val ≤ i ∧ i < live.val) by omega), ite_eq_right h3]
    · have hgt' : ¬ at_.val < pl.val := fun c => hgt ((UScalar.lt_equiv _ _).mpr c)
      simp only [hgt, ↓reduceIte, hn1, bind_ok]
      obtain ⟨res, hres, hv⟩ := ih places n1 (by omega) (by omega)
      refine ⟨res, hres, fun i => ?_⟩
      rw [hv i]
      by_cases hi : i = next.val
      · subst hi
        rw [ite_eq_right (show ¬ (n1.val ≤ next.val ∧ next.val < live.val) by omega),
          ite_eq_left (show next.val ≤ next.val ∧ next.val < live.val by omega), ← hplv, ite_eq_right hgt']
      · by_cases h3 : next.val ≤ i ∧ i < live.val
        · rw [ite_eq_left (show n1.val ≤ i ∧ i < live.val by omega), ite_eq_left h3]
        · rw [ite_eq_right (show ¬ (n1.val ≤ i ∧ i < live.val) by omega), ite_eq_right h3]

theorem renumber_spec (places : Array Usize N) (at_ live : Usize) (hlive : live.val ≤ N.val) :
    ∃ res, rows.renumber places at_ live = ok res ∧
      ∀ i, sv res.val i = if i < live.val then
        (if at_.val < sv places.val i then sv places.val i - 1 else sv places.val i)
        else sv places.val i := by
  unfold rows.renumber
  obtain ⟨res, hres, hv⟩ := renumber_loop_spec at_ live hlive _ places 0#usize rfl (by simp)
  refine ⟨res, hres, fun i => ?_⟩
  rw [hv i]
  have z : (0#usize : Usize).val = 0 := rfl
  simp [z]

theorem sv_raised {ty : UScalarTy} (o : List (UScalar ty)) (res : List (UScalar ty)) (at_ next : Nat)
    (hv : ∀ i, res[i]? = raised o at_ next i) (i : Nat) :
    sv res i = if at_ < i ∧ i ≤ next then sv o (i - 1) else sv o i := by
  unfold sv; rw [hv i]; unfold raised; split <;> rfl

theorem sv_shifted {ty : UScalarTy} (o : List (UScalar ty)) (res : List (UScalar ty)) (next live : Nat)
    (hv : ∀ i, res[i]? = shifted o next live i) (i : Nat) :
    sv res i = if next ≤ i ∧ i + 1 < live then sv o (i + 1) else sv o i := by
  unfold sv; rw [hv i]; unfold shifted; split <;> rfl

/-- The slots after `push`, as before the index: the row goes into the
first free slot. -/
theorem push_slots (r : rows.Rows V N) (xs : List (U64 × V)) (h : Slots r xs) (id : U64) (v : V)
    (slot : Usize) (hslot : r.order.val[r.live.val]? = some slot) (r' : rows.Rows V N)
    (horder : r'.order = r.order) (hids : r'.ids = r.ids.set slot id)
    (hvalues : r'.values = r.values.set slot v) (hl1 : r'.live.val = r.live.val + 1) :
    Slots r' (xs ++ [(id, v)]) := by
  obtain ⟨hlive, hle, hinj, hbound, hrows⟩ := h
  unfold Slots
  rw [horder, hids, hvalues, hl1]
  have hsb := hbound _ _ hslot
  have hil : slot.val < r.ids.val.length := by rw [r.ids.property]; exact hsb
  have hvl : slot.val < r.values.val.length := by rw [r.values.property]; exact hsb
  have hol : r.order.val.length = N.val := r.order.property
  have hlt : r.live.val < N.val := by have := get_lt hslot; omega
  refine ⟨by simp [hlive], by simp; omega, hinj, hbound, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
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

/-- `push` of an identity no live row holds, with room: the row goes after
every live row. -/
theorem push_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (id : U64) (v : V) (room : xs.length < N.val)
    (fresh : id.val ∉ xs.map (·.1.val)) :
    ∃ r', rows.Rows.push inst r id v = ok (true, r') ∧ Holds r' (xs ++ [(id, v)]) := by
  have hslots := h.1
  obtain ⟨hlive, hle, hinj, hbound, hrows⟩ := h.1
  obtain ⟨k, hk, hkL, hbelow, habove⟩ := lower_bound_spec inst r xs h id
  have hidx := h.2
  obtain ⟨sorted, fwd, bwd⟩ := h.2
  unfold rows.Rows.push
  have hn : ¬ r.live ≥ N := by
    intro hc; have := (UScalar.le_equiv _ _).mp hc; omega
  have hol : r.order.val.length = N.val := r.order.property
  have hlt : r.live.val < r.order.val.length := by omega
  obtain ⟨slot, hslot⟩ : ∃ slot, r.order.val[r.live.val]? = some slot :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  have hsb := hbound _ _ hslot
  simp only [hn, ↓reduceIte, index_ok _ _ _ hslot, bind_ok, update_ok _ _ _ hsb]
  simp only [rows.Rows.lower_bound] at hk ⊢
  rw [hk, bind_ok]
  have hLN : r.live.val < N.val := by omega
  obtain ⟨a2, ha2, hv2⟩ := shift_up_spec core.marker.CopyU64 r.keys k r.live hLN
  obtain ⟨a3, ha3, hv3⟩ := shift_up_spec core.marker.CopyUsize r.places k r.live hLN
  have hkN : k.val < N.val := by omega
  simp only [ha2, ha3, bind_ok, update_ok _ _ _ hkN]
  obtain ⟨l1, hl1, hl1v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := r.live) (y := 1#usize) (by scalar_tac))
  have h1 : (1#usize : Usize).val = 1 := rfl
  rw [h1] at hl1v
  simp only [hl1, bind_ok]
  refine ⟨_, rfl, push_slots r xs hslots id v slot hslot _ rfl rfl rfl hl1v, ?_⟩
  unfold Indexed
  -- The index after the insertion at `k`.
  have hk2 : ∀ i, sv (a2.set k id).val i =
      if i = k.val then id.val else if k.val < i ∧ i ≤ xs.length then sv r.keys.val (i - 1)
      else sv r.keys.val i := by
    intro i
    rw [Array.set_val_eq, sv_set, sv_raised _ _ _ _ hv2 i, hlive]
    have : k.val < a2.val.length := by rw [a2.property]; exact hkN
    by_cases e : i = k.val
    · subst e; rw [ite_eq_left ⟨rfl, this⟩, ite_eq_left rfl]
    · have e' : ¬ (k.val = i ∧ k.val < a2.val.length) := fun c => e c.1.symm
      simp only [e', e, ↓reduceIte]
  have hp3 : ∀ i, sv (a3.set k r.live).val i =
      if i = k.val then xs.length else if k.val < i ∧ i ≤ xs.length then sv r.places.val (i - 1)
      else sv r.places.val i := by
    intro i
    rw [Array.set_val_eq, sv_set, sv_raised _ _ _ _ hv3 i, hlive]
    have : k.val < a3.val.length := by rw [a3.property]; exact hkN
    by_cases e : i = k.val
    · subst e; rw [ite_eq_left ⟨rfl, this⟩, ite_eq_left rfl]
    · have e' : ¬ (k.val = i ∧ k.val < a3.val.length) := fun c => e c.1.symm
      simp only [e', e, ↓reduceIte]
  -- Every live key from `k` on is above `id`.
  have hgt : ∀ i, k.val ≤ i → i < xs.length → id.val < sv r.keys.val i := by
    intro i hi hiL
    have := habove i hi hiL
    obtain ⟨hp, hpx⟩ := fst_of_place r xs hidx hiL
    have hne : (xs[sv r.places.val i]).1.val ≠ id.val := by
      intro e; apply fresh
      exact List.mem_map.mpr ⟨_, List.getElem_mem hp, e⟩
    omega
  simp only [List.length_append, List.length_singleton]
  refine ⟨fun i j hij hj => ?_, fun i hi => ?_, fun p hp => ?_⟩
  · show sv (a2.set k id).val i < sv (a2.set k id).val j
    rw [hk2 i, hk2 j]
    by_cases ei : i = k.val
    · have ej : ¬ j = k.val := by omega
      simp only [ei, ej, ↓reduceIte, true_and, show k.val < j by omega, show j ≤ xs.length by omega]
      exact hgt (j - 1) (by omega) (by omega)
    · by_cases ej : j = k.val
      · simp only [ei, ej, ↓reduceIte]
        have : ¬ (k.val < i ∧ i ≤ xs.length) := by omega
        simp only [this, ↓reduceIte]
        exact hbelow i (by omega)
      · simp only [ei, ej, ↓reduceIte]
        by_cases ci : k.val < i
        · simp only [ci, true_and, show i ≤ xs.length by omega, ↓reduceIte,
            show k.val < j by omega, show j ≤ xs.length by omega]
          exact sorted (i - 1) (j - 1) (by omega) (by omega)
        · simp only [ci, false_and, ↓reduceIte]
          by_cases cj : k.val < j
          · simp only [cj, true_and, show j ≤ xs.length by omega, ↓reduceIte]
            have a := hbelow i (by omega)
            have b := hgt (j - 1) (by omega) (by omega)
            omega
          · simp only [cj, false_and, ↓reduceIte]
            exact sorted i j hij (by omega)
  · show ((xs ++ [(id, v)])[sv (a3.set k r.live).val i]?).map (·.1.val) = some (sv (a2.set k id).val i)
    rw [hk2 i, hp3 i]
    by_cases ei : i = k.val
    · simp [ei]
    · simp only [ei, ↓reduceIte]
      have src : ∀ j, j < xs.length → ((xs ++ [(id, v)])[sv r.places.val j]?).map (·.1.val) =
          some (sv r.keys.val j) := by
        intro j hj
        obtain ⟨hp, _⟩ := fst_of_place r xs hidx hj
        rw [List.getElem?_append_left hp]; exact fwd j hj
      by_cases ci : k.val < i ∧ i ≤ xs.length
      · simp only [ci, ↓reduceIte]; exact src (i - 1) (by omega)
      · simp only [ci, ↓reduceIte]; exact src i (by omega)
  · show ∃ i, i < xs.length + 1 ∧ sv (a3.set k r.live).val i = p
    by_cases ep : p = xs.length
    · exact ⟨k.val, by omega, by rw [hp3]; simp [ep]⟩
    · obtain ⟨k0, hk0, hk0p⟩ := bwd p (by omega)
      by_cases c : k0 < k.val
      · refine ⟨k0, by omega, ?_⟩
        rw [hp3]
        rw [ite_eq_right (show ¬ k0 = k.val by omega),
          ite_eq_right (show ¬ (k.val < k0 ∧ k0 ≤ xs.length) by omega), hk0p]
      · refine ⟨k0 + 1, by omega, ?_⟩
        rw [hp3, ite_eq_right (show ¬ k0 + 1 = k.val by omega),
          ite_eq_left (show k.val < k0 + 1 ∧ k0 + 1 ≤ xs.length by omega), Nat.add_sub_cancel, hk0p]

/-- A full table refuses the row and nothing changes. -/
theorem push_full_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (id : U64) (v : V) (full : N.val ≤ xs.length) :
    rows.Rows.push inst r id v = ok (false, r) := by
  unfold rows.Rows.push
  have hn : r.live ≥ N := (UScalar.le_equiv _ _).mpr (by rw [h.1.1]; exact full)
  simp [hn]

/-- `push` on both sides: it takes a row whose identity no live row holds
exactly when the table has room, and a refusal changes nothing. -/
theorem push_iff (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (id : U64) (v : V) (fresh : id.val ∉ xs.map (·.1.val)) :
    ∃ took r', rows.Rows.push inst r id v = ok (took, r') ∧ (took = decide (xs.length < N.val)) ∧
      Holds r' (if took then xs ++ [(id, v)] else xs) := by
  by_cases room : xs.length < N.val
  · obtain ⟨r', hr', hh⟩ := push_spec inst r xs h id v room fresh
    exact ⟨true, r', hr', by simp [room], by simpa using hh⟩
  · exact ⟨false, r, push_full_spec inst r xs h id v (by omega), by simp [room], by simpa using h⟩

/-- The slots after `remove`, as before the index. -/
theorem remove_slots (r : rows.Rows V N) (xs : List (U64 × V)) (h : Slots r xs) (k : Usize)
    (hk : k.val < xs.length) (x : Usize) (hx : r.order.val[k.val]? = some x) (res : Array Usize N)
    (hv : ∀ i, res.val[i]? = shifted r.order.val k.val r.live.val i) (l1 : Usize)
    (hl1v : l1.val = r.live.val - 1) (r' : rows.Rows V N) (horder : r'.order = res.set l1 x)
    (hids : r'.ids = r.ids) (hvalues : r'.values = r.values) (hlive' : r'.live = l1) :
    Slots r' (xs.eraseIdx k.val) := by
  obtain ⟨hlive, hle, hinj, hbound, hrows⟩ := h
  unfold Slots
  rw [horder, hids, hvalues, hlive']
  have hol : r.order.val.length = N.val := r.order.property
  have hl1N : l1.val < N.val := by omega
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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

/-- The identity at a position of `xs.eraseIdx at`. -/
theorem erase_fst (xs : List (U64 × V)) (at_ : Nat) (q : Nat) :
    ((xs.eraseIdx at_)[q]?).map (·.1.val) =
      (xs[if q < at_ then q else q + 1]?).map (·.1.val) := by
  rw [List.getElem?_eraseIdx]
  split <;> rfl

theorem remove_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (k : Usize) (hk : k.val < xs.length) :
    ∃ r', rows.Rows.remove inst r k = ok r' ∧ Holds r' (xs.eraseIdx k.val) := by
  have hslots := h.1
  obtain ⟨hlive, hle, hinj, hbound, hrows⟩ := h.1
  have hidx := h.2
  obtain ⟨sorted, fwd, bwd⟩ := h.2
  unfold rows.Rows.remove
  have hn : ¬ k ≥ r.live := by intro hc; have := (UScalar.le_equiv _ _).mp hc; omega
  obtain ⟨x, hx, hxi, _⟩ := hrows k.val hk
  have hol : r.order.val.length = N.val := r.order.property
  simp only [hn, ↓reduceIte, index_ok _ _ _ hx, bind_ok, index_ok _ _ _ hxi]
  obtain ⟨key, hkey, hkL, hbelow, habove⟩ := lower_bound_spec inst r xs h xs[k.val].1
  rw [hkey, bind_ok]
  -- The key of the removed row is `key`.
  obtain ⟨k0, hk0, hk0p, hk0x⟩ := key_of_pos r xs hidx hk
  have hk0 : k0 = key.val := by
    rcases Nat.lt_trichotomy k0 key.val with c | c | c
    · have := hbelow k0 c; omega
    · exact c
    · have a := sorted key.val k0 c hk0
      have b := habove key.val le_rfl (by omega)
      omega
  subst hk0
  have hLN : r.live.val ≤ N.val := by omega
  have hkeyL : key.val < r.live.val := by omega
  obtain ⟨a, ha, hva⟩ := shift_down_spec core.marker.CopyU64 r.keys key r.live hLN hkeyL
  obtain ⟨a1, ha1, hva1⟩ := shift_down_spec core.marker.CopyUsize r.places key r.live hLN hkeyL
  obtain ⟨l1, hl1, hl1v, -⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := r.live) (y := 1#usize) (by have : (1#usize : Usize).val = 1 := rfl; omega))
  have h1 : (1#usize : Usize).val = 1 := rfl
  rw [h1] at hl1v
  obtain ⟨a2, ha2, hva2⟩ := renumber_spec a1 k l1 (by omega)
  obtain ⟨res, hres, hv⟩ := shift_down_spec core.marker.CopyUsize r.order k r.live hLN (by omega)
  have hl1N : l1.val < N.val := by omega
  simp only [ha, ha1, hl1, ha2, hres, bind_ok, update_ok _ _ _ hl1N]
  refine ⟨_, rfl, remove_slots r xs hslots k hk x hx res hv l1 hl1v _ rfl rfl rfl rfl, ?_⟩
  unfold Indexed
  have hlen : (xs.eraseIdx k.val).length = xs.length - 1 := List.length_eraseIdx_of_lt hk
  have hka : ∀ i, i < xs.length - 1 → sv a.val i =
      sv r.keys.val (if i < key.val then i else i + 1) := by
    intro i hi
    rw [sv_shifted _ _ _ _ hva i]
    split_ifs <;> first | rfl | omega
  have hpa : ∀ i, i < xs.length - 1 → sv a2.val i =
      (let q := sv r.places.val (if i < key.val then i else i + 1)
       if k.val < q then q - 1 else q) := by
    intro i hi
    rw [hva2 i, sv_shifted _ _ _ _ hva1 i]
    have : i < l1.val := by omega
    simp only [this, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  -- The place of a key other than `key` is not the removed position.
  have hne : ∀ j, j < xs.length → j ≠ key.val → sv r.places.val j ≠ k.val := by
    intro j hj hjk e
    obtain ⟨_, hpx⟩ := fst_of_place r xs hidx hj
    have := key_inj r xs hidx hj hk0 (by
      have e1 : sv r.keys.val j = (xs[k.val]).1.val := by
        rw [← hpx]; simp only [e]
      omega)
    exact hjk this
  rw [hlen]
  refine ⟨fun i j hij hj => ?_, fun i hi => ?_, fun p hp => ?_⟩
  · show sv a.val i < sv a.val j
    rw [hka i (by omega), hka j hj]
    split_ifs <;> exact sorted _ _ (by omega) (by omega)
  · show ((xs.eraseIdx k.val)[sv a2.val i]?).map (·.1.val) = some (sv a.val i)
    rw [hpa i hi, hka i hi]
    simp only
    have hsl : (if i < key.val then i else i + 1) < xs.length := by split <;> omega
    have hsk : (if i < key.val then i else i + 1) ≠ key.val := by split <;> omega
    generalize (if i < key.val then i else i + 1) = j at hsl hsk ⊢
    have hq := hne j hsl hsk
    have e := fwd j hsl
    rw [erase_fst xs k.val]
    by_cases c1 : k.val < sv r.places.val j
    · rw [ite_eq_left c1, ite_eq_right (show ¬ (sv r.places.val j - 1 < k.val) by omega),
        show sv r.places.val j - 1 + 1 = sv r.places.val j by omega]
      exact e
    · rw [ite_eq_right c1, ite_eq_left (show sv r.places.val j < k.val by omega)]
      exact e
  · show ∃ i, i < xs.length - 1 ∧ sv a2.val i = p
    have hsp : (if p < k.val then p else p + 1) < xs.length := by split <;> omega
    obtain ⟨k1, hk1, hk1p⟩ := bwd _ hsp
    have hk1k : k1 ≠ key.val := by
      intro e; subst e; rw [hk0p] at hk1p; split at hk1p <;> omega
    refine ⟨if k1 < key.val then k1 else k1 - 1, by split <;> omega, ?_⟩
    rw [hpa _ (by split <;> omega)]
    simp only
    have : (if (if k1 < key.val then k1 else k1 - 1) < key.val then
        (if k1 < key.val then k1 else k1 - 1) else (if k1 < key.val then k1 else k1 - 1) + 1) = k1 := by
      split_ifs <;> omega
    rw [this, hk1p]
    split_ifs <;> omega

/-- A position at or past the live rows: `remove` changes nothing. -/
theorem remove_past_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) (k : Usize) (hk : xs.length ≤ k.val) :
    rows.Rows.remove inst r k = ok r := by
  unfold rows.Rows.remove
  have hn : k ≥ r.live := (UScalar.le_equiv _ _).mpr (by rw [h.1.1]; exact hk)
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
  have hl : xs.length = ys.length := by rw [← hx.1.1, ← hy.1.1]
  apply List.ext_getElem hl
  intro k h1 h2
  obtain ⟨x, hxo, hxi, hxv⟩ := hx.1.2.2.2.2 k h1
  obtain ⟨y, hyo, hyi, hyv⟩ := hy.1.2.2.2.2 k h2
  rw [hxo] at hyo
  cases hyo
  have e1 := hxi.symm.trans hyi
  have e2 := hxv.symm.trans hyv
  simp only [Option.some.injEq] at e1 e2
  exact Prod.ext e1 e2

theorem clear_spec (inst : core.marker.Copy V) (r : rows.Rows V N) (xs : List (U64 × V))
    (h : Holds r xs) : ∃ r', rows.Rows.clear inst r = ok r' ∧ Holds r' [] :=
  ⟨_, rfl, ⟨rfl, by simp, h.1.2.2.1, h.1.2.2.2.1, fun k hk => by simp at hk⟩,
    fun i j _ hj => by simp at hj, fun k hk => by simp at hk, fun p hp => by simp at hp⟩

end Http3Rows
