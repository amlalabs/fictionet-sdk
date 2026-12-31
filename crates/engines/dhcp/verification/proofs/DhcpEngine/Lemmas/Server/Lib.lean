import FictionetEngineDhcp

/-! # What the server's effect files share

The server's effect lemmas (`Effect/Server/<module>/<Function>.lean`) read a
translated body with these: a bind that answered (`bind_ok_iff`), a pair a
bind answered (`bind_pair`, `bind_pair_ok_iff`), a check
that answered `true` through a guard (`guard_true`, `guard_false`,
`ite_false_true`, `ite_true_false`), a slice read in bounds (`index_ok`),
the next index (`next`), and the three shapes of the server's scans: every
row passes (`all_loop`, `all_loop_eq`), some row passes (`any_loop`), and
the first row that passes (`find_loop`, read as `FirstAt`); and a scan that
answers for the first row a check refuses (`Scans`). Nothing here
names a translated function. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem ok_inj {α : Type _} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  rw [ok.injEq] at h
  exact h

theorem bind_ok_iff {α β : Type _} {x : Result α} {f : α → Result β} {v : β} :
    Aeneas.Std.bind x f = ok v ↔ ∃ a, x = ok a ∧ f a = ok v := by
  constructor
  · intro h
    cases hx : x with
    | ret a => rw [hx, bind_ok] at h; exact ⟨a, rfl, h⟩
    | vis e k =>
      rw [hx, bind_vis] at h
      have h1 : (ok v : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hx, bind_div] at h
      have h1 : (ok v : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨a, rfl, h⟩
    rw [bind_ok, h]

/-- A pair a computation returns, taken apart. -/
theorem bind_pair {α β γ : Type} (x : Result (α × β)) (a : α) (b : β) (f : α → β → Result γ)
    (hx : x = ok (a, b)) : (do let (u, v) ← x; f u v) = f a b := by
  rw [hx, bind_ok]
  rfl

/-- A pair a computation answers, taken apart, for an `ok` answer. -/
theorem bind_pair_ok_iff {α β γ : Type} {x : Result (α × β)} {f : α → β → Result γ} {r : γ} :
    (do let (u, v) ← x; f u v) = ok r ↔ ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  rw [bind_ok_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hx, h⟩
    exact ⟨a, b, hx, h⟩
  · rintro ⟨a, b, hx, h⟩
    exact ⟨(a, b), hx, h⟩

/-- A check that passes only when `m` answers `true` and then `r` does. -/
theorem guard_true {m r : Result Bool} :
    Aeneas.Std.bind m (fun b => if b then r else ok false) = ok true ↔ m = ok true ∧ r = ok true :=
        by
  rw [bind_ok_iff]
  constructor
  · rintro ⟨b, hm, h⟩
    cases b
    · simp at h
    · exact ⟨hm, by simpa using h⟩
  · rintro ⟨hm, hr⟩
    exact ⟨true, hm, by simpa using hr⟩

/-- A check that passes only when `m` answers `false` and then `r` passes. -/
theorem guard_false {m r : Result Bool} :
    Aeneas.Std.bind m (fun b => if b then ok false else r) = ok true ↔ m = ok false ∧ r = ok true :=
        by
  rw [bind_ok_iff]
  constructor
  · rintro ⟨b, hm, h⟩
    cases b
    · exact ⟨hm, by simpa using h⟩
    · simp at h
  · rintro ⟨hm, hr⟩
    exact ⟨false, hm, by simpa using hr⟩

/-- A value read, then checked through a guard. -/
theorem bind_guard_true {α : Type} {m : Result α} {k : α → Result Bool} {r : Result Bool} :
    Aeneas.Std.bind m (fun s => Aeneas.Std.bind (k s) (fun b => if b then r else ok false)) = ok
        true ↔
      (∃ s, m = ok s ∧ k s = ok true) ∧ r = ok true := by
  rw [bind_ok_iff]
  constructor
  · rintro ⟨s, hm, h⟩
    rw [guard_true] at h
    exact ⟨⟨s, hm, h.1⟩, h.2⟩
  · rintro ⟨⟨s, hm, hk⟩, hr⟩
    exact ⟨s, hm, guard_true.2 ⟨hk, hr⟩⟩

theorem ite_false_true {c : Prop} {_ : Decidable c} {r : Result Bool} :
    (if c then ok false else r) = ok true ↔ ¬ c ∧ r = ok true := by
  by_cases hc : c <;> simp [hc]

theorem ite_true_false {c : Prop} {_ : Decidable c} {r : Result Bool} :
    (if c then r else ok false) = ok true ↔ c ∧ r = ok true := by
  by_cases hc : c <;> simp [hc]

/-- A slice read in bounds. -/
theorem index_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

theorem len_lt {T : Type} (s : Slice T) (i : Usize) : i < Slice.len s ↔ i.val < s.val.length := by
  show i.val < (Slice.len s).val ↔ _
  rw [Slice.len_val]

theorem len_le {T : Type} (s : Slice T) (i : Usize) : Slice.len s ≤ i ↔ s.val.length ≤ i.val := by
  show (Slice.len s).val ≤ i.val ↔ _
  rw [Slice.len_val]

/-- The index after `i`. -/
theorem next (i : Usize) (h : i.val < Usize.max) :
    ∃ z : Usize, i + 1#usize = ok z ∧ z.val = i.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- A row number below a slice's length, as an index. -/
theorem usize_of {α : Type} (s : Slice α) (k : Nat) (h : k < s.val.length) :
    ∃ u : Usize, u.val = k := by
  have := s.property
  exact ⟨UScalar.ofNatCore k (by scalar_tac), UScalar.ofNatCore_val_eq _⟩

/-! ## Every row passes -/

/-- A scan that answers `true` when every row from `i` passes and `false`
at the first that does not: it answers `true` exactly when every row from
`i` meets `P`. -/
theorem all_loop (n : Nat) (hn : n ≤ Usize.max) (L : Usize → Result Bool)
    (P : (j : Nat) → j < n → Prop)
    (step : ∀ (i z : Usize) (hi : i.val < n), i + 1#usize = ok z →
      (L i = ok true ↔ P i.val hi ∧ L z = ok true))
    (stop : ∀ i : Usize, n ≤ i.val → L i = ok true) (i : Usize) :
    L i = ok true ↔ ∀ j (hj : j < n), i.val ≤ j → P j hj := by
  suffices key : ∀ k (i : Usize), n - i.val = k →
      (L i = ok true ↔ ∀ j (hj : j < n), i.val ≤ j → P j hj) from key _ i rfl
  intro k
  induction k with
  | zero =>
    intro i hk
    simp only [stop i (by omega), true_iff]
    intro j hj hij
    omega
  | succ k ih =>
    intro i hk
    have hi : i.val < n := by omega
    obtain ⟨z, hz, hzv⟩ := next i (by omega)
    rw [step i z hi hz, ih z (by omega)]
    constructor
    · rintro ⟨hp, hall⟩ j hj hij
      by_cases he : j = i.val
      · subst he
        exact hp
      · exact hall j hj (by omega)
    · intro hall
      exact ⟨hall i.val hi (Nat.le_refl _), fun j hj hzj => hall j hj (by omega)⟩

/-- A scan of `rows` from `i` that answers `false` at the first row `p`
fails, else `true`: it answers whether every row from `i` passes. -/
theorem all_loop_eq {α : Type} (rows : List α) (hn : rows.length ≤ Usize.max) (p : α → Bool)
    (L : Usize → Result Bool)
    (step : ∀ (i z : Usize) (hi : i.val < rows.length), i + 1#usize = ok z →
      L i = if p rows[i.val] then L z else ok false)
    (stop : ∀ i : Usize, rows.length ≤ i.val → L i = ok true) (i : Usize) :
    L i = ok ((rows.drop i.val).all p) := by
  suffices key : ∀ k (i : Usize), rows.length - i.val = k →
      L i = ok ((rows.drop i.val).all p) from key _ i rfl
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [stop i (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i hk
    have hi : i.val < rows.length := by omega
    obtain ⟨z, hz, hzv⟩ := next i (by omega)
    rw [step i z hi hz, List.drop_eq_getElem_cons hi, List.all_cons]
    cases hp : p rows[i.val]
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      rw [ih z (by omega), hzv]

/-! ## Some row passes -/

/-- A scan of `rows` from `i` that answers `true` at the first row `p`
passes, else `false`: it answers whether some row from `i` passes. -/
theorem any_loop {α : Type} (rows : List α) (hn : rows.length ≤ Usize.max) (p : α → Bool)
    (L : Usize → Result Bool)
    (step : ∀ (i z : Usize) (hi : i.val < rows.length), i + 1#usize = ok z →
      L i = if p rows[i.val] then ok true else L z)
    (stop : ∀ i : Usize, rows.length ≤ i.val → L i = ok false) (i : Usize) :
    L i = ok ((rows.drop i.val).any p) := by
  suffices key : ∀ k (i : Usize), rows.length - i.val = k →
      L i = ok ((rows.drop i.val).any p) from key _ i rfl
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [stop i (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i hk
    have hi : i.val < rows.length := by omega
    obtain ⟨z, hz, hzv⟩ := next i (by omega)
    rw [step i z hi hz, List.drop_eq_getElem_cons hi, List.any_cons]
    cases hp : p rows[i.val]
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      rw [ih z (by omega), hzv]
    · simp

/-! ## The first row that passes -/

/-- The first row of `rows` from `i` that passes `p`, or `none` when no row
from `i` passes. -/
inductive FirstAt {α : Type} (rows : List α) (p : α → Bool) (i : Nat) : Option Usize → Prop
  | none (miss : ∀ j (hj : j < rows.length), i ≤ j → p rows[j] = false) : FirstAt rows p i none
  | some {k : Usize} (lo : i ≤ k.val) (hk : k.val < rows.length) (hit : p rows[k.val] = true)
      (miss : ∀ j (hj : j < rows.length), i ≤ j → j < k.val → p rows[j] = false) :
      FirstAt rows p i (some k)

/-- There is one first row. -/
theorem FirstAt.unique {α : Type} {rows : List α} {p : α → Bool} {i : Nat} {r r' : Option Usize}
    (h : FirstAt rows p i r) (h' : FirstAt rows p i r') : r = r' := by
  cases h with
  | none miss =>
    cases h' with
    | none _ => rfl
    | some lo hk hit _ =>
      have := miss _ hk lo
      rw [hit] at this
      cases this
  | @some k lo hk hit miss =>
    cases h' with
    | none miss' =>
      have := miss' _ hk lo
      rw [hit] at this
      cases this
    | @some k' lo' hk' hit' miss' =>
      congr 1
      apply UScalar.eq_of_val_eq
      rcases Nat.lt_trichotomy k.val k'.val with h1 | h1 | h1
      · have := miss' _ hk lo h1
        rw [hit] at this
        cases this
      · exact h1
      · have := miss _ hk' lo' h1
        rw [hit'] at this
        cases this

/-- A scan of `rows` from `i` that answers the first row `p` passes. -/
theorem find_loop {α : Type} (rows : List α) (hn : rows.length ≤ Usize.max) (p : α → Bool)
    (L : Usize → Result (Option Usize))
    (step : ∀ (i z : Usize) (hi : i.val < rows.length), i + 1#usize = ok z →
      L i = if p rows[i.val] then ok (some i) else L z)
    (stop : ∀ i : Usize, rows.length ≤ i.val → L i = ok none) (i : Usize) :
    ∃ r, L i = ok r ∧ FirstAt rows p i.val r := by
  suffices key : ∀ k (i : Usize), rows.length - i.val = k →
      ∃ r, L i = ok r ∧ FirstAt rows p i.val r from key _ i rfl
  intro k
  induction k with
  | zero =>
    intro i hk
    exact ⟨none, stop i (by omega), .none fun j hj hij => by omega⟩
  | succ k ih =>
    intro i hk
    have hi : i.val < rows.length := by omega
    obtain ⟨z, hz, hzv⟩ := next i (by omega)
    rw [step i z hi hz]
    cases hp : p rows[i.val]
    · obtain ⟨r, hr, hf⟩ := ih z (by omega)
      refine ⟨r, by simpa using hr, ?_⟩
      cases hf with
      | none miss =>
        refine .none fun j hj hij => ?_
        by_cases he : j = i.val
        · subst he
          exact hp
        · exact miss j hj (by omega)
      | some lo hk hit miss =>
        refine .some (by omega) hk hit fun j hj hij hjk => ?_
        by_cases he : j = i.val
        · subst he
          exact hp
        · exact miss j hj (by omega) hjk
    · exact ⟨some i, by simp, .some (Nat.le_refl _) hi hp fun j hj hij hjk => by omega⟩

/-- The row a first-row search finds is in bounds. -/
theorem FirstAt.lt {α : Type} {rows : List α} {p : α → Bool} {i : Nat} {k : Usize}
    (h : FirstAt rows p i (Option.some k)) : k.val < rows.length := by
  cases h with
  | some _ hk _ _ => exact hk

/-- A first-row search from row 0 finds what `List.find?` finds. -/
theorem FirstAt.find {α : Type} {rows : List α} {p : α → Bool} {r : Option Usize}
    (h : FirstAt rows p 0 r) : (r.bind fun j => rows[j.val]?) = rows.find? p := by
  cases h with
  | none miss =>
    change Option.none = rows.find? p
    rw [eq_comm, List.find?_eq_none]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp [miss j hj (Nat.zero_le _)]
  | @some k lo hk hit miss =>
    change rows[k.val]? = rows.find? p
    rw [List.getElem?_eq_getElem hk, eq_comm, List.find?_eq_some_iff_getElem]
    refine ⟨hit, k.val, hk, ?_⟩
    exact ⟨rfl, fun j hj => by simp [miss j (by omega) (Nat.zero_le _) hj]⟩

/-- A scan that answers its first row, read both ways. -/
theorem find_iff {α : Type} {rows : List α} {p : α → Bool} {i : Nat} {m : Result (Option Usize)}
    (h : ∃ r, m = ok r ∧ FirstAt rows p i r) (r : Option Usize) :
    m = ok r ↔ FirstAt rows p i r := by
  obtain ⟨r0, hm, hf⟩ := h
  rw [hm]
  constructor
  · intro he
    rw [ok.injEq] at he
    subst he
    exact hf
  · intro hr
    rw [hf.unique hr]

/-- Two tests that agree on every row find the same first row. -/
theorem FirstAt.congr {α : Type} {rows : List α} {p q : α → Bool} {i : Nat} {r : Option Usize}
    (hpq : ∀ x ∈ rows, p x = q x) (h : FirstAt rows p i r) : FirstAt rows q i r := by
  cases h with
  | none miss =>
    exact .none fun j hj hij => by rw [← hpq _ (List.getElem_mem hj)]; exact miss j hj hij
  | some lo hk hit miss =>
    refine .some lo hk (by rw [← hpq _ (List.getElem_mem hk)]; exact hit) fun j hj hij hjk => ?_
    rw [← hpq _ (List.getElem_mem hj)]
    exact miss j hj hij hjk

/-! ## The first of the first `n` rows -/

/-- A scan of the first `n` rows of `rows` (`n` at most their number) from
`i`, answering the first row `p` passes. -/
theorem find_loop_below {α : Type} (rows : List α) (n : Nat) (hn : n ≤ rows.length)
    (hmax : rows.length ≤ Usize.max) (p : α → Bool) (L : Usize → Result (Option Usize))
    (step : ∀ (i z : Usize) (hi : i.val < n), i + 1#usize = ok z →
      L i = if p (rows[i.val]'(by omega)) then ok (some i) else L z)
    (stop : ∀ i : Usize, n ≤ i.val → L i = ok none) (i : Usize) :
    ∃ r, L i = ok r ∧ FirstAt (rows.take n) p i.val r :=
  find_loop (rows.take n) (by rw [List.length_take]; omega) p L
    (fun i z hi hz => by
      rw [List.length_take] at hi
      rw [step i z (by omega) hz]
      simp only [List.getElem_take])
    (fun i hi => stop i (by rw [List.length_take] at hi; omega)) i

/-- A first-row search of the first `n` rows finding none, read on the rows. -/
theorem FirstAt.take_none {α : Type} {rows : List α} {n : Nat} {p : α → Bool} {i : Nat}
    (h : FirstAt (rows.take n) p i Option.none) (hn : n ≤ rows.length) :
    ∀ j (hj : j < n), i ≤ j → p (rows[j]'(by omega)) = false := by
  cases h with
  | none miss =>
    intro j hj hij
    have := miss j (by rw [List.length_take]; omega) hij
    simpa only [List.getElem_take] using this

/-- A first-row search of the first `n` rows finding row `k`, read on the rows. -/
theorem FirstAt.take_some {α : Type} {rows : List α} {n : Nat} {p : α → Bool} {i : Nat}
    {k : Usize} (h : FirstAt (rows.take n) p i (Option.some k)) (hn : n ≤ rows.length) :
    ∃ hk : k.val < n, i ≤ k.val ∧ p (rows[k.val]'(by omega)) = true ∧
      ∀ j (hj : j < k.val), i ≤ j → p (rows[j]'(by omega)) = false := by
  cases h with
  | some lo hk hit miss =>
    rw [List.length_take] at hk
    refine ⟨by omega, lo, by simpa only [List.getElem_take] using hit, fun j hj hij => ?_⟩
    have := miss j (by rw [List.length_take]; omega) hij hj
    simpa only [List.getElem_take] using this

/-! ## The first row whose check answers `true` -/

/-- The first of the first `n` rows of `rows` from `i` whose check `c`
answers `true`, every row before it answering `false`; `none` when every
such row answers `false`. -/
inductive FirstOk {α : Type} (rows : List α) (n : Nat) (c : α → Result Bool) (i : Nat) :
    Option Usize → Prop
  | none (miss : ∀ j, j < n → ∀ hr : j < rows.length, i ≤ j → c rows[j] = ok false) :
      FirstOk rows n c i none
  | some {k : Usize} (lo : i ≤ k.val) (hk : k.val < n) (hr : k.val < rows.length)
      (hit : c rows[k.val] = ok true)
      (miss : ∀ j, j < n → ∀ hr : j < rows.length, i ≤ j → j < k.val → c rows[j] = ok false) :
      FirstOk rows n c i (some k)

/-- A scan of the first `n` rows from `i` that answers the first row whose
check answers `true`: it answers `r` exactly when `r` is that row. -/
theorem find_ok_loop {α : Type} (rows : List α) (n : Nat) (hn : n ≤ rows.length)
    (hmax : rows.length ≤ Usize.max) (c : α → Result Bool) (L : Usize → Result (Option Usize))
    (step : ∀ (i z : Usize) (hi : i.val < n), i + 1#usize = ok z →
      L i = Aeneas.Std.bind (c (rows[i.val]'(by omega))) (fun b => if b then ok (some i) else L z))
    (stop : ∀ i : Usize, n ≤ i.val → L i = ok none) (i : Usize) (r : Option Usize) :
    L i = ok r ↔ FirstOk rows n c i.val r := by
  suffices key : ∀ k (i : Usize), n - i.val = k →
      ∀ r, (L i = ok r ↔ FirstOk rows n c i.val r) from key _ i rfl r
  intro k
  induction k with
  | zero =>
    intro i hk r
    rw [stop i (by omega)]
    constructor
    · intro h
      rw [ok.injEq] at h
      subst h
      exact .none fun j hj _ hij => by omega
    · intro h
      cases h with
      | none _ => rfl
      | some lo hk' _ _ _ => omega
  | succ k ih =>
    intro i hk r
    have hi : i.val < n := by omega
    obtain ⟨z, hz, hzv⟩ := next i (by omega)
    rw [step i z hi hz, bind_ok_iff]
    constructor
    · rintro ⟨b, hb, h⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [ih z (by omega), hzv] at h
        cases h with
        | none miss =>
          refine .none fun j hj hr hij => ?_
          by_cases he : j = i.val
          · subst he
            exact hb
          · exact miss j hj hr (by omega)
        | some lo hk' hr hit miss =>
          refine .some (by omega) hk' hr hit fun j hj hr' hij hjk => ?_
          by_cases he : j = i.val
          · subst he
            exact hb
          · exact miss j hj hr' (by omega) hjk
      · simp only [↓reduceIte, ok.injEq] at h
        subst h
        exact .some (Nat.le_refl _) hi (by omega) hb fun j _ _ hij hjk => by omega
    · intro h
      cases h with
      | none miss =>
        refine ⟨false, miss i.val hi (by omega) (Nat.le_refl _), ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih z (by omega), hzv]
        exact .none fun j hj hr hij => miss j hj hr (by omega)
      | @some k lo hk' hr hit miss =>
        by_cases he : k.val = i.val
        · have hki : k = i := UScalar.eq_of_val_eq he
          subst hki
          exact ⟨true, hit, by simp⟩
        · refine ⟨false, miss i.val hi (by omega) (Nat.le_refl _) (by omega), ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih z (by omega), hzv]
          exact .some (by omega) hk' hr hit fun j hj hr' hij hjk => miss j hj hr' (by omega) hjk

/-- On rows whose check answers `p`, the first row whose check answers
`true` is the first row `p` passes. -/
theorem FirstOk.firstAt {α : Type} {rows : List α} {n : Nat} {c : α → Result Bool}
    {p : α → Bool} {i : Nat} {r : Option Usize} (hn : n ≤ rows.length)
    (hc : ∀ j (hj : j < n), c (rows[j]'(by omega)) = ok (p (rows[j]'(by omega))))
    (h : FirstOk rows n c i r) : FirstAt (rows.take n) p i r := by
  cases h with
  | none miss =>
    refine .none fun j hj hij => ?_
    rw [List.length_take] at hj
    have h1 := miss j (by omega) (by omega) hij
    rw [hc j (by omega)] at h1
    simpa only [List.getElem_take] using ok_inj h1
  | some lo hk hr hit miss =>
    refine .some lo (by rw [List.length_take]; omega) ?_ fun j hj hij hjk => ?_
    · rw [hc _ hk] at hit
      simpa only [List.getElem_take] using ok_inj hit
    · rw [List.length_take] at hj
      have h1 := miss j (by omega) (by omega) hij hjk
      rw [hc j (by omega)] at h1
      simpa only [List.getElem_take] using ok_inj h1

/-- On rows whose check answers `p`, the first row `p` passes is the first
row whose check answers `true`. -/
theorem FirstAt.firstOk {α : Type} {rows : List α} {n : Nat} {c : α → Result Bool}
    {p : α → Bool} {i : Nat} {r : Option Usize} (hn : n ≤ rows.length)
    (hc : ∀ j (hj : j < n), c (rows[j]'(by omega)) = ok (p (rows[j]'(by omega))))
    (h : FirstAt (rows.take n) p i r) : FirstOk rows n c i r := by
  cases h with
  | none miss =>
    refine .none fun j hj hr hij => ?_
    have h1 := miss j (by rw [List.length_take]; omega) hij
    rw [hc j hj]
    simp only [List.getElem_take] at h1
    rw [h1]
  | some lo hk hit miss =>
    rw [List.length_take] at hk
    refine .some lo (by omega) (by omega) ?_ fun j hj hr hij hjk => ?_
    · rw [hc _ (by omega)]
      simp only [List.getElem_take] at hit
      rw [hit]
    · have h1 := miss j (by rw [List.length_take]; omega) hij hjk
      rw [hc j hj]
      simp only [List.getElem_take] at h1
      rw [h1]

/-- Every row has a first row from it that `p` passes, or none. -/
theorem FirstAt.exists {α : Type} (rows : List α) (hn : rows.length ≤ Usize.max) (p : α → Bool)
    (i : Usize) : ∃ r, FirstAt rows p i.val r := by
  suffices key : ∀ k (i : Usize), rows.length - i.val = k → ∃ r, FirstAt rows p i.val r from
    key _ i rfl
  intro k
  induction k with
  | zero =>
    intro i hk
    exact ⟨Option.none, .none fun j hj hij => by omega⟩
  | succ k ih =>
    intro i hk
    have hi : i.val < rows.length := by omega
    obtain ⟨z, -, hzv⟩ := next i (by omega)
    cases hp : p rows[i.val]
    · obtain ⟨r, hf⟩ := ih z (by omega)
      rw [hzv] at hf
      refine ⟨r, ?_⟩
      cases hf with
      | none miss =>
        refine .none fun j hj hij => ?_
        by_cases he : j = i.val
        · subst he
          exact hp
        · exact miss j hj (by omega)
      | some lo hk hit miss =>
        refine .some (by omega) hk hit fun j hj hij hjk => ?_
        by_cases he : j = i.val
        · subst he
          exact hp
        · exact miss j hj (by omega) hjk
    · exact ⟨Option.some i, .some (Nat.le_refl _) hi hp fun j hj hij hjk => by omega⟩

/-- A row below `n` is a row of the first `n`. -/
theorem mem_take_at {α : Type} (l : List α) {n i : Nat} (hi : i < n) (hl : i < l.length) :
    l[i] ∈ l.take n := by
  have h := List.getElem_mem (show i < (l.take n).length by rw [List.length_take]; omega)
  rwa [List.getElem_take] at h

/-! ## The first row a check refuses -/

/-- Why a check refuses, in the words `w` of its caller; none when it does not. -/
def refusal {E R : Type} (w : E → R) (m : Result (core.result.Result Unit E)) :
    Result (Option R) := do
  let r ← m
  match r with
  | .Ok _ => ok none
  | .Err e => ok (some (w e))

theorem refusal_none {E R : Type} {w : E → R} {m : Result (core.result.Result Unit E)} :
    refusal w m = ok none ↔ m = ok (.Ok ()) := by
  cases m with
  | ret r => cases r <;> simp [refusal]
  | _ => simp [refusal]

theorem refusal_some {E R : Type} {w : E → R} {m : Result (core.result.Result Unit E)} {r : R} :
    refusal w m = ok (some r) ↔ ∃ e, m = ok (.Err e) ∧ w e = r := by
  cases m with
  | ret r => cases r <;> simp [refusal]
  | _ => simp [refusal]

theorem refusal_returns {E R : Type} {w : E → R} {m : Result (core.result.Result Unit E)}
    (h : ∃ r, m = ok r) : ∃ o, refusal w m = ok o := by
  obtain ⟨_ | _, rfl⟩ := h
  · exact ⟨none, by simp [refusal]⟩
  · exact ⟨some (w _), by simp [refusal]; rfl⟩

/-- Two continuations of one step that answer alike. -/
theorem bind_same {α β : Type} (m : Result α) {f g : α → Result β} (h : ∀ a, f a = g a) :
    Std.bind m f = Std.bind m g := by
  rw [funext h]

/-- `m` asks `f` of the rows below `n` in turn and answers what it says of the first it does
not pass, or `pass`. -/
structure Scans {R : Type} (n : Nat) (f : (i : Usize) → i.val < n → Result (Option R)) (pass : R)
    (m : Result R) : Prop where
  reads : ∀ r, m = ok r → (r = pass ∧ ∀ i hi, f i hi = ok none) ∨ ∃ i hi, f i hi = ok (some r)
  returns : (∀ i hi, (∀ j hj, j.val < i.val → f j hj = ok none) → ∃ o, f i hi = ok o) →
    ∃ r, m = ok r

/-- A scan that passed passed every row. -/
theorem Scans.passed {R : Type} {n : Nat} {f : (i : Usize) → i.val < n → Result (Option R)}
    {pass : R} {m : Result R} (h : Scans n f pass m) (run : m = ok pass)
    (never : ∀ i hi, f i hi ≠ ok (some pass)) (i : Usize) (hi : i.val < n) : f i hi = ok none := by
  rcases h.reads _ run with ⟨-, all⟩ | ⟨j, hj, some_⟩
  · exact all i hi
  · exact absurd some_ (never j hj)

/-- A scan passes when every row does. -/
theorem Scans.passes {R : Type} {n : Nat} {f : (i : Usize) → i.val < n → Result (Option R)}
    {pass : R} {m : Result R} (h : Scans n f pass m) (rows : ∀ i hi, f i hi = ok none) :
    m = ok pass := by
  obtain ⟨r, run⟩ := h.returns fun i hi _ => ⟨_, rows i hi⟩
  rcases h.reads _ run with ⟨rfl, -⟩ | ⟨i, hi, some_⟩
  · exact run
  · simp [rows i hi] at some_

/-- The loops that are such scans. -/
theorem scans {R : Type} {n : Nat} (hn : n ≤ Usize.max) {pass : R}
    {f : (i : Usize) → i.val < n → Result (Option R)} (L : Usize → Result R)
    (step : ∀ (i z : Usize) (hi : i.val < n), i + 1#usize = ok z →
      L i = do
        let o ← f i hi
        match o with
        | none => L z
        | some r => ok r)
    (stop : ∀ i : Usize, n ≤ i.val → L i = ok pass) : Scans n f pass (L 0#usize) := by
  suffices key : ∀ k (i : Usize), n - i.val = k →
      (∀ r, L i = ok r → (r = pass ∧ ∀ j hj, i.val ≤ j.val → f j hj = ok none) ∨
        ∃ j hj, f j hj = ok (some r)) ∧
      ((∀ i hi, (∀ j hj, j.val < i.val → f j hj = ok none) → ∃ o, f i hi = ok o) →
        (∀ j hj, j.val < i.val → f j hj = ok none) → ∃ r, L i = ok r) by
    obtain ⟨h1, h2⟩ := key _ 0#usize rfl
    exact ⟨fun r hr => (h1 r hr).imp_left fun h => ⟨h.1, fun j hj => h.2 j hj (by simp)⟩,
      fun rows => h2 rows fun j _ before => by simp at before⟩
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [stop i (by omega)]
    exact ⟨fun r hr => .inl ⟨(ok_inj hr).symm, fun j hj hij => by omega⟩, fun _ _ => ⟨_, rfl⟩⟩
  | succ k ih =>
    intro i hk
    have hi : i.val < n := by omega
    obtain ⟨z, hz, hzv⟩ := next i (by omega)
    obtain ⟨h1, h2⟩ := ih z (by omega)
    rw [step i z hi hz]
    refine ⟨fun r hr => ?_, fun hf before => ?_⟩
    · obtain ⟨o, ho, hr⟩ := bind_ok_iff.1 hr
      cases o with
      | none =>
        refine (h1 r hr).imp_left fun h => ⟨h.1, fun j hj hij => ?_⟩
        by_cases he : j = i
        · subst he
          exact ho
        · exact h.2 j hj (by have : j.val ≠ i.val := fun h => he (UScalar.eq_of_val_eq h); omega)
      | some r' =>
        cases ok_inj hr
        exact .inr ⟨i, hi, ho⟩
    · obtain ⟨o, ho⟩ := hf i hi before
      rw [ho, bind_ok]
      cases o with
      | none =>
        refine h2 hf fun j hj past => ?_
        by_cases same : j.val = i.val
        · obtain rfl := UScalar.eq_of_val_eq same
          exact ho
        · exact before j hj (by omega)
      | some r => exact ⟨r, rfl⟩

end DhcpServerEffect
