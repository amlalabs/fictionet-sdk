import FictionetEngineDhcp

/-! # What the server's effect files share

The server's effect lemmas (`Effect/Server/<module>/<Function>.lean`) read a
translated body with these: a bind that answered (`bind_ok_iff`), a check
that answered `true` through a guard (`guard_true`, `guard_false`,
`ite_false_true`, `ite_true_false`), a slice read in bounds (`index_ok`),
the next index (`next`), and the three shapes of the server's scans: every
row passes (`all_loop`, `all_loop_eq`), some row passes (`any_loop`), and
the first row that passes (`find_loop`, read as `FirstAt`). Nothing here
names a translated function. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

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

/-- A check that passes only when `m` answers `true` and then `r` does. -/
theorem guard_true {m r : Result Bool} :
    Aeneas.Std.bind m (fun b => if b then r else ok false) = ok true ↔ m = ok true ∧ r = ok true := by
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
    Aeneas.Std.bind m (fun b => if b then ok false else r) = ok true ↔ m = ok false ∧ r = ok true := by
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
    Aeneas.Std.bind m (fun s => Aeneas.Std.bind (k s) (fun b => if b then r else ok false)) = ok true ↔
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

end DhcpServerEffect
