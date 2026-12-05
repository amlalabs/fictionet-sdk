import FictionetEngineDns

/-! # Walks over the store's rows

The store's lookups walk the indices `i, i + 1, …` below a bound. This file
states such walks once, so each lookup's effect file states only what one
index does.

* `Scan`: a walk that stops at the first index that answers (`hit`), goes
  on past an index that does not (`go`), and answers `miss` past the bound.
  `scan_effect` turns a loop's one-index step into `f i = ok v ↔ Scan … i v`;
  `Scan.first` reads a walk as "the first index that answers, or none".
* `Fold`: a walk that carries a value from index to index (`step`) and
  answers `out` of it past the bound; `fold_effect` is its `scan_effect`. -/

open Aeneas Aeneas.Std Result

namespace DnsEffect.Responder.Store

theorem bind_ok_iff {α β : Type _} {m : Result α} {f : α → Result β} {y : β} :
    (m >>= f) = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_tc_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_tc_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hx, h⟩
    rw [hx]; simp only [bind_tc_ok]; exact h

theorem ok_inj {α : Type _} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  Result.ok_injective h

private theorem spec_ok {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem usize_succ (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := spec_ok (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- The successor of an index below a `Usize` bound. -/
theorem usize_succ_lt (i n : Usize) (h : i.val < n.val) :
    ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 :=
  usize_succ i (by scalar_tac)

theorem ite_yes {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_no {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Two indices with one value are one index. -/
theorem usize_eq {i j : Usize} (h : i.val = j.val) : i = j := by scalar_tac

/-- A walk from index `i` below `n`: it answers `v` at the first index where
`hit` holds, going on past each index where `go` holds, and `miss` past `n`. -/
inductive Scan {α : Type} (n : Nat) (go : Usize → Prop) (hit : Usize → α → Prop) (miss : α) :
    Usize → α → Prop
  | found {i : Usize} {v : α} (lt : i.val < n) (answer : hit i v) : Scan n go hit miss i v
  | next {i i1 : Usize} {v : α} (lt : i.val < n) (pass : go i) (succ : i1.val = i.val + 1)
      (rest : Scan n go hit miss i1 v) : Scan n go hit miss i v
  | done {i : Usize} (ge : n ≤ i.val) : Scan n go hit miss i miss

/-- The effect of a loop that walks as `Scan` says, from what one index does. -/
theorem scan_effect {α : Type} (n : Nat) (go : Usize → Prop) (hit : Usize → α → Prop) (miss : α)
    (f : Usize → Result α)
    (step : ∀ (i : Usize) (v : α), i.val < n →
      (f i = ok v ↔ hit i v ∨ (go i ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ f i1 = ok v)))
    (stop : ∀ i : Usize, n ≤ i.val → f i = ok miss) (i : Usize) (v : α) :
    f i = ok v ↔ Scan n go hit miss i v := by
  have key : ∀ k (i : Usize), n - i.val ≤ k → ∀ v, (f i = ok v ↔ Scan n go hit miss i v) := by
    intro k
    induction k with
    | zero =>
      intro i hk v
      have hge : n ≤ i.val := by omega
      rw [stop i hge]
      constructor
      · intro h; rw [← ok_inj h]; exact Scan.done hge
      · intro hs
        cases hs with
        | found lt _ => omega
        | next lt _ _ _ => omega
        | done _ => rfl
    | succ k ih =>
      intro i hk v
      by_cases hi : i.val < n
      · rw [step i v hi]
        constructor
        · rintro (h | ⟨hg, i1, hi1, hf⟩)
          · exact Scan.found hi h
          · exact Scan.next hi hg hi1 ((ih i1 (by omega) v).mp hf)
        · intro hs
          cases hs with
          | found _ h => exact Or.inl h
          | @next _ i1 _ _ hg hi1 hr => exact Or.inr ⟨hg, i1, hi1, (ih i1 (by omega) v).mpr hr⟩
          | done hge => omega
      · have hge : n ≤ i.val := by omega
        rw [stop i hge]
        constructor
        · intro h; rw [← ok_inj h]; exact Scan.done hge
        · intro hs
          cases hs with
          | found lt _ => omega
          | next lt _ _ _ => omega
          | done _ => rfl
  exact key (n - i.val) i (le_refl _) v

/-- `k` is the first index from `i` that answers, with `v`: every index from
`i` before it goes on. -/
@[mk_iff scanFirstHit_iff]
structure Scan.FirstHit {α : Type} (n : Nat) (go : Usize → Prop) (hit : Usize → α → Prop) (i : Usize)
    (v : α) (k : Usize) : Prop where
  from_i : i.val ≤ k.val
  lt : k.val < n
  passes : ∀ j : Usize, i.val ≤ j.val → j.val < k.val → go j
  answer : hit k v

/-- A walk read whole: the first index from `i` that answers, every index
before it going on; or `miss`, every index from `i` below `n` going on. -/
theorem Scan.firstHit {α : Type} {n : Nat} {go : Usize → Prop} {hit : Usize → α → Prop} {miss : α}
    {i : Usize} {v : α} (hs : Scan n go hit miss i v) :
    (∃ k, Scan.FirstHit n go hit i v k) ∨ (v = miss ∧ ∀ j : Usize, i.val ≤ j.val → j.val < n → go j) := by
  match hs with
  | .found (lt := lt) (answer := answer) =>
    exact Or.inl ⟨i, { from_i := le_refl _, lt := lt, passes := fun j h1 h2 => absurd h2 (by omega),
                       answer := answer }⟩
  | .next (lt := lt) (pass := pass) (succ := succ) (rest := rest) =>
    rcases Scan.firstHit rest with ⟨k, hk⟩ | ⟨hv, hall⟩
    · have hfrom := hk.from_i
      refine Or.inl ⟨k, { from_i := by omega, lt := hk.lt, passes := fun j hj1 hj2 => ?_,
                          answer := hk.answer }⟩
      by_cases hj : j.val = i.val
      · rw [usize_eq hj]; exact pass
      · exact hk.passes j (by omega) hj2
    · refine Or.inr ⟨hv, fun j hj1 hj2 => ?_⟩
      by_cases hj : j.val = i.val
      · rw [usize_eq hj]; exact pass
      · exact hall j (by omega) hj2
  | .done (ge := ge) => exact Or.inr ⟨rfl, fun j h1 h2 => absurd h2 (by omega)⟩

/-- `Scan.firstHit` with the first index's facts as one conjunction (the form
the lookup proofs read). -/
theorem Scan.first {α : Type} {n : Nat} {go : Usize → Prop} {hit : Usize → α → Prop} {miss : α}
    {i : Usize} {v : α} (hs : Scan n go hit miss i v) :
    (∃ k : Usize, i.val ≤ k.val ∧ k.val < n ∧ (∀ j : Usize, i.val ≤ j.val → j.val < k.val → go j) ∧
        hit k v) ∨
      (v = miss ∧ ∀ j : Usize, i.val ≤ j.val → j.val < n → go j) :=
  (Scan.firstHit hs).imp_left fun ⟨k, hk⟩ => ⟨k, (scanFirstHit_iff _ _ _ _ _ _).mp hk⟩

/-- A walk whose every index below `n` from `i` goes on answers `miss`. -/
theorem Scan.of_all {α : Type} {n : Nat} {go : Usize → Prop} {hit : Usize → α → Prop} {miss : α}
    (hn : n ≤ Usize.max) (hall : ∀ j : Usize, j.val < n → go j) :
    ∀ k (i : Usize), n - i.val ≤ k → Scan n go hit miss i miss := by
  intro k
  induction k with
  | zero => intro i hk; exact Scan.done (by omega)
  | succ k ih =>
    intro i hk
    by_cases hi : i.val < n
    · obtain ⟨i1, -, hi1⟩ := usize_succ i (by omega)
      exact Scan.next hi (hall i hi) hi1 (ih i1 (by omega))
    · exact Scan.done (by omega)

/-- A walk that reaches index `k` going on past every index before it
answers what `k` answers. -/
theorem Scan.of_first {α : Type} {n : Nat} {go : Usize → Prop} {hit : Usize → α → Prop} {miss : α}
    {k : Usize} {v : α} (hk : k.val < n) (hv : hit k v)
    (hbefore : ∀ j : Usize, j.val < k.val → go j) :
    ∀ d (i : Usize), k.val - i.val ≤ d → i.val ≤ k.val → Scan n go hit miss i v := by
  intro d
  induction d with
  | zero =>
    intro i hd hi
    have : i = k := usize_eq (by omega)
    rw [this]; exact Scan.found hk hv
  | succ d ih =>
    intro i hd hi
    by_cases he : i.val = k.val
    · rw [usize_eq he]; exact Scan.found hk hv
    · obtain ⟨i1, -, hi1⟩ := usize_succ i (by scalar_tac)
      exact Scan.next (by omega) (hbefore i (by omega)) hi1 (ih i1 (by omega) (by omega))

/-- A walk that carries `acc` from index `i` below `n`: `step` at each index,
then `out acc` past `n`. -/
inductive Fold {σ α : Type} (n : Nat) (step : Usize → σ → σ → Prop) (out : σ → α) :
    Usize → σ → α → Prop
  | next {i i1 : Usize} {acc acc' : σ} {r : α} (lt : i.val < n) (move : step i acc acc')
      (succ : i1.val = i.val + 1) (rest : Fold n step out i1 acc' r) : Fold n step out i acc r
  | done {i : Usize} {acc : σ} (ge : n ≤ i.val) : Fold n step out i acc (out acc)

/-- The effect of a loop that walks as `Fold` says, from what one index does. -/
theorem fold_effect {σ α : Type} (n : Nat) (step : Usize → σ → σ → Prop) (out : σ → α)
    (f : σ → Usize → Result α)
    (move : ∀ (i : Usize) (acc : σ) (v : α), i.val < n →
      (f acc i = ok v ↔ ∃ acc', step i acc acc' ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ f acc' i1 = ok v))
    (stop : ∀ (i : Usize) (acc : σ), n ≤ i.val → f acc i = ok (out acc)) (acc : σ) (i : Usize)
    (v : α) : f acc i = ok v ↔ Fold n step out i acc v := by
  have key : ∀ k (i : Usize), n - i.val ≤ k → ∀ acc v, (f acc i = ok v ↔ Fold n step out i acc v) := by
    intro k
    induction k with
    | zero =>
      intro i hk acc v
      have hge : n ≤ i.val := by omega
      rw [stop i acc hge]
      constructor
      · intro h; rw [← ok_inj h]; exact Fold.done hge
      · intro hs
        cases hs with
        | next lt _ _ _ => omega
        | done _ => rfl
    | succ k ih =>
      intro i hk acc v
      by_cases hi : i.val < n
      · rw [move i acc v hi]
        constructor
        · rintro ⟨acc', hrest⟩
          obtain ⟨hs, i1, hi1, hf⟩ := hrest
          exact Fold.next hi hs hi1 ((ih i1 (by omega) acc' v).mp hf)
        · intro hs
          cases hs with
          | @next _ i1 _ acc' _ _ hs hi1 hr => exact Exists.intro acc' ⟨hs, i1, hi1, (ih i1 (by omega) acc' v).mpr hr⟩
          | done hge => omega
      · have hge : n ≤ i.val := by omega
        rw [stop i acc hge]
        constructor
        · intro h; rw [← ok_inj h]; exact Fold.done hge
        · intro hs
          cases hs with
          | next lt _ _ _ => omega
          | done _ => rfl
  exact key (n - i.val) i (le_refl _) acc v

end DnsEffect.Responder.Store


namespace DnsEffect.Responder.Store

/-- What a walk does at index `i`, as `Scan.build` asks of it: `P` holds there
and the walk stops with a value other than `miss`, or `P` fails there and the
walk goes on. -/
inductive Scan.Step {α : Type} (P : Nat → Prop) (go : Usize → Prop) (hit : Usize → α → Prop) (miss : α)
    (i : Usize) : Prop
  | found (holds : P i.val) (v : α) (stops : hit i v) (ne : v ≠ miss)
  | next (fails : ¬ P i.val) (goes : go i)

/-- A walk built from what each index does: where `P` holds it answers a
value other than `miss`, elsewhere it goes on. It answers `miss` exactly when
`P` holds at no index from `i` below `n`. -/
theorem Scan.build {α : Type} {n : Nat} {go : Usize → Prop} {hit : Usize → α → Prop} {miss : α}
    (P : Nat → Prop) (hn : n ≤ Usize.max)
    (hstep : ∀ i : Usize, i.val < n → Scan.Step P go hit miss i) :
    ∀ d (i : Usize), n - i.val ≤ d →
      ∃ v, Scan n go hit miss i v ∧ (v = miss ↔ ∀ j, i.val ≤ j → j < n → ¬ P j) := by
  intro d
  induction d with
  | zero =>
    intro i hd
    exact ⟨miss, Scan.done (by omega), by simp only [true_iff]; intro j h1 h2; omega⟩
  | succ d ih =>
    intro i hd
    by_cases hi : i.val < n
    · match hstep i hi with
      | .found (holds := hp) (v := v) (stops := hv) (ne := hne) =>
        refine ⟨v, Scan.found hi hv, ?_⟩
        constructor
        · intro h; exact absurd h hne
        · intro hall; exact absurd hp (hall i.val (le_refl _) hi)
      | .next (fails := hnp) (goes := hgo) =>
        obtain ⟨i1, -, hi1⟩ := usize_succ i (by omega)
        obtain ⟨v, hs, hiff⟩ := ih i1 (by omega)
        refine ⟨v, Scan.next hi hgo hi1 hs, ?_⟩
        rw [hiff]
        constructor
        · intro hall j hj1 hj2 hpj
          by_cases hji : j = i.val
          · subst hji; exact hnp hpj
          · exact hall j (by omega) hj2 hpj
        · intro hall j hj1 hj2; exact hall j (by omega) hj2
    · exact ⟨miss, Scan.done (by omega), by simp only [true_iff]; intro j h1 h2; omega⟩

/-- `Scan.build` from index 0 for a walk that answers true or false. -/
theorem Scan.build_bool {n : Nat} {go : Usize → Prop} {hit : Usize → Bool → Prop}
    (P : Nat → Prop) (hn : n ≤ Usize.max)
    (hstep : ∀ i : Usize, i.val < n → Scan.Step P go hit false i) :
    ∃ v, Scan n go hit false 0#usize v ∧ (v = true ↔ ∃ j, j < n ∧ P j) := by
  obtain ⟨v, hs, hiff⟩ := Scan.build (go := go) (hit := hit) (miss := false) P hn hstep n 0#usize
    (by omega)
  refine ⟨v, hs, ?_⟩
  cases v
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj hp
    exact (hiff.mp rfl) j (by simp) hj hp
  · simp only [true_iff]
    by_contra hne
    simp only [not_exists, not_and] at hne
    exact absurd (hiff.mpr (fun j _ hj => hne j hj)) (by simp)

end DnsEffect.Responder.Store
