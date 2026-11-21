module

public import FictionetCore
public import FictionetNetwork

@[expose] public section

/-! # Ordered rows

Theorems about the Aeneas translation of `network/src/sorted.rs`, one per
translated function, for every input. A search takes the key test through
the `Below` trait; `Pure inst w p` says the translated test for `w` returns
`p k` on every row `k`. Rows are in order for `p` when every row `p` accepts
comes before every row it rejects; the search then returns the place of the
first rejected row.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core

namespace NetSorted

variable {K B T : Type}

/-- The translated test for `w` computes `p` on every row. -/
def Pure (inst : fictionet_network.sorted.Below B K) (w : B) (p : K → Bool) : Prop :=
  ∀ k, inst.below w k = ok (p k)

/-- Every row `p` accepts comes before every row it rejects. -/
def Ordered (p : K → Bool) (l : List K) : Prop :=
  ∀ i j (hi : i < l.length) (hj : j < l.length), i ≤ j → p l[j] = true → p l[i] = true

/-- `r` is the place of the first row `p` rejects, or the length. -/
def PlaceOf (p : K → Bool) (l : List K) (r : Nat) : Prop :=
  r ≤ l.length ∧ (∀ i (hi : i < l.length), i < r → p l[i] = true) ∧
    (∀ i (hi : i < l.length), r ≤ i → p l[i] = false)

theorem place_of_loop_spec (inst : fictionet_network.sorted.Below B K) (rows : Slice K) (w : B) (p : K → Bool)
    (hp : Pure inst w p) (ho : Ordered p rows.val) :
    ∀ (n : Nat) (low high : Usize), high.val - low.val = n → low.val ≤ high.val →
      high.val ≤ rows.val.length →
      (∀ i (hi : i < rows.val.length), i < low.val → p rows.val[i] = true) →
      (∀ i (hi : i < rows.val.length), high.val ≤ i → p rows.val[i] = false) →
      fictionet_network.sorted.place_of_loop inst rows w low high ⦃ r => PlaceOf p rows.val r.val ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro low high hn hlh hhl hlow hhigh
    rw [fictionet_network.sorted.place_of_loop, loop]
    simp only [fictionet_network.sorted.place_of_loop.body]
    by_cases hc : low < high
    · have hc' : low.val < high.val := by scalar_tac
      simp only [hc, ↓reduceIte]
      step as ⟨d, hd⟩
      step as ⟨h2, hh2⟩
      step as ⟨middle, hmiddle⟩
      have hm : low.val ≤ middle.val ∧ middle.val < high.val := by
        constructor <;> scalar_tac
      step as ⟨t, ht⟩
      rw [hp t]
      simp only [bind_ok]
      by_cases hb : p t = true
      · simp only [hb, ↓reduceIte]
        step as ⟨low1, hlow1⟩
        change fictionet_network.sorted.place_of_loop inst rows w low1 high ⦃ r => PlaceOf p rows.val r.val ⦄
        apply ih (high.val - low1.val) (by omega) low1 high rfl (by omega) hhl
        · intro i hi hil
          exact ho i middle.val hi (by omega) (by omega) (by rw [← ht]; exact hb)
        · exact hhigh
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok]
        change fictionet_network.sorted.place_of_loop inst rows w low middle ⦃ r => PlaceOf p rows.val r.val ⦄
        apply ih (middle.val - low.val) (by omega) low middle rfl (by omega) (by omega) hlow
        intro i hi hmi
        cases hpi : p rows.val[i] with
        | false => rfl
        | true =>
          exfalso
          apply hb
          rw [ht]
          exact ho middle.val i (by omega) hi hmi hpi
    · have hc' : low.val = high.val := by scalar_tac
      simp only [hc, ↓reduceIte, bind_ok, spec_ok]
      exact ⟨by omega, hlow, fun i hi hi' => hhigh i hi (by omega)⟩

theorem place_of_spec (inst : fictionet_network.sorted.Below B K) (rows : Slice K) (w : B) (p : K → Bool)
    (hp : Pure inst w p) (ho : Ordered p rows.val) :
    fictionet_network.sorted.place_of inst rows w ⦃ r => PlaceOf p rows.val r.val ⦄ := by
  unfold fictionet_network.sorted.place_of
  exact place_of_loop_spec inst rows w p hp ho _ 0#usize (Slice.len rows) rfl (by simp)
    (by simp) (fun i _ h => absurd h (by simp)) (fun i hi h => absurd hi (by simp at h; omega))

/-- One shift: the row before the gap moves into it, and the gap moves one
place earlier. -/
theorem shift_once (a b : List T) (r y : T) :
    (a ++ [r] ++ [y] ++ b).set (a.length + 1) r = a ++ [r] ++ [r] ++ b := by
  simp

theorem shift_at (a b : List T) (r y : T) (idx : Nat) (h : idx = a.length + 1) :
    (a ++ [r] ++ [y] ++ b).set idx r = a ++ [r] ++ [r] ++ b := by
  subst h; exact shift_once a b r y

theorem insert_loop_unfold (rows : alloc.vec.Vec T) (at' dst : Usize) :
    fictionet_network.sorted.insert_loop rows at' dst = Std.bind (fictionet_network.sorted.insert_loop.body at' rows dst) (fun r =>
      match r with
      | cont x => fictionet_network.sorted.insert_loop x.1 at' x.2
      | done x => ok x) := by
  unfold fictionet_network.sorted.insert_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

/-- The shifting loop: the gap at `dst` moves down to `at'`, each row on the
way moving one place later. -/
theorem insert_loop_spec (rows : List T) (at' : Usize) :
    ∀ (n : Nat) (y : T) (cur : alloc.vec.Vec T) (dst : Usize), dst.val - at'.val = n →
      at'.val ≤ dst.val → dst.val ≤ rows.length →
      cur.val = rows.take dst.val ++ [y] ++ rows.drop dst.val →
      fictionet_network.sorted.insert_loop cur at' dst ⦃ z => ∃ y', z.val = rows.take at'.val ++ [y'] ++ rows.drop at'.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro y cur dst hn hle hto hcur
    have he : dst.val = at'.val := by omega
    rw [fictionet_network.sorted.insert_loop, loop]
    simp only [fictionet_network.sorted.insert_loop.body]
    have hc : ¬ dst > at' := by scalar_tac
    simp only [hc, ↓reduceIte, bind_ok, spec_ok]
    exact ⟨y, by rw [hcur, he]⟩
  | succ n ih =>
    intro y cur dst hn hle hto hcur
    have hc : dst > at' := by scalar_tac
    rw [insert_loop_unfold]
    simp only [fictionet_network.sorted.insert_loop.body, hc, ↓reduceIte]
    have hlen : cur.val.length = rows.length + 1 := by
      rw [hcur]; simp; omega
    have hsplit : rows.take dst.val = rows.take (dst.val - 1) ++ [rows[dst.val - 1]'(by omega)] := by
      have h1 := List.take_concat_get' rows (dst.val - 1) (by omega)
      simp only [Nat.sub_add_cancel (show 1 ≤ dst.val by omega)] at h1
      exact h1.symm
    have hdrop : rows.drop (dst.val - 1) = rows[dst.val - 1]'(by omega) :: rows.drop dst.val := by
      have h1 := List.drop_eq_getElem_cons (l := rows) (i := dst.val - 1) (by omega)
      simp only [Nat.sub_add_cancel (show 1 ≤ dst.val by omega)] at h1
      exact h1
    step as ⟨i, hi⟩
    step as ⟨t, ht⟩
    step as ⟨pr, _hpr1, hpr2⟩
    rcases pr with ⟨_p1, back⟩
    simp only at hpr2
    subst hpr2
    change Std.bind (ok (cont (cur.set dst t, i))) _ ⦃ _ ⦄
    simp only [bind_ok]
    have htv : t = rows[dst.val - 1]'(by omega) := by
      rw [ht, List.getElem_of_eq hcur]
      simp only [List.getElem_of_eq (congrArg (· ++ [y] ++ rows.drop dst.val) hsplit)]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_right (by simp; omega)]
      simp
    apply ih t (cur.set dst t) i (by omega) (by omega) (by omega)
    rw [alloc.vec.Vec.set_val_eq, hcur, hsplit, htv]
    have hd : dst.val = (rows.take (dst.val - 1)).length + 1 := by simp; omega
    rw [shift_at _ _ _ _ _ hd, hi, hdrop]
    simp

theorem insert_spec (inst : core.marker.Copy T) (rows : alloc.vec.Vec T) (at' : Usize) (item : T)
    (hat : at'.val ≤ rows.val.length) (hroom : rows.val.length < Usize.max) :
    fictionet_network.sorted.insert inst rows at' item ⦃ z => z.val = rows.val.take at'.val ++ [item] ++ rows.val.drop at'.val ⦄ := by
  unfold fictionet_network.sorted.insert
  step as ⟨rows1, hrows1⟩
  step as ⟨dst, hto⟩
  have hto' : dst.val = rows.val.length := by
    have hl1 := congrArg List.length hrows1
    simp only [List.length_append, List.length_singleton] at hl1
    scalar_tac
  step with insert_loop_spec rows.val at' _ item rows1 dst rfl (by omega) (by omega)
    (by rw [hrows1, hto']; simp) as ⟨rows2, y', hy'⟩
  have hb : at'.val < rows2.length := by
    simp only [alloc.vec.Vec.length, hy', List.length_append, List.length_take, List.length_drop,
      List.length_singleton]; omega
  step as ⟨_p1, back, _h1, hback⟩
  subst hback
  rw [alloc.vec.Vec.set_val_eq, hy']
  have hl : (rows.val.take at'.val).length = at'.val := by simp; omega
  rw [← hl]
  simp [hl]

#print axioms place_of_spec
#print axioms insert_spec

end NetSorted

