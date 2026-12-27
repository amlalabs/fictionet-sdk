module
public import Http1Engine.Effect.Core.Result
import all FictionetCore.Groups.queue_Queue_impl_len
import all FictionetCore.Groups.queue_Queue_push
@[expose] public section

/-! # Effect lemmas for `Queue.push` and scalar arithmetic helpers -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

theorem usub_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h, Result.match.ok] at e
  exact ⟨e.1, by omega⟩

theorem uadd_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h, Result.match.ok] at e
  exact e.2.1

/-- The simp set that turns `call = ok r` into the calls it made. -/
macro "ok_simp" h:ident : tactic =>
  `(tactic| simp only [bind_tc_eq_ok, bind_eq_ok, itree_bind_eq_ok, Prod.exists, uncurry_apply_pair,
    ok_eq_ok] at $h:ident)

/-- Pure array index effect lemma. -/
theorem array_index_usize_ok {α : Type _} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (h : Array.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Array.index_usize at h
  rw [Array.getElem?_Usize_eq] at h
  split at h
  · simp at h
  · rename_i y hy; rw [hy, ok_eq_ok.mp h]

/-- Pure array index evaluation from `getElem?`. -/
theorem array_index_usize_of_getElem? {α : Type _} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (h : v.val[i.val]? = some x) : Array.index_usize v i = ok x := by
  unfold Array.index_usize
  rw [Array.getElem?_Usize_eq, h]

/-- Pure mutable array index effect lemma. -/
theorem array_index_mut_usize_ok {α : Type _} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (back : α → Array α n) (h : Array.index_mut_usize v i = ok (x, back)) :
    v.val[i.val]? = some x ∧ back = v.set i := by
  unfold Array.index_mut_usize at h
  ok_simp h
  obtain ⟨y, hy, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨array_index_usize_ok v i _ hy, rfl⟩

/-- Pure mutable array index evaluation from `getElem?`. -/
theorem array_index_mut_usize_of_getElem? {α : Type _} {n : Usize} (v : Array α n) (i : Usize)
    (x : α) (h : v.val[i.val]? = some x) :
    Array.index_mut_usize v i = ok (x, v.set i) := by
  unfold Array.index_mut_usize
  rw [array_index_usize_of_getElem? v i x h]
  simp

/-- Pure `Queue.impl.len` equation. -/
theorem queue_len_eq {T : Type _} {N : Usize} (q : fictionet_core.queue.Queue T N) :
    fictionet_core.queue.Queue.impl.len q = ok q.len := by rfl

/-- `push` on a full queue hands the item back; otherwise it puts the item
in the slot after the newest. -/
theorem push_ok {T : Type _} {N : Usize} (q : fictionet_core.queue.Queue T N) (item : T) :
    Ok (fictionet_core.queue.Queue.push q item) fun r =>
      (N.val ≤ q.len.val ∧ r.1 = .Err item ∧ r.2 = q) ∨
      (q.len.val < N.val ∧ r.1 = .Ok () ∧ Pushed q r.2 [item]) := by
  unfold fictionet_core.queue.Queue.push
  by_cases hfull : q.len ≥ N
  · simp only [hfull, ↓reduceIte, Ok.ret]
    exact Or.inl ⟨(UScalar.le_equiv _ _).mp hfull, trivial, trivial⟩
  · have hlt : q.len.val < N.val := by
      have := (UScalar.le_equiv N q.len).not.mp hfull; omega
    simp only [hfull, ↓reduceIte]
    intro r hr
    simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at hr
    obtain ⟨room, hroom, hr⟩ := hr
    obtain ⟨at_, hat, hr⟩ := hr
    obtain ⟨u, hu, hr⟩ := hr
    obtain ⟨o, hr⟩ := hr
    obtain ⟨back, hidx, hr⟩ := hr
    obtain ⟨a1, hupd, hr⟩ := hr
    obtain ⟨i, hi, hr⟩ := hr
    obtain ⟨hhead, hroomv⟩ := usub_ok hroom
    have hatv : at_.val = qpos N.val q.head.val q.len.val := by
      unfold qpos
      split at hat
      · rename_i hlr
        have := (UScalar.lt_equiv _ _).mp hlr
        have := uadd_ok hat; split <;> omega
      · rename_i hlr
        have := (UScalar.lt_equiv _ _).not.mp hlr
        have := usub_ok hat; split <;> omega
    have hil := uadd_ok hi
    obtain ⟨hx, rfl⟩ := array_index_mut_usize_ok q.slots at_ o back hidx
    obtain ⟨hxl, -⟩ := List.getElem?_eq_some_iff.mp hx
    unfold Array.update at hupd
    split at hupd
    · simp at hupd
    · simp only [ok_eq_ok] at hupd
      simp only [ok_eq_ok] at hr
      subst hr
      subst hupd
      refine Or.inr ⟨hlt, rfl, ?_⟩
      refine {
        head := rfl
        len := by simp [hil]
        fits := Or.inr ⟨hhead, by simp; omega⟩
        slots := ?_
        others := ?_
      }
      · intro j hj
        simp only [List.length_singleton, Nat.lt_one_iff] at hj
        subst hj
        simp only [Nat.add_zero, ← hatv, List.getElem_singleton]
        simp only [Array.from_val, Array.set_val_eq, List.set_set]
        rw [List.getElem?_set_self (by simpa using hxl)]
      · intro i' hi'
        have hne : at_.val ≠ i' := by
          intro e; exact hi' 0 (by simp) (by rw [← e, hatv]; simp)
        simp only [Array.from_val, Array.set_val_eq, List.set_set]
        rw [List.getElem?_set_ne hne]

end Http1EngineLengthBody
