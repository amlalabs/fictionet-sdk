import CoreProofs.Lemmas.CountedLength
import CoreProofs.Lemmas.Loop.Admissible
import FictionetEngineSsh.Groups.ring_Slab_get
import FictionetEngineSsh.Groups.ring_Slab_get_mut
import FictionetEngineSsh.Groups.ring_Slab_insert
import FictionetEngineSsh.Groups.ring_Slab_key_at
import FictionetEngineSsh.Groups.ring_Slab_new_loop
import FictionetEngineSsh.Groups.ring_Slab_remove_loop
import SshEngine.Effect.Ring
import SshEngine.Window.Account

/-! # The table that keeps channels and opens at their numbers -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open TableProofs (ok_of_spec)
open ReceiveBufferProofs (bind_ok_inv)

set_option autoImplicit false

namespace SshEngine.Window

variable {T : Type} {t t' : ring.Slab T} {k pos : Usize} {o : Option T} {cap : Nat} {o' : Option Usize}

/-- What the table holds at place `k`. -/
def item (t : ring.Slab T) (k : Nat) : Option T := t.slots.val[k]?.join

/-- The table's list of places in use names each once. -/
structure Listed (t : ring.Slab T) (cap : Nat) : Prop where
  slots : t.slots.val.length = cap
  order : t.order.val.length = cap
  fits : t.len.val ≤ cap
  once : (t.order.val.take t.len.val).Nodup
  places : ∀ k : Usize, k ∈ t.order.val.take t.len.val ↔ (item t k.val).isSome

namespace Table

theorem get (run : ring.Slab.get t k = ok o) : o = item t k.val := by
  unfold ring.Slab.get at run
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, alloc.vec.Vec.deref, bind_ok] at run
  unfold item
  grind

theorem vec {v : alloc.vec.Vec T} : v.val = v.slice.val := rfl

theorem set_opt {xs : List T} {i : Nat} {x : Option T} :
    xs.set_opt i x = (x.map (xs.set i)).getD xs := by
  induction xs generalizing i <;> cases i <;> cases x <;> simp_all [List.set_opt]

private theorem back_mut {back : Option T → ring.Slab T}
    (run : ring.Slab.get_mut t k = ok (o, back)) :
    o = item t k.val ∧ ∀ x, (back x).order = t.order ∧ (back x).len = t.len ∧
      (back x).slots.val.length = t.slots.val.length ∧
      item (back x) = put (item t) k.val (o.map x.getD) := by
  unfold ring.Slab.get_mut at run
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, alloc.vec.Vec.deref_mut,
    lift, bind_ok, Aeneas.Std.uncurry] at run
  repeat' split at run
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
    rename_i eq
    refine ⟨?_, fun x => ⟨rfl, rfl, by simp [Slice.set_opt, vec], funext fun j => ?_⟩⟩
    all_goals simp only [Slice.getElem?_Usize_eq] at eq
    · simp [item, vec, eq]
    · cases x <;> simp [item, put, Slice.set_opt, set_opt, vec, eq] <;> grind

theorem get_mut {back : Option T → ring.Slab T} (h : Listed t cap)
    (run : ring.Slab.get_mut t k = ok (o, back)) :
    o = item t k.val ∧ ∀ x, Listed (back x) cap ∧ item (back x) = put (item t) k.val (o.map x.getD) := by
  obtain ⟨rfl, after⟩ := back_mut run
  refine ⟨rfl, fun x => ?_⟩
  obtain ⟨order, len, slots, holds⟩ := after x
  refine ⟨{
    slots := slots.trans h.slots, order := order ▸ h.order, fits := len ▸ h.fits
    once := by rw [order, len]; exact h.once
    places := fun j => ?_ }, holds⟩
  rw [order, len, h.places, holds]
  grind [put]

private theorem index {v : alloc.vec.Vec T} {x : T} (run : v.index_usize k = ok x) :
    v.val[k.val]? = some x := by
  rw [alloc.vec.Vec.index_usize] at run
  split at run
  · simp at run
  · simp_all

private theorem index_mut {v : alloc.vec.Vec T} {x : T} {back : T → alloc.vec.Vec T}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v k = ok (x, back)) :
    k.val < v.val.length ∧ back = v.set k := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at run
  obtain ⟨_, read, done⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp done
  exact ⟨(List.getElem?_eq_some_iff.mp (index read)).1, rfl⟩

theorem insert {x : T} {done : Bool} (h : Listed t cap) (free : item t k.val = none)
    (room : k.val < cap) (run : ring.Slab.insert t k x = ok (done, t')) :
    Listed t' cap ∧ item t' = put (item t) k.val (some x) := by
  have slots := h.slots
  have order := h.order
  have new : k ∉ t.order.val.take t.len.val := by simp [h.places, free]
  have less : t.len.val < cap := by
    have used : ∀ j ∈ (k :: t.order.val.take t.len.val).map (·.val), j ∈ List.range cap := by
      simp only [List.mem_map, List.mem_cons]
      rintro _ ⟨j, rfl | held, rfl⟩
      · simpa
      · have := (h.places j).mp held
        grind [item]
    have names : ((k :: t.order.val.take t.len.val).map (·.val)).Nodup :=
      (List.nodup_cons.mpr ⟨new, h.once⟩).map fun _ _ => UScalar.eq_of_val_eq
    have := (names.subperm used).length_le
    simp at this
    omega
  unfold ring.Slab.insert at run
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok] at run
  rw [ite_eq_right (by scalar_tac)] at run
  have empty : (alloc.vec.Vec.deref t.slots)[k]? = some none := by grind [item, alloc.vec.Vec.deref]
  rw [empty] at run
  obtain ⟨⟨_, _⟩, one, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, _⟩, two, run⟩ := bind_ok_inv run
  obtain ⟨i, add, run⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp run
  obtain ⟨_, rfl⟩ := index_mut one
  obtain ⟨_, rfl⟩ := index_mut two
  have next := Counted.uscalar_add_ok add
  have more : (t.order.set t.len k).val.take i.val = t.order.val.take t.len.val ++ [k] := by
    rw [next, show (1#usize).val = 1 from rfl, List.take_add_one, alloc.vec.Vec.set_val_eq,
      List.take_set_of_le (Nat.le_refl _), List.getElem?_set_self (by omega)]
    rfl
  have held {t'} (same : t'.slots = t.slots.set k (some x)) : item t' = put (item t) k.val (some x) := by
    funext j
    grind [item, put]
  refine ⟨{
    slots := by simpa, order := by simpa, fits := by simp [next]; omega
    once := ?_, places := fun j => ?_ }, held rfl⟩
  · rw [more]
    grind [h.once]
  · rw [more, held rfl]
    grind [put, h.places, → UScalar.eq_of_val_eq]

theorem key_at (run : ring.Slab.key_at t pos = ok o') : o' = (t.order.val.take t.len.val)[pos.val]? := by
  unfold ring.Slab.key_at at run
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, alloc.vec.Vec.deref, bind_ok] at run
  grind

private theorem position (from_ : Usize) (run : ring.Slab.position_loop t k from_ = ok pos) :
    if pos.val < t.len.val then t.order.val[pos.val]? = some k else
      ∀ j, from_.val ≤ j → (t.order.val.take t.len.val)[j]? ≠ some k := by
  rw [ring.Slab.position_loop] at run
  split at run
  · obtain ⟨here, read, run⟩ := bind_ok_inv run
    rw [alloc.vec.Vec.index_slice_index] at read
    have := index read
    split at run
    · grind
    · obtain ⟨next, add, run⟩ := bind_ok_inv run
      have := Counted.uscalar_add_ok add
      have := position next run
      grind
  · grind
termination_by t.len.val - from_.val
decreasing_by scalar_tac

private theorem shift (v v' : alloc.vec.Vec Usize) (count dest : Usize) (less : dest.val < count.val)
    (fits : count.val ≤ v.val.length) (run : ring.Slab.remove_loop v count dest = ok v') :
    v'.val.length = v.val.length ∧
      v'.val.take (count.val - 1) = (v.val.take count.val).eraseIdx dest.val := by
  rw [ring.Slab.remove_loop] at run
  obtain ⟨next, add, run⟩ := bind_ok_inv run
  have step := Counted.uscalar_add_ok add
  split at run
  · obtain ⟨key, read, run⟩ := bind_ok_inv run
    obtain ⟨⟨_, _⟩, write, run⟩ := bind_ok_inv run
    obtain ⟨_, rfl⟩ := index_mut write
    rw [alloc.vec.Vec.index_slice_index] at read
    have ⟨size, moved⟩ := shift _ v' count next (by scalar_tac) (by simpa) run
    refine ⟨by simpa using size, moved.trans (List.ext_getElem? fun j => ?_)⟩
    have := index read
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_eraseIdx, List.getElem?_take,
      List.getElem?_set]
    grind
  · cases Result.ok.injEq.mp run
    refine ⟨rfl, List.ext_getElem? fun j => ?_⟩
    simp only [List.getElem?_eraseIdx, List.getElem?_take]
    grind
termination_by count.val - dest.val
decreasing_by scalar_tac

theorem remove (h : Listed t cap) (run : ring.Slab.remove t k = ok (o, t')) :
    Listed t' cap ∧ o = item t k.val ∧ item t' = put (item t) k.val none := by
  have order := h.order
  have fits := h.fits
  rw [ring.Slab.remove] at run
  obtain ⟨pos, find, run⟩ := bind_ok_inv run
  have found := position _ find
  split at run
  · cases Result.ok.injEq.mp run
    have free : item t k.val = none := by
      rw [ite_eq_right (by scalar_tac)] at found
      have := mt (h.places k).mpr fun used => by
        obtain ⟨j, here⟩ := List.mem_iff_getElem?.mp used
        exact found j (Nat.zero_le _) here
      simpa using this
    exact ⟨h, free.symm, funext fun j => by grind [put]⟩
  rw [ite_eq_left (by scalar_tac)] at found
  have used : k ∈ t.order.val.take t.len.val :=
    List.mem_iff_getElem?.mpr ⟨pos.val, by rw [List.getElem?_take_of_lt (by scalar_tac), found]⟩
  obtain ⟨v, move, run⟩ := bind_ok_inv run
  obtain ⟨less, sub, run⟩ := bind_ok_inv run
  have ⟨size, moved⟩ := shift _ _ _ _ (by scalar_tac) (by omega) move
  have count : less.val = t.len.val - 1 := by have := Counted.uscalar_sub_ok sub; scalar_tac
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, alloc.vec.Vec.deref_mut,
    lift, bind_ok, Aeneas.Std.uncurry, core.option.Option.take] at run
  split at run <;> rename_i eq <;> simp only [Slice.getElem?_Usize_eq] at eq <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
  · have := (h.places k).mp used
    simp [item, vec, eq] at this
  have gone {t'} (same : t'.slots.slice = t.slots.slice.set_opt k (some none)) :
      item t' = put (item t) k.val none :=
    funext fun j => by simp [item, put, vec, same, Slice.set_opt, set_opt]; grind
  refine ⟨{
    slots := by simpa [Slice.set_opt, vec] using h.slots, order := size.trans order
    fits := by dsimp only; omega
    once := ?_, places := fun j => ?_ }, by simp [item, vec, eq], gone rfl⟩
  · rw [count, moved]
    exact h.once.sublist (List.eraseIdx_sublist ..)
  · have here : (t.order.val.take t.len.val)[pos.val]'(by simp; scalar_tac) = k := by grind
    rw [count, moved, gone rfl, ← List.Nodup.erase_getElem h.once _ (by simp; scalar_tac), here,
      h.once.mem_erase_iff, h.places]
    grind [put, → UScalar.eq_of_val_eq]

private theorem places (count made : Usize) (v v' : alloc.vec.Vec Usize)
    (size : v.val.length = made.val) (le : made.val ≤ count.val)
    (run : ring.Slab.new_loop count v made = ok v') : v'.val.length = count.val := by
  rw [ring.Slab.new_loop] at run
  split at run
  · obtain ⟨w, push, run⟩ := bind_ok_inv run
    obtain ⟨i, add, run⟩ := bind_ok_inv run
    have step := Counted.uscalar_add_ok add
    obtain ⟨_, same, eq⟩ := ok_of_spec (alloc.vec.Vec.push_spec v 0#usize (by scalar_tac))
    cases Result.ok.injEq.mp (push.symm.trans same)
    exact places count i w v' (by simp [eq, size, step]) (by scalar_tac) run
  · cases Result.ok.injEq.mp run
    scalar_tac
termination_by count.val - made.val
decreasing_by scalar_tac

theorem new (count : Usize) (run : ring.Slab.new T count = ok t) :
    Listed t count.val ∧ item t = fun _ => none := by
  rw [ring.Slab.new] at run
  obtain ⟨order, list, run⟩ := bind_ok_inv run
  obtain ⟨slots, empty, run⟩ := bind_ok_inv run
  have empty := Holds.slots empty
  have free : item t = fun _ => none := by
    cases Result.ok.injEq.mp run
    funext k
    grind [item]
  cases Result.ok.injEq.mp run
  exact ⟨{
    slots := by simp [empty]
    order := places _ _ _ _ (by simp [alloc.vec.Vec.with_capacity]) (by simp) list
    fits := by simp, once := by simp, places := fun k => by simp [free] }, free⟩

end Table
end SshEngine.Window
