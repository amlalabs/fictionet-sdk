module

public import FictionetCore
public import Table

@[expose] public section

/-! # Pools

Theorems about the Aeneas translation of `core/src/pool.rs` and
`core/src/pool/example.rs`.

* `Laws`: the laws of a pool, stated over what it holds. `model p h` is the object the
  handle `h` names, `issued p h` says `take` has given `h` out, `inv` is kept from
  call to call. An engine proved over `Laws` holds for every pool and every memory under it.
* `laws`: the free-list pool keeps the laws, over any slots whose `AsRef` and `AsMut`
  are `Lawful`; `arrayLawful`: arrays are. `new_spec`: a new pool holds nothing and has
  given out no handle.
* `kept_handle`: over any pool with the laws, a handle kept after `give` names nothing,
  even after its slot is given out again.
* `open_spec`, `close_spec`, `open_close`: the example engine, whose connections own the
  buffers they were opened with, over any pool with the laws. A connection opened on two
  buffers and closed hands back exactly those buffers; with no room, `open` hands them back
  at once.

The free list is threaded through the slots: `Chain L head fl` says the list `fl` of slot
indices is the one reached from `head`, each a free slot pointing at the next, ending at
`END`. `Inv` says that list holds every free slot below `fresh` once, and that slots from
`fresh` on have not been taken.
-/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)

namespace PoolProofs

theorem set_opt_none {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ k => rw [List.set_opt_cons_nzero' _ _ _ _ (by omega)]; simp [ih]

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ k => rw [List.set_opt_cons_nzero' _ _ _ _ (by omega)]; simp [ih]

theorem end_val : pool.END.val = Usize.max := by
  unfold pool.END; simp

/-- Slots the pool can read and write in place: `AsRef` and `AsMut` show the same slice
`view s`, and writing back a slice of that length stores it. Arrays are lawful
(`arrayLawful`). -/
structure Lawful {S E : Type} (r : core.convert.AsRef S (Slice E))
    (m : core.convert.AsMut S (Slice E)) : Type where
  view : S → Slice E
  as_ref : ∀ s, r.as_ref s = ok (view s)
  as_mut : ∀ s, ∃ back, m.as_mut s = ok (view s, back) ∧
    ∀ x : Slice E, x.length = (view s).length → view (back x) = x

variable {T : Type}

/-- Whether a slot is free. -/
def isFree : pool.State T → Bool
  | .Free _ => true
  | _ => false

/-- `fl` is the free list read from `head`: each index a free slot holding the next, the
last holding `END`. -/
def Chain (L : List (pool.Slot T)) : Usize → List Nat → Prop
  | head, [] => head = pool.END
  | head, i :: rest => head.val = i ∧ ∃ g next, L[i]? = some ⟨g, .Free next⟩ ∧ Chain L next rest

/-- What the free-list pool keeps true: `fresh` is inside the slots, and one free list,
with no repeats and all below `fresh`, holds exactly the free slots below `fresh`. -/
def Inv (L : List (pool.Slot T)) (free fresh : Usize) : Prop :=
  fresh.val ≤ L.length ∧ ∃ fl : List Nat, fl.Nodup ∧ Chain L free fl ∧
    (∀ i ∈ fl, i < fresh.val) ∧
    ∀ i slot, i < fresh.val → L[i]? = some slot → (isFree slot.state = true ↔ i ∈ fl)

/-- The object a handle names: the slot's object, when the slot is below `fresh`, holds an
object, and is at the handle's generation. -/
def Model (L : List (pool.Slot T)) (fresh : Usize) (h : pool.Id) : Option T :=
  if h.index.val < fresh.val then
    match L[h.index.val]? with
    | some ⟨g, .Taken v⟩ => if g = h.generation then some v else none
    | _ => none
  else none

/-- Whether `take` has given out the handle: its slot is below `fresh` and the handle's
generation is an earlier one, or the current one of a slot that is not free. -/
def Issued (L : List (pool.Slot T)) (fresh : Usize) (h : pool.Id) : Prop :=
  h.index.val < fresh.val ∧ ∃ slot, L[h.index.val]? = some slot ∧
    (h.generation.val < slot.generation.val ∨
      (h.generation = slot.generation ∧ isFree slot.state = false))

theorem chain_set {L : List (pool.Slot T)} {head : Usize} {fl : List Nat} {i : Nat}
    (x : pool.Slot T) (h : Chain L head fl) (hi : i ∉ fl) : Chain (L.set i x) head fl := by
  induction fl generalizing head with
  | nil => exact h
  | cons j rest ih =>
    obtain ⟨hj, g, next, hL, hc⟩ := h
    simp only [List.mem_cons, not_or] at hi
    refine ⟨hj, g, next, ?_, ih hc hi.2⟩
    rw [List.getElem?_set_ne hi.1]; exact hL

theorem length_le (s : Slice (pool.Slot T)) : s.val.length ≤ Usize.max := s.property

/-- The head of the free list: `END` when it is empty, else a free slot. -/
theorem chain_head {L : List (pool.Slot T)} {head : Usize} {fl : List Nat}
    (hlen : L.length ≤ Usize.max) (h : Chain L head fl) :
    (fl = [] ∧ L[head.val]? = none) ∨
      ∃ rest g next, fl = head.val :: rest ∧ L[head.val]? = some ⟨g, .Free next⟩ ∧
        Chain L next rest := by
  cases fl with
  | nil =>
    left; refine ⟨rfl, ?_⟩
    have : head = pool.END := h
    subst this
    apply List.getElem?_eq_none; rw [end_val]; omega
  | cons j rest =>
    right
    obtain ⟨hj, g, next, hL, hc⟩ := h
    subst hj
    exact ⟨rest, g, next, rfl, hL, hc⟩


variable {S : Type} {r : core.convert.AsRef S (Slice (pool.Slot T))}
  {m : core.convert.AsMut S (Slice (pool.Slot T))}

/-- `back` writes a slice of the same length: its view is that slice's list. -/
theorem view_back (lw : Lawful r m) {s : S} {back : Slice (pool.Slot T) → S}
    (hb : ∀ x : Slice (pool.Slot T), x.length = (lw.view s).length → lw.view (back x) = x)
    (i : Usize) (o : Option (pool.Slot T)) :
    (lw.view (back ((lw.view s).set_opt i o))).val = (lw.view s).val.set_opt i.val o := by
  rw [hb _ (by simp [Slice.set_opt, List.length_set_opt])]
  simp [Slice.set_opt]

theorem take_free (lw : Lawful r m) (p : pool.FreeList T S) (v : T) {g : U32} {next : Usize}
    (hL : (lw.view p.slots).val[p.free.val]? = some ⟨g, .Free next⟩) :
    ∃ p', pool.FreeList.Insts.Fictionet_corePoolPoolTId.take r m p v =
        ok (.Ok ⟨p.free, g⟩, p') ∧
      (lw.view p'.slots).val = (lw.view p.slots).val.set p.free.val ⟨g, .Taken v⟩ ∧
      p'.free = next ∧ p'.fresh = p.fresh := by
  obtain ⟨back, hm, hb⟩ := lw.as_mut p.slots
  unfold pool.FreeList.Insts.Fictionet_corePoolPoolTId.take
  simp [hm, core.slice.Slice.get_mut, hL]
  rw [view_back lw hb, set_opt_some]


@[simp] theorem slice_set_opt_none {α : Type} (s : Slice α) (i : Usize) : s.set_opt i none = s := by
  apply Slice.ext; simp [Slice.set_opt, set_opt_none]

theorem take_fresh (lw : Lawful r m) (p : pool.FreeList T S) (v : T) {slot : pool.Slot T}
    (hfree : (lw.view p.slots).val[p.free.val]? = none)
    (hL : (lw.view p.slots).val[p.fresh.val]? = some slot) :
    ∃ p', pool.FreeList.Insts.Fictionet_corePoolPoolTId.take r m p v =
        ok (.Ok ⟨p.fresh, slot.generation⟩, p') ∧
      (lw.view p'.slots).val = (lw.view p.slots).val.set p.fresh.val ⟨slot.generation, .Taken v⟩ ∧
      p'.free = p.free ∧ p'.fresh.val = p.fresh.val + 1 := by
  obtain ⟨back, hm, hb⟩ := lw.as_mut p.slots
  have hlt : p.fresh.val < (lw.view p.slots).val.length := by
    rcases (List.getElem?_eq_some_iff.mp hL) with ⟨h, _⟩; exact h
  have hmax := (lw.view p.slots).property
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := p.fresh) (y := 1#usize) (by scalar_tac))
  unfold pool.FreeList.Insts.Fictionet_corePoolPoolTId.take
  simp [hm, core.slice.Slice.get_mut, hfree, hL, hi]
  refine ⟨?_, by simpa using hiv⟩
  rw [view_back lw hb, set_opt_some]

theorem take_full (lw : Lawful r m) (p : pool.FreeList T S) (v : T)
    (hfree : (lw.view p.slots).val[p.free.val]? = none)
    (hL : (lw.view p.slots).val[p.fresh.val]? = none) :
    ∃ p', pool.FreeList.Insts.Fictionet_corePoolPoolTId.take r m p v = ok (.Err v, p') ∧
      (lw.view p'.slots).val = (lw.view p.slots).val ∧
      p'.free = p.free ∧ p'.fresh = p.fresh := by
  obtain ⟨back, hm, hb⟩ := lw.as_mut p.slots
  unfold pool.FreeList.Insts.Fictionet_corePoolPoolTId.take
  simp [hm, core.slice.Slice.get_mut, hfree, hL]
  rw [hb _ rfl]


theorem set_same {α : Type} {L : List α} {i : Nat} {x : α} (h : L[i]? = some x) : L.set i x = L := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  exact List.set_getElem_self hi

theorem view_back_same (lw : Lawful r m) {s : S} {back : Slice (pool.Slot T) → S}
    (hb : ∀ x : Slice (pool.Slot T), x.length = (lw.view s).length → lw.view (back x) = x)
    (i : Usize) {slot : pool.Slot T} (hL : (lw.view s).val[i.val]? = some slot) :
    (lw.view (back ((lw.view s).set_opt i (some slot)))).val = (lw.view s).val := by
  rw [view_back lw hb, set_opt_some, set_same hL]

theorem give_nothing (lw : Lawful r m) (p : pool.FreeList T S) (h : pool.Id)
    (hn : Model (lw.view p.slots).val p.fresh h = none) :
    ∃ p', pool.FreeList.Insts.Fictionet_corePoolPoolTId.give r m p h = ok (none, p') ∧
      (lw.view p'.slots).val = (lw.view p.slots).val ∧ p'.free = p.free ∧ p'.fresh = p.fresh := by
  obtain ⟨back, hm, hb⟩ := lw.as_mut p.slots
  unfold pool.FreeList.Insts.Fictionet_corePoolPoolTId.give
  unfold Model at hn
  by_cases hi : h.index.val < p.fresh.val
  · have hge : ¬ (h.index ≥ p.fresh) := by scalar_tac
    simp only [hi, ↓reduceIte] at hn
    cases hL : (lw.view p.slots).val[h.index.val]? with
    | none => simp [hge, hm, core.slice.Slice.get_mut, hL]; rw [hb _ rfl]
    | some slot =>
      obtain ⟨g, st⟩ := slot
      rw [hL] at hn
      by_cases hg : g = h.generation
      · cases st with
        | Free n =>
          simp [hge, hm, core.slice.Slice.get_mut, hL, hg]
          subst hg; exact view_back_same lw hb _ hL
        | Taken v => simp [hg] at hn
        | Retired =>
          simp [hge, hm, core.slice.Slice.get_mut, hL, hg]
          subst hg; exact view_back_same lw hb _ hL
      · have hgv : ¬ (g.val = h.generation.val) := fun e => hg (by scalar_tac)
        simp [hge, hm, core.slice.Slice.get_mut, hL, hgv]
        exact view_back_same lw hb _ hL
  · have hge : h.index ≥ p.fresh := by scalar_tac
    simp [hge]

theorem u32_max_val : core.num.U32.MAX.val = U32.max := by
  simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits]

theorem give_last (lw : Lawful r m) (p : pool.FreeList T S) (h : pool.Id) {v : T}
    (hi : h.index.val < p.fresh.val) (hmax : h.generation = core.num.U32.MAX)
    (hL : (lw.view p.slots).val[h.index.val]? = some ⟨h.generation, .Taken v⟩) :
    ∃ p', pool.FreeList.Insts.Fictionet_corePoolPoolTId.give r m p h = ok (some v, p') ∧
      (lw.view p'.slots).val =
        (lw.view p.slots).val.set h.index.val ⟨h.generation, .Retired⟩ ∧
      p'.free = p.free ∧ p'.fresh = p.fresh := by
  obtain ⟨back, hm, hb⟩ := lw.as_mut p.slots
  have hge : ¬ (h.index ≥ p.fresh) := by scalar_tac
  unfold pool.FreeList.Insts.Fictionet_corePoolPoolTId.give
  simp [hge, hm, core.slice.Slice.get_mut, hL, hmax]
  rw [view_back lw hb, set_opt_some]

theorem give_taken (lw : Lawful r m) (p : pool.FreeList T S) (h : pool.Id) {v : T}
    (hi : h.index.val < p.fresh.val) (hmax : h.generation ≠ core.num.U32.MAX)
    (hL : (lw.view p.slots).val[h.index.val]? = some ⟨h.generation, .Taken v⟩) :
    ∃ p' g', pool.FreeList.Insts.Fictionet_corePoolPoolTId.give r m p h = ok (some v, p') ∧
      g'.val = h.generation.val + 1 ∧
      (lw.view p'.slots).val =
        (lw.view p.slots).val.set h.index.val ⟨g', .Free p.free⟩ ∧
      p'.free = h.index ∧ p'.fresh = p.fresh := by
  obtain ⟨back, hm, hb⟩ := lw.as_mut p.slots
  have hge : ¬ (h.index ≥ p.fresh) := by scalar_tac
  have hmv := u32_max_val
  have hne : h.generation.val ≠ U32.max := fun e => hmax (by scalar_tac)
  obtain ⟨g', hg', hg'v⟩ := ok_of_spec (U32.add_spec (x := h.generation) (y := 1#u32) (by scalar_tac))
  unfold pool.FreeList.Insts.Fictionet_corePoolPoolTId.give
  simp [hge, hm, core.slice.Slice.get_mut, hL, hmax, hg']
  refine ⟨g', ⟨by simpa using hg'v, ?_⟩⟩
  rw [view_back lw hb, set_opt_some]


theorem get_spec (lw : Lawful r m) (p : pool.FreeList T S) (h : pool.Id) :
    pool.FreeList.Insts.Fictionet_corePoolPoolTId.get r m p h =
      ok (Model (lw.view p.slots).val p.fresh h) := by
  unfold pool.FreeList.Insts.Fictionet_corePoolPoolTId.get Model
  by_cases hi : h.index.val < p.fresh.val
  · have hge : ¬ (h.index ≥ p.fresh) := by scalar_tac
    simp only [hge, hi, ↓reduceIte, lw.as_ref, bind_ok, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
    cases hL : (lw.view p.slots).val[h.index.val]? with
    | none => rfl
    | some slot =>
      obtain ⟨g, st⟩ := slot
      by_cases hg : g = h.generation
      · cases st <;> simp [hg]
      · have hgv : ¬ (g.val = h.generation.val) := fun e => hg (by scalar_tac)
        cases st <;> simp [hg]
  · have hge : h.index ≥ p.fresh := by scalar_tac
    simp [hge, hi]

/-- What `get_mut`'s write-back stores: the object it showed, changed in place, or nothing. -/
theorem get_mut_spec (lw : Lawful r m) (p : pool.FreeList T S) (h : pool.Id) :
    ∃ back, pool.FreeList.Insts.Fictionet_corePoolPoolTId.get_mut r m p h =
        ok (Model (lw.view p.slots).val p.fresh h, back) ∧
      ∀ x, (back x).free = p.free ∧ (back x).fresh = p.fresh ∧
        (lw.view (back x).slots).val =
          match Model (lw.view p.slots).val p.fresh h with
          | none => (lw.view p.slots).val
          | some u => (lw.view p.slots).val.set h.index.val ⟨h.generation, .Taken (x.getD u)⟩ := by
  obtain ⟨b, hm, hb⟩ := lw.as_mut p.slots
  unfold pool.FreeList.Insts.Fictionet_corePoolPoolTId.get_mut Model
  by_cases hi : h.index.val < p.fresh.val
  · have hge : ¬ (h.index ≥ p.fresh) := by scalar_tac
    cases hL : (lw.view p.slots).val[h.index.val]? with
    | none =>
      simp [hge, hi, hm, core.slice.Slice.get_mut, hL]
      rw [hb _ rfl]
    | some slot =>
      obtain ⟨g, st⟩ := slot
      by_cases hg : g = h.generation
      · subst hg
        cases st with
        | Taken u =>
          simp [hge, hi, hm, core.slice.Slice.get_mut, hL]
          intro x; rw [view_back lw hb, set_opt_some]; cases x <;> rfl
        | Free n =>
          simp [hge, hi, hm, core.slice.Slice.get_mut, hL]
          exact view_back_same lw hb _ hL
        | Retired =>
          simp [hge, hi, hm, core.slice.Slice.get_mut, hL]
          exact view_back_same lw hb _ hL
      · have hgv : ¬ (g.val = h.generation.val) := fun e => hg (by scalar_tac)
        cases st <;>
        · simp [hge, hi, hm, core.slice.Slice.get_mut, hL, hg, hgv]
          exact view_back_same lw hb _ hL
  · have hge : h.index ≥ p.fresh := by scalar_tac
    simp [hge, hi]


/-! ## What each change to the slots does to the model -/

section Lists
variable {L : List (pool.Slot T)}

theorem model_set_other {fresh : Usize} {j : Nat} (s : pool.Slot T) {h : pool.Id}
    (hj : h.index.val ≠ j) : Model (L.set j s) fresh h = Model L fresh h := by
  unfold Model; rw [List.getElem?_set_ne (Ne.symm hj)]

theorem issued_set_other {fresh : Usize} {j : Nat} (s : pool.Slot T) {h : pool.Id}
    (hj : h.index.val ≠ j) : Issued (L.set j s) fresh h ↔ Issued L fresh h := by
  unfold Issued; rw [List.getElem?_set_ne (Ne.symm hj)]

theorem model_set_self {fresh : Usize} {s : pool.Slot T} {h : pool.Id}
    (hi : h.index.val < fresh.val) (hlen : h.index.val < L.length) :
    Model (L.set h.index.val s) fresh h =
      match s with
      | ⟨g, .Taken v⟩ => if g = h.generation then some v else none
      | _ => none := by
  unfold Model; simp only [hi, ↓reduceIte, List.getElem?_set_self hlen]
  obtain ⟨g, st⟩ := s; cases st <;> rfl

theorem issued_set_self {fresh : Usize} {s : pool.Slot T} {h : pool.Id}
    (hlen : h.index.val < L.length) :
    Issued (L.set h.index.val s) fresh h ↔ h.index.val < fresh.val ∧
      (h.generation.val < s.generation.val ∨
        (h.generation = s.generation ∧ isFree s.state = false)) := by
  unfold Issued; simp [List.getElem?_set_self hlen]

theorem lt_of_some {i : Nat} {s : pool.Slot T} (h : L[i]? = some s) : i < L.length :=
  (List.getElem?_eq_some_iff.mp h).1

end Lists


/-! ## The free-list pool keeps its invariant and its laws -/

theorem live_issued {L : List (pool.Slot T)} {fresh : Usize} {h : pool.Id} {v : T}
    (hm : Model L fresh h = some v) : Issued L fresh h := by
  unfold Model at hm
  by_cases hi : h.index.val < fresh.val
  · simp only [hi, ↓reduceIte] at hm
    cases hL : L[h.index.val]? with
    | none => simp [hL] at hm
    | some s =>
      obtain ⟨g, st⟩ := s
      rw [hL] at hm
      cases st with
      | Taken u =>
        by_cases hg : g = h.generation
        · exact ⟨hi, _, hL, Or.inr ⟨hg.symm, rfl⟩⟩
        · simp [hg] at hm
      | Free n => simp at hm
      | Retired => simp at hm
  · simp [hi] at hm

/-- A take from the free list: the slot at its head. -/
theorem take_free_laws {L : List (pool.Slot T)} {free fresh next : Usize} {g : U32}
    {rest : List Nat} (v : T) (hle : fresh.val ≤ L.length) (hnd : (free.val :: rest).Nodup)
    (hlt : ∀ i ∈ free.val :: rest, i < fresh.val)
    (hfr : ∀ i slot, i < fresh.val → L[i]? = some slot →
      (isFree slot.state = true ↔ i ∈ free.val :: rest))
    (hL : L[free.val]? = some ⟨g, .Free next⟩) (hc : Chain L next rest) :
    let L' := L.set free.val ⟨g, .Taken v⟩
    let h : pool.Id := ⟨free, g⟩
    Inv L' next fresh ∧ ¬ Issued L fresh h ∧ Issued L' fresh h ∧ Model L' fresh h = some v ∧
      (∀ h', h' ≠ h → Model L' fresh h' = Model L fresh h') ∧
      (∀ h', Issued L fresh h' → Issued L' fresh h') := by
  intro L' h
  have hlen := lt_of_some hL
  have hfree : free.val < fresh.val := hlt _ (List.mem_cons_self ..)
  have hni : free.val ∉ rest := (List.nodup_cons.mp hnd).1
  refine ⟨⟨by simpa [L'] using hle, rest, (List.nodup_cons.mp hnd).2, chain_set _ hc hni,
      fun i hi => hlt i (List.mem_cons_of_mem _ hi), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i slot hi hs
    by_cases hij : i = free.val
    · subst hij
      rw [List.getElem?_set_self hlen] at hs
      cases hs; simp [isFree, hni]
    · rw [List.getElem?_set_ne (Ne.symm hij)] at hs
      rw [hfr i slot hi hs]; simp [hij]
  · rintro ⟨_, s, hs, hiss⟩
    rw [hL] at hs; cases hs
    simp [isFree] at hiss
    exact lt_irrefl _ hiss
  · exact (issued_set_self (h := h) hlen).mpr ⟨hfree, Or.inr ⟨rfl, rfl⟩⟩
  · rw [model_set_self (h := h) hfree hlen]; simp [h]
  · intro h' hne
    by_cases hj : h'.index.val = free.val
    · have hg : h'.generation ≠ g := by
        intro e; apply hne; cases h'; simp_all [h]
      unfold Model; simp only [L', hj, List.getElem?_set_self hlen, hL]
      split <;> simp [Ne.symm hg]
    · exact model_set_other _ hj
  · intro h' hiss
    by_cases hj : h'.index.val = free.val
    · obtain ⟨hi', s, hs, hgen⟩ := hiss
      rw [hj, hL] at hs; cases hs
      refine ⟨hi', _, by rw [hj]; exact List.getElem?_set_self hlen, ?_⟩
      simp [isFree] at hgen ⊢; exact Or.inl hgen
    · exact (issued_set_other _ hj).mpr hiss


/-- A take from the slots not reached yet: the first of them. -/
theorem take_fresh_laws {L : List (pool.Slot T)} {free fresh fresh' : Usize} {s : pool.Slot T}
    (v : T) (hfresh : fresh'.val = fresh.val + 1)
    (hc : Chain L free [])
    (hfr : ∀ i slot, i < fresh.val → L[i]? = some slot → (isFree slot.state = true ↔ i ∈ ([] : List Nat)))
    (hL : L[fresh.val]? = some s) :
    let L' := L.set fresh.val ⟨s.generation, .Taken v⟩
    let h : pool.Id := ⟨fresh, s.generation⟩
    Inv L' free fresh' ∧ ¬ Issued L fresh h ∧ Issued L' fresh' h ∧ Model L' fresh' h = some v ∧
      (∀ h', h' ≠ h → Model L' fresh' h' = Model L fresh h') ∧
      (∀ h', Issued L fresh h' → Issued L' fresh' h') := by
  intro L' h
  have hlen := lt_of_some hL
  refine ⟨⟨by simp [L']; omega, [], List.nodup_nil, chain_set _ hc (by simp),
      fun i hi => by simp at hi, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i slot hi hs
    by_cases hij : i = fresh.val
    · subst hij
      rw [List.getElem?_set_self hlen] at hs
      cases hs; simp [isFree]
    · rw [List.getElem?_set_ne (Ne.symm hij)] at hs
      exact hfr i slot (by omega) hs
  · rintro ⟨hi, _⟩; exact lt_irrefl _ hi
  · exact (issued_set_self (h := h) hlen).mpr ⟨by simp [h]; omega, Or.inr ⟨rfl, rfl⟩⟩
  · rw [model_set_self (h := h) (by simp [h]; omega) hlen]; simp [h]
  · intro h' hne
    by_cases hj : h'.index.val = fresh.val
    · have hg : h'.generation ≠ s.generation := by
        intro e; apply hne; cases h'; simp_all [h]
      unfold Model; simp only [L', hj, List.getElem?_set_self hlen, lt_irrefl, ↓reduceIte]
      simp [hfresh, Ne.symm hg]
    · unfold Model
      rw [List.getElem?_set_ne (Ne.symm hj)]
      have : h'.index.val < fresh'.val ↔ h'.index.val < fresh.val := by omega
      simp only [this]
  · intro h' ⟨hi', rest⟩
    have hj : h'.index.val ≠ fresh.val := by omega
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_set_ne (Ne.symm hj)]; exact rest


/-- Other handles on the slot of `h`, which holds `h`'s object, name nothing. -/
theorem model_same_slot {L : List (pool.Slot T)} {fresh : Usize} {h h' : pool.Id} {v : T}
    (hL : L[h.index.val]? = some ⟨h.generation, .Taken v⟩) (hj : h'.index.val = h.index.val)
    (hne : h' ≠ h) : Model L fresh h' = none := by
  have hg : h'.generation ≠ h.generation := by
    intro e; apply hne; cases h; cases h'; simp_all
  unfold Model; split
  · rw [hj, hL]; simp [Ne.symm hg]
  · rfl

/-- `give` of a live object at a generation before the last: the slot goes to the head of
the free list, one generation on. -/
theorem give_taken_laws {L : List (pool.Slot T)} {free fresh : Usize} {h : pool.Id} {v : T}
    {g' : U32} (hg' : g'.val = h.generation.val + 1) (hinv : Inv L free fresh)
    (hi : h.index.val < fresh.val) (hL : L[h.index.val]? = some ⟨h.generation, .Taken v⟩) :
    let L' := L.set h.index.val ⟨g', .Free free⟩
    Inv L' h.index fresh ∧ Model L' fresh h = none ∧
      (∀ h', h' ≠ h → Model L' fresh h' = Model L fresh h') ∧
      (∀ h', Issued L' fresh h' ↔ Issued L fresh h') := by
  intro L'
  obtain ⟨hle, fl, hnd, hch, hlt, hfr⟩ := hinv
  have hlen := lt_of_some hL
  have hni : h.index.val ∉ fl := by
    intro hm; have := (hfr _ _ hi hL).mpr hm; simp [isFree] at this
  refine ⟨⟨by simpa [L'] using hle, h.index.val :: fl, List.nodup_cons.mpr ⟨hni, hnd⟩,
      ⟨rfl, g', free, List.getElem?_set_self hlen, chain_set _ hch hni⟩,
      fun i hm => ?_, ?_⟩, ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hm with e | e
    · rw [e]; exact hi
    · exact hlt i e
  · intro i slot hi' hs
    by_cases hij : i = h.index.val
    · subst hij
      rw [List.getElem?_set_self hlen] at hs
      cases hs; simp [isFree]
    · rw [List.getElem?_set_ne (Ne.symm hij)] at hs
      rw [hfr i slot hi' hs]; simp [hij]
  · rw [model_set_self hi hlen]
  · intro h' hne
    by_cases hj : h'.index.val = h.index.val
    · rw [model_same_slot hL hj hne]
      unfold Model; split
      · simp only [L', hj, List.getElem?_set_self hlen]
      · rfl
    · exact model_set_other _ hj
  · intro h'
    by_cases hj : h'.index.val = h.index.val
    · constructor
      · rintro ⟨hi', s, hs, hgen⟩
        rw [hj, List.getElem?_set_self hlen] at hs; cases hs
        refine ⟨hi', _, by rw [hj]; exact hL, ?_⟩
        simp [isFree] at hgen ⊢
        by_cases e : h'.generation = h.generation
        · exact Or.inr e
        · left; have : h'.generation.val ≠ h.generation.val := fun x => e (by scalar_tac)
          omega
      · rintro ⟨hi', s, hs, hgen⟩
        rw [hj, hL] at hs; cases hs
        refine ⟨hi', _, by rw [hj]; exact List.getElem?_set_self hlen, ?_⟩
        simp [isFree] at hgen ⊢
        rcases hgen with x | x
        · omega
        · rw [x]; omega
    · exact issued_set_other _ hj

/-- `give` of a live object at the last generation: the slot retires. -/
theorem give_last_laws {L : List (pool.Slot T)} {free fresh : Usize} {h : pool.Id} {v : T}
    (hinv : Inv L free fresh) (hi : h.index.val < fresh.val)
    (hL : L[h.index.val]? = some ⟨h.generation, .Taken v⟩) :
    let L' := L.set h.index.val ⟨h.generation, .Retired⟩
    Inv L' free fresh ∧ Model L' fresh h = none ∧
      (∀ h', h' ≠ h → Model L' fresh h' = Model L fresh h') ∧
      (∀ h', Issued L' fresh h' ↔ Issued L fresh h') := by
  intro L'
  obtain ⟨hle, fl, hnd, hch, hlt, hfr⟩ := hinv
  have hlen := lt_of_some hL
  have hni : h.index.val ∉ fl := by
    intro hm; have := (hfr _ _ hi hL).mpr hm; simp [isFree] at this
  refine ⟨⟨by simpa [L'] using hle, fl, hnd, chain_set _ hch hni, hlt, ?_⟩, ?_, ?_, ?_⟩
  · intro i slot hi' hs
    by_cases hij : i = h.index.val
    · subst hij
      rw [List.getElem?_set_self hlen] at hs
      cases hs; simp [isFree, hni]
    · rw [List.getElem?_set_ne (Ne.symm hij)] at hs
      exact hfr i slot hi' hs
  · rw [model_set_self hi hlen]
  · intro h' hne
    by_cases hj : h'.index.val = h.index.val
    · rw [model_same_slot hL hj hne]
      unfold Model; split
      · simp only [L', hj, List.getElem?_set_self hlen]
      · rfl
    · exact model_set_other _ hj
  · intro h'
    by_cases hj : h'.index.val = h.index.val
    · constructor
      · rintro ⟨hi', s, hs, hgen⟩
        rw [hj, List.getElem?_set_self hlen] at hs; cases hs
        exact ⟨hi', _, by rw [hj]; exact hL, by simpa [isFree] using hgen⟩
      · rintro ⟨hi', s, hs, hgen⟩
        rw [hj, hL] at hs; cases hs
        exact ⟨hi', _, by rw [hj]; exact List.getElem?_set_self hlen, by simpa [isFree] using hgen⟩
    · exact issued_set_other _ hj


/-- Changing a live object in place. -/
theorem change_laws {L : List (pool.Slot T)} {free fresh : Usize} {h : pool.Id} {u : T}
    (w : T) (hinv : Inv L free fresh) (hi : h.index.val < fresh.val)
    (hL : L[h.index.val]? = some ⟨h.generation, .Taken u⟩) :
    let L' := L.set h.index.val ⟨h.generation, .Taken w⟩
    Inv L' free fresh ∧ Model L' fresh h = some w ∧
      (∀ h', h' ≠ h → Model L' fresh h' = Model L fresh h') ∧
      (∀ h', Issued L' fresh h' ↔ Issued L fresh h') := by
  intro L'
  obtain ⟨hle, fl, hnd, hch, hlt, hfr⟩ := hinv
  have hlen := lt_of_some hL
  have hni : h.index.val ∉ fl := by
    intro hm; have := (hfr _ _ hi hL).mpr hm; simp [isFree] at this
  refine ⟨⟨by simpa [L'] using hle, fl, hnd, chain_set _ hch hni, hlt, ?_⟩, ?_, ?_, ?_⟩
  · intro i slot hi' hs
    by_cases hij : i = h.index.val
    · subst hij
      rw [List.getElem?_set_self hlen] at hs
      cases hs; simp [isFree, hni]
    · rw [List.getElem?_set_ne (Ne.symm hij)] at hs
      exact hfr i slot hi' hs
  · rw [model_set_self hi hlen]; simp
  · intro h' hne
    by_cases hj : h'.index.val = h.index.val
    · rw [model_same_slot hL hj hne]
      have hL' : L'[h.index.val]? = some ⟨h.generation, .Taken w⟩ := List.getElem?_set_self hlen
      exact model_same_slot hL' hj hne
    · exact model_set_other _ hj
  · intro h'
    by_cases hj : h'.index.val = h.index.val
    · constructor
      · rintro ⟨hi', s, hs, hgen⟩
        rw [hj, List.getElem?_set_self hlen] at hs; cases hs
        exact ⟨hi', _, by rw [hj]; exact hL, by simpa [isFree] using hgen⟩
      · rintro ⟨hi', s, hs, hgen⟩
        rw [hj, hL] at hs; cases hs
        exact ⟨hi', _, by rw [hj]; exact List.getElem?_set_self hlen, by simpa [isFree] using hgen⟩
    · exact issued_set_other _ hj

/-- A live object sits in a slot below `fresh` that holds it at the handle's generation. -/
theorem model_some {L : List (pool.Slot T)} {fresh : Usize} {h : pool.Id} {v : T}
    (hm : Model L fresh h = some v) :
    h.index.val < fresh.val ∧ L[h.index.val]? = some ⟨h.generation, .Taken v⟩ := by
  unfold Model at hm
  by_cases hi : h.index.val < fresh.val
  · simp only [hi, ↓reduceIte] at hm
    refine ⟨hi, ?_⟩
    cases hL : L[h.index.val]? with
    | none => simp [hL] at hm
    | some s =>
      obtain ⟨g, st⟩ := s
      rw [hL] at hm
      cases st with
      | Taken u =>
        by_cases hg : g = h.generation
        · simp [hg] at hm; rw [hg, hm]
        · simp [hg] at hm
      | Free n => simp at hm
      | Retired => simp at hm
  · simp [hi] at hm


/-! ## The laws of a pool -/

/-- The laws of a pool, stated over what it holds. `model p h` is the object the handle
`h` names in `p`. `issued p h` says that `take` gave `h` out at some time: `take` never
gives it out again, so a handle kept after `give` names nothing for ever. `inv` is what the
pool keeps true from one call to the next. An engine is proved over any pool with these
laws, so it cannot tell which pool, or which memory, is under it. -/
structure Laws {P T H : Type} (inst : pool.Pool P T H) (inv : P → Prop)
    (model : P → H → Option T) (issued : P → H → Prop) : Prop where
  /-- A handle that names an object was given out. -/
  live : ∀ p h v, inv p → model p h = some v → issued p h
  /-- `room` says whether `take` puts a value in. -/
  room : ∀ p, inv p → ∃ b, inst.room p = ok b ∧
    ∀ v, (b = true ↔ ∃ h p', inst.take p v = ok (.Ok h, p'))
  /-- `take` gives a handle never given before, naming the value, and changes nothing
  else; or, with no room, gives the value back and changes nothing. -/
  take : ∀ p v, inv p → ∃ res p', inst.take p v = ok (res, p') ∧ inv p' ∧
    match res with
    | .Ok h => ¬ issued p h ∧ issued p' h ∧ model p' h = some v ∧
        (∀ h', h' ≠ h → model p' h' = model p h') ∧ (∀ h', issued p h' → issued p' h')
    | .Err v' => v' = v ∧ (∀ h', model p' h' = model p h') ∧
        (∀ h', issued p' h' ↔ issued p h')
  /-- `get` reads the model. -/
  get : ∀ p h, inv p → inst.get p h = ok (model p h)
  /-- `get_mut` shows the model's object, and writing back changes that object only. -/
  get_mut : ∀ p h, inv p → ∃ back, inst.get_mut p h = ok (model p h, back) ∧
    ∀ x, inv (back x) ∧ (∀ h', issued (back x) h' ↔ issued p h') ∧
      match model p h with
      | none => ∀ h', model (back x) h' = model p h'
      | some u => model (back x) h = some (x.getD u) ∧
          ∀ h', h' ≠ h → model (back x) h' = model p h'
  /-- `give` takes the object out; the handle names nothing after, and nothing else
  changes. -/
  give : ∀ p h, inv p → ∃ p', inst.give p h = ok (model p h, p') ∧ inv p' ∧
    model p' h = none ∧ (∀ h', h' ≠ h → model p' h' = model p h') ∧
    (∀ h', issued p' h' ↔ issued p h')


/-- Over any pool with the laws: a handle kept after its object is given back names nothing,
even after the pool gives out its slot again. -/
theorem kept_handle {P T H : Type} {inst : pool.Pool P T H} {inv : P → Prop}
    {model : P → H → Option T} {issued : P → H → Prop} (hl : Laws inst inv model issued)
    (p : P) (h : H) (v : T) (hp : inv p) (hv : model p h = some v) :
    ∃ p', inst.give p h = ok (some v, p') ∧ ∀ w, ∃ res p'', inst.take p' w = ok (res, p'') ∧
      model p'' h = none := by
  obtain ⟨p', hg, hinv, hn, _, hiss⟩ := hl.give p h hp
  rw [hv] at hg
  refine ⟨p', hg, fun w => ?_⟩
  have hi : issued p' h := (hiss h).mpr (hl.live p h v hp hv)
  obtain ⟨res, p'', ht, _, hres⟩ := hl.take p' w hinv
  refine ⟨res, p'', ht, ?_⟩
  cases res with
  | Ok h2 =>
    obtain ⟨hn2, _, _, ho, _⟩ := hres
    have hne : h ≠ h2 := fun e => hn2 (e ▸ hi)
    rw [ho h hne, hn]
  | Err _ =>
    obtain ⟨_, ho, _⟩ := hres
    rw [ho h, hn]

section FreeList
variable (lw : Lawful r m)

/-- The free-list pool's invariant, model and handles given out, read from its slots. -/
def inv (p : pool.FreeList T S) : Prop := Inv (lw.view p.slots).val p.free p.fresh
def model (p : pool.FreeList T S) (h : pool.Id) : Option T := Model (lw.view p.slots).val p.fresh h
def issued (p : pool.FreeList T S) (h : pool.Id) : Prop := Issued (lw.view p.slots).val p.fresh h

theorem take_law (p : pool.FreeList T S) (v : T) (hp : inv lw p) :
    ∃ res p', pool.FreeList.Insts.Fictionet_corePoolPoolTId.take r m p v = ok (res, p') ∧
      inv lw p' ∧
      match res with
      | .Ok h => ¬ issued lw p h ∧ issued lw p' h ∧ model lw p' h = some v ∧
          (∀ h', h' ≠ h → model lw p' h' = model lw p h') ∧
          (∀ h', issued lw p h' → issued lw p' h')
      | .Err v' => v' = v ∧ (∀ h', model lw p' h' = model lw p h') ∧
          (∀ h', issued lw p' h' ↔ issued lw p h') := by
  obtain ⟨hle, fl, hnd, hch, hlt, hfr⟩ := hp
  rcases chain_head (lw.view p.slots).property hch with ⟨hfl, hfree⟩ | ⟨rest, g, next, hfl, hL, hc⟩
  · subst hfl
    cases hL : (lw.view p.slots).val[p.fresh.val]? with
    | some s =>
      obtain ⟨p', ht, hv, hf, hfr'⟩ := take_fresh lw p v hfree hL
      obtain ⟨hi, hn, hi', hm, ho, hio⟩ := take_fresh_laws (fresh' := p'.fresh) v hfr' hch hfr hL
      refine ⟨_, p', ht, ?_, ?_⟩
      · unfold inv; rw [hv, hf]; exact hi
      · simp only [issued, model, hv]
        exact ⟨hn, hi', hm, ho, hio⟩
    | none =>
      obtain ⟨p', ht, hv, hf, hfr'⟩ := take_full lw p v hfree hL
      refine ⟨_, p', ht, ?_, ?_⟩
      · unfold inv; rw [hv, hf, hfr']; exact ⟨hle, [], hnd, hch, hlt, hfr⟩
      · simp only [issued, model, hv, hfr']
        simp
  · subst hfl
    obtain ⟨p', ht, hv, hf, hfr'⟩ := take_free lw p v hL
    obtain ⟨hi, hn, hi', hm, ho, hio⟩ := take_free_laws v hle hnd hlt hfr hL hc
    refine ⟨_, p', ht, ?_, ?_⟩
    · unfold inv; rw [hv, hf, hfr']; exact hi
    · simp only [issued, model, hv, hfr']
      exact ⟨hn, hi', hm, ho, hio⟩

theorem room_law (p : pool.FreeList T S) (hp : inv lw p) :
    ∃ b, pool.FreeList.Insts.Fictionet_corePoolPoolTId.room r m p = ok b ∧
      ∀ v, (b = true ↔ ∃ h p',
        pool.FreeList.Insts.Fictionet_corePoolPoolTId.take r m p v = ok (.Ok h, p')) := by
  obtain ⟨hle, fl, hnd, hch, hlt, hfr⟩ := hp
  unfold pool.FreeList.Insts.Fictionet_corePoolPoolTId.room
  simp only [lw.as_ref, bind_ok]
  rcases chain_head (lw.view p.slots).property hch with ⟨hfl, hfree⟩ | ⟨rest, g, next, hfl, hL, hc⟩
  · have hge : ¬ (p.free.val < (lw.view p.slots).val.length) := by
      intro e; rw [List.getElem?_eq_none_iff] at hfree; omega
    have hge' : ¬ (p.free < Slice.len (lw.view p.slots)) := by scalar_tac
    simp only [hge', ↓reduceIte]
    refine ⟨_, rfl, fun v => ?_⟩
    cases hL : (lw.view p.slots).val[p.fresh.val]? with
    | some s =>
      have hlt' := lt_of_some hL
      have : p.fresh < Slice.len (lw.view p.slots) := by scalar_tac
      obtain ⟨p', ht, _⟩ := take_fresh lw p v hfree hL
      simp only [this, decide_true, true_iff]; exact ⟨_, _, ht⟩
    | none =>
      have hge2 : ¬ (p.fresh.val < (lw.view p.slots).val.length) := by
        intro e; rw [List.getElem?_eq_none_iff] at hL; omega
      have : ¬ (p.fresh < Slice.len (lw.view p.slots)) := by scalar_tac
      obtain ⟨p', ht, _⟩ := take_full lw p v hfree hL
      simp only [this, decide_false, Bool.false_eq_true, false_iff, ht]
      rintro ⟨h, p'', e⟩; have := Result.ok_injective e; simp at this
  · have hlt' := lt_of_some hL
    have : p.free < Slice.len (lw.view p.slots) := by scalar_tac
    simp only [this, ↓reduceIte]
    refine ⟨_, rfl, fun v => ?_⟩
    obtain ⟨p', ht, _⟩ := take_free lw p v hL
    simp only [true_iff]; exact ⟨_, _, ht⟩

theorem get_law (p : pool.FreeList T S) (h : pool.Id) :
    pool.FreeList.Insts.Fictionet_corePoolPoolTId.get r m p h = ok (model lw p h) :=
  get_spec lw p h

theorem get_mut_law (p : pool.FreeList T S) (h : pool.Id) (hp : inv lw p) :
    ∃ back, pool.FreeList.Insts.Fictionet_corePoolPoolTId.get_mut r m p h =
        ok (model lw p h, back) ∧
      ∀ x, inv lw (back x) ∧ (∀ h', issued lw (back x) h' ↔ issued lw p h') ∧
        match model lw p h with
        | none => ∀ h', model lw (back x) h' = model lw p h'
        | some u => model lw (back x) h = some (x.getD u) ∧
            ∀ h', h' ≠ h → model lw (back x) h' = model lw p h' := by
  obtain ⟨back, hg, hb⟩ := get_mut_spec lw p h
  refine ⟨back, hg, fun x => ?_⟩
  obtain ⟨hf, hfr, hv⟩ := hb x
  unfold inv issued model
  cases hm : Model (lw.view p.slots).val p.fresh h with
  | none =>
    rw [hm] at hv; simp only at hv
    rw [hv, hf, hfr]
    exact ⟨hp, fun _ => Iff.rfl, fun _ => rfl⟩
  | some u =>
    rw [hm] at hv; simp only at hv
    obtain ⟨hi, hL⟩ := model_some hm
    obtain ⟨hinv, hmod, hoth, hiss⟩ := change_laws (x.getD u) hp hi hL
    rw [hv, hf, hfr]
    exact ⟨hinv, hiss, hmod, hoth⟩

theorem give_law (p : pool.FreeList T S) (h : pool.Id) (hp : inv lw p) :
    ∃ p', pool.FreeList.Insts.Fictionet_corePoolPoolTId.give r m p h = ok (model lw p h, p') ∧
      inv lw p' ∧ model lw p' h = none ∧ (∀ h', h' ≠ h → model lw p' h' = model lw p h') ∧
      (∀ h', issued lw p' h' ↔ issued lw p h') := by
  unfold inv issued model
  cases hm : Model (lw.view p.slots).val p.fresh h with
  | none =>
    obtain ⟨p', hg, hv, hf, hfr⟩ := give_nothing lw p h hm
    refine ⟨p', hg, ?_⟩
    rw [hv, hf, hfr]
    exact ⟨hp, hm, fun _ _ => rfl, fun _ => Iff.rfl⟩
  | some v =>
    obtain ⟨hi, hL⟩ := model_some hm
    by_cases hmax : h.generation = core.num.U32.MAX
    · obtain ⟨p', hg, hv, hf, hfr⟩ := give_last lw p h hi hmax hL
      obtain ⟨hinv, hmod, hoth, hiss⟩ := give_last_laws hp hi hL
      refine ⟨p', hg, ?_⟩
      rw [hv, hf, hfr]
      exact ⟨hinv, hmod, hoth, hiss⟩
    · obtain ⟨p', g', hg, hg', hv, hf, hfr⟩ := give_taken lw p h hi hmax hL
      obtain ⟨hinv, hmod, hoth, hiss⟩ := give_taken_laws hg' hp hi hL
      refine ⟨p', hg, ?_⟩
      rw [hv, hf, hfr]
      exact ⟨hinv, hmod, hoth, hiss⟩

/-- The free-list pool keeps the laws of a pool, over any slots whose `AsRef` and `AsMut`
are lawful. -/
theorem laws :
    Laws (pool.FreeList.Insts.Fictionet_corePoolPoolTId r m) (inv lw) (model lw) (issued lw) where
  live _ _ _ _ hm := live_issued hm
  room p hp := room_law lw p hp
  take p v hp := by
    obtain ⟨res, p', h1, h2, h3⟩ := take_law lw p v hp
    exact ⟨res, p', h1, h2, by cases res <;> exact h3⟩
  get p h _ := get_law lw p h
  get_mut p h hp := by
    obtain ⟨back, h1, h2⟩ := get_mut_law lw p h hp
    refine ⟨back, h1, fun x => ?_⟩
    obtain ⟨h3, h4, h5⟩ := h2 x
    exact ⟨h3, h4, by revert h5; cases model lw p h <;> exact id⟩
  give p h hp := give_law lw p h hp

/-- A new pool keeps its invariant, holds nothing, and has given out no handle. -/
theorem new_spec (s : S) :
    ∃ p, pool.FreeList.new r m s = ok p ∧ inv lw p ∧ (∀ h, model lw p h = none) ∧
      ∀ h, ¬ issued lw p h := by
  refine ⟨_, rfl, ⟨by simp, [], List.nodup_nil, rfl, by simp, by simp⟩, ?_, ?_⟩
  · intro h; simp [model, Model]
  · rintro h ⟨hi, _⟩; simp at hi

end FreeList


/-- Arrays are lawful slots: a pool over `[Slot<T>; N]` keeps the laws. -/
def arrayLawful (E : Type) (N : Usize) :
    Lawful (Array.Insts.CoreConvertAsRefSlice E N) (Array.Insts.CoreConvertAsMutSlice E N) where
  view a := Slice.from a.val (by scalar_tac)
  as_ref a := rfl
  as_mut a := by
    refine ⟨_, rfl, fun x hx => ?_⟩
    have hN : x.length = N.val := by simp at hx; simpa using hx
    apply Slice.ext
    simp [hN]


/-! ## An engine over any pool, with the buffers handed in -/

section Example
variable {B P H : Type} {bm : core.convert.AsMut B (Slice U8)}
  {pl : pool.Pool P (pool.example.Connection B) H}
  {inv : P → Prop} {model : P → H → Option (pool.example.Connection B)} {issued : P → H → Prop}

/-- `open` over any pool with the laws: with room, the connection holds the two buffers
handed over and nothing else in the pool changes; with no room, the very same buffers come
back and nothing changes. -/
theorem open_spec (hl : Laws pl inv model issued) (e : pool.example.Connections B P)
    (bufs : pool.example.Buffers B) (hp : inv e.rows) :
    ∃ res e', pool.example.Connections.open bm pl e bufs = ok (res, e') ∧ inv e'.rows ∧
      match res with
      | .Ok h => ¬ issued e.rows h ∧
          model e'.rows h = some ⟨bufs.receive, bufs.send, 0#usize⟩ ∧
          ∀ h', h' ≠ h → model e'.rows h' = model e.rows h'
      | .Err back => back = bufs ∧ ∀ h', model e'.rows h' = model e.rows h' := by
  obtain ⟨res, p', ht, hinv, hres⟩ := hl.take e.rows ⟨bufs.receive, bufs.send, 0#usize⟩ hp
  unfold pool.example.Connections.open
  cases res with
  | Ok h =>
    obtain ⟨hn, _, hm, ho, _⟩ := hres
    exact ⟨.Ok h, { rows := p', marker := e.marker }, by simp [ht], hinv, hn, hm, ho⟩
  | Err row =>
    obtain ⟨hrow, ho, _⟩ := hres
    subst hrow
    exact ⟨.Err ⟨bufs.receive, bufs.send⟩, { rows := p', marker := e.marker }, by simp [ht],
      hinv, rfl, ho⟩

/-- `close` over any pool with the laws hands back the buffers of the connection the
handle names, and the handle names nothing after. -/
theorem close_spec (hl : Laws pl inv model issued) (e : pool.example.Connections B P) (h : H)
    (hp : inv e.rows) :
    ∃ e', pool.example.Connections.close bm pl e h =
        ok ((model e.rows h).map (fun c => ⟨c.receive, c.send⟩), e') ∧
      inv e'.rows ∧ model e'.rows h = none ∧
      ∀ h', h' ≠ h → model e'.rows h' = model e.rows h' := by
  obtain ⟨p', hg, hinv, hn, ho, _⟩ := hl.give e.rows h hp
  unfold pool.example.Connections.close
  cases hm : model e.rows h with
  | none => exact ⟨{ rows := p', marker := e.marker }, by simp [hg, hm], hinv, hn, ho⟩
  | some c => exact ⟨{ rows := p', marker := e.marker }, by simp [hg, hm], hinv, hn, ho⟩

/-- Over any pool with the laws: a connection opened on two buffers and then closed hands
back exactly those two buffers. -/
theorem open_close (hl : Laws pl inv model issued) (e : pool.example.Connections B P)
    (bufs : pool.example.Buffers B) (hp : inv e.rows) :
    ∃ res e', pool.example.Connections.open bm pl e bufs = ok (res, e') ∧
      match res with
      | .Ok h => ∃ e'', pool.example.Connections.close bm pl e' h = ok (some bufs, e'')
      | .Err back => back = bufs := by
  obtain ⟨res, e', ho, hinv, hres⟩ := open_spec (bm := bm) hl e bufs hp
  refine ⟨res, e', ho, ?_⟩
  cases res with
  | Ok h =>
    obtain ⟨_, hm, _⟩ := hres
    obtain ⟨e'', hc, _⟩ := close_spec (bm := bm) hl e' h hinv
    rw [hm] at hc
    exact ⟨e'', hc⟩
  | Err back => exact hres.1

end Example

end PoolProofs

#print axioms PoolProofs.laws
#print axioms PoolProofs.new_spec
#print axioms PoolProofs.kept_handle
#print axioms PoolProofs.open_close
#print axioms PoolProofs.arrayLawful
