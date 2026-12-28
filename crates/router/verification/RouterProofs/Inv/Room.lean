import Library
import RouterAcceptance.Native

/-! # Container helpers for `Keeps`

Reading and writing elements of any container satisfying `RouterAccept.Keeps`
through `room.Room.all` and `room.Room.all_mut`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Room

variable {C T : Type} {room : room.Room C T} {items : C → List T}

/-- Borrowing a container gives a slice whose elements and length match `items c`. -/
theorem all_spec (h : Keeps room items) (c : C) :
    ∃ s : Slice T, room.all c = ok s ∧ s.val = items c ∧
      s.length = (items c).length ∧ (Slice.len s).val = (items c).length := by
  obtain ⟨s, hall, hs⟩ := h.all c
  have hlen : s.length = (items c).length := by
    simp only [Slice.length, hs]
  have hlenVal : (Slice.len s).val = (items c).length := by
    rw [Slice.len_val, hlen]
  exact ⟨s, hall, hs, hlen, hlenVal⟩

/-- Borrowing a container mutably gives a slice and a write-back that preserves
same-length updates. -/
theorem change_spec (h : Keeps room items) (c : C) :
    ∃ (s : Slice T) (back : Slice T → C),
      room.all_mut c = ok (s, back) ∧ s.val = items c ∧
      s.length = (items c).length ∧ (Slice.len s).val = (items c).length ∧
      ∀ s' : Slice T, s'.length = s.length → items (back s') = s'.val := by
  obtain ⟨s, back, hmut, hs, hback⟩ := h.change c
  have hlen : s.length = (items c).length := by
    simp only [Slice.length, hs]
  have hlenVal : (Slice.len s).val = (items c).length := by
    rw [Slice.len_val, hlen]
  exact ⟨s, back, hmut, hs, hlen, hlenVal, hback⟩

/-- Reading element `i` of a container within bounds. -/
theorem get_at (h : Keeps room items) (c : C) (i : Usize)
    (hi : i.val < (items c).length) :
    ∃ (s : Slice T) (x : T),
      room.all c = ok s ∧ Slice.index_usize s i = ok x ∧
      s.val = items c ∧ x = (items c)[i.val] := by
  obtain ⟨s, hall, hs, hlen, _⟩ := all_spec h c
  obtain ⟨x, hidx, hx⟩ := Library.ok_of_spec (Slice.index_usize_spec s i (by omega))
  refine ⟨s, x, hall, hidx, hs, ?_⟩
  simpa only [hs] using hx

/-- Mutably indexing element `i` of a container within bounds. -/
theorem mut_at (h : Keeps room items) (c : C) (i : Usize)
    (hi : i.val < (items c).length) :
    ∃ (s : Slice T) (all_back : Slice T → C) (x : T) (idx_back : T → Slice T),
      room.all_mut c = ok (s, all_back) ∧
      Slice.index_mut_usize s i = ok (x, idx_back) ∧
      s.val = items c ∧ x = (items c)[i.val] ∧
      ∀ v : T, (idx_back v).val = (items c).set i.val v ∧
        (idx_back v).length = s.length ∧
        items (all_back (idx_back v)) = (items c).set i.val v := by
  obtain ⟨s, all_back, hmut, hs, hlen, _, hback⟩ := change_spec h c
  obtain ⟨⟨x, idx_back⟩, hidx, hx, hset⟩ :=
    Library.ok_of_spec (Slice.index_mut_usize_spec s i (by omega))
  refine ⟨s, all_back, x, idx_back, hmut, hidx, hs, by simpa only [hs] using hx, ?_⟩
  intro v
  have hval : (idx_back v).val = (items c).set i.val v := by
    simp only [hset, Slice.set_val_eq, hs]
  have hsame : (idx_back v).length = s.length := by
    simp only [Slice.length, hval, List.length_set, hs]
  exact ⟨hval, hsame, by rw [hback _ hsame, hval]⟩

/-- The length of a container fits in `Usize.max`. -/
theorem length_le_max (h : Keeps room items) (c : C) :
    (items c).length ≤ Usize.max := by
  obtain ⟨s, _, _, _, hlenVal⟩ := all_spec h c
  rw [← hlenVal]
  have := (Slice.len s).hBounds
  scalar_tac

end RouterProofs.Room
