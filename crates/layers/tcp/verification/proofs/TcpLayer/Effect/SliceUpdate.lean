import Library

/-! # A slice written in place keeps its length -/

open Aeneas Aeneas.Std Result
open Library (ok_inj ok_of_spec)

set_option autoImplicit false

namespace TcpLayerQueue

theorem update_len {α : Type} {v v' : Slice α} {i : Usize} {x : α}
    (h : Slice.update v i x = ok v') : v'.length = v.length := by
  by_cases hb : i.val < v.length
  · obtain ⟨w, hw, e⟩ := ok_of_spec (Slice.update_spec v i x hb)
    rw [hw] at h
    rw [← ok_inj h, e]
    simp
  · unfold Slice.update at h
    have : v.val[i.val]? = none := List.getElem?_eq_none (by simpa [Slice.length] using hb)
    rw [this] at h
    exact absurd h fail_not_ok

end TcpLayerQueue
