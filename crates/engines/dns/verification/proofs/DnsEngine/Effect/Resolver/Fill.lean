import DnsEngine.Effect.Lib.Search
import FictionetEngineDns

/-! # What a new resolver writes to a whole table -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {α : Type} {copy : core.marker.Copy α} {rows source after : Slice α} {x : α}

/-- `fill`: each row is `x`. -/
theorem fill_ok (run : resolver.fill copy rows x = ok after) :
    after.val = rows.val.map fun _ => x :=
  each_row (loop := fun s i => resolver.fill_loop s x i)
    (fun s i below => by
      rw [resolver.fill_loop.eq_def]
      simp only [show i < Slice.len s by simpa using below, ↓reduceIte, Slice.update,
        Slice.index_mut_usize, index_eq s i below, List.getElem?_eq_getElem below, bind_ok,
        bind_tc_ok]
      rfl)
    (fun s i past => by
      rw [resolver.fill_loop.eq_def]; simp [show ¬ i < Slice.len s by simpa using past]) run

theorem fill_returns (copy : core.marker.Copy α) (rows : Slice α) (x : α) :
    ∃ after, resolver.fill copy rows x = ok after := by
  suffices ∀ (left : Nat) (rows : Slice α) (i : Usize), rows.val.length - i.val = left →
      ∃ after, resolver.fill_loop rows x i = ok after from this _ rows 0#usize rfl
  intro left
  induction left with
  | zero =>
    intro rows i none_
    rw [resolver.fill_loop.eq_def]
    exact ⟨rows, by simp [show ¬ i < Slice.len rows by simp; omega]⟩
  | succ left ih =>
    intro rows i some_
    have below : i.val < rows.val.length := by omega
    obtain ⟨next, step, is_⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨rows', put, rfl⟩ := ok_of_spec (Slice.update_spec rows i x (by simpa using below))
    obtain ⟨after, run⟩ := ih (rows.set i x) next (by simp at is_ ⊢; omega)
    rw [resolver.fill_loop.eq_def]
    exact ⟨after, by simpa [show i < Slice.len rows by simpa using below, put, step] using run⟩

/-- `copy_from_slice`: the slices have one length, and the first is as the other then. -/
theorem copy_ok (run : core.slice.Slice.copy_from_slice copy rows source = ok after) :
    after = source ∧ after.val.length = rows.val.length := by
  unfold core.slice.Slice.copy_from_slice at run
  split at run
  · next same =>
    obtain rfl := ok_inj run
    exact ⟨rfl, by simpa using (congrArg UScalar.val same).symm⟩
  · simp at run

end DnsResolver
