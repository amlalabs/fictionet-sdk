import FictionetEngineDhcp.Groups.setup_Settings_octets
import Library

/-! # Counting the bytes of the vendor lists before copying them -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

def vendorBytes (xs : List (Slice U8)) : Nat :=
  (xs.map fun x => x.val.length).sum

private theorem total_range (xs : Slice (Slice U8)) (a b : Usize)
    (order : a.val ≤ b.val) (top : b.val ≤ xs.val.length) :
    ∃ t, setup.total xs a b = ok t ∧
      (t.val < (UScalar.max .Usize) →
        vendorBytes (xs.val.drop a.val) = t.val + vendorBytes (xs.val.drop b.val)) := by
  rw [setup.total]
  split
  · have eq : a.val = b.val := by scalar_tac
    exact ⟨_, rfl, fun _ => by simp [eq]⟩
  next more =>
  have lt : a.val < b.val := by scalar_tac
  obtain ⟨n, sub, size, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := b) (y := a) order)
  rw [sub, bind_ok]
  split
  · next one =>
    obtain ⟨_, get, rfl⟩ := Library.ok_of_spec (Slice.index_usize_spec xs a (by simpa using lt.trans_le top))
    rw [get, bind_ok]
    have eq : b.val = a.val + 1 := by scalar_tac
    refine ⟨_, rfl, fun _ => ?_⟩
    rw [List.drop_eq_getElem_cons (show a.val < xs.val.length by omega)]
    simp only [eq, vendorBytes, List.map_cons, List.sum_cons, Slice.len_val]
  next many =>
  obtain ⟨half, div, hv⟩ := Library.ok_of_spec (Usize.div_spec n (y := 2#usize) (by simp))
  have hn : 1 < n.val := by scalar_tac
  have hhalf : half.val = n.val / 2 := by simpa using hv
  obtain ⟨mid, add, mv⟩ := Library.ok_of_spec
    (Usize.add_spec (x := a) (y := half) (by scalar_tac))
  obtain ⟨l, left, lsize⟩ := total_range xs a mid (by omega) (by omega)
  obtain ⟨r, right, rsize⟩ := total_range xs mid b (by omega) top
  rw [div, bind_ok, add, bind_ok, left, bind_ok, right, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [core.num.Usize.saturating_add_val_eq]
  intro fits
  rw [lsize (by omega), rsize (by omega)]
  omega
termination_by b.val - a.val
decreasing_by all_goals omega

theorem total_returns (xs : Slice (Slice U8)) :
    ∃ t, setup.total xs 0#usize xs.len = ok t ∧
      (t.val < (UScalar.max .Usize) → vendorBytes xs.val = t.val) := by
  obtain ⟨t, run, size⟩ := total_range xs 0#usize xs.len (by simp) (by simp)
  exact ⟨t, run, fun h => by simpa [vendorBytes] using size h⟩

end DhcpReturns
