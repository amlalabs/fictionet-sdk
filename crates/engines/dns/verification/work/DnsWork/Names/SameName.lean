import DnsWork.Names.Ends
import DnsWork.Names.SameLabel
import FictionetEngineDnsCounted.zones_same_name_loop

/-! # The work of `same_name`

The walk stops at the first label that differs, so the length of the second name bounds it. Each octet is folded on both sides. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem zones.same_name_loop_rounds_le {x y : Slice U8} {m : Nat} (here there : Usize) (ends : Ends y there.val m) :
    Bounded (zones.same_name_loop x y here there) (5 * m + 1) := by
  induction m using Nat.strong_induction_on generalizing here there with
  | _ m ih =>
  rw [zones.same_name_loop]
  bound_ite
  · rename_i inside
    obtain ⟨tag, read⟩ : ∃ tag, Slice.index_usize x here = ok tag :=
      ⟨_, (DnsEffect.Lib.slice_index_iff ..).mpr (List.getElem?_eq_getElem (by scalar_tac))⟩
    have wide : Std.lift (UScalar.cast .Usize tag) = ok (UScalar.cast .Usize tag) := rfl
    -- a label that is the same on both sides is a label of the second name
    have go (inside : ¬ there ≥ Slice.len y) (same : Slice.index_usize y there = ok tag) (nonzero : ¬ tag = 0#u8) :
        (tag.val ≠ 0 ∧ tag.val < m) ∧ ∀ next next' : Usize, next'.val = there.val + tag.val + 1 →
          Bounded (zones.same_name_loop x y next next') (5 * (m - tag.val - 1) + 1) := by
      obtain ⟨_, -, read', after⟩ := ends.turn (by scalar_tac)
      obtain rfl := DnsEffect.Lib.ok_inj (same.symm.trans read')
      obtain ⟨m', is, rest⟩ := after nonzero
      exact ⟨by scalar_tac, fun next next' at_ => (ih m' (by omega) next next' (rest next' at_)).mono (by omega)⟩
    clear ih
    bound_walk
    any_goals omega
    all_goals
      simp only [bne_iff_ne, ne_eq, not_not] at *
      subst_vars
      obtain ⟨some, next⟩ := go ‹_› ‹_› ‹_›
    · refine (next _ _ ?_).mono (by omega)
      bound_sat
      scalar_tac
    · omega
  · bound_done

counted_work zones.same_name {m : Nat} (ends : Ends y b.val m)

end fictionet_engine_dns.Counted
