import FictionetStack.Groups.Stack_sync_link_due
import StackProofs.Effect.Stack.SyncLinkDue
import Library

/-! # `sync_link_due` as the driven steps read it

`Stack::sync_link_due` ends every call that touches the link: it sets the
stack's link deadline to the link's earliest and changes nothing else. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

/-- `sync_link_due` sets `link_due` to `min(link.due, link.arp_due)` and
changes nothing else. -/
theorem sync_link_due_spec {st st' : Stack R MB} (h : Stack.sync_link_due st = ok st') :
    st' = { st with link_due := st'.link_due } ∧
      st'.link_due.val = min st.link.due.val st.link.arp_due.val := by
  rw [StackEffect.sync_link_due_eq] at h
  by_cases hlt : st.link.due < st.link.arp_due
  · simp only [hlt, ↓reduceIte] at h
    obtain rfl := Library.ok_inj h
    refine ⟨rfl, ?_⟩
    have : st.link.due.val < st.link.arp_due.val := hlt
    show st.link.due.val = min st.link.due.val st.link.arp_due.val
    omega
  · simp only [hlt, ↓reduceIte] at h
    obtain rfl := Library.ok_inj h
    refine ⟨rfl, ?_⟩
    have : ¬ st.link.due.val < st.link.arp_due.val := hlt
    show st.link.arp_due.val = min st.link.due.val st.link.arp_due.val
    omega

/-- `sync_link_due` returns. -/
theorem sync_link_due_returns (st : Stack R MB) : ∃ st', Stack.sync_link_due st = ok st' := by
  rw [StackEffect.sync_link_due_eq]
  by_cases hlt : st.link.due < st.link.arp_due
  · simp only [hlt, ↓reduceIte]
    exact ⟨_, rfl⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨_, rfl⟩

end StackDriven
