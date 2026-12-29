import FictionetLayerLinkCounted.Link_has_ipv4_broadcasts_loop
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import Library

/-! # Work of asking whether the link holds a list of broadcast addresses -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

theorem Link.has_ipv4_broadcasts_loop_rounds_le (count : Usize) (broadcasts held : Slice U32) (at_ : Usize) :
    Bounded (Link.has_ipv4_broadcasts_loop count broadcasts held at_) ((Slice.len held).val - at_.val) := by
  generalize hk : (Slice.len held).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Link.has_ipv4_broadcasts_loop]
    dsimp only
    bound_ite
    · rename_i more
      have inside : at_.val < (Slice.len held).val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at more
        exact more.2
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len held) inside
      have IH := ih _ (by scalar_tac) nxt rfl
      clear ih
      have budget : (Slice.len held).val - at_.val = 1 + ((Slice.len held).val - nxt.val) := by scalar_tac
      rw [budget]
      apply Bounded.bind_tick
      apply Bounded.bind_lift
      intro ours _
      apply Bounded.bind_lift
      intro theirs _
      bound_ite
      · exact Bounded.pure_le _ _
      · apply Bounded.bind_lift
        intro next run
        rw [hnxt] at run
        cases Library.ok_inj run
        exact IH
    · exact Bounded.pure_le _ _

theorem Link.has_ipv4_broadcasts_configured_work (self : lm.State) (broadcasts : Slice U32) :
    Bounded (Link.has_ipv4_broadcasts lm.mem self broadcasts) 6 := by
  unfold Link.has_ipv4_broadcasts
  apply (Bounded.bind_tick (K := 5))
  apply (Bounded.bind_storage (K := 4))
  intro rows run
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.ipv4_broadcasts = ok rows at run
  rw [array_as_ref_eq] at run
  cases Library.ok_inj run
  apply (Link.has_ipv4_broadcasts_loop_rounds_le self.broadcasts_len broadcasts
    self.ipv4_broadcasts.to_slice 0#usize).mono
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.ipv4_broadcasts.property]
  decide

end fictionet_layer_link.Counted
