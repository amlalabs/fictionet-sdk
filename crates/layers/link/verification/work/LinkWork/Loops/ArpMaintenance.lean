import FictionetLayerLinkCounted.Link_fail_due_arp_loop
import LinkLayer.Lemmas.PlaceBounds
import LinkWork.PlacesKept
import LinkWork.QueueUp
import LinkLayer.Lemmas.Arp.Ring
import CoreProofs.Lemmas.Loop.For
import Library
import FictionetLayerLinkCounted.Link_pull_owed

/-! # Work of configured address resolution maintenance -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

theorem Link.fail_due_arp_loop_rounds_le (self : lm.State) (now : U64) (at_ : Usize) (P : Nat)
    (places : self.neighbours.val.length = P) :
    Bounded (Link.fail_due_arp_loop lm.mem self now at_)
      (Link.neighbours_len.cost + (P - at_.val) * (Link.neighbours_len.cost + 12 + pending.cost + spaced.cost + emptied.cost)) := by
  generalize hk : P - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [Link.fail_due_arp_loop]
    apply Bounded.bind_dep (Link.neighbours_len.bounded lm.mem self)
    intro count c run
    have native := (Link.neighbours_len.erase lm.mem self count).mpr ⟨c, run⟩
    rw [LinkLayerArp.neighbours_len_eq] at native
    have e := Library.ok_inj native
    subst count
    bound_ite
    · rename_i inside
      have before : at_.val < P := places ▸ nb_slice_len self.neighbours ▸ inside
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at_ self.neighbours.to_slice.len inside
      have IH : ∀ self : lm.State, self.neighbours.val.length = P → Bounded (Link.fail_due_arp_loop lm.mem self now next)
          (Link.neighbours_len.cost + (P - next.val) * (Link.neighbours_len.cost + 12 + pending.cost + spaced.cost + emptied.cost)) :=
        fun self places => ih _ (by omega) self next places rfl
      have remaining : P - at_.val = (P - next.val) + 1 := by omega
      rw [remaining, Nat.add_mul, Nat.one_mul]
      have cap := Link.up_capacity_configured_work self
      have queue := Link.queue_up_configured_work self
      have kept : ∀ item limit queued (out : lm.State) c, (Link.queue_up lm.mem self item limit).run = ok ((queued, out), c) →
          out.neighbours.val.length = P :=
        fun _ _ _ _ _ run => (Link.queue_up_places run).trans places
      have written : ∀ item limit queued (out : lm.State) c rows back row put new,
          (Link.queue_up lm.mem self item limit).run = ok ((queued, out), c) →
          lm.mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut out.neighbours = ok (rows, back) →
          Slice.index_mut_usize rows at_ = ok (row, put) → (back (put new)).val.length = P := by
        intro item limit queued out c rows back row put new run asMut write
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans asMut)
        rw [(LinkLayerState.nb_index_mut_bounds out.neighbours at_ row put write).2.2, List.length_set]
        exact kept _ _ _ _ _ run
      clear ih
      bound_done_split
    · bound_done

end fictionet_layer_link.Counted
