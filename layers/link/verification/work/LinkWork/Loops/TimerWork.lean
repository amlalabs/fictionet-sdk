import FictionetLayerLinkCounted.nd_Verdict
import LinkWork.QueueUp
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.Loop.For
import Library
import LinkWork.Loops.AddressMaintenance
import LinkWork.Loops.RouterQuery
import LinkLayer.Lemmas.Nd.Core.Lengths

/-! # Work composition for scheduled table maintenance -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem discovery.Link.timers_loop0_work
    (self : ArrayLink) (now : U64) (at_ : Usize) (N D : Nat)
    (limit : self.nd.own_len.val ≤ N)
    (dadCost : ∀ self at_, Bounded (discovery.Link.dad_timer Mem self now at_) D)
    (keeps : ∀ self at_ next c, self.nd.own_len.val ≤ N →
      (discovery.Link.dad_timer Mem self now at_).run = ok (next, c) →
      next.nd.own_len.val ≤ N) :
    Bounded (discovery.Link.timers_loop0 Mem self now at_)
      ((N - at_.val) * (2 + D)) := by
  generalize hk : N - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [discovery.Link.timers_loop0]
    bound_ite
    · obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at_ self.nd.own_len (by scalar_tac)
      have remaining : N - at_.val = (N - next.val) + 1 := by scalar_tac
      have IH : ∀ self, self.nd.own_len.val ≤ N →
          Bounded (discovery.Link.timers_loop0 Mem self now next) ((N - next.val) * (2 + D)) :=
        fun self held => ih _ (by omega) self next held rfl
      rw [remaining, Nat.add_mul, Nat.one_mul]
      have budget : (N - next.val) * (2 + D) + (2 + D) =
          1 + (1 + (D + (N - next.val) * (2 + D))) := by omega
      rw [budget]
      apply Bounded.bind_tick
      apply Bounded.bind_storage
      intro rows _
      apply Bounded.bind_lift
      intro own _
      cases own.state
      · simp only [Counted.c_pure_bind_value, Bool.true_and]
        apply Bounded.bind_dep (Bounded.ite_same (fun _ => dadCost self at_) (fun _ => Bounded.pure_le self D))
        intro out c run
        have held : out.nd.own_len.val ≤ N := by
          split at run
          · exact keeps self at_ out c limit run
          · have eq := (Counted.run_pure_value_ok run).1
            subst out
            exact limit
        apply Bounded.bind_lift
        intro index hi
        rw [hn] at hi
        have e := Library.ok_inj hi
        subst index
        exact IH out held
      all_goals
        simp only [Counted.c_pure_bind_value, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        apply Bounded.bind_lift
        intro index hi
        rw [hn] at hi
        have e := Library.ok_inj hi
        subst index
        exact (IH self limit).mono (by omega)
    · bound_done

theorem nd.Nd.drop_router_configured_work (self : ArrayNd) (router : U128) :
    Bounded (nd.Nd.drop_router Mem self router) 10 := by
  unfold nd.Nd.drop_router
  change Bounded _ (1 + 9)
  apply Bounded.bind_tick
  bound_ite
  · exact Bounded.pure_le _ _
  · change Bounded _ (1 + 8)
    apply Bounded.bind_storage
    intro pair read
    rcases pair with ⟨rows, back⟩
    change Array.Insts.CoreConvertAsMutSlice.as_mut self.dests = ok (rows, back) at read
    rw [array_as_mut_eq] at read
    have eq := (Library.ok_pair_inj read).1
    subst rows
    dsimp only
    have loop := nd.Nd.drop_router_loop_rounds_le router 0#usize self.dests.to_slice
    have cost : (Slice.len self.dests.to_slice).val - (0#usize).val = 8 := by
      simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.dests.property]
      scalar_tac
    rw [cost] at loop
    bound_done

theorem discovery.Link.routers_changed_configured_work (self : ArrayLink) (delta : U64) :
    Bounded (discovery.Link.routers_changed Mem self delta) 84 := by
  have parametersWork (self : ArrayLink) :
      Bounded (discovery.Link.parameters Mem self) 39 := by
    unfold discovery.Link.parameters
    have router := nd.Nd.default_router_configured_work self.nd
    bound_done
  have oweWork (self : ArrayLink) :
      Bounded (discovery.Link.owe_parameters Mem self) 45 := by
    unfold discovery.Link.owe_parameters
    have queue := Link.owe_up_configured_work self
    bound_done
  unfold discovery.Link.routers_changed
  have router := nd.Nd.default_router_configured_work
  bound_done

theorem discovery.Link.timers_loop2_work (self : ArrayLink) (now : U64) (at_ : Usize) :
    Bounded (discovery.Link.timers_loop2 Mem self now at_)
      (2 + (2 - at_.val) * (15 + elapsed.cost + 84)) := by
  generalize hk : 2 - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [discovery.Link.timers_loop2]
    apply Bounded.bind_dep (nd.Nd.routers_len_configured_work self.nd)
    intro count c run
    have native := (nd.Nd.routers_len.erase Mem self.nd count).mpr ⟨c, run⟩
    rw [LinkLayerNdCore.routers_len_eq] at native
    have e := Library.ok_inj native
    subst count
    bound_ite
    · obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at_ 2#usize (by scalar_tac)
      have IH : ∀ self, Bounded (discovery.Link.timers_loop2 Mem self now next)
          (2 + (2 - next.val) * (15 + elapsed.cost + 84)) :=
        fun self => ih _ (by scalar_tac) self next rfl
      have remaining : 2 - at_.val = (2 - next.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      have drop := nd.Nd.drop_router_configured_work
      have changed := discovery.Link.routers_changed_configured_work
      clear ih
      bound_done
    · bound_done

theorem nd.Nd.cache_len_configured_work (self : ArrayNd) :
    Bounded (nd.Nd.cache_len Mem self) 2 := by
  unfold nd.Nd.cache_len
  bound_done

theorem discovery.Link.timers_loop1_work (self : ArrayLink) (now : U64) (at_ : Usize)
    (A T : Nat)
    (sourceCost : ∀ self : ArrayNd, Bounded (nd.Nd.assigned_source Mem self) A)
    (timerCost : ∀ self entry, Bounded (discovery.Link.neighbour_timer Mem self now entry) T) :
    Bounded (discovery.Link.timers_loop1 Mem self now at_)
      (2 + (8 - at_.val) * (6 + A + T + discovery.active_at.cost)) := by
  generalize hk : 8 - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [discovery.Link.timers_loop1]
    apply Bounded.bind_dep (nd.Nd.cache_len_configured_work self.nd)
    intro count c run
    have native := (nd.Nd.cache_len.erase Mem self.nd count).mpr ⟨c, run⟩
    rw [LinkLayerNdCore.cache_len_eq] at native
    have e := Library.ok_inj native
    subst count
    bound_ite
    · obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at_ 8#usize (by scalar_tac)
      have IH : ∀ self, Bounded (discovery.Link.timers_loop1 Mem self now next)
          (2 + (8 - next.val) * (6 + A + T + discovery.active_at.cost)) :=
        fun self => ih _ (by scalar_tac) self next rfl
      have remaining : 8 - at_.val = (8 - next.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      clear ih
      bound_done_split
    · bound_done

end fictionet_layer_link.Counted
