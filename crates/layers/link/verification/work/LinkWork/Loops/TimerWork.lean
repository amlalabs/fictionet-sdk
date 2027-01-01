import FictionetLayerLinkCounted.nd_Verdict
import LinkWork.QueueUp
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.Loop.For
import Library
import LinkWork.Loops.AddressMaintenance
import LinkWork.Loops.RouterQuery
import LinkWork.PlacesKept
import LinkLayer.Lemmas.Nd.Core.Lengths
import FictionetLayerLinkCounted.discovery_Link_dad_timer
import FictionetLayerLinkCounted.discovery_Link_timers_loop0

/-! # Work composition for scheduled table maintenance -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

theorem discovery.Link.timers_loop0_work
    (self : lm.State) (now : U64) (at_ : Usize) (N D : Nat)
    (limit : self.nd.own_len.val ≤ N)
    (dadCost : ∀ self at_, Bounded (discovery.Link.dad_timer lm.mem self now at_) D)
    (keeps : ∀ self at_ next c, self.nd.own_len.val ≤ N →
      (discovery.Link.dad_timer lm.mem self now at_).run = ok (next, c) →
      next.nd.own_len.val ≤ N) :
    Bounded (discovery.Link.timers_loop0 lm.mem self now at_)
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
          Bounded (discovery.Link.timers_loop0 lm.mem self now next) ((N - next.val) * (2 + D)) :=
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

theorem nd.Nd.drop_router_configured_work (self : lm.NdState) (router : U128) :
    Bounded (nd.Nd.drop_router lm.mem self router) 10 := by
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

/-- The work of `routers_changed` with `P` places in the Neighbor Cache: the default router is looked for in it twice. -/
def routersChangedWork (P : Nat) : Nat := 53 + 4 * P

theorem discovery.Link.routers_changed_configured_work (self : lm.State) (delta : U64) :
    Bounded (discovery.Link.routers_changed lm.mem self delta) (routersChangedWork self.nd.cache.val.length) := by
  have parametersWork := discovery.Link.parameters_configured_work (lm := lm)
  have oweWork (self : lm.State) :
      Bounded (discovery.Link.owe_parameters lm.mem self) (30 + 2 * self.nd.cache.val.length) := by
    unfold discovery.Link.owe_parameters
    have queue := Link.owe_up_configured_work self
    bound_done
  unfold discovery.Link.routers_changed routersChangedWork
  have router := nd.Nd.default_router_configured_work (lm := lm)
  bound_done

-- Only its cost counts here, so the arithmetic need not look at its subtraction.
seal elapsed in
theorem discovery.Link.timers_loop2_work (self : lm.State) (now : U64) (at_ : Usize) (P : Nat)
    (places : self.nd.cache.val.length = P) :
    Bounded (discovery.Link.timers_loop2 lm.mem self now at_)
      (2 + (2 - at_.val) * (15 + elapsed.cost + routersChangedWork P)) := by
  generalize hk : 2 - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [discovery.Link.timers_loop2]
    apply Bounded.bind_dep (nd.Nd.routers_len_configured_work self.nd)
    intro count c run
    have native := (nd.Nd.routers_len.erase lm.mem self.nd count).mpr ⟨c, run⟩
    rw [LinkLayerNdCore.routers_len_eq] at native
    have e := Library.ok_inj native
    subst count
    bound_ite
    · obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at_ 2#usize (by scalar_tac)
      have IH : ∀ self : lm.State, self.nd.cache.val.length = P → Bounded (discovery.Link.timers_loop2 lm.mem self now next)
          (2 + (2 - next.val) * (15 + elapsed.cost + routersChangedWork P)) :=
        fun self places => ih _ (by scalar_tac) self next places rfl
      have remaining : 2 - at_.val = (2 - next.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      have drop := nd.Nd.drop_router_configured_work (lm := lm)
      have dropped : ∀ routers router (n : lm.NdState) c,
          (nd.Nd.drop_router lm.mem { self.nd with routers } router).run = ok (n, c) → n.cache.val.length = P :=
        fun _ _ _ _ run => (nd.Nd.drop_router_places run).trans places
      have changed : ∀ n : lm.NdState, n.cache.val.length = P → ∀ delta,
          Bounded (discovery.Link.routers_changed lm.mem { self with nd := n } delta) (routersChangedWork P) :=
        fun n places delta => places ▸ discovery.Link.routers_changed_configured_work { self with nd := n } delta
      have kept : ∀ routers router (n : lm.NdState) c delta (out : lm.State) c',
          (nd.Nd.drop_router lm.mem { self.nd with routers } router).run = ok (n, c) →
          (discovery.Link.routers_changed lm.mem { self with nd := n } delta).run = ok (out, c') →
          out.nd.cache.val.length = P :=
        fun _ _ _ _ _ _ _ drop run => (discovery.Link.routers_changed_places run).trans (dropped _ _ _ _ drop)
      clear ih
      bound_done_split
    · bound_done

theorem nd.Nd.cache_len_configured_work (self : lm.NdState) :
    Bounded (nd.Nd.cache_len lm.mem self) 2 := by
  unfold nd.Nd.cache_len
  bound_done

theorem discovery.Link.timers_loop1_work (self : lm.State) (now : U64) (at_ : Usize)
    (P T U : Nat) (places : self.nd.cache.val.length = P)
    (timerCost : ∀ (self : lm.State) entry, self.nd.cache.val.length = P →
      Bounded (discovery.Link.neighbour_timer lm.mem self now entry) T)
    (unsendableCost : ∀ self place, Bounded (discovery.Link.unsendable6 lm.mem self now place) U) :
    Bounded (discovery.Link.timers_loop1 lm.mem self now at_)
      (2 + (P - at_.val) * (4 + T + U)) := by
  generalize hk : P - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [discovery.Link.timers_loop1]
    apply Bounded.bind_dep (nd.Nd.cache_len_configured_work self.nd)
    intro count c run
    have native := (nd.Nd.cache_len.erase lm.mem self.nd count).mpr ⟨c, run⟩
    rw [LinkLayerNdCore.cache_len_eq] at native
    have e := Library.ok_inj native
    subst count
    bound_ite
    · rename_i inside
      have before : at_.val < P := places ▸ cache_slice_len self.nd.cache ▸ inside
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at_ self.nd.cache.to_slice.len inside
      have IH : ∀ self : lm.State, self.nd.cache.val.length = P →
          Bounded (discovery.Link.timers_loop1 lm.mem self now next) (2 + (P - next.val) * (4 + T + U)) :=
        fun self places => ih _ (by omega) self next places rfl
      have remaining : P - at_.val = (P - next.val) + 1 := by omega
      rw [remaining, Nat.add_mul, Nat.one_mul]
      have ended : ∀ place (out : lm.State) c, (discovery.Link.unsendable6 lm.mem self now place).run = ok (out, c) →
          out.nd.cache.val.length = P :=
        fun _ _ _ run => (discovery.Link.unsendable6_places run).trans places
      have timed : ∀ row place (mid out : lm.State) c c',
          (discovery.Link.neighbour_timer lm.mem self now row).run = ok (mid, c) →
          (discovery.Link.unsendable6 lm.mem mid now place).run = ok (out, c') → out.nd.cache.val.length = P :=
        fun _ _ _ _ _ _ timer run => (discovery.Link.unsendable6_places run).trans
          ((discovery.Link.neighbour_timer_places timer).trans places)
      clear ih
      bound_done_split
    · bound_done

end fictionet_layer_link.Counted
