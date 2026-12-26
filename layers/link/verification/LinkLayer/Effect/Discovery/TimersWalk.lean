import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.Discovery.ArpKeptCore
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Record.SameTactic

/-! # The steps `discovery::Link::timers` takes

`timers_walk`: a run over the own addresses, the Neighbor Cache and the routers is a chain of the timers
that ran out, each with the row it read. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop
open LinkLayerNdCore (LinkStateFields linkOfFields)

set_option autoImplicit false

namespace LinkLayerArp

/-- One timer that ran out at `now`, or the time of the next one. -/
inductive TimerStep (now : U64) (s : ArrayLink) : ArrayLink → Prop
  | dad {at_ : Usize} {own : nd.Own} {s' : ArrayLink} (inside : at_ < s.nd.own_len)
      (read : s.nd.own.val[at_.val]? = some own) (tentative : own.state = .Tentative)
      (run : discovery.Link.dad_timer Mem s now at_ = ok s') : TimerStep now s s'
  /-- A solicitation that has no address to go from. -/
  | unsendable {place : Usize} {s' : ArrayLink} (run : discovery.Link.unsendable6 Mem s now place = ok s') :
      TimerStep now s s'
  | neighbour {place : Nat} {row : nd.Neighbour6} {s' : ArrayLink} (read : s.nd.cache.val[place]? = some row)
      (held : row.address ≠ 0#u128)
      (run : discovery.Link.neighbour_timer Mem s now { row with want_ns := .Nothing } = ok s') : TimerStep now s s'
  | router {place : Nat} {router : nd.Router6} {routers : Std.Array nd.Router6 2#usize} {n : ArrayNd} {s' : ArrayLink}
      (read : s.nd.routers.val[place]? = some router) (held : router.address ≠ 0#u128)
      (over : elapsed now router.since router.lifetime_ms = ok true)
      (write : routers.val = s.nd.routers.val.set place nd.NO_ROUTER6)
      (drop : nd.Nd.drop_router Mem { s.nd with routers } router.address = ok n)
      (run : discovery.Link.routers_changed Mem { s with nd := n } 1#u64 = ok s') : TimerStep now s s'
  | due (due : U64) : TimerStep now s { s with due }

abbrev TimerSteps (now : U64) : ArrayLink → ArrayLink → Prop := Relation.ReflTransGen (TimerStep now)

private theorem own_walk {now : U64} : ∀ (st : ArrayLink) (at_ : Usize) (res : LinkTuple38),
    discovery.Link.timers_loop0 Mem st now at_ = ok res → TimerSteps now st (linkOfFields43 res) := by
  delta discovery.Link.timers_loop0
  unfold discovery.Link.timers_loop0.mutual
  refine Lean.Order.fix_induct _
    (motive := fun (f : ArrayLink → Usize → Result LinkTuple38) =>
      ∀ st at_ res, f st at_ = ok res → TimerSteps now st (linkOfFields43 res))
    (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
      result_admissible_ok (fun res : LinkTuple38 => TimerSteps now st (linkOfFields43 res)))
    ?_
  intro f ih st at_ res run
  dsimp only at run
  split at run
  · rename_i inside
    obtain ⟨_, slice, run⟩ := bind_ok_elim run
    obtain rfl := Library.ok_inj slice
    obtain ⟨own, read, run⟩ := bind_ok_elim run
    obtain ⟨tentative, state, run⟩ := bind_ok_elim run
    obtain ⟨st1, step, run⟩ := bind_ok_elim run
    obtain ⟨at1, -, run⟩ := bind_ok_elim run
    refine .trans ?_ (ih st1 at1 res run)
    split at step
    · rename_i due
      refine .single (.dad inside (LinkLayerResCap.slice_index_ok_bounds _ _ _ read).2 ?_ step)
      cases is : own.state <;> rw [is] at state <;> (obtain rfl := Library.ok_inj state; simp at due)
    · obtain rfl := Library.ok_inj step
      exact .refl
  · obtain rfl := Library.ok_inj run
    exact .refl

private theorem cache_walk {now : U64} : ∀ (st : ArrayLink) (place : Usize) (res : LinkStateFields),
    discovery.Link.timers_loop1 Mem st now place = ok res → TimerSteps now st (linkOfFields res) := by
  delta discovery.Link.timers_loop1
  unfold discovery.Link.timers_loop1.mutual
  refine Lean.Order.fix_induct _
    (motive := fun (f : ArrayLink → Usize → Result LinkStateFields) =>
      ∀ st place res, f st place = ok res → TimerSteps now st (linkOfFields res))
    (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
      result_admissible_ok (fun res : LinkStateFields => TimerSteps now st (linkOfFields res)))
    ?_
  intro f ih st place res run
  dsimp only at run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  split at run
  · obtain ⟨_, slice, run⟩ := bind_ok_elim run
    obtain rfl := Library.ok_inj slice
    obtain ⟨row, index, run⟩ := bind_ok_elim run
    have read := (LinkLayerResCap.slice_index_ok_bounds _ _ _ index).2
    obtain ⟨st1, step, run⟩ := bind_ok_elim run
    obtain ⟨place1, -, run⟩ := bind_ok_elim run
    refine .trans ?_ (ih st1 place1 res run)
    split at step
    · rename_i held
      have held : row.address ≠ 0#u128 := by simpa using held
      obtain ⟨want, idle, wants, step⟩ := bind_pair_ok_elim step
      obtain ⟨_, timed, step⟩ := bind_ok_elim step
      refine .tail ?_ (.unsendable step)
      split at timed
      · rename_i ran
        obtain rfl : want = .Nothing := by
          cases is : row.want_ns <;> rw [is] at wants <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj wants) <;>
            first | rfl | simp at ran
        exact .single (.neighbour read held timed)
      · obtain rfl := Library.ok_inj timed
        exact .refl
    · obtain rfl := Library.ok_inj step
      exact .refl
  · obtain rfl := Library.ok_inj run
    exact .refl

private theorem router_walk {now : U64} : ∀ (st : ArrayLink) (r : Usize) (res : LinkStateFields),
    discovery.Link.timers_loop2 Mem st now r = ok res → TimerSteps now st (linkOfFields res) := by
  delta discovery.Link.timers_loop2
  refine Lean.Order.fix_induct _
    (motive := fun (f : ArrayLink → Usize → Result LinkStateFields) =>
      ∀ st r res, f st r = ok res → TimerSteps now st (linkOfFields res))
    (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
      result_admissible_ok (fun res : LinkStateFields => TimerSteps now st (linkOfFields res))) ?_
  intro f ih st r res run
  dsimp only at run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  split at run
  · obtain ⟨_, slice, run⟩ := bind_ok_elim run
    obtain rfl := Library.ok_inj slice
    obtain ⟨router, index, run⟩ := bind_ok_elim run
    obtain ⟨over, elapsed, run⟩ := bind_ok_elim run
    obtain ⟨st1, step, run⟩ := bind_ok_elim run
    obtain ⟨r1, -, run⟩ := bind_ok_elim run
    refine .trans ?_ (ih st1 r1 res run)
    split at step
    · rename_i due
      obtain ⟨held, rfl⟩ : router.address ≠ 0#u128 ∧ over = true := by simpa using due
      obtain ⟨_, _, asMut, step⟩ := bind_pair_ok_elim step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj asMut)
      obtain ⟨_, update, step⟩ := bind_ok_elim step
      obtain ⟨n, drop, step⟩ := bind_ok_elim step
      exact .single (.router (LinkLayerResCap.slice_index_ok_bounds _ _ _ index).2 held elapsed
        (LinkLayerResCap.slice_update_ok_bounds _ _ _ _ update).2 drop step)
    · obtain rfl := Library.ok_inj step
      exact .refl
  · obtain rfl := Library.ok_inj run
    exact .refl

theorem timers_walk {s s' : ArrayLink} {now : U64} (run : discovery.Link.timers Mem s now = ok s') :
    TimerSteps now s s' := by
  obtain ⟨own, cache, routers, due, owns, caches, listed, -, rfl⟩ := timers_steps Mem run
  exact (((own_walk s _ own owns).trans (cache_walk _ _ cache caches)).trans (router_walk _ _ routers listed)).tail
    (.due due)

end LinkLayerArp
