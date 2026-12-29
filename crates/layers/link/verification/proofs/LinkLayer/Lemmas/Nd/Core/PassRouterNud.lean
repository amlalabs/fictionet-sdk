import LinkLayer.Lemmas.Nd.Core.PassRouter
import LinkLayer.Lemmas.Nd.Core.RemoveRouter

/-! # A neighbor timer that fails a router's address resolution

RFC 4861 section 6.3.6: when no router is known reachable, routers are
selected in turn, and a router whose address resolution failed is passed
over. After the failure (`applyNud`), `pass_router` passes the neighbour
over when it is listed and hands the default router then selected up
(`NdState.afterNud`, `Ev.nud`'s `router`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `toldOf` reads neither `missedDeadline` nor writes it. -/
theorem toldOf_missed (cap : Option Nat) (n : _root_.Link.Calls.NdState) (m : Bool)
    (d : Option _root_.Link.Nd.Ip6) :
    toldOf cap { n with missedDeadline := m } d =
      { (if d ≠ n.routerTold then n.tell cap d else n) with missedDeadline := m } := by
  unfold toldOf _root_.Link.Calls.NdState.tell
  by_cases same : d = n.routerTold
  · simp only [same, ↓reduceIte, ne_eq, not_true_eq_false]
  · simp only [same, ↓reduceIte, ne_eq, not_false_eq_true]
    split <;> rfl

/-- `pass_router` after a neighbor timer `ev` for `a` that failed its
address resolution, from `mid` related to the RFC state after `applyNud`:
it runs, and the state it gives is related to the RFC state after the
timer (`afterNud`) for the default router `r` it hands up, which the host
selects (`passedNud`, `DefaultRouter`) when the timer passes over a router. -/
theorem nud_pass_router {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {t : Nat} {ev : _root_.Link.Nd.Host.Event} {m : Bool} {mid : lm.State} {router : U128}
    (inv : StateInv c mid { q.at t with nd :=
      { q.nd.applyNud c.resolutionOwedUp t (ip6Of router) ev with missedDeadline := m } })
    (nz : router ≠ 0#u128)
    (passes : q.nd.passesRouter c.resolutionOwedUp (ip6Of router) ev = (q.nd.routers (ip6Of router)).isSome) :
    ∃ s' r, discovery.Link.pass_router lm.mem mid router = ok s' ∧
      s' = { mid with
        nd := { mid.nd with
          generation := s'.nd.generation, router_told := s'.nd.router_told,
          router_next := s'.nd.router_next }
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
      (q.nd.passesRouter c.resolutionOwedUp (ip6Of router) ev = true →
        (q.nd.passedNud c t (ip6Of router) ev).DefaultRouter r) ∧
      StateInv c s' { q.at t with nd :=
        { q.nd.afterNud c t (ip6Of router) ev r with missedDeadline := m } } := by
  obtain ⟨s', run, result⟩ := pass_router_inv inv router nz
  have keep := q.nd.applyNud_routers c.resolutionOwedUp t (ip6Of router) ev
  rcases result with ⟨absent, same⟩ | ⟨listed, mid2, inv2, mid2Eq, post⟩
  · have unlisted : (q.nd.routers (ip6Of router)).isSome = false := by
      rw [← keep.1]; exact absent
    have np : q.nd.passesRouter c.resolutionOwedUp (ip6Of router) ev = false := by
      rw [passes, unlisted]
    refine ⟨s', none, run, by rw [same], fun h => absurd h (by rw [np]; decide), ?_⟩
    rw [_root_.Link.Calls.NdState.afterNud_of_not_passes _ np, same]
    exact inv
  · have listedQ : (q.nd.routers (ip6Of router)).isSome = true := by
      rw [← keep.1]; exact listed
    have yes : q.nd.passesRouter c.resolutionOwedUp (ip6Of router) ev = true := by
      rw [passes, listedQ]
    let r := routerOf (selectedRouter mid2.nd)
    have passedEq : (passedQ { q.at t with nd :=
        { q.nd.applyNud c.resolutionOwedUp t (ip6Of router) ev with missedDeadline := m } }
        (ip6Of router)) =
        { q.at t with nd := { q.nd.passedNud c t (ip6Of router) ev with missedDeadline := m } } := by
      unfold passedQ _root_.Link.Calls.NdState.passedNud
      simp only [listed, yes, ↓reduceIte]
    have selects := selectedRouter_default inv2
    rw [passedEq] at selects
    refine ⟨s', r, run, by rw [post.frame, mid2Eq], fun _ => defaultRouter_congr selects rfl (fun _ _ => rfl) rfl rfl, ?_⟩
    have told := post.stateInv inv2
    rw [passedEq, toldOf_missed] at told
    unfold _root_.Link.Calls.NdState.afterNud
    simp only [yes, true_and]
    exact told

end LinkLayerNdCore
