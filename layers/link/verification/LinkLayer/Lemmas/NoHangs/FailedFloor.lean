import LinkLayer.Lemmas.Nd.Bridge.Base.TimersQuiet
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Effect.Prepare

/-! # Failed holds after the timers run

A pass of the timers at the link's clock `t` empties every failed Neighbor
Cache row whose hold ran out and holds a newly failed row until
`activeAt (t + UnreachableTime)`: every failed hold it leaves is at least
`min t (u64::MAX - 1)` (`timers_failed_floor`). When `prepare`'s timers and
prune leave a timer due at the clock, the timers ran there, so the same
holds after them (`settle_failed_floor`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore

set_option autoImplicit false

namespace LinkNoHangs

/-- Every failed Neighbor Cache row of `s` holds until `t` or later. -/
def FailedFloor (t : Nat) (s : ArrayLink) : Prop :=
  ∀ row ∈ s.nd.cache.val, row.address ≠ 0#u128 → row.failed = true → t ≤ row.deadline.val

theorem FailedFloor.of_nd {t : Nat} {s s' : ArrayLink} (floor : FailedFloor t s)
    (nd : s'.nd = s.nd) : FailedFloor t s' := by
  intro row member
  rw [nd] at member
  exact floor row member

/-- **The timers leave every failed hold at the clock or later.** -/
theorem timers_failed_floor {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (due : s.due.val ≤ s.now.val)
    (run : discovery.Link.timers Mem s s.now = ok s') :
    FailedFloor (min s.now.val (U64.max - 1)) s' := by
  obtain ⟨z, es, qz, post⟩ := LinkLayerNdBridge.timers_quiescent_full inv due
  have ez : z = s' := by have := post.run; rw [run, ok.injEq] at this; exact this.symm
  subst ez
  intro row member nonzero failed
  by_cases e : U64.max ≤ s.now.val + 1
  · have := post.failed_end e row member nonzero failed
    omega
  · have := (post.failed_live (by omega)).1 row member nonzero failed
    rw [post.now_eq] at this
    omega

/-- `prune_owed` at the link's clock: the timers when due, then the expiry of
anycast advertisements, which keeps Neighbor Discovery's state and `due`. -/
theorem prune_cases {c : _root_.Link.Calls.Config} {s2 s3 : ArrayLink}
    {q2 : _root_.Link.Calls.State} (inv2 : StateInv c s2 q2)
    (prune : LinkEffect.PreparePrune Mem s2 s2.now s3) :
    (s3.nd = s2.nd ∧ s3.due = s2.due) ∨
      (s2.due.val ≤ s2.now.val ∧ ∃ z, discovery.Link.timers Mem s2 s2.now = ok z ∧
        s3.nd = z.nd ∧ s3.due = z.due) := by
  cases prune with
  | empty _ => exact .inl ⟨rfl, rfl⟩
  | owed _ run =>
    rw [LinkEffect.prune_owed_eq] at run
    obtain ⟨settled, hset, hexp⟩ := Library.bind_ok_inv run
    by_cases d : s2.now ≥ s2.due
    · rw [ite_eq_left d] at hset
      obtain ⟨z, es, qz, post⟩ := timers_spec inv2 d
      have ez : z = settled := by have := post.run; rw [hset, ok.injEq] at this; exact this.symm
      subst ez
      obtain ⟨e3, es3, q3, epost⟩ := expire_anycast_owed_spec post.inv
      have run3 := epost.run
      rw [post.now_eq, hexp, ok.injEq] at run3
      subst run3
      refine .inr ⟨d, z, post.run, ?_, ?_⟩
      · rw [epost.frame]
      · rw [epost.frame]
    · rw [ite_eq_right d, ok.injEq] at hset
      subst hset
      obtain ⟨e3, es3, q3, epost⟩ := expire_anycast_owed_spec inv2
      have run3 := epost.run
      rw [hexp, ok.injEq] at run3
      subst run3
      exact .inl ⟨by rw [epost.frame], by rw [epost.frame]⟩

/-- **After `prepare`'s timers and prune leave a timer due at the clock, every
failed hold is at the clock or later.** -/
theorem settle_failed_floor {c : _root_.Link.Calls.Config} {s1 s2 s3 : ArrayLink}
    {q1 q2 : _root_.Link.Calls.State} (inv1 : StateInv c s1 q1) (inv2 : StateInv c s2 q2)
    (timers : LinkEffect.PrepareTimers Mem s1 s2) (now2 : s2.now = s1.now)
    (prune : LinkEffect.PreparePrune Mem s2 s1.now s3)
    (due : s3.due.val ≤ s1.now.val) :
    FailedFloor (min s1.now.val (U64.max - 1)) s3 := by
  rw [← now2] at prune
  have cases3 := prune_cases inv2 prune
  cases timers with
  | early hd =>
    have hd' : s1.now.val < s1.due.val := by
      have : ¬ (s1.due.val ≤ s1.now.val) := hd
      omega
    rcases cases3 with ⟨-, d3⟩ | ⟨d2, -⟩
    · rw [d3] at due; omega
    · omega
  | due hd run =>
    have floor2 := timers_failed_floor inv1 hd run
    rcases cases3 with ⟨nd3, -⟩ | ⟨d2, z, runz, nd3, -⟩
    · exact floor2.of_nd nd3
    · have floorz := timers_failed_floor inv2 d2 runz
      rw [now2] at floorz
      exact floorz.of_nd nd3

end LinkNoHangs
