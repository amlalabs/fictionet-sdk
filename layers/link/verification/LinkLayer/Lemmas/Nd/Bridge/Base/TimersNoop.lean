import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Effect.Constants

/-! # `timers` changes nothing at a calm instant

`discovery::Link::timers` at the link's clock leaves a state as it is when
nothing it reads is due there (`TimersCalm`): every DAD test, live Neighbor
Cache row and router timer runs out later (`TimersQuiescentFull`), every
failed row's hold runs out later, no solicitation waits while no source
address is assigned, the Router Solicitation check has nothing to retire,
and `due` is already `next_due`. `timers_noop` holds for any state with the
invariant, not only states `timers` itself produced. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerNdBridge

/-- What a quiet pass of `timers` (nothing but failed holds due) does to the
Neighbor Cache place `j`: keeps it, a failed row there not due, or empties
it, a failed row there due. -/
def QuietRow (s s' : ArrayLink) (j : Nat) : Prop :=
  (s'.nd.cache.val[j]? = s.nd.cache.val[j]? ∧
    ∀ n, s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 → n.failed = true →
      s.now.val < n.deadline.val) ∨
  (∃ n, s.nd.cache.val[j]? = some n ∧ n.failed = true ∧ n.deadline.val ≤ s.now.val ∧
    s'.nd.cache.val[j]? = some nd.NO_NEIGHBOUR6)

/-- Nothing `timers` reads is due at the link's clock. -/
structure TimersCalm (s : ArrayLink) : Prop where
  quiescent : TimersQuiescentFull s
  failed : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true →
    s.now.val < nb.deadline.val
  want : nd.Nd.assigned_source Mem s.nd = ok 0#u128 →
    ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.want_ns = .Nothing
  due : discovery.Link.next_due Mem s = ok s.due

/-- **`timers` at a calm instant changes nothing.** -/
theorem timers_noop {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (calm : TimersCalm s) :
    discovery.Link.timers Mem s s.now = ok s := by
  have hq_s := calm.quiescent
  obtain ⟨s1, _, _, loop0⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := loop0.run
  have hs1_id : s1 = s := loop0.noop (fun j _ hj o ho ht hs => hq_s.1 j hj o ho ht hs)
  subst s1
  obtain ⟨s2, loop1⟩ :=
    timers_loop1_quiescent_pure 8 s (cachePure_of_stateInv inv) 0#usize (by decide) rfl
  have hl1 := loop1.run
  have hs2_id : s2 = s := loop1.noop (fun j _ hj nb hnb hnbz =>
    ⟨fun hlive hwn => hq_s.2.1 nb (List.mem_of_getElem? hnb) hnbz hlive hwn,
      fun hbf => calm.failed nb (List.mem_of_getElem? hnb) hnbz hbf,
      fun has0 => calm.want has0 nb (List.mem_of_getElem? hnb) hnbz⟩)
  subst s2
  have hl2 : discovery.Link.timers_loop2 Mem s s.now 0#usize = ok (timerLinkFields s) :=
    timers_loop2_noop 2 s s.now 0#usize (by decide) rfl
      (fun j _ hj rt hrt hnz => hq_s.2.2 rt (List.mem_of_getElem? hrt) hnz)
  exact LinkEffect.timers_of_steps Mem (own := s) (cache := s) (routers := s) hl0 hl1 hl2 calm.due

end LinkLayerNdBridge
