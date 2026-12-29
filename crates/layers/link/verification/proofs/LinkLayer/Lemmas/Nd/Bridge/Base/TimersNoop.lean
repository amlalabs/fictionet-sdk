import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.Bridge.Base.CachePass
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Effect.Constants

/-! # `timers` changes nothing at a calm instant

`discovery::Link::timers` at the link's clock leaves a state as it is when
nothing it reads is due there (`TimersCalm`): every DAD test, live Neighbor
Cache row and router timer runs out later (`TimersQuiescentFull`), every
failed row's hold runs out later, no lookup ends for want of an address to
solicit from, the Router Solicitation check has nothing to retire,
and `due` is already `next_due`. `timers_noop` holds for any state with the
invariant, not only states `timers` itself produced. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What a quiet pass of `timers` (nothing but failed holds due) does to the
Neighbor Cache place `j`: keeps it, a failed row there not due, or empties
it, a failed row there due. -/
def QuietRow (s s' : lm.State) (j : Nat) : Prop :=
  (s'.nd.cache.val[j]? = s.nd.cache.val[j]? ∧
    ∀ n, s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 → n.failed = true →
      s.now.val < n.deadline.val) ∨
  (∃ n, s.nd.cache.val[j]? = some n ∧ n.failed = true ∧ n.deadline.val ≤ s.now.val ∧
    s'.nd.cache.val[j]? = some nd.NO_NEIGHBOUR6)

/-- Nothing `timers` reads is due at the link's clock. -/
structure TimersCalm (s : lm.State) : Prop where
  quiescent : TimersQuiescentFull s
  failed : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true →
    s.now.val < nb.deadline.val
  goes_on : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → ¬ Ends s nb
  due : discovery.Link.next_due lm.mem s = ok s.due

/-- **`timers` at a calm instant changes nothing.** -/
theorem timers_noop {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (calm : TimersCalm s) :
    discovery.Link.timers lm.mem s s.now = ok s := by
  have hq_s := calm.quiescent
  obtain ⟨s1, _, _, loop0⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := loop0.run
  have hs1_id : s1 = s := loop0.noop (fun j _ hj o ho ht hs => hq_s.1 j hj o ho ht hs)
  subst s1
  obtain ⟨s2, hl1, pass⟩ := timers_loop1_pass _ (cachePure_of_stateInv inv) 0#usize rfl
  have hs2_id : s2 = s := pass.noop fun j nb _ _ hnb hnbz =>
    have member := List.mem_of_getElem? hnb
    ⟨hq_s.2.1 nb member hnbz, calm.failed nb member hnbz, calm.goes_on nb member hnbz⟩
  subst s2
  have hl2 : discovery.Link.timers_loop2 lm.mem s s.now 0#usize = ok (timerLinkFields s) :=
    timers_loop2_noop 2 s s.now 0#usize (by decide) rfl
      (fun j _ hj rt hrt hnz => hq_s.2.2 rt (List.mem_of_getElem? hrt) hnz)
  exact LinkEffect.timers_of_steps lm.mem (own := s) (cache := s) (routers := s) hl0 hl1 hl2 calm.due

end LinkLayerNdBridge
