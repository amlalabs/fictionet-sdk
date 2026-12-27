module

public import WireProofs.Effect.Network.Accessors
public import WireProofs.Effect.Ranked.Ops
import all FictionetNetwork.Groups.Network_wake

@[expose] public section

/-! # Effect lemma for `Network::wake`

`wake_effect` states the machine-level effect of `Network::wake`: it reads the
least key from `m.firsts` and clamps it to at least `m.now`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetRanked NetModel NetBasics

namespace WireEffectNetwork

/-- Machine-level outcome of `Network::wake`. -/
structure WakeEffect (m : Net) (w : Option U128) (least : Option (Usize × U128)) : Prop where
  none_iff : least = none ↔ ∀ j, keyOf m.firsts j = none
  some_min : ∀ id k, least = some (id, k) →
    keyOf m.firsts id.val = some k ∧ ∀ j k', keyOf m.firsts j = some k' → u128Lt k' k = false
  wake_eq : w.map (·.val) = least.map (fun p => max p.2.val (tval m.now))

theorem wake_effect (m : Net) (n : Nat) (h : RInv u128Lt m.firsts n) :
    fictionet_network.Network.wake mem m ⦃ w => ∃ least, WakeEffect m w least ⦄ := by
  unfold fictionet_network.Network.wake
  simp only [mem_order_ref, mem_order_mut, mem_places_ref, mem_places_mut, mem_times_ref,
    mem_times_mut]
  step with least_spec m.firsts n h as ⟨x1, n1, s1⟩
  rcases x1 with _ | ⟨id1, k1⟩
  · simp only [spec_ok]
    exact ⟨none, { none_iff := n1, some_min := s1, wake_eq := rfl }⟩
  · step with later_spec as ⟨due, hdue⟩
    exact ⟨some (id1, k1),
      { none_iff := n1
        some_min := s1
        wake_eq := by simp [hdue] }⟩

end WireEffectNetwork
