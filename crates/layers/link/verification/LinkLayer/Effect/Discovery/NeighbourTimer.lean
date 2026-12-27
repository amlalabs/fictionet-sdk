import Library
import FictionetLayerLink

/-! # `discovery::Link::neighbour_timer`, the one place proofs read it -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The timer of an entry changes nothing, or applies one step to the entry. -/
theorem neighbour_timer_applies {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {row : nd.Neighbour6}
    (run : discovery.Link.neighbour_timer mem s now row = ok s') :
    s' = s ∨ ∃ after actions, discovery.Link.apply6 mem s now row.address after actions .No = ok s' := by
  unfold discovery.Link.neighbour_timer at run
  split at run
  · exact .inr ⟨_, _, run⟩
  split at run
  case h_3 => exact .inl (Library.ok_inj run).symm
  all_goals
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨⟨after, actions⟩, -, run⟩ := Library.bind_ok_inv run
      exact .inr ⟨after, actions, run⟩
    · exact .inl (Library.ok_inj run).symm

end LinkEffect
