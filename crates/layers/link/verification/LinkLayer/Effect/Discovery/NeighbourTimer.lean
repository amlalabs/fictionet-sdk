import Library
import FictionetLayerLink

/-! # `discovery::Link::neighbour_timer`, the one place proofs read it -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The timer of an entry changes nothing, forgets a failed entry, or applies one step to a live one. -/
theorem neighbour_timer_applies {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {row : nd.Neighbour6}
    (run : discovery.Link.neighbour_timer mem s now row = ok s') :
    s' = s ∨
      (row.failed = true ∧ ∃ at', nd.Nd.place mem s.nd row.address = ok at' ∧ discovery.Link.forget6 mem s at' = ok s') ∨
      (row.failed = false ∧ ∃ after actions, discovery.Link.apply6 mem s now row.address after actions .No = ok s') := by
  unfold discovery.Link.neighbour_timer at run
  split at run
  · obtain ⟨at', place, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · exact .inr (.inl ⟨‹_›, at', place, run⟩)
    · exact .inl (Library.ok_inj run).symm
  rename_i live
  have live := Bool.eq_false_iff.mpr live
  split at run
  case h_3 => exact .inl (Library.ok_inj run).symm
  all_goals
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨⟨after, actions⟩, -, run⟩ := Library.bind_ok_inv run
      exact .inr (.inr ⟨live, after, actions, run⟩)
    · exact .inl (Library.ok_inj run).symm

end LinkEffect
