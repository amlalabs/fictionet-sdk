import FictionetLayerLink
import Library

/-! # `nd.Nd.set_dest`: the parts it changes

It names a destination's next hop in the destination table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- Only the destination table and its next place change. -/
theorem set_dest_frame {n n' : nd.Nd M A N O N6 R6 D6 Ow OU} {destination hop : U128}
    (run : nd.Nd.set_dest mem n destination hop = ok n') :
    n' = { n with dests := n'.dests, dest_next := n'.dest_next } := by
  unfold nd.Nd.set_dest at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split_ifs at run
  · rw [ok.injEq] at run; rw [← run]
  · rw [ok.injEq] at run; rw [← run]
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    rw [ok.injEq] at run; rw [← run]

end LinkEffect
