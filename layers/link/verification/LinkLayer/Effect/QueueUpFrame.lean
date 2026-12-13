import FictionetLayerLink
import Library

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _}

/-- Queue insertion changes only the ring and its length. -/
theorem queue_up_frame (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {item : OwedUp} {limit : Usize} {b : Bool}
    (run : Link.queue_up mem s item limit = ok (b, s')) :
    s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } := by
  unfold Link.queue_up at run
  split at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  · cases Library.ok_inj run
    rfl

end LinkEffect
