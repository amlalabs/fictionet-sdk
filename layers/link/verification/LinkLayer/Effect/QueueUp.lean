import FictionetLayerLink
import Library
import LinkLayer.Record.SameTactic

/-! # `Link::queue_up`: the parts it changes

`Link::queue_up` puts a notice on the ring of notices owed up when it has
room: it changes that ring and its length, and keeps every other part. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- `Link::queue_up` changes the ring of notices owed up and its length alone. -/
theorem queue_up_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {item : OwedUp} {limit : Usize} {b : Bool}
    (run : Link.queue_up mem s item limit = ok (b, s')) :
    LinkRecord.Keeps [.owedUp, .owedUpLen] s s' := by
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
    frame_same
  · cases Library.ok_inj run
    exact LinkRecord.Keeps.refl _ s

end LinkEffect
