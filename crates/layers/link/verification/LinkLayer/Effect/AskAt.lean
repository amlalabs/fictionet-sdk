import FictionetLayerLink
import Library
import LinkLayer.Record.SameTactic

/-! # `Link::ask_at`: the parts it changes

`Link::ask_at` moves the ARP timer earlier, and keeps every other part of
the link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- `Link::ask_at` changes the ARP timer alone. -/
theorem ask_at_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {at' : U64}
    (run : Link.ask_at mem s at' = ok s') :
    LinkRecord.Keeps [.arpDue] s s' := by
  unfold Link.ask_at at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run
    frame_same
  · cases Library.ok_inj run
    exact LinkRecord.Keeps.refl _ s

end LinkEffect
