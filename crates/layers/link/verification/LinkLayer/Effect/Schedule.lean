import FictionetLayerLink
import Library
import LinkLayer.Record.SameTactic

/-! # `Link::schedule`: the parts it changes

`Link::schedule` moves the timer earlier, and keeps every other part. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- `Link::schedule` changes the timer alone. -/
theorem schedule_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {at' : U64}
    (run : Link.schedule mem s at' = ok s') :
    LinkRecord.Keeps [.due] s s' := by
  unfold Link.schedule at run
  split at run
  · cases Library.ok_inj run
    frame_same
  · cases Library.ok_inj run
    exact LinkRecord.Keeps.refl _ s

end LinkEffect
