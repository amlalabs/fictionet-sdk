import LinkLayer.Effect.Refused
import RfcFormLinkCalls.Memory

/-! # IP's refusal of a packet -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

/-- A packet that IP refused leaves the link as it was. -/
theorem link_refused {lm : _root_.Link.Calls.LinkMemory} {s s' : lm.State} {now why}
    (ran : lm.takes.refused s now why = ok s') : s' = s :=
  (Library.ok_inj ((LinkEffect.refused_eq lm.mem s now why).symm.trans ran)).symm

end LinkLayerTop
