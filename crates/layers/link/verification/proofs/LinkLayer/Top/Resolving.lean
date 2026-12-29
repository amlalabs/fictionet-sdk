import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Inv.State.Memory
import Library

/-! # Link's IPv6 resolution query leaves the link alone -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Querying an in-progress IPv6 resolution leaves the link unchanged. -/
theorem resolving_v6_same {s s' : lm.State} {request : fictionet_interface_packets.Frame U32}
    {answer : Option U128}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem s request =
      ok (answer, s')) :
    s' = s := by
  obtain ⟨_, read, _⟩ := LinkEffect.resolving_v6_read s request
  exact (Library.ok_pair_inj (run.symm.trans read)).2

end LinkLayerTop
