import FictionetLayerLink
import Library

/-! # The link's `refused` and `release`: nothing changes

The link holds no record for the layer above, so `Takes::refused` and
`Holds::release` answer the link as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- `Takes::refused` keeps the link. -/
theorem refused_eq (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (why : fictionet_interface_packets.Taken) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
      mem s now why = ok s := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
  rfl

/-- `Holds::release` keeps the link. -/
theorem release_eq (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (refused : Option Unit) :
    Link.Insts.Fictionet_coreLayerHoldsTuple.release mem s now refused = ok s := by
  unfold Link.Insts.Fictionet_coreLayerHoldsTuple.release
  rfl

end LinkEffect
