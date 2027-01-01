import FictionetLayerUdp

/-! # Effect of UDP's `refused`, `held`, `held_refused` and `release`

UDP holds no unit across a call, and keeps its state when the layer above
refuses what it handed up. The only proofs that unfold the four. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A refusal from above changes nothing in UDP. -/
theorem refused_eq (s : Udp X M P R AD) (now : U64)
    (why : fictionet_interface_datagrams_with_ports.RecvError) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
      mem).refused s now why = ok s := rfl

/-- UDP holds no unit. -/
theorem held_eq (s : Udp X M P R AD) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
      mem).held s = ok none := rfl

/-- The refusal of a held unit returns. -/
theorem held_refused_eq (s : Udp X M P R AD)
    (why : fictionet_interface_datagrams_with_ports.RecvError) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
      mem).held_refused s why = ok () := rfl

/-- With no unit held, letting go of one changes nothing. -/
theorem release_eq (s : Udp X M P R AD) (now : U64) (refused : Option Unit) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
      mem).HoldsInst.release s now refused = ok s := rfl

end UdpEffect
