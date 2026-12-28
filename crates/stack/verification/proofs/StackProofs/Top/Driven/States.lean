import StackProofs.Lemmas.StackMemory
import FictionetStack
import FictionetLayerUdp
import RfcFormTcpInPlace

/-! # The layers and the state the stack holds them in

`LinkState` and `IpState` are the link and IP as the stack holds them,
`udpTakes` is UDP's calls as translated, `Transports` is the TCP and the UDP
layer a socket set holds, and `State` is the stack with these two. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDriven

/-- The link as the stack holds it. -/
abbrev LinkState :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Std.Array U32 4#usize)
    (Std.Array fictionet_layer_link.Neighbour 8#usize) (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize)

/-- IP as the stack holds it. -/
abbrev IpState (R MB : Usize) := StackEffect.StackIp R MB

/-- UDP as a layer of calls (the translated `Takes`). -/
abbrev udpTakes {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    umem

/-- The two layers a socket set holds, without its entries. -/
structure Transports (M UX Bf Rn Rw Ow UM UP UR UAD : Type) where
  tcp : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow
  udp : fictionet_layer_udp.Udp UX UM UP UR UAD

variable {R MB : Usize}
variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}

/-- The stack and the transports above it. -/
structure State (R MB : Usize) (M Bf Rn Rw Ow UX UM UP UR UAD : Type) where
  /-- The stack: link, IP and its own clock and configuration. -/
  stack : Stack R MB
  up : Transports M UX Bf Rn Rw Ow UM UP UR UAD

end StackDriven
