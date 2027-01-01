import StackProofs.Acceptance.OnMemory
import StackProofs.Lemmas.StackMemory
import FictionetStack
import FictionetLayerUdp
import RfcFormTcpInPlace

/-! # The layers and the state the stack holds them in

`IpState` is IP as the stack holds it, `udpTakes` is UDP's calls as
translated, `Transports` is the TCP and the UDP layer a socket set holds, and
`State` is the stack with these two. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackDriven

/-- IP as the stack holds it. -/
abbrev IpState (im : IpMemory) := StackEffect.StackIp im

/-- UDP as a layer of calls (the translated `Takes`). -/
abbrev udpTakes {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
    umem

/-- The two layers a socket set holds, without its entries. -/
structure Transports (M UX Bf Rn Rw Ow UM UP UR UAD : Type) where
  tcp : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow
  udp : fictionet_layer_udp.Udp UX UM UP UR UAD

variable {im : IpMemory}
variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}

/-- The stack and the transports above it. -/
structure State (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) (M Bf Rn Rw Ow UX UM UP UR UAD : Type) where
  /-- The stack: link, IP and its own clock and configuration. -/
  stack : stackOn! lm im
  up : Transports M UX Bf Rn Rw Ow UM UP UR UAD

end StackDriven
