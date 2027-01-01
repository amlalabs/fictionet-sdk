import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.LinkIpChain
import FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_arrive
import FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTold_told
import FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_arrive
import FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLearns_learned
import FictionetInterfaceDatagrams.Groups.upward_protocol
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerToldTooBig_told
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_a61f0ab9bec1dcb5
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLearnsTooBig_learned
import FictionetLayerUdp.Groups.PROTOCOL
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_51e90b0fb6958ec4
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLearnsTooBig_learned
import FictionetLayerTcp.Groups.PROTOCOL
import FictionetInterfaceDatagrams.Groups.Up_Insts_Fictionet_coreLayerRouted_protocol

/-! # The four stack layers as core's joins: the transport `Pair` over the Link/IP `Chain` -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_core
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackDriven.Prepare

open StackEffect.Tx (ipMem)

variable {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- TCP and UDP as one translated `Pair` of `Takes`. -/
abbrev transportsTakes :=
  layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither
    (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple udp)
    (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal udp)
    (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple tcp)
    (fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted
      (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)))

/-- What the transport pair learns from IP. -/
abbrev transportsLearns :=
  layer.Pair.Insts.Fictionet_coreLayerLearns
    (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple udp)
    (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal udp)
    (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple tcp)
    (fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted
      (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)))
    (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig udp)
    (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig tcp)

/-- The Link/IP `Chain` as a translated `Takes`. -/
abbrev networkTakes (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) :=
  layer.Chain.Insts.Fictionet_coreLayerTakes
    (ipTakes im) (ipLayer im) lm.takes linkTold (ipLearns im)

/-- What the Link/IP `Chain` tells the transports. -/
abbrev networkTold (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) :=
  layer.Chain.Insts.Fictionet_coreLayerTold
    linkTold (ipTakes im) (ipLayer im) lm.takes (ipLearns im)
    (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerToldTooBig (ipMem im))

/-- Core's emission of the transports over the Link/IP `Chain`. -/
abbrev ifaceEmit (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) :=
  layer.Chain.Insts.Fictionet_coreLayerLayer.emit
    (transportsTakes tcp udp) (transportsTakes tcp udp).LayerInst
    (networkTakes lm im) (networkTold lm im) (transportsLearns tcp udp)

end StackDriven.Prepare
