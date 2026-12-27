import StackProofs.Effect.Tx.LinkIpChain
import FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_arrive
import FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTold_told
import FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_arrive
import FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLearns_learned
import FictionetInterfaceDatagrams.Groups.upward_protocol
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerToldTooBig_told
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_c55109f799daa171
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLearnsTooBig_learned
import FictionetLayerUdp.Groups.PROTOCOL
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_574c2b8d3bf1093c
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLearnsTooBig_learned
import FictionetLayerTcp.Groups.PROTOCOL
import FictionetInterfaceDatagrams.Groups.Up_Insts_Fictionet_coreLayerRouted_protocol

/-! # The four stack layers as core's joins: the transport `Pair` over the Link/IP `Chain` -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core
set_option autoImplicit false

namespace StackDriven.Prepare

open StackEffect.Tx (linkMem ipMem)

variable {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- TCP and UDP as one translated `Pair` of `Takes`. -/
abbrev transportsTakes :=
  layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither
    (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple udp)
    (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal udp)
    (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple tcp)
    (fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted
      (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)))

/-- What the transport pair learns from IP. -/
abbrev transportsLearns :=
  layer.Pair.Insts.Fictionet_coreLayerLearns
    (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple udp)
    (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal udp)
    (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple tcp)
    (fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted
      (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)))
    (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig udp)
    (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig tcp)

/-- The Link/IP `Chain` as a translated `Takes`. -/
abbrev networkTakes (R MB : Usize) :=
  layer.Chain.Insts.Fictionet_coreLayerTakes
    (ipTakes R MB) (ipLayer R MB) linkTakes linkTold (ipLearns R MB)

/-- What the Link/IP `Chain` tells the transports. -/
abbrev networkTold (R MB : Usize) :=
  layer.Chain.Insts.Fictionet_coreLayerTold
    linkTold (ipTakes R MB) (ipLayer R MB) linkTakes (ipLearns R MB)
    (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerToldTooBig (ipMem R MB))

/-- Core's preparation of the transports over the Link/IP `Chain`. -/
abbrev ifacePrepare (R MB : Usize) :=
  layer.Chain.Insts.Fictionet_coreLayerLayer.prepare
    (transportsTakes tcp udp) (transportsTakes tcp udp).LayerInst
    (networkTakes R MB) (networkTold R MB) (transportsLearns tcp udp)

/-- Core's emission of the transports over the Link/IP `Chain`. -/
abbrev ifaceEmit (R MB : Usize) :=
  layer.Chain.Insts.Fictionet_coreLayerLayer.emit
    (transportsTakes tcp udp) (transportsTakes tcp udp).LayerInst
    (networkTakes R MB) (networkTold R MB) (transportsLearns tcp udp)

end StackDriven.Prepare
