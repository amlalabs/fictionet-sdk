import NetProofs.Lemmas.TopCore
import LinkLayer.Top.Nd.Bridge

/-! # Top-level `fictionet-net` stack theorems (`net_meets_rfc`, `net_on_time`)

Plugs `LinkLayerNdBridge.link_meets_rfc` into `NetTopCore` (`Stack.new` ↔
`Link.new` + `Ip.build`, `IpLayerTop.ip_meets_rfc`,
`TcpLayerTop.tcp_meets_rfc` / `TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`,
and `UdpLayerTop.udp_meets_rfc`) to discharge the top-level four-layer stack
safety and timeliness theorems `net_meets_rfc`, `net_on_time`,
`net_meets_rfc_open`, and `net_on_time_open`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open NetTopCore
open scoped TcpLayerTop

set_option autoImplicit false

namespace NetTop

/-- **Top safety theorem (`net_meets_rfc`)**: the four-layer network stack built
from `Stack.new` (`link` + `ip`), `Tcp`, and `Udp.new` meets the composed RFC
specifications of Link, IP, TCP, and UDP (`Machines.Calls.StackMeetsRfc`). -/
theorem net_meets_rfc {M Bf Rn Rw Ow Secret UX UM UP UR UAD : Type} {medium : fictionet_layer_link.Medium}
    {address : Std.Array U8 6#usize} {mtu : Usize} {source : fictionet_core.entropy.NdSource} {st : Stack}
    {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow} (cfgOf : Secret → TcpProtoSpec.LocalConfig)
    (secret : Secret) (tolPpm : Nat) (tcfg : TcpProtoSpec.EndpointConfig) {tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {tn : Usize}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD} {ucfg : fictionet_layer_udp.memory.Config}
    {uhost : fictionet_layer_udp.memory.HostConfig} {uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD} {udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hinit : NetStackInit medium address mtu source st tmem tcp₀ tn umem ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧ Machines.Calls.StackMeetsRfc netRouted netLinkTakes netIpTakes
        (netTcpTakes tmem) (netUdpTakes umem)
        netLinkApi netIpApi (Machines.Calls.Api.none _) (netUdpApi umem)
        (netLinkRfc medium address source) _root_.Link.Calls.linkReading
        (netIpRfc mtu) RfcFormIpReading.ipReading
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcfg)
        tcpReadingN
        (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
        _root_.Link.Calls.linkMaxFrame RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.maxIpPayload Udp.maxLength
        (fun _ _ => True) (fun _ _ => True) Udp.Host.udpBack
        (fun _ _ => False) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSizedDown _root_.Link.Calls.linkSized
        (fun rq n => n = rq.payload.val) (fun _ _ => True) (fun _ _ => True) :=
  net_meets_rfc_of_link LinkLayerNdBridge.link_meets_rfc cfgOf secret tolPpm tcfg hinit

/-- **Top driven-run liveness/timeliness theorem (`net_on_time`)**: on every
`DrivenReach` run from `netStackOf st tcp₀ udp₀` to state `s` at time `T`, the
stack satisfies `StackOnTime` (joined Link/IP/TCP/UDP logs, each with no
missed RFC deadline unless what crossed the stack holds a deferral at a call
before `T`). -/
theorem net_on_time {M Bf Rn Rw Ow Secret UX UM UP UR UAD : Type} {medium : fictionet_layer_link.Medium}
    {address : Std.Array U8 6#usize} {mtu : Usize} {source : fictionet_core.entropy.NdSource} {st : Stack}
    {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow} (cfgOf : Secret → TcpProtoSpec.LocalConfig)
    (secret : Secret) (tolPpm : Nat) (tcfg : TcpProtoSpec.EndpointConfig) {tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {tn : Usize}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD} {ucfg : fictionet_layer_udp.memory.Config}
    {uhost : fictionet_layer_udp.memory.HostConfig} {uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD} {udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hinit : NetStackInit medium address mtu source st tmem tcp₀ tn umem ucfg uhost uarenas udp₀) {T : Nat} {s}
    {D : List U64}
    (run : Machines.Calls.DrivenReach (Machines.Calls.stackT netRouted netLinkTakes netIpTakes (netTcpTakes tmem) (netUdpTakes umem)) (Machines.Calls.stackApi (Machines.Calls.Api.none _) (netUdpApi umem)) (Machines.Calls.pairBackUp (fun _ _ => False) (fun _ _ => True)) (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True)) (Machines.Calls.stackInside netRouted netLinkTakes netIpTakes (netTcpTakes tmem) (netUdpTakes umem)) (netStackOf st tcp₀ udp₀) T s D) :
    StackOnTime netRouted
      (netLinkRfc medium address source) _root_.Link.Calls.linkReading
      (netIpRfc mtu) RfcFormIpReading.ipReading
      (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcfg)
      tcpReadingN
      (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
      s T D :=
  net_on_time_of_link LinkLayerNdBridge.link_meets_rfc cfgOf secret tolPpm tcfg hinit run

#print axioms net_meets_rfc
#print axioms net_on_time

/-- **Open-API whole-stack safety theorem (`net_meets_rfc_open`)**:
plugs `LinkLayerNdBridge.link_meets_rfc` and
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged` (full `TcpHostCall` user API over
`Tcp.new` on its own key) into the four-layer `StackMeetsRfc` join. -/
theorem net_meets_rfc_open {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (source : fictionet_core.entropy.NdSource) (st : Stack)
    (key : Std.Array U8 32#usize) (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_BufferSliceU8Inst tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_RunsSliceRunInst tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_OwedSliceOwedInst tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config) (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig) (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD)
    (hinit : NetOpenStackInit medium address mtu source st key tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧
      Machines.Calls.StackMeetsRfc netRouted netLinkTakes netIpTakes
        (netTcpTakes tmem) (netUdpTakes umem)
        netLinkApi netIpApi (netTcpOpenApi tmem) (netUdpApi umem)
        (netLinkRfc medium address source) _root_.Link.Calls.linkReading
        (netIpRfc mtu) RfcFormIpReading.ipReading
        (TcpProtoSpec.HostCalls.tcpHostForm tcfg.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
        _root_.Link.Calls.linkMaxFrame RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.maxIpPayload Udp.maxLength
        (fun _ _ => True) (fun _ _ => True) Udp.Host.udpBack
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSizedDown _root_.Link.Calls.linkSized
        (fun rq n => n = rq.payload.val) (fun _ _ => True) (fun _ _ => True) :=
  net_meets_rfc_open_of_link LinkLayerNdBridge.link_meets_rfc
    medium address mtu source st key tmem tBuf tRuns tRows tOwed
    tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀ hinit

/-- **Open-API whole-stack driven-run timeliness theorem (`net_on_time_open`)**:
on every `DrivenReach` run over the full open-API `(TcpHostCall, ToUdp)` stack,
`StackOnTime` holds at time `T`. -/
theorem net_on_time_open {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (source : fictionet_core.entropy.NdSource) (st : Stack)
    (key : Std.Array U8 32#usize) (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_BufferSliceU8Inst tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_RunsSliceRunInst tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_OwedSliceOwedInst tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config) (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig) (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD)
    (hinit : NetOpenStackInit medium address mtu source st key tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀)
    {T : Nat} {s} {D : List U64}
    (run : Machines.Calls.DrivenReach
      (Machines.Calls.stackT netRouted netLinkTakes netIpTakes (netTcpTakes tmem) (netUdpTakes umem))
      (Machines.Calls.stackApi (netTcpOpenApi tmem) (netUdpApi umem))
      (Machines.Calls.pairBackUp (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.stackInside netRouted netLinkTakes netIpTakes (netTcpTakes tmem) (netUdpTakes umem))
      (netStackOf st tcp₀ udp₀) T s D) :
    StackOnTime netRouted
      (netLinkRfc medium address source) _root_.Link.Calls.linkReading
      (netIpRfc mtu) RfcFormIpReading.ipReading
      (TcpProtoSpec.HostCalls.tcpHostForm tcfg.receive_bytes key)
      TcpProtoSpec.HostCalls.tcpReading
      (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
      s T D :=
  net_on_time_open_of_link LinkLayerNdBridge.link_meets_rfc
    medium address mtu source st key tmem tBuf tRuns tRows tOwed
    tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀ hinit run

#print axioms net_meets_rfc_open
#print axioms net_on_time_open

end NetTop
