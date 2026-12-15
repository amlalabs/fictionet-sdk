import StackProofs.Top.Glue.PollClosingTcpCalls
import StackProofs.Top.Glue.PollLayerLiveHistoryParametric

/-! The native closing sweep extends histories from the live egress output. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage TcpLayerTopJoin

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {EL BL UL WL DL EI BI UI WI DI ET BT UT WT DT EU BU UU WU DU QU AU : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Replay the closing calls from the live egress point and use their local
scheduler segment to preserve all component histories. -/
theorem finish_egress_poll_preserves_layerStatesLive
    {Q A : Type} {api : Api Layers Q A} {deviceMtu : U32}
    {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {linkRfc : Rfc EL BL UL WL DL} {linkReading : PollLinkReading BL UL WL DL}
    {ipRfc : Rfc EI BI UI WI DI} {ipReading : PollIpReading BI UI WI DI}
    {tcpRfc : Rfc ET BT UT WT DT}
    {tcpReading : PollTcpReading BT UT WT DT TcpSettleCall TcpSettleAnswer}
    {udpRfc : Rfc EU BU UU WU DU} {udpReading : PollUdpReading BU UU WU DU QU AU}
    {linkBound linkBack linkRel linkSized linkDevice}
    {ipBound ipBack ipRel ipSized ipAdmits ipArrival}
    {tcpBound tcpRel tcpAdmits tcpArrival udpBound udpRel udpAdmits udpArrival}
    {bundleInitial initial joined : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu) udpApi
      linkRfc linkReading linkBound linkBack linkRel linkSized linkDevice
      ipRfc ipReading ipBound ipBack ipRel ipSized ipAdmits ipArrival
      tcpRfc tcpReading tcpBound tcpRel tcpAdmits tcpArrival
      udpRfc udpReading udpBound udpRel udpAdmits udpArrival bundleInitial}
    {mid out : State} {control : Control} {swept : Bool}
    (rowsLaw : RowsLawful rowOps)
    (embed : ∀ {before after}, PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi)
      before after → PollReach tcp udp api before after)
    (prior : PollReach tcp udp api initial joined)
    (related : RelatedByRows rowOps mid.ifaceState mid.sockets control joined)
    (live : LayerStatesLive bundle joined)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets))
    (ifaceEq : mid.ifaceState = out.ifaceState) :
    ∃ final,
      PollReach tcp udp api initial final ∧
      PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) joined final ∧
      RelatedByRows rowOps out.ifaceState out.sockets control final ∧
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets ∧
      LayerStatesLive bundle final := by
  obtain ⟨final, _, segment, kept, book⟩ :=
    finish_egress_poll_reaches_with_tcp_calls (deviceMtu := deviceMtu) (udpApi := udpApi)
      rowsLaw (initial := joined) Reach.start related sweep ifaceEq
  have scheduled : PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) joined final :=
    segment.withScheduleCalls
  exact ⟨final, prior.append (embed scheduled), scheduled, kept, book,
    layerStatesLive_of_schedule_from live scheduled⟩

#print axioms finish_egress_poll_preserves_layerStatesLive

end StackGlue.Poll
