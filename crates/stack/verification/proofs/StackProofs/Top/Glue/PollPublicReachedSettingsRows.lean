import StackProofs.Top.Glue.PollTcpRowsAgree
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLive
import StackProofs.Top.Glue.PollPublicSocketObservationsUdp
import StackProofs.Top.Glue.PollUdpRetainedBundleShadow
import TcpLayer.Top.Calls.IoAnswersCore
import UdpLayer.Top.RowsOk

/-! # What a reached state gives the TCP and UDP reads

The public UDP reads need both queues of every row to read back, and the reads
of a live TCP connection need the row facts of the TCP host. Each comes from
the relation a reached state has. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section TcpReads

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

/-- At a reached state every read of a live connection is the observed one. The
relation is asked of the joined layers, whose TCP rows read as the native ones. -/
theorem tcpSockets_live_observations_of_reached
    {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    (entries : Machines.Storage.SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32} {s : ifaceOn! lm im} {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control : Control} {joined : Joined lm im TM UM B G C O U P Rows Addr} {log history}
    (related : RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s ss control joined)
    (reached : TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst laws config key
      cookieKey deviceMtu joined.upper.first log history)
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : fictionet_layer_tcp.conn.Conn B G}
    (at_ : TcpLiveAt tcp ss.tcp handle slot entry row) : TcpLiveObservations tcp laws ss.tcp handle slot entry row := by
  have native := openResolutionRelWithSettle_of_rowsAgree related.1 reached
  have same : { joined.upper.first with rows := ss.tcp.host.rows } = ss.tcp.host := by rw [related.2]; rfl
  rw [same] at native
  obtain ⟨sends, received, -⟩ := TcpTop.row_wf_of_rel native at_.rowAt at_.owned
  exact ⟨tcpSockets_status_live laws at_ sends, tcpSockets_peek_live laws at_ received,
    tcpSockets_peek_slice_live laws entries at_ received⟩

end TcpReads

section Udp

open fictionet_layer_udp UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue

variable {TM UM TE UE B G C O U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- A row the native table has lies under its count. -/
theorem udp_row_inside {rows : Rows} {n slot : Usize} {row : Socket U P}
    (law : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok n)
    (read : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row rows slot =
      ok (some row)) : slot.val < n.val := (udpRowsOkOfLawful law).inside count read

end Udp

#print axioms tcpSockets_live_observations_of_reached
end StackGlue.Poll
