import StackProofs.Top.Glue.PollLayerLiveHistoryCore
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLive
import StackProofs.Top.Glue.PollPublicSocketObservationsUdp
import StackProofs.Top.Glue.PollUdpConfiguredStable

/-! # What a reached state gives the TCP and UDP reads

The public UDP reads need both queues of every row to read back, and the reads
of a live TCP connection need the row facts of the TCP host. Each comes from
the relation a reached state has. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Tcp

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
variable {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : fictionet_layer_tcp.memory.Config}
variable {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The row facts of a TCP host in the reached relation. -/
theorem tcp_rows_of_open_resolution {host : fictionet_layer_tcp.Tcp TM B G C O} {log history}
    (reached : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log history) :
    ∃ cs l, TcpLayerTopInv.RowsBody mem laws config key cookieKey deviceMtu host cs l := by
  obtain ⟨_, _, top, _, _, _, _⟩ := reached
  obtain ⟨cs, _, rows, _, _⟩ := top.witness
  exact ⟨cs, _, rows.1.toRowsBody⟩

end Tcp

section TcpReads

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

/-- At a reached state every read of a live connection is the observed one. The
relation is asked of the joined layers, whose TCP rows read as the native ones. -/
theorem tcpSockets_live_observations_of_reached
    {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    (entries : Machines.Storage.SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {config : fictionet_layer_tcp.memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32} {s : iface.InterfaceOf R MB} {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr} {log history}
    (related : RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s ss control joined)
    (reached : TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst laws config key
      cookieKey deviceMtu joined.upper.first log history)
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : fictionet_layer_tcp.conn.Conn B G}
    (at_ : TcpLiveAt tcp ss.tcp handle slot entry row) : TcpLiveObservations tcp laws ss.tcp handle slot entry row := by
  have native := openResolutionRelWithSettle_of_rowsAgree related.1 reached
  have same : { joined.upper.first with rows := ss.tcp.host.rows } = ss.tcp.host := by rw [related.2]; rfl
  rw [same] at native
  obtain ⟨_, _, rows⟩ := tcp_rows_of_open_resolution native
  exact tcpSockets_live_observations laws entries rows at_

end TcpReads

section Udp

open fictionet_layer_udp UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue

variable {TM UM TE UE B G C O U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- A row the native table has lies under its count. -/
theorem udp_row_inside {rows : Rows} {n slot : Usize} {row : Socket U P}
    (law : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok n)
    (read : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row rows slot =
      ok (some row)) : slot.val < n.val := by
  by_contra past
  have none := law.2.2.1 rows n slot count (by omega)
  rw [read] at none
  cases Library.ok_inj none

/-- At a reached state of the configured relation both queues of every UDP row
read back. -/
theorem udpQueuesRead_of_configured {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {table : sockets.udp.UdpSockets UM UE U P Rows Addr} {log history}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (reached : UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n table.udp log history) :
    UdpQueuesRead udp table := by
  obtain ⟨_, _, state⟩ := reached
  intro slot row read
  have stands := state.body.fifo slot row (udp_row_inside storage.rows state.body.count read) read
  obtain ⟨held, metas, octets, rx⟩ := stands.rx
  obtain ⟨sent, metas', octets', tx⟩ := stands.tx
  exact ⟨⟨held, metas, octets, rx.view, rx.datagrams⟩, sent, metas', octets', tx.view⟩

end Udp

#print axioms tcpSockets_live_observations_of_reached
#print axioms udpQueuesRead_of_configured

end StackGlue.Poll
