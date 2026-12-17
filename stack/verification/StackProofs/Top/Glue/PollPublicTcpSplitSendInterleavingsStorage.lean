import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsLedger
import StackProofs.Lemmas.StackStorageSliceVec

/-! # Rooms followed on owned and borrowed storage -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)
open TcpLayerTopDataRing (ringBytes)
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- One storage form: every history of public calls has a ledger for every handle, every
`send_written` returns, and what it adds is the caller's own where the ledger ends with a
room. -/
def TcpRoomsFollowed {TM TE B G C O : Type} (tcp : sockets.TcpMemory TM TE B G C O)
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) : Prop :=
  ∀ {R MB : Usize} {D UM UE U P Rows Addr : Type} {driver : device.Device D}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {deviceMtu : U32}
    {before after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    (calls : NativeTcpRoomCalls driver tcp udp deviceMtu before after) (handle : sockets.TcpHandle),
    calls.GivesFrom handle (fun state => TcpSendRingsWf laws state.sockets.tcp) →
    TcpSendRingsWf laws after.sockets.tcp →
    ∃ last, TcpRoomLedger laws handle none calls last ∧
      (∀ loan, last = some loan → loan.handle = handle ∧ TcpRoomStands tcp laws loan after.sockets.tcp) ∧
      ∀ count, ∃ answer table,
        sockets.tcp_data.TcpSockets.send_written tcp after.sockets.tcp handle count = ok (answer, table) ∧
        (answer = .Ok () → count ≠ 0#usize → ∃ slot conn conn', slot.val = handle.row.val ∧
          tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            after.sockets.tcp.host.rows slot = ok (some conn) ∧
          tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            table.host.rows slot = ok (some conn') ∧
          ringBytes (bufLaw laws) conn'.send_buffer =
            ringBytes (bufLaw laws) conn.send_buffer ++ tcpTail (bufLaw laws) conn.send_buffer count.val ∧
          ∀ loan, last = some loan → count.val ≤ loan.written.length ∧
            tcpTail (bufLaw laws) conn.send_buffer count.val = loan.written.val.take count.val)

theorem tcpSockets_rooms_followed {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (entries : Machines.Storage.SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) : TcpRoomsFollowed tcp laws := by
  intro R MB D UM UE U P Rows Addr driver udp deviceMtu before after calls handle wf wfAfter
  obtain ⟨last, ledger, stands⟩ := tcp_room_ledger laws entries calls wf (room := none) (by simp)
  refine ⟨last, ledger, stands, fun count => ?_⟩
  obtain ⟨answer, table, ran, _⟩ := tcpSockets_send_written_returns laws entries wfAfter handle count
  refine ⟨answer, table, ran, ?_⟩
  rintro rfl positive
  exact ledger.commit entries (by simp) wfAfter positive ran

theorem vecTcpSockets_rooms_followed : TcpRoomsFollowed vecTcpSocketsMemory vecTcpStorageLaws :=
  tcpSockets_rooms_followed _ vecTcpEntriesLawful

theorem borrowTcpSockets_rooms_followed : TcpRoomsFollowed borrowTcpSocketsMemory borrowTcpStorageLaws :=
  tcpSockets_rooms_followed _ borrowTcpEntriesLawful

end StackGlue.Poll
