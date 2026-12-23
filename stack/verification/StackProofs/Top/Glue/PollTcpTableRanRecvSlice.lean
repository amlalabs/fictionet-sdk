import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollTcpTableHostKept
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import StackProofs.Top.Glue.PollTcpRecvNone
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_read_into
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_none
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_slice

/-! # `recv_slice` as the host's RECEIVE

The table copies unread octets out of the row and consumes them there, in one lookup: a
RECEIVE on the row itself (`TcpHostRan.received`), with no premise on the row's clock. When
it gives no octet it makes no call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopInv (RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
  {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {out written : Slice U8}

theorem tcp_read_into_ran {at_ : Usize} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (ready : ∀ row, layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        ts.host.rows at_ = ok (some row) → RingWf (bufLaw laws) row.recv_buffer)
    (run : sockets.tcp_data.TcpSockets.read_into tcp ts at_ out = ok (answer, ts', written)) :
    TcpTableRan tcp laws mtu opens ts ts' := by
  obtain ⟨said, host, read, last, _⟩ := tcp_read_into_outcome run
  cases tcp_read_recv_at_outcome laws.rows (bufLaw laws) ready read with
  | kept rows _ same _ =>
    refine ⟨⟨[], ?_⟩, .inl (by rw [last])⟩
    rw [last]
    exact .rows (rows := rows) same (.nil _)
  | took row row1 back first second _ count place owned _ counted some_ _ consumed =>
    have ran := TcpHostRan.received (laws := laws) (deviceMtu := mtu) (opens := opens) (host := tcpAtMtu ts.host mtu)
      (nm := ⟨at_, row.generation⟩) (data := tcpNoOctets) place ⟨rfl, owned⟩ some_ (by omega) consumed (.nil _)
    exact ⟨⟨_, by rw [last]; exact ran⟩, .inl (by rw [last])⟩

/-- `recv_slice` makes one RECEIVE of the octets it gave, or none when it gave none. -/
theorem public_tcp_recv_slice_ran {h : sockets.TcpHandle} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (ready : ∀ at_ row, layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        ts.host.rows at_ = ok (some row) → RingWf (bufLaw laws) row.recv_buffer)
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp ts h out = ok (answer, ts', written)) :
    TcpTableRan tcp laws mtu opens ts ts' := by
  unfold sockets.tcp_data.TcpSockets.recv_slice at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run
    obtain ⟨_, rest⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, _⟩ := Prod.mk.inj rest
    exact .refl _
  | Ok at_ =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact tcp_read_into_ran (ready at_) run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, rest⟩ := Library.ok_pair_inj run
        obtain ⟨rfl, _⟩ := Prod.mk.inj rest
        exact .refl _
      · rcases tcp_recv_none_cases run with ⟨_, _, rfl, _⟩ | ⟨_, run⟩
        · exact .refl _
        · exact tcp_read_into_ran (ready at_) run

#print axioms public_tcp_recv_slice_ran

end StackGlue.Poll
