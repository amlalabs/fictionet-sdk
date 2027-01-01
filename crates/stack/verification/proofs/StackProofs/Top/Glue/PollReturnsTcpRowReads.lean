import StackProofs.Top.Glue.PollReturnsTcpOpen
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveLookup
import TcpLayer.Effect.Ring.Room
import TcpLayer.Top.Calls.IoReadAnswers
import TcpLayer.Top.Runs.Read

/-! # What the socket table reads of a row returns

By place or by name, for any row the place may hold, open or not, and for a place with none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv (RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {one : p.TcpTable}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "rowAt" => layer.Rows.row p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem tcp_row_read (table : p.TcpTable) (at_ : Usize) : ∃ found, rowAt table.host.rows at_ = ok found := by
  obtain ⟨found, _, read, _⟩ := p.storage.tcpLayer.rows.1 table.host.rows at_
  exact ⟨found, read⟩

theorem TcpTableLive.rings (live : TcpTableLive p m one) {at_ : Usize} {row : conn.Conn p.B p.G}
    (read : rowAt one.host.rows at_ = ok (some row)) (owned : row.orphaned = false) :
    RingWf (bufLaw p.storage.tcpLayer) row.send_buffer ∧ RingWf (bufLaw p.storage.tcpLayer) row.recv_buffer := by
  obtain ⟨_, _, rel⟩ := live
  have wf := TcpTop.row_wf_of_rel rel read owned
  exact ⟨wf.1, wf.2.1⟩

/-- The two runs of a receive ring are no longer than a slice can be. -/
theorem TcpTableLive.readable_small (live : TcpTableLive p m one) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ first second, stream.Tcp.readable TcpMem one.host nm = ok (first, second) ∧
      first.length + second.length ≤ Usize.max := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨first, second, runs⟩ := TcpTop.readable_ok (s := tcpAtMtu one.host m.base.mtu) rel nm
  exact ⟨first, second, runs, (TcpTop.readable_fits rel runs).trans (by scalar_tac)⟩

theorem TcpTableLive.readable (live : TcpTableLive p m one) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ first second, stream.Tcp.readable TcpMem one.host nm = ok (first, second) := by
  obtain ⟨first, second, run, _⟩ := live.readable_small nm
  exact ⟨first, second, run⟩

theorem tcp_error_returns (error : user.CallError) : ∃ said, tcp_error_of error = ok said := by
  unfold tcp_error_of
  cases error <;> exact ⟨_, rfl⟩

theorem tcp_recv_error_returns (error : fictionet_interface_streams.tcp.TcpError) :
    ∃ said, sockets.tcp_data.recv_error error = ok said := by
  unfold sockets.tcp_data.recv_error
  cases error <;> exact ⟨_, rfl⟩

theorem tcp_read_refusal_returns (table : p.TcpTable) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ refusal, stream.Tcp.read_refusal TcpMem table.host nm = ok refusal := by
  obtain ⟨found, read⟩ := tcp_row_read table nm.row
  exact ⟨_, TcpTop.read_refusal_eq read⟩

theorem tcp_listens_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ listens, sockets.tcp_data.TcpSockets.listens p.tcp table at_ = ok listens := by
  obtain ⟨found, read⟩ := tcp_row_read table at_
  obtain ⟨listens, asked, _⟩ := tcp_listens_eq (tcp := p.tcp) read
  exact ⟨listens, asked⟩

theorem tcp_recv_empty_returns (table : p.TcpTable) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ answer, sockets.tcp_data.TcpSockets.recv_empty p.tcp table nm = ok answer := by
  obtain ⟨listens, asked⟩ := tcp_listens_returns table nm.row
  obtain ⟨refusal, read⟩ := tcp_read_refusal_returns table nm
  rw [tcp_recv_empty_eq asked read]
  split
  · exact ⟨_, rfl⟩
  cases refusal with
  | none => exact ⟨_, rfl⟩
  | some error =>
    exact tcp_recv_error_returns error

theorem TcpTableLive.layer_status (live : TcpTableLive p m one) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ status, stream.Tcp.status TcpMem one.host nm = ok status := by
  obtain ⟨found, read⟩ := tcp_row_read one nm.row
  by_cases named : ∃ row, found = some row ∧ (row.generation = nm.generation ∧ row.orphaned = false) ∧
      row.incarnation.state ≠ .Closed
  · obtain ⟨row, rfl, owned, open_⟩ := named
    obtain ⟨status, run, _⟩ := TcpTop.status_live read owned open_ (live.rings read owned.2).1.sized.2.1
    exact ⟨_, run⟩
  · exact ⟨_, TcpTop.status_none read fun row same owned =>
      by_contra fun open_ => named ⟨row, same, owned, open_⟩⟩

theorem tcp_row_unread_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ count, stream.Tcp.row_unread TcpMem table.host at_ = ok count := by
  obtain ⟨_ | _, read⟩ := tcp_row_read table at_
  · exact ⟨_, (TcpTop.row_reads_none read).2.1⟩
  · exact ⟨_, TcpTop.row_unread_some read⟩

theorem tcp_row_ready_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ ready, stream.Tcp.row_ready TcpMem table.host at_ = ok ready := by
  obtain ⟨_ | _, read⟩ := tcp_row_read table at_
  · exact ⟨_, (TcpTop.row_reads_none read).2.2.1⟩
  · exact ⟨_, TcpTop.row_ready_some read⟩

theorem tcp_row_may_recv_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ may, stream.Tcp.row_may_recv TcpMem table.host at_ = ok may := by
  obtain ⟨_ | _, read⟩ := tcp_row_read table at_
  · exact ⟨_, (TcpTop.row_reads_none read).2.2.2.2.1⟩
  · exact ⟨_, TcpTop.row_may_recv_some read⟩

theorem tcp_row_may_send_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ may, stream.Tcp.row_may_send TcpMem table.host at_ = ok may := by
  obtain ⟨_ | _, read⟩ := tcp_row_read table at_
  · exact ⟨_, (TcpTop.row_reads_none read).2.2.2.1⟩
  · exact ⟨_, TcpTop.row_may_send_some read⟩

theorem TcpTableLive.row_can_send (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ can, stream.Tcp.row_can_send TcpMem one.host at_ = ok can := by
  obtain ⟨_ | row, read⟩ := tcp_row_read one at_
  · exact ⟨_, (TcpTop.row_reads_none read).2.2.2.2.2.1⟩
  · obtain ⟨_, _, rel⟩ := live
    obtain ⟨_, free, _⟩ := Library.ok_of_spec (Usize.sub_spec (TcpTop.row_sized_of_rel rel read).1.2.1)
    exact ⟨_, TcpTop.row_can_send_some read (TcpEffect.room_eq.trans free)⟩

end StackGlue.Poll
