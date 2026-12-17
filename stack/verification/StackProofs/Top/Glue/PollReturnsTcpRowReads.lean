import StackProofs.Top.Glue.PollReturnsTcpOpen
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveLookup
import TcpLayer.Effect.Tcp.TcpErrorOf
import TcpLayer.Effect.User.Receive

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
    (read : rowAt one.host.rows at_ = ok (some row)) :
    RingWf (bufLaw p.storage.tcpLayer) row.send_buffer ∧ RingWf (bufLaw p.storage.tcpLayer) row.recv_buffer := by
  obtain ⟨_, _, rel⟩ := live
  exact open_resolution_rows_ringWf rel read

theorem tcp_named_returns (table : p.TcpTable) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ found, stream.Tcp.named TcpMem table.host nm = ok found ∧
      ∀ row, found = some row → rowAt table.host.rows nm.row = ok (some row) := by
  obtain ⟨found, read⟩ := tcp_row_read table nm.row
  cases found with
  | none => exact ⟨_, (TcpEffect.named_effect _ _ _ _).mpr (.missing read), fun _ same => by cases same⟩
  | some row =>
    by_cases owns : TcpEffect.ownsName row nm.generation
    · exact ⟨_, (TcpEffect.named_effect _ _ _ _).mpr (.live read owns), fun _ same => by cases same; exact read⟩
    · exact ⟨_, (TcpEffect.named_effect _ _ _ _).mpr (.stale read owns), fun _ same => by cases same⟩

theorem TcpTableLive.readable (live : TcpTableLive p m one) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ first second, stream.Tcp.readable TcpMem one.host nm = ok (first, second) := by
  unfold stream.Tcp.readable
  obtain ⟨found, read, held⟩ := tcp_named_returns one nm
  simp only [read, Std.bind_ok]
  cases found with
  | none => exact ⟨_, _, by simp only [lift, Std.bind_ok]; rfl⟩
  | some row =>
    obtain ⟨first, second, run, _⟩ := tcpUnreadRuns_of_front (bufLaw p.storage.tcpLayer) row.recv_buffer
      (live.rings (held row rfl)).2
    exact ⟨first, second, run⟩

theorem tcp_error_returns (error : user.CallError) : ∃ said, tcp_error_of error = ok said := by
  rw [TcpEffect.tcp_error_of_eq]
  cases error <;> exact ⟨_, rfl⟩

theorem tcp_read_empty_returns (row : conn.Conn p.B p.G) :
    ∃ refusal, stream.read_empty_at (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst (TcpMem).coreconvertAsMutSelf_BufferSliceU8Inst
      (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst row = ok refusal := by
  unfold stream.read_empty_at
  rw [TcpEffect.receive_end_eq, Std.bind_ok]
  cases TcpEffect.receiveEnd row with
  | none => cases row.incarnation.state <;> simp
  | some error =>
    obtain ⟨said, named⟩ := tcp_error_returns error
    simp only [named, Std.bind_ok]
    exact ⟨_, rfl⟩

theorem tcp_recv_error_returns (error : fictionet_interface_streams.tcp.TcpError) :
    ∃ said, sockets.tcp_data.recv_error error = ok said := by
  unfold sockets.tcp_data.recv_error
  cases error <;> exact ⟨_, rfl⟩

theorem tcp_read_refusal_returns (table : p.TcpTable) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ refusal, stream.Tcp.read_refusal TcpMem table.host nm = ok refusal := by
  unfold stream.Tcp.read_refusal
  obtain ⟨found, read, _⟩ := tcp_named_returns table nm
  simp only [read, Std.bind_ok]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact tcp_read_empty_returns row

theorem tcp_recv_empty_returns (table : p.TcpTable) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ answer, sockets.tcp_data.TcpSockets.recv_empty p.tcp table nm = ok answer := by
  unfold sockets.tcp_data.TcpSockets.recv_empty
  obtain ⟨refusal, read⟩ := tcp_read_refusal_returns table nm
  simp only [read, Std.bind_ok]
  cases refusal with
  | none => exact ⟨_, rfl⟩
  | some error =>
    obtain ⟨said, named⟩ := tcp_recv_error_returns error
    simp only [named, Std.bind_ok]
    exact ⟨_, rfl⟩

theorem TcpTableLive.layer_status (live : TcpTableLive p m one) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ status, stream.Tcp.status TcpMem one.host nm = ok status := by
  unfold stream.Tcp.status
  obtain ⟨found, read⟩ := tcp_row_read one nm.row
  simp only [read, Std.bind_ok]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    simp only [conn.Conn.matches_name_eq, Std.bind_ok]
    split
    · obtain ⟨room, free, _⟩ := tcpSendRoom_of_wf (bufLaw p.storage.tcpLayer) row.send_buffer (live.rings read).1
      obtain ⟨here, there, ends⟩ : ∃ here there, addresses_of row.incarnation.ends.network = ok (here, there) := by
        cases row.incarnation.ends.network <;>
          simp [TcpEffect.addresses_of_eq, fictionet_core.addresses.Address.v4, fictionet_core.addresses.Address.v6, lift]
      rw [TcpEffect.tcp_status_of_eq]
      simp only [ends, free, Std.bind_ok, uncurry_apply_pair, TcpEffect.tcp_state_of_eq]
      cases row.incarnation.state <;> cases row.incarnation.send.fin <;> simp
    · exact ⟨_, rfl⟩

theorem tcp_row_unread_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ count, stream.Tcp.row_unread TcpMem table.host at_ = ok count := by
  unfold stream.Tcp.row_unread
  obtain ⟨found, read⟩ := tcp_row_read table at_
  simp only [read, Std.bind_ok]
  cases found <;> exact ⟨_, rfl⟩

theorem tcp_row_ready_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ ready, stream.Tcp.row_ready TcpMem table.host at_ = ok ready := by
  unfold stream.Tcp.row_ready
  obtain ⟨count, read⟩ := tcp_row_unread_returns table at_
  simp only [read, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem tcp_row_may_recv_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ may, stream.Tcp.row_may_recv TcpMem table.host at_ = ok may := by
  unfold stream.Tcp.row_may_recv
  obtain ⟨found, read⟩ := tcp_row_read table at_
  simp only [read, Std.bind_ok]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    dsimp only
    cases row.incarnation.state <;> simp

theorem tcp_row_may_send_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ may, stream.Tcp.row_may_send TcpMem table.host at_ = ok may := by
  unfold stream.Tcp.row_may_send
  obtain ⟨found, read⟩ := tcp_row_read table at_
  simp only [read, Std.bind_ok]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    dsimp only
    cases row.incarnation.state <;> cases row.incarnation.send.fin <;> simp

theorem TcpTableLive.row_can_send (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ can, stream.Tcp.row_can_send TcpMem one.host at_ = ok can := by
  unfold stream.Tcp.row_can_send
  obtain ⟨found, read⟩ := tcp_row_read one at_
  simp only [read, Std.bind_ok]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    obtain ⟨room, free, _⟩ := tcpSendRoom_of_wf (bufLaw p.storage.tcpLayer) row.send_buffer (live.rings read).1
    simp only [free]
    cases row.incarnation.state <;> cases row.incarnation.send.fin <;> simp

#print axioms TcpTableLive.readable
#print axioms TcpTableLive.layer_status
#print axioms TcpTableLive.row_can_send

end StackGlue.Poll
