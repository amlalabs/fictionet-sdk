import StackProofs.Top.Glue.PollPublicTcpLoopbackShown
import StackProofs.Top.Glue.PollTcpClosedReadCall
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleStatus
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveStatus
import StackProofs.Top.Glue.PollPublicTcpLoopbackCloseSpec

/-! # The octets of a CLOSED row, read once

The accepted socket kept its handle while its connection closed, and left octets unread. A read
into a buffer with room for all of them gives them, in order. From then on every read answers that
the peer finished, and changes neither the sockets nor the buffer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing
open TcpLayerTopDataUserClosed (closedRead)

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

/-- The octet rings of the rows. -/
noncomputable abbrev bufs := bufLaw vecTcpStorageLaws

/-- Row 0 of the table is CLOSED, its peer finished, its buffer holds `data`, and `handle` names it. -/
structure ClosedRowAt (table : Net.TcpTable) (handle : sockets.TcpHandle) (entry : sockets.TcpEntry)
    (row other : LoopbackTcpRow) (extra : Option LoopbackTcpRow) (data : List U8) : Prop where
  named : sockets.tcp.TcpSockets.row_of Net.tcp table handle = ok (.Ok 0#usize)
  slot : handle.row = 0#u32
  entryAt : table.entries.val[0]? = some entry
  tag : entry.tag = handle.tag
  opened : entry.opened = some row.generation
  rows : table.host.rows = loopbackTcpRowsOf row other extra
  closed : row.incarnation.state = .Closed
  owned : row.orphaned = false
  finished : row.incarnation.recv.fin = true
  received : RingWf bufs row.recv_buffer
  sends : RingWf bufs row.send_buffer
  octets : ringBytes bufs row.recv_buffer = data

namespace ClosedRowAt

variable {table : Net.TcpTable} {handle : sockets.TcpHandle} {entry : sockets.TcpEntry}
  {row other : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {data : List U8}

theorem live (at_ : ClosedRowAt table handle entry row other extra data) :
    TcpLiveAt Net.tcp table handle 0#usize entry row where
  selected := at_.named
  place := by rw [at_.slot]; rfl
  entryAt := ⟨_, rfl, at_.entryAt⟩
  tag := at_.tag
  opened := at_.opened
  rowAt := by rw [at_.rows]; exact loopbackTcpRowsOf_row0 _ _ _
  owned := at_.owned

/-- The buffer holds as many octets as it counts. -/
theorem length (at_ : ClosedRowAt table handle entry row other extra data) :
    row.recv_buffer.len.val = data.length := by
  rw [← at_.octets]
  by_cases cap : 0 < (bufs.view row.recv_buffer.storage).length
  · exact (ringSlice_length _ _ _ cap).symm
  · have none_ := at_.received.2.2.2 (Nat.eq_zero_of_not_pos cap)
    simp [ringBytes, ringSlice, none_.2]

/-- What the status says of the row: closed, with its unread octets and nothing else. -/
theorem status (at_ : ClosedRowAt table handle entry row other extra data) :
    ∃ status, sockets.tcp.TcpSockets.status Net.tcp table handle = ok (.Ok status) ∧ status.state = .Closed ∧
      (status.can_recv = true ↔ data ≠ []) ∧ status.recv_queue.val = data.length := by
  obtain ⟨status, run, live⟩ := tcpSockets_status_live vecTcpStorageLaws at_.live at_.sends
  refine ⟨status, run, by rw [live.state, at_.closed]; rfl, live.can_recv.trans ?_, by rw [live.recv_queue, at_.length]⟩
  rw [not_iff_not]
  constructor
  · intro none_
    have := at_.length
    rw [none_] at this
    exact List.length_eq_zero_iff.mp this.symm
  · intro none_
    exact UScalar.eq_of_val_eq (by rw [at_.length, none_]; rfl)

/-- The read of all the octets. It leaves the row as it was but for its buffer, which is empty. -/
theorem read (at_ : ClosedRowAt table handle entry row other extra data) {out : Slice U8} (some_ : data ≠ [])
    (room : data.length ≤ out.length) :
    ∃ count shown buffer cold mask filled drained,
      sockets.tcp_data.TcpSockets.recv_slice Net.tcp table handle out = ok (.Ok count, drained, filled) ∧
      count.val = data.length ∧ filled.val = data ++ out.val.drop data.length ∧
      ClosedRowAt drained handle { entry with shown := shown } (closedRead row row.now buffer cold mask) other extra [] ∧
      drained.entries.val = table.entries.val.set 0 { entry with shown := shown } ∧
      TcpOnlyRows Net.tcp 0#usize table drained (loopbackTcpRowsOf (closedRead row row.now buffer cold mask) other extra) := by
  have pos : 0 < data.length := List.length_pos_iff.mpr some_
  have len := at_.length
  obtain ⟨back, place, put⟩ := loopbackTcpRowsOf_row_mut0 row other extra
  obtain ⟨count, buffer, cold, mask, filled, drained, run, kept, counted, ring, left, bytes⟩ :=
    tcpSockets_recv_slice_closed (tcp := Net.tcp) vecTcpStorageLaws vecTcpEntriesLawful at_.live (back := back)
      (out := out)
      (by rw [at_.rows]; exact place) at_.closed at_.received (by omega) (by omega)
  replace kept : TcpOnlyRows Net.tcp 0#usize table drained (loopbackTcpRowsOf (closedRead row row.now buffer cold mask) other extra) :=
    put _ ▸ kept
  have all : count.val = data.length := by omega
  have zero : buffer.len.val = 0 := by omega
  obtain ⟨mid, moved, same⟩ := kept.entries
  obtain ⟨shown, wrote⟩ := loopback_shown_moved moved at_.entryAt
  rw [← same] at wrote
  have entryAt : drained.entries.val[0]? = some { entry with shown := shown } := by
    rw [wrote]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_.entryAt).1
  refine ⟨count, shown, buffer, cold, mask, filled, drained, run, all, ?_, ?_, wrote, kept⟩
  · have octets : ringBytes (bufLaw vecTcpStorageLaws) row.recv_buffer = data := at_.octets
    exact bytes.trans (by erw [octets]; rw [all, List.take_length])
  · exact {
      named := row_of_at_entry (UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq, at_.slot]; rfl))
        entryAt at_.tag.symm
      slot := at_.slot, entryAt := entryAt, tag := at_.tag, opened := at_.opened
      rows := by rw [kept.host], closed := at_.closed, owned := at_.owned, finished := at_.finished
      received := ring, sends := at_.sends
      octets := by
        show ringBytes bufs buffer = []
        unfold ringBytes
        rw [zero]
        simp [ringSlice] }

/-- Once the buffer is empty a read answers that the peer finished, and leaves everything. -/
theorem read_finished (at_ : ClosedRowAt table handle entry row other extra []) (out : Slice U8) :
    sockets.tcp_data.TcpSockets.recv_slice Net.tcp table handle out = ok (.Err .Finished, table, out) := by
  obtain ⟨back, place, put⟩ := loopbackTcpRowsOf_row_mut0 row other extra
  exact tcpSockets_recv_slice_finished (tcp := Net.tcp) out at_.live (back := back) (by rw [at_.rows]; exact place)
    ((put row).trans at_.rows.symm) at_.closed at_.finished (UScalar.eq_of_val_eq (by rw [at_.length]; rfl))

end ClosedRowAt

#print axioms ClosedRowAt.status
#print axioms ClosedRowAt.read
#print axioms ClosedRowAt.read_finished

end StackGlue.Poll.TcpLoopback
