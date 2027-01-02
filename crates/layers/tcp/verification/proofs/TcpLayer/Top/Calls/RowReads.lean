import FictionetLayerTcp
import StorageLaws
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Tcp.TcpStateOf
import TcpLayer.Inv.TopInv.OfFrame

/-! # What the reads by place read

`Tcp::row_state`, `row_unread`, `row_ready`, `row_may_send`, `row_may_recv`, `row_can_send` and
`row_syn_acknowledged` of a place, from the row it holds. No other proof unfolds them. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv (RingWf)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {slot : Usize}

/-- A SEND goes out in ESTABLISHED and CLOSE-WAIT, before the CLOSE (RFC 9293 3.10.2, 3.10.4). -/
def sendsIn : conn.State → conn.Fin → Bool
  | .Established, .None | .CloseWait, .None => true
  | _, _ => false

/-- The states in which more octets may come (RFC 9293 3.10.3). -/
def receivesIn : conn.State → Bool
  | .Established | .FinWait1 | .FinWait2 => true
  | _ => false

/-- The states of a connection that has a SYN of its own: all but CLOSED and LISTEN. -/
def hasSyn : conn.State → Bool
  | .Closed | .Listen => false
  | _ => true

/-- The state told of a connection in each state of a row (RFC 9293 3.3.2): a CLOSED row has none to tell. -/
def stateTold : conn.State → Option fictionet_interface_streams.tcp.TcpState
  | .Closed => none
  | .Listen => some .Listen
  | .SynSent => some .SynSent
  | .SynReceived => some .SynReceived
  | .Established => some .Established
  | .FinWait1 => some .FinWait1
  | .FinWait2 => some .FinWait2
  | .CloseWait => some .CloseWait
  | .Closing => some .Closing
  | .LastAck => some .LastAck
  | .TimeWait => some .TimeWait

/-- The reads of a place without a connection. -/
def SaysNothing (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (slot : Usize) : Prop :=
  stream.Tcp.row_state mem s slot = ok none ∧ stream.Tcp.row_unread mem s slot = ok 0#usize ∧
    stream.Tcp.row_ready mem s slot = ok false ∧ stream.Tcp.row_may_send mem s slot = ok false ∧
    stream.Tcp.row_may_recv mem s slot = ok false ∧ stream.Tcp.row_can_send mem s slot = ok false ∧
    stream.Tcp.row_syn_acknowledged mem s slot = ok false

/-- The answer is that of the row the place holds, or none. -/
private theorem row_state_found {found : Option (conn.Conn Bf Rn)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok found) :
    stream.Tcp.row_state mem s slot = ok (found.bind fun row => stateTold row.incarnation.state) := by
  unfold stream.Tcp.row_state
  rw [read, Std.bind_ok]
  cases found with
  | none => rfl
  | some row =>
    dsimp only
    rw [TcpEffect.tcp_state_of_eq]
    cases at_ : row.incarnation.state <;> simp [at_, stateTold]

/-- A place that holds no row says nothing. -/
theorem row_reads_none
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok none) :
    SaysNothing mem s slot := by
  refine ⟨row_state_found read, ?_⟩
  unfold stream.Tcp.row_ready stream.Tcp.row_unread stream.Tcp.row_may_send stream.Tcp.row_may_recv
    stream.Tcp.row_can_send stream.Tcp.row_syn_acknowledged
  simp [read]

/-- The answer is LISTEN exactly when a row is there and listens. -/
theorem row_state_listen {found : Option (conn.Conn Bf Rn)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok found) :
    ∃ state, stream.Tcp.row_state mem s slot = ok state ∧
      (state = some .Listen ↔ ∃ row, found = some row ∧ row.incarnation.state = .Listen) := by
  refine ⟨_, row_state_found read, ?_⟩
  cases found with
  | none => simp
  | some row => cases at_ : row.incarnation.state <;> simp [at_, stateTold]

variable {row : conn.Conn Bf Rn}
  (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row))

include read

/-- The answer for a row, in every state. -/
theorem row_state_some : stream.Tcp.row_state mem s slot = ok (stateTold row.incarnation.state) :=
  row_state_found read

/-- A CLOSED row has no state to tell. -/
theorem row_state_closed (closed : row.incarnation.state = .Closed) :
    stream.Tcp.row_state mem s slot = ok none := by
  rw [row_state_some read, closed]
  rfl

theorem row_unread_some : stream.Tcp.row_unread mem s slot = ok row.recv_buffer.len := by
  unfold stream.Tcp.row_unread
  simp [read]

theorem row_ready_some : stream.Tcp.row_ready mem s slot = ok (decide (0 < row.recv_buffer.len.val)) := by
  unfold stream.Tcp.row_ready
  rw [row_unread_some read, Std.bind_ok]
  rfl

theorem row_may_send_some : stream.Tcp.row_may_send mem s slot =
    ok (sendsIn row.incarnation.state row.incarnation.send.fin) := by
  unfold stream.Tcp.row_may_send
  simp only [read, Std.bind_ok]
  cases row.incarnation.state <;> cases row.incarnation.send.fin <;> simp [sendsIn]

theorem row_may_recv_some : stream.Tcp.row_may_recv mem s slot =
    ok (receivesIn row.incarnation.state || decide (0 < row.recv_buffer.len.val)) := by
  unfold stream.Tcp.row_may_recv
  simp only [read, Std.bind_ok]
  cases row.incarnation.state <;> simp [receivesIn]

theorem row_can_send_some {room : Usize}
    (free : ring.Ring.room mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer = ok room) :
    stream.Tcp.row_can_send mem s slot =
      ok (sendsIn row.incarnation.state row.incarnation.send.fin && decide (0 < room.val)) := by
  unfold stream.Tcp.row_can_send
  simp only [read, free, Std.bind_ok]
  cases row.incarnation.state <;> cases row.incarnation.send.fin <;> simp [sendsIn]

/-- A row can send while its buffer has a free octet. -/
theorem row_can_send_held
    {law : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst}
    (ring : RingWf law row.send_buffer) :
    stream.Tcp.row_can_send mem s slot = ok (sendsIn row.incarnation.state row.incarnation.send.fin &&
      decide (row.send_buffer.len.val < (law.view row.send_buffer.storage).length)) := by
  obtain ⟨room, free, left, -⟩ := Library.ok_of_spec (Usize.sub_spec ring.sized.2.1)
  rw [row_can_send_some read (TcpEffect.room_eq.trans free), ring.stored, left]
  congr 3
  exact propext Nat.sub_pos_iff_lt

/-- A row without an octet to send answers too. -/
theorem row_can_send_empty (unsent : row.send_buffer.len = 0#usize) :
    stream.Tcp.row_can_send mem s slot = ok (sendsIn row.incarnation.state row.incarnation.send.fin &&
      decide (0 < row.send_buffer.size.val)) := by
  obtain ⟨room, free, left, -⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := row.send_buffer.size) (y := row.send_buffer.len) (by rw [unsent]; exact Nat.zero_le _))
  rw [row_can_send_some read (TcpEffect.room_eq.trans free), left, unsent]
  rfl

/-- The SYN of a row is acknowledged once SND.UNA is past ISS (RFC 9293 3.10.7.4). -/
theorem row_syn_acknowledged_some : stream.Tcp.row_syn_acknowledged mem s slot =
    ok (hasSyn row.incarnation.state &&
      decide (row.incarnation.send.iss.val < row.incarnation.send.una.val)) := by
  unfold stream.Tcp.row_syn_acknowledged
  simp only [read, Std.bind_ok]
  cases row.incarnation.state <;> simp [hasSyn]

end TcpTop
