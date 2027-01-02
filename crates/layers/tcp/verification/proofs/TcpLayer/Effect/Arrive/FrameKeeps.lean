import TcpLayer.Effect.Arrive.SendBufferKept
import TcpLayer.Effect.Conn.SendShut
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage

/-! # `Keeps` from the frames of the ACK check's steps

The frames give the row's holder, its state, its FIN and its receive side as they were. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerArrive

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} {full : Bool}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem fin_of_ackReceiveStorage {row next : conn.Conn B E}
    (kept : ackReceiveStorage full next = ackReceiveStorage full row) :
    next.incarnation.send.fin = row.incarnation.send.fin :=
  congrArg (·.2.2.2.2.2.1) kept

theorem unread_of_ackReceiveStorage {row next : conn.Conn B E}
    (kept : ackReceiveStorage full next = ackReceiveStorage full row) :
    row.recv_buffer.len = 0#usize → next.recv_buffer.len = 0#usize :=
  (congrArg (·.2.1.len) kept).trans

/-- The ACK leaves the timestamps on or off. -/
private theorem stamps_of_ackReceiveStorage {row next : conn.Conn B E}
    (kept : ackReceiveStorage full next = ackReceiveStorage full row) :
    next.incarnation.agreed.stamps = row.incarnation.agreed.stamps :=
  congrArg (·.2.2.2.1.2.2.1) kept

theorem front_of_ackReceiveStorage {row next : conn.Conn B E}
    (kept : ackReceiveStorage full next = ackReceiveStorage full row) :
    next.recv_buffer.start.val ≤ row.recv_buffer.start.val :=
  (congrArg (·.2.1.start.val) kept).le

private theorem dial_of_ackReceiveStorage {row next : conn.Conn B E}
    (kept : ackReceiveStorage full next = ackReceiveStorage full row)
    (state : next.incarnation.state = row.incarnation.state) : DialStays (dialOf next) (dialOf row) :=
  .of_same state (congrArg (·.2.2.2.1.2.2.2.2.2) kept)

/-- SND.UNA does not move back. -/
private theorem answered_of_ackReceiveStorage {row next : conn.Conn B E}
    (kept : ackReceiveStorage full next = ackReceiveStorage full row)
    (una : row.incarnation.send.una.val ≤ next.incarnation.send.una.val) (answered : SynAnswered row) : SynAnswered next :=
  (congrArg (·.2.2.2.1.2.2.2.2.2.2.2.1.val) kept).trans_lt (answered.trans_le una)

theorem Keeps.of_frame {row next : conn.Conn B E} (frame : AckStorageFrame full row next) :
    Keeps next row :=
  .of_named frame.named frame.state (congrArg conn.Sending.fin frame.send)
    (unread_of_ackReceiveStorage frame.receiveStorage) (fun _ => (congrArg (·.len) frame.sendBuffer).trans)
    (received_of_recv frame.recv (stamps_of_ackReceiveStorage frame.receiveStorage)
      (answered_of_ackReceiveStorage frame.receiveStorage (congrArg (·.una.val) frame.send).ge))
    (front_of_ackReceiveStorage frame.receiveStorage) (dial_of_ackReceiveStorage frame.receiveStorage frame.state)

theorem cap_successive_loss_keeps {row next : conn.Conn B E} {una cwnd thresh : U64}
    (run : arrive.Conn.cap_successive_loss iR iM eR eM row una cwnd thresh = ok next) :
    Keeps next row := by
  obtain ⟨recv, state, send, storage, same⟩ :=
    cap_successive_loss_ack_frame iR iM eR eM true _ _ _ _ _ run
  exact .of_named same state (congrArg conn.Sending.fin send) (unread_of_ackReceiveStorage storage)
    (fun _ => (congrArg (·.len) (cap_successive_loss_send_buffer run)).trans)
    (received_of_recv recv (stamps_of_ackReceiveStorage storage)
      (answered_of_ackReceiveStorage storage (congrArg (·.una.val) send).ge))
    (front_of_ackReceiveStorage storage) (dial_of_ackReceiveStorage storage state)

theorem init_recovery_budget_keeps {row next : conn.Conn B E} {flight una high : U64}
    (run : arrive.Conn.init_recovery_budget iR iM eR eM row flight una high = ok next) :
    Keeps next row := by
  obtain ⟨storage, same⟩ := init_recovery_budget_ack_frame iR iM eR eM true _ _ _ _ _ run
  obtain ⟨recv, state, una⟩ := init_recovery_budget_frame iR iM eR eM _ _ _ _ _ run
  exact .of_named same state (fin_of_ackReceiveStorage storage) (unread_of_ackReceiveStorage storage)
    (fun _ => (congrArg (·.len) (init_recovery_budget_send_buffer run)).trans)
    (received_of_recv recv (stamps_of_ackReceiveStorage storage)
      (answered_of_ackReceiveStorage storage (congrArg UScalar.val una).ge))
    (front_of_ackReceiveStorage storage) (dial_of_ackReceiveStorage storage state)

/-- Any segment: the two steps read one field of it each. -/
private def anySeg : arrive.Seg := ⟨0#u32, 0#u32, 0#u8, 0#u16, 0#u16, 0#usize, 0#usize, none⟩

theorem advance_una_inner_keeps {row next : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)} {eceBlock : Bool}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps eceBlock = ok next)
    (moved : row.incarnation.send.una.val ≤ ack.val) : Keeps next row := by
  have storage := una_step_ack_storage iR iM eR eM true row
    { anySeg with stamps := stamps } ack true false eceBlock false next
    (by simpa using run) (fun impossible => nomatch impossible)
  obtain ⟨recv, state, una⟩ := advance_una_inner_frame iR iM eR eM _ _ _ _ _ run
  exact .of_named (advance_una_inner_named iR iM eR eM _ _ _ _ _ run) state (fin_of_ackReceiveStorage storage)
    (unread_of_ackReceiveStorage storage) (fun _ => advance_una_inner_unsent run)
    (received_of_recv recv (stamps_of_ackReceiveStorage storage)
      (answered_of_ackReceiveStorage storage (moved.trans_eq (congrArg UScalar.val una).symm)))
    (front_of_ackReceiveStorage storage) (dial_of_ackReceiveStorage storage state)

theorem duplicate_keeps {row next : conn.Conn B E} {seg : arrive.Seg} {eceBlock newSack : Bool}
    (run : arrive.Conn.duplicate iR iM eR eM row seg eceBlock newSack = ok next) :
    Keeps next row := by
  have storage := una_step_ack_storage iR iM eR eM true row
    seg 0#u64 false true eceBlock newSack next
    (by simpa using run) (fun impossible => nomatch impossible)
  obtain ⟨recv, state, una⟩ := duplicate_frame iR iM eR eM _ _ _ _ _ run
  exact .of_named (duplicate_named iR iM eR eM _ _ _ _ _ run) state (fin_of_ackReceiveStorage storage)
    (unread_of_ackReceiveStorage storage) (fun _ => (congrArg (·.len) (duplicate_send_buffer run)).trans)
    (received_of_recv recv (stamps_of_ackReceiveStorage storage)
      (answered_of_ackReceiveStorage storage (congrArg UScalar.val una).ge))
    (front_of_ackReceiveStorage storage) (dial_of_ackReceiveStorage storage state)

end TcpEffect
