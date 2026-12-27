import FictionetLayerTcp
import Library

/-! Consuming text frees receive space and can make a window update due. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

def consumeTrim (row : conn.Conn B E) (count : Usize) : Result (ring.Ring B) :=
  if (count ≥ row.recv_buffer.len) && (row.early.len = 0#usize) then
    ring.Ring.clear bufferRef bufferMut row.recv_buffer
  else ring.Ring.consume bufferRef bufferMut row.recv_buffer count

def consumeRemember (row : conn.Conn B E) (trimmed : ring.Ring B) : Result (conn.Conn B E) := do
  let next := { row with recv_buffer := trimmed }
  let mask ← lift (row.incarnation.cold_mask &&& conn.COLD_RX)
  if mask != 0#u8 then
    user.Conn.consume_cold bufferRef bufferMut runsRef runsMut next else ok next

def consumeWindowUpdate (row : conn.Conn B E) (freed : Usize) (offered capacity : U64) :
    Result (conn.Conn B E) := do
  let (state, synchronized) ← match row.incarnation.state with
    | .Closed => ok (conn.State.Closed, false)
    | .Listen => ok (conn.State.Listen, false)
    | .SynSent => ok (conn.State.SynSent, false)
    | .SynReceived => ok (conn.State.SynReceived, false)
    | .Established => ok (conn.State.Established, true)
    | .FinWait1 => ok (conn.State.FinWait1, true)
    | .FinWait2 => ok (conn.State.FinWait2, true)
    | .CloseWait => ok (conn.State.CloseWait, false)
    | .Closing => ok (conn.State.Closing, false)
    | .LastAck => ok (conn.State.LastAck, false)
    | .TimeWait => ok (conn.State.TimeWait, false)
  let ready := { row with incarnation.state := state }
  if synchronized then
    if freed > 0#usize then
      let doubled ← 2#u64 * offered
      if doubled ≤ capacity then
        let next ← conn.Conn.window_offered bufferRef bufferMut runsRef runsMut ready
        let shifted ← next >>> row.incarnation.agreed.receive_shift
        let capped ← seq.min64 shifted 65535#u64
        let scaled ← capped <<< row.incarnation.agreed.receive_shift
        if scaled > offered then ok { ready with incarnation.ack_owed := true, owes := true } else ok ready
      else ok ready
    else ok ready
  else ok ready

inductive ConnConsumeRun (row : conn.Conn B E) (count : Usize) : conn.Conn B E → Prop where
  | consumed {trimmed : ring.Ring B} {remembered answer : conn.Conn B E} {offered : U64} {capacity : Usize}
      (trim : consumeTrim bufferRef bufferMut row count = ok trimmed)
      (remember : consumeRemember bufferRef bufferMut runsRef runsMut row trimmed = ok remembered)
      (window : conn.Conn.receive_window bufferRef bufferMut runsRef runsMut remembered = ok offered)
      (capacityRun : ring.Ring.capacity bufferRef bufferMut remembered.recv_buffer = ok capacity)
      (update : consumeWindowUpdate bufferRef bufferMut runsRef runsMut remembered
        (if count < row.recv_buffer.len then count else row.recv_buffer.len) offered
        (UScalar.cast .U64 capacity) = ok answer) :
      ConnConsumeRun row count answer

theorem consume_eq (row : conn.Conn B E) (count : Usize) :
  user.Conn.consume bufferRef bufferMut runsRef runsMut row count =
      (do
        let freed ← if count < row.recv_buffer.len then ok count else ok row.recv_buffer.len
        let trimmed ← consumeTrim bufferRef bufferMut row count
        let remembered ← consumeRemember bufferRef bufferMut runsRef runsMut row trimmed
        let offered ← conn.Conn.receive_window bufferRef bufferMut runsRef runsMut remembered
        let capacity ← ring.Ring.capacity bufferRef bufferMut remembered.recv_buffer
        let capacity64 ← lift (UScalar.cast .U64 capacity)
        consumeWindowUpdate bufferRef bufferMut runsRef runsMut remembered freed offered capacity64) := by
    unfold user.Conn.consume consumeTrim consumeRemember consumeWindowUpdate
    simp only [lift, bind_ok]; rfl

theorem conn_consume_effect (row : conn.Conn B E) (count : Usize) (answer : conn.Conn B E) :
    user.Conn.consume bufferRef bufferMut runsRef runsMut row count = ok answer ↔
      ConnConsumeRun bufferRef bufferMut runsRef runsMut row count answer := by
  have freed :
      (if count < row.recv_buffer.len then ok count else ok row.recv_buffer.len) =
        ok (if count < row.recv_buffer.len then count else row.recv_buffer.len) := by split <;> rfl
  rw [consume_eq]
  simp only [freed, lift, bind_ok]
  constructor
  · intro run
    obtain ⟨_, trim, next⟩ := Library.bind_ok_inv run
    obtain ⟨_, remember, next⟩ := Library.bind_ok_inv next
    obtain ⟨_, window, next⟩ := Library.bind_ok_inv next
    obtain ⟨_, capacity, update⟩ := Library.bind_ok_inv next
    exact .consumed trim remember window capacity update
  · intro run
    cases run with
    | consumed trim remember window capacity update =>
      simp only [trim, remember, window, capacity, update, bind_ok]

end TcpEffect
