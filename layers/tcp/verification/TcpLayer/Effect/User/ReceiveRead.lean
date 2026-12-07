import FictionetLayerTcp
import Library

/-! A read consumes octets from a ready connection and returns the status of other connections. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

inductive ReceiveReadRun (row : conn.Conn B E) (count : Usize) :
    core.result.Result Unit user.CallError × conn.Conn B E → Prop where
  | consumed {next : conn.Conn B E}
      (status : user.Conn.receive bufferRef bufferMut runsRef runsMut row = ok .Ready)
      (consume : user.Conn.consume bufferRef bufferMut runsRef runsMut row count = ok next) :
      ReceiveReadRun row count (.Ok (), next)
  | closing (status : user.Conn.receive bufferRef bufferMut runsRef runsMut row = ok .Closing) :
      ReceiveReadRun row count (.Err .ConnectionClosing, row)
  | absent (status : user.Conn.receive bufferRef bufferMut runsRef runsMut row = ok .DoesNotExist) :
      ReceiveReadRun row count (.Err .ConnectionDoesNotExist, row)

theorem receive_read_effect (row : conn.Conn B E) (count : Usize)
    (answer : core.result.Result Unit user.CallError × conn.Conn B E) :
    user.Conn.receive_read bufferRef bufferMut runsRef runsMut row count = ok answer ↔
      ReceiveReadRun bufferRef bufferMut runsRef runsMut row count answer := by
  unfold user.Conn.receive_read
  constructor
  · intro run
    obtain ⟨status, receive, next⟩ := Library.bind_ok_inv run
    cases status with
    | Ready =>
      obtain ⟨_, consume, next⟩ := Library.bind_ok_inv next
      cases Library.ok_inj next
      exact .consumed receive consume
    | Closing =>
      cases Library.ok_inj next
      exact .closing receive
    | DoesNotExist =>
      cases Library.ok_inj next
      exact .absent receive
  · intro run
    cases run with
    | consumed receive consume => simp only [receive, consume, bind_ok]
    | closing receive | absent receive => simp only [receive, bind_ok]

end TcpEffect
