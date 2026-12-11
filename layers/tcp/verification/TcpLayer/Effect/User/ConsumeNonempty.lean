import FictionetLayerTcp.Groups.user_Conn_consume_window_update

/-! # `Conn::consume_nonempty`, the one place proofs read it

`consume_nonempty` frees `count` octets the user read from the receive buffer
(all of it when it is drained and nothing is held early), refreshes the cold
receive state, and in a synchronized state owes a window update when the
window had shrunk below half the buffer (`consume_window_update`).

`consume_nonempty_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.user.Conn.consume_nonempty`. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `user.Conn.consume_nonempty` as the translation writes it. -/
theorem consume_nonempty_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (self : conn.Conn B E) (count : Std.Usize) :
    fictionet_layer_tcp.user.Conn.consume_nonempty coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self count =
      ((do
      let r ←
        if (count >= self.recv_buffer.len) && (self.early.len = 0#usize)
        then
          ring.Ring.clear coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
            self.recv_buffer
        else
          ring.Ring.consume coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst self.recv_buffer count
      let i ← lift (self.incarnation.cold_mask &&& conn.COLD_RX)
      let self1 ←
        if i != 0#u8
        then
          user.Conn.consume_cold coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst { self with recv_buffer := r }
        else ok { self with recv_buffer := r }
      let (s, synchronized) ←
        match self1.incarnation.state with
        | conn.State.Closed => ok (conn.State.Closed, false)
        | conn.State.Listen => ok (conn.State.Listen, false)
        | conn.State.SynSent => ok (conn.State.SynSent, false)
        | conn.State.SynReceived => ok (conn.State.SynReceived, false)
        | conn.State.Established => ok (conn.State.Established, true)
        | conn.State.FinWait1 => ok (conn.State.FinWait1, true)
        | conn.State.FinWait2 => ok (conn.State.FinWait2, true)
        | conn.State.CloseWait => ok (conn.State.CloseWait, false)
        | conn.State.Closing => ok (conn.State.Closing, false)
        | conn.State.LastAck => ok (conn.State.LastAck, false)
        | conn.State.TimeWait => ok (conn.State.TimeWait, false)
      if synchronized
      then
        let offered ←
          conn.Conn.receive_window coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst
            { self1 with incarnation := { self1.incarnation with state := s } }
        let i1 ←
          ring.Ring.capacity coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst self1.recv_buffer
        let cap ← lift (UScalar.cast .U64 i1)
        let i2 ← 2#u64 * offered
        if i2 <= cap
        then
          user.Conn.consume_window_update coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst
            { self1 with incarnation := { self1.incarnation with state := s } }
            offered
        else ok { self1 with incarnation := { self1.incarnation with state := s } }
      else ok { self1 with incarnation := { self1.incarnation with state := s } }
      ) : Result (conn.Conn B E)) := rfl

end TcpEffect
