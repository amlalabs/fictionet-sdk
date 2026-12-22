import FictionetLayerTcp.Groups.tcp_state_of
import FictionetLayerTcp.Groups.tcp_status_of

/-! # `tcp_status_of`, the one place proofs read it

STATUS of `row` (RFC 9293 section 3.10.6), or `None` in CLOSED.

`tcp_status_of_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.tcp_status_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `tcp_status_of` as the translation writes it. -/
theorem tcp_status_of_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (row : conn.Conn B E) :
    fictionet_layer_tcp.tcp_status_of coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst row =
      ((do
      let o ← tcp_state_of row.incarnation.state
      match o with
      | none => ok none
      | some state =>
        let (local_address, remote_address) ←
          addresses_of row.incarnation.ends.network
        let i ←
          ring.Ring.room coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
            row.send_buffer
        let b ←
          match row.incarnation.send.fin with
          | conn.Fin.None => ok true
          | conn.Fin.Queued => ok false
          | conn.Fin.Sent _ => ok false
        ok (some
          {
            state,
            ready := row.recv_buffer.len,
            queued := row.send_buffer.len,
            room := i,
            closed_here := (¬ b),
            closed_there := row.incarnation.recv.fin,
            local_address,
            local_port := row.incarnation.ends.local_port,
            remote_address,
            remote_port := row.incarnation.ends.remote_port
          })
      ) : Result (Option fictionet_interface_streams.tcp.TcpStatus)) := rfl

end TcpEffect
