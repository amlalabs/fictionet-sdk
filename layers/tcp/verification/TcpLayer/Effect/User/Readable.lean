import FictionetLayerTcp

/-! The readable slices are the held portion of the receive buffer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

theorem conn_readable_eq (row : conn.Conn B E) :
    user.Conn.readable bufferRef bufferMut runsRef runsMut row =
      ring.Ring.front bufferRef bufferMut row.recv_buffer row.recv_buffer.len := rfl

end TcpEffect
