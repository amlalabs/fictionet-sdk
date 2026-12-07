import FictionetLayerTcp

/-! The number of octets held by the connection buffer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

theorem send_queue_eq (row : conn.Conn B E) :
    user.Conn.send_queue bufferRef bufferMut runsRef runsMut row = ok row.send_buffer.len := rfl

end TcpEffect
