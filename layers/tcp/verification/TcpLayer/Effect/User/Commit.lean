import FictionetLayerTcp

/-! Committing a changed send queue leaves the connection owing a segment. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

theorem commit_written_eq (row : conn.Conn B E) (count : Usize) :
    user.Conn.commit bufferRef bufferMut runsRef runsMut row count =
      (do
        let held ← ring.Ring.commit bufferRef bufferMut row.send_buffer count
        ok { row with owes := row.owes || (held.len != row.send_buffer.len), send_buffer := held }) := rfl

end TcpEffect
