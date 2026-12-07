import FictionetLayerTcp

/-! A plain SEND commits the written octets without the urgent flag. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

theorem send_written_eq (row : conn.Conn B E) (count : Usize) :
    user.Conn.send_written bufferRef bufferMut runsRef runsMut row count =
      user.Conn.send_written_urgent bufferRef bufferMut runsRef runsMut row count false := rfl

end TcpEffect
