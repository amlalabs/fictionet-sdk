import FictionetLayerTcp.Groups.user_Conn_readable
import FictionetLayerTcp.Groups.stream_Tcp_readable
import FictionetLayerTcp.Groups.stream_ready_of

/-! A row's readable octets come from its receive ring.
`ready_of_eq` is the only proof that unfolds `stream.ready_of`. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem ready_of_eq {Bf Rn : Type} (bufferRef : core.convert.AsRef Bf (Slice U8))
    (bufferMut : core.convert.AsMut Bf (Slice U8)) (runsRef : core.convert.AsRef Rn (Slice assemble.Run))
    (runsMut : core.convert.AsMut Rn (Slice assemble.Run)) (row : conn.Conn Bf Rn) :
    stream.ready_of bufferRef bufferMut runsRef runsMut row =
      user.Conn.readable bufferRef bufferMut runsRef runsMut row := by
  unfold stream.ready_of
  rfl

end TcpEffect
