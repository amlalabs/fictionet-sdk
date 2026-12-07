import FictionetLayerTcp

/-! Turning Nagle off installs the setting and releases the pending send. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

theorem set_nagle_off_eq (row : conn.Conn B E) :
    user.Conn.set_nagle_off bufferRef bufferMut runsRef runsMut row =
      user.Conn.release_nagle bufferRef bufferMut runsRef runsMut
        { row with settings := { row.settings with nagle := .Off } } := rfl

end TcpEffect
