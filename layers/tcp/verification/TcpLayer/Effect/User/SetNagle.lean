import FictionetLayerTcp

/-! # `Conn::set_nagle`, the one place proofs read it

Nagle on is written to the settings and nothing else changes; Nagle off is
written and then releases what the send queue holds (`release_nagle`).

`set_nagle_eq` states the call. It is the only proof that unfolds
`user.Conn.set_nagle`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem set_nagle_eq (self : conn.Conn B E) (enabled : Bool) :
    user.Conn.set_nagle iR iM eR eM self enabled =
      if enabled then ok { self with settings := { self.settings with nagle := .On } }
      else user.Conn.release_nagle iR iM eR eM
        { self with settings := { self.settings with nagle := .Off } } := by
  unfold user.Conn.set_nagle
  cases enabled <;> simp

end TcpEffect
