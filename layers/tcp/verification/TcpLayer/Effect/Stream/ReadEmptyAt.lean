import FictionetLayerTcp.Groups.stream_read_empty_at
import TcpLayer.Effect.User.Receive

/-! # `read_empty_at`, the one place proofs read it

What a read of a row with no octet ready answers: the end of the connection, if there is one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem read_empty_at_eq (row : conn.Conn B E) :
    stream.read_empty_at iR iM eR eM row =
      (match receiveEnd row with
      | none => ok none
      | some e => do
        let said ← tcp_error_of e
        ok (some said)) := by
  unfold stream.read_empty_at
  rw [receive_end_eq, Std.bind_ok]
  cases receiveEnd row <;> rfl

end TcpEffect
