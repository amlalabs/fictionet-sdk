import FictionetLayerTcp.Groups.arrive_Conn_update_window_scaled
import TcpLayer.Effect.Arrive.RecordWindow
import TcpLayer.Effect.Output.StartWait

/-! # `Conn::update_window_scaled`, the one place proofs read it

The window of a segment that acknowledges nothing new: `Conn::record_window` takes it, and
`Conn::start_wait` starts the persist timer of what it left waiting. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The effect lemma of `Conn::update_window_scaled`, the only proof that unfolds it. -/
theorem update_window_scaled_eq (self : conn.Conn B E) (position ack window : U64) :
    arrive.Conn.update_window_scaled iR iM eR eM self position ack window =
      ok (waitedRow (recordWindow self position ack window)) := by
  unfold arrive.Conn.update_window_scaled
  rw [record_window_eq, bind_ok, start_wait_eq]

/-- From a run of `record_window`. -/
theorem update_window_scaled_of_record {self row : conn.Conn B E} {position ack window : U64}
    (run : arrive.Conn.record_window iR iM eR eM self position ack window = ok row) :
    arrive.Conn.update_window_scaled iR iM eR eM self position ack window = ok (waitedRow row) := by
  rw [update_window_scaled_eq, Library.ok_inj ((record_window_eq iR iM eR eM _ _ _ _).symm.trans run)]

end TcpEffect
