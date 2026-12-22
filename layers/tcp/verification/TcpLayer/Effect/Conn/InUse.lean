import FictionetLayerTcp.Groups.user_Conn_in_use
import TcpLayer.Effect.User.Receive
import Library

/-! `Conn.in_use` answers false exactly on a CLOSED row with nothing left of a connection: no octet to read, no
end to tell a reader, no reset to send. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The call answers on every row. -/
theorem Conn.in_use_answers (row : conn.Conn B E) : ∃ b, user.Conn.in_use bR bM eR eM row = ok b := by
  unfold user.Conn.in_use
  rw [receive_refusal_eq]
  cases receiveRefusal row with
  | none => cases row.reset <;> simp
  | some e => cases e <;> cases row.reset <;> simp

theorem Conn.in_use_false_iff (row : conn.Conn B E) :
    user.Conn.in_use bR bM eR eM row = ok false ↔
      row.incarnation.state = .Closed ∧ row.reset = .None ∧ row.recv_buffer.len = 0#usize ∧
        row.incarnation.recv.fin = false ∧
        (row.incarnation.ended = none ∨ row.incarnation.ended = some .ConnectionDoesNotExist) := by
  have empty : ¬ row.recv_buffer.len > 0#usize ↔ row.recv_buffer.len = 0#usize := by
    constructor <;> intro h <;> scalar_tac
  unfold user.Conn.in_use
  rw [receive_refusal_eq, receiveRefusal, receiveEnd]
  by_cases unread : row.recv_buffer.len > 0#usize
  · have some_ : row.recv_buffer.len ≠ 0#usize := fun h => empty.mpr h unread
    cases row.reset <;> simp [unread, some_]
  · have none_ := empty.mp unread
    cases fin : row.incarnation.recv.fin <;> cases state : row.incarnation.state <;>
      rcases ended : row.incarnation.ended with _ | e <;> (try cases e) <;> cases reset : row.reset <;> simp [none_]

end TcpEffect
