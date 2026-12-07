import TcpLayer.Effect.User.SeatIss

/-! The seated row has the same shape for both ways of updating its urgent pointer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem SeatIssRun.shape {B E : Type} {row next : conn.Conn B E} {iss : U32}
    (run : SeatIssRun row iss next) :
    ∃ start urgent : U64, seq.CYCLE + core.convert.num.FromU64U32.from iss = ok start ∧
      next = seatedUrgent row start urgent ∧
      (row.incarnation.send_cold.urgent_active = false → urgent = row.incarnation.send_cold.urgent) :=
  match run with
  | .quiet (add := add) .. => ⟨_, _, add, rfl, fun _ => rfl⟩
  | .urgent (add := add) (urgentActive := active) .. =>
    ⟨_, _, add, rfl, fun quiet => absurd (active.symm.trans quiet) Bool.noConfusion⟩

end TcpEffect
