import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.EcnOff

/-! # A row that ECN is taken off is plain if it was (`PlainKept`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «TcpEffect.ecnOffIf» {B E : Type} {off : Bool} {row : conn.Conn B E} :
    PlainKept (_root_.TcpEffect.ecnOffIf off row) row := fun plain =>
  ⟨plain.offers, plain.enabled, by cases off; exacts [plain.agreed, rfl], plain.lives, plain.listener, plain.reset⟩

end TcpRowKept
