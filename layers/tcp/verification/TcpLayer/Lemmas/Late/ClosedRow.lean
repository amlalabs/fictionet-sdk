import Library
import TcpLayer.Effect.Arrive.CloseRow

/-! # `close_row` leaves the row CLOSED -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E}

theorem closed_row (run : arrive.Conn.close_row iR iM eR eM row = ok out) : out.incarnation.state = .Closed := by
  rw [TcpEffect.close_row_eq] at run
  exact Library.ok_inj run ▸ rfl

end TcpLayerLate
