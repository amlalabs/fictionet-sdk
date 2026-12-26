import FictionetLayerTcp.Groups.conn_Conn_owes_nothing

/-! # A row with no segment to send -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The row owes no segment, so it waits for no address either (`Conn::owes_nothing`). -/
@[reducible] def owesNothing {B : Type _} {E : Type _} (row : conn.Conn B E) : conn.Conn B E :=
  { row with owes := false, incarnation := { row.incarnation with wait_v6 := 0#u128 } }

/-- `Conn::owes_nothing` answers that row. -/
theorem owes_nothing_eq {B : Type _} {E : Type _} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) : conn.Conn.owes_nothing iR iM eR eM row = ok (owesNothing row) := rfl

end TcpEffect
