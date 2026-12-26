import FictionetLayerTcp.Groups.conn_Conn_owes_nothing

/-! # A row with no segment to send -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The row owes no segment, so it waits for no address either (`Conn::owes_nothing`). -/
@[reducible] def owesNothing {B E : Type} (row : conn.Conn B E) : conn.Conn B E :=
  { row with owes := false, incarnation := { row.incarnation with wait_v6 := 0#u128 } }

end TcpEffect
