import FictionetLayerTcp.Groups.conn_Conn_end_time_wait

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Ending TIME-WAIT queues a normal close report and closes the row. -/
theorem end_time_wait_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    conn.Conn.end_time_wait iR iM eR eM row =
      arrive.Conn.close_row iR iM eR eM
        { row with reports := { row.reports with close := .Normal, pending := true } } := rfl

end TcpEffect
