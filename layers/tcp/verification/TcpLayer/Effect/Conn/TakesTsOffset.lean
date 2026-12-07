import FictionetLayerTcp

/-! # `Conn::takes_ts_offset`

`takes_ts_offset` answers whether applying `setting` to `row` needs a timestamp
offset: the setting turns the Timestamps offer on, and the row has both ends. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerHostSet

section conn
variable {B E : Type}

/-- The value `takes_ts_offset` answers: the setting turns the Timestamps offer
on, and the row has both ends. -/
def takesOffset (row : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting) :
    Bool :=
  (match setting with | .Timestamps on => on | _ => false) &&
    (match row.incarnation.state with | .Closed | .Listen => false | _ => true)

theorem takes_ts_offset_eq
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting) :
    conn.Conn.takes_ts_offset bR bM eR eM row setting = ok (takesOffset row setting) := by
  unfold conn.Conn.takes_ts_offset takesOffset
  cases setting with
  | Timestamps on => cases on <;> cases row.incarnation.state <;> simp
  | _ => cases row.incarnation.state <;> simp

end conn

end TcpLayerHostSet
