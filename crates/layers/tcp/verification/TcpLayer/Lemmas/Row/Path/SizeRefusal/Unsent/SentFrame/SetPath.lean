import FictionetLayerTcp.Groups.assemble_Runs

/-! # Setting a row's path MSS

`setPath pm c` is `c` with `incarnation.send_cold.path_mss` set to `pm` and
every other field kept; `setCold pm sc` does the same to the cold send state
alone. The files beside this one show that `Conn::sent` and its callees never
read the path MSS and carry it through unchanged (native
`crates/layers/tcp/src/output.rs`: `sent` and the functions it calls read no
`send_cold.path_mss`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

/-- `sc` with its path MSS set to `pm`. -/
@[reducible] def setCold (pm : U64) (sc : conn.SendCold) : conn.SendCold :=
  { sc with path_mss := pm }

/-- The incarnation `i` with its path MSS set to `pm`. -/
@[reducible] def setInc (pm : U64) (i : conn.Incarnation) : conn.Incarnation :=
  { i with send_cold := setCold pm i.send_cold }

/-- `c` with its path MSS set to `pm`. -/
@[reducible] def setPath {B E : Type} (pm : U64) (c : conn.Conn B E) : conn.Conn B E :=
  { c with incarnation := setInc pm c.incarnation }

/-- Fields passed through by the native send commit. -/
structure SendFields where
  pathMss : Option U64 := none
  waitToken : Option U128 := none
  softError : Option fictionet_interface_datagrams.IcmpMessage := none
  reports : Option conn.Reports := none
  markChanged : Bool := false

@[reducible] def SendFields.cold (fields : SendFields) (cold : conn.SendCold) : conn.SendCold :=
  { cold with path_mss := fields.pathMss.getD cold.path_mss }

@[reducible] def SendFields.incarnation (fields : SendFields) (row : conn.Incarnation) : conn.Incarnation :=
  { row with
    send_cold := fields.cold row.send_cold
    wait_v6 := fields.waitToken.getD row.wait_v6
    soft_error := fields.softError.or row.soft_error }

@[reducible] def SendFields.row {B E : Type} (fields : SendFields) (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    incarnation := fields.incarnation row.incarnation
    reports := fields.reports.getD row.reports
    changed := if fields.markChanged then true else row.changed }

/-- These fields on a row that waits for no address: what `Conn::sent` answers. -/
@[reducible] def SendFields.sent (fields : SendFields) : SendFields :=
  { fields with waitToken := some 0#u128 }

end TcpLayerSentFrame
