import FictionetLayerTcp.Groups.assemble_Runs

/-! # Setting a row's path MSS

`setPath pm c` is `c` with `incarnation.send_cold.path_mss` set to `pm` and
every other field kept; `setCold pm sc` does the same to the cold send state
alone. The files beside this one show that `Conn::sent` and its callees never
read the path MSS and carry it through unchanged (native
`layers/tcp/src/output.rs`: `sent` and the functions it calls read no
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

theorem setPath_path_mss {B E : Type} (pm : U64) (c : conn.Conn B E) :
    (setPath pm c).incarnation.send_cold.path_mss = pm := rfl

/-- Setting the path MSS to the value it has gives the row back. -/
theorem setPath_self {B E : Type} (c : conn.Conn B E) :
    setPath c.incarnation.send_cold.path_mss c = c := rfl

theorem setPath_setPath {B E : Type} (p q : U64) (c : conn.Conn B E) :
    setPath p (setPath q c) = setPath p c := rfl

end TcpLayerSentFrame
