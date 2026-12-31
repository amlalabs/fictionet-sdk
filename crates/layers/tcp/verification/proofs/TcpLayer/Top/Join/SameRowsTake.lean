import TcpLayer.Lemmas.SameRows.Take

/-! # What TCP does with a segment depends on what its rows read

not on how the table stores them. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree RowsLawful)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Over a second table that reads the same, TCP answers a segment the same, leaves
every other field of the host the same, and the two tables read the same again. -/
theorem tcp_take_same_rows (law : RowsLawful rowOps)
    {host next : Tcp M Bf Rn Rw Ow} {other : Rw} (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {traffic : U8} {now : U64} {mtu : U32} {answer : Arrived}
    (run : Tcp.take mem host network bytes syns traffic now mtu = ok (answer, next)) :
    ∃ written,
      Tcp.take mem { host with rows := other } network bytes syns traffic now mtu =
        ok (answer, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written :=
  TcpLayerSameRows.tcp_take_rows law same run

#print axioms tcp_take_same_rows

end TcpLayerTopJoin
