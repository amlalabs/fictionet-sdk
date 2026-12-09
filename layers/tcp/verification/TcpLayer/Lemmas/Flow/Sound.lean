import TcpLayer.Effect.Tcp.FindFiled
import TcpLayer.Effect.Tcp.FindInFlows

/-! # A row the flow table names is the segment's connection

`find_filed` answers a place only after `matches_peer` said `Connection`
for the row there, and only below the row count: the place-0 check reads
`0 < count`, and the table lookup skips every entry at or past `count`. So
the answer is sound whatever the table holds; a stale entry costs a scan,
never a wrong row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerFindFor (Answers)

set_option autoImplicit false

namespace TcpLayerFlow

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The place `find_filed` answers is below the row count and answers
`Connection` for the segment. -/
theorem find_filed_connection {s : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {at_ : Usize}
    (found : Tcp.find_filed mem s net sp dp = ok (some at_)) :
    ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count ∧
      at_.val < count.val ∧ Answers mem s.rows net sp dp at_ .Connection := by
  cases (TcpEffect.find_filed_effect mem s net sp dp).mp found with
  | first count read nonempty answer => exact ⟨count, read, nonempty, answer⟩
  | table count result read _ lookup =>
    cases (TcpEffect.find_in_flows_effect mem s count net sp dp (some at_)).mp lookup with
    | hit _ _ _ hit =>
      obtain ⟨at', _, below, answer, same⟩ := hit
      cases same
      exact ⟨count, read, below, answer⟩

end TcpLayerFlow
