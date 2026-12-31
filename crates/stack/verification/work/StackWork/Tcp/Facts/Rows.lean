import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # The rows, read off the invariant

Under `TcpTopInvPlus` the row table's `count` answers: `n` rows, at least
the configured connections. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
  {h : List LayerEv}

/-- The row table's count answers, with at least the configured rows. -/
theorem rows_count (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧
      config.connections.val ≤ n.val := by
  obtain ⟨_, _, hr, _⟩ := inv.witness
  obtain ⟨n, count, enough, -⟩ := hr.1.count_ok
  exact ⟨n, count, enough⟩

end StackWork.Tcp
