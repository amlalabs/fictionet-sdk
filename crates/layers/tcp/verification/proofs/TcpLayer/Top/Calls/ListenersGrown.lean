import TcpLayer.Top.Calls.DialsGrown
import TcpLayer.Top.Calls.ListenersNumbered

/-! # The numbers of the connections of listeners, through a growth of the table

A row that comes is closed, so no connection is being opened in it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {micros : Nat → U64} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {rows : Rw}
  {added : List (conn.Conn Bf Rn)}

theorem ListenersNumbered.grown (numbered : ListenersNumbered mem config key cookieKey deviceMtu micros s l)
    (laws : TcpStorageLaws mem) (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (more : RowsGrown mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst s.rows rows added)
    (without : ∀ row ∈ added, RowWithoutMemory mem row) :
    ListenersNumbered mem config key cookieKey deviceMtu micros { s with rows } l where
  rows i row slot := by
    refine ((grown_slots laws counted more).2 i row slot).elim
      (numbered.rows i row) fun new => ?_
    have rest : ¬ Opening row := by
      rintro (opens | opens) <;> exact nomatch (row_without_memory (without row new)).1.symm.trans opens
    exact ⟨.of_rest fun _ => rest, fun _ opens => (rest opens).elim⟩
  sent := numbered.sent

end TcpTop
