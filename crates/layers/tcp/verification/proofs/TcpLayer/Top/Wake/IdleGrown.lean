import TcpLayer.Top.Join.TableGrown
import TcpLayer.Top.Wake.IdleUntil

/-! # An idle host whose table grows stays idle -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {rows : Rw}
  {added : List (conn.Conn Bf Rn)} {wake : U64}

theorem _root_.TcpLayerTopJoin.RowWithoutMemory.clear {row : conn.Conn Bf Rn} (laws : TcpStorageLaws mem)
    (made : RowWithoutMemory mem row) : RowClear row := by
  have fresh := (made.fresh (laws := laws)).1
  exact ⟨fresh.state, fresh.owes, fresh.reset, fresh.timers, fresh.user_timeout_at, fresh.cold_mask⟩

theorem IdleUntil.grown (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake)
    (grown : RowsGrown mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst s.rows rows added)
    (without : ∀ row ∈ added, RowWithoutMemory mem row) : IdleUntil mem { s with rows } wake where
  owed := idle.owed
  mask := idle.mask
  counted := have ⟨n, counted⟩ := idle.counted; (grown n counted).imp fun _ found => found.1
  rows i row slot := ((grown_slots laws idle.counted grown).2 i row slot).elim (idle.rows i row) fun member => by
    have clear := (without row member).clear laws
    refine ⟨clear.owes, clear.reset, ?_⟩
    rw [clear.timers, conn.Timers.NONE_eq]
    have := seq.FAR_val
    scalar_tac

end TcpTop
