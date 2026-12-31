import TcpLayer.Top.Join.TableGrown
import TcpLayer.Top.Wake.TextStood

/-! # Text waits through a growth of the table

The rows that come are CLOSED, so no text rests in them, and those that were there stay in their places. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {rows : Rw} {added : List (conn.Conn Bf Rn)} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem TextStood.grown (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (grown : RowsGrown mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst s.rows rows added)
    (without : ∀ row ∈ added, RowWithoutMemory mem row) :
    TextStood mem laws config key cookieKey deviceMtu s l { s with rows } l := by
  obtain ⟨forth, back⟩ := grown_slots laws (rows_counted rel) grown
  refine .of_call (fun _ timed off i row slot rests => ?_)
    fun _ _ ⟨i, row, slot, called, waits⟩ => ⟨i, row, forth i row slot, called, waits⟩
  refine (back i row slot).elim (timed off i row · rests) fun new => ?_
  have closed : row.incarnation.state = .Closed := ((without row new).fresh (laws := laws)).1.state
  exact absurd (closed ▸ rests.opened) (by simp [TcpEffect.Opened])

end TcpTop
