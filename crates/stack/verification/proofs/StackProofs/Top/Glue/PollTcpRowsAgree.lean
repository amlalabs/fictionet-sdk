import TcpLayer.Top.Join.RowsHeldRel
import CoreProofs.Lemmas.RowsAgree

/-! # The TCP relation over tables that read the same

A native write back of a row table may give another table with the same count and the same
rows. The relation of the TCP host reads the rows alone, so it holds of either. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin
open Machines.Storage (RowsAgree)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {rows : Rw} {log : List TcpSettleEv} {h : List LayerEvSettle}

theorem openResolutionRelWithSettle_of_rowsAgree
    (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows s.rows)
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu { s with rows } log h :=
  related.of_rowsHeld {
    count := same.count
    back := fun i row read => ⟨row, (same.row i).symm.trans read, .refl row⟩
    fwd := fun i row read => ⟨row, (same.row i).trans read, .refl row⟩ }

end StackGlue.Poll
