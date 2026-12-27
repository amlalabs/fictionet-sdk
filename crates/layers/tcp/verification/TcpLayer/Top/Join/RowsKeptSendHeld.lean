import TcpLayer.Lemmas.Frame.SendHeldHost
import TcpLayer.Top.Join.RowsKept

/-! # A write in the free room of the send rings keeps who holds each row -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopFrameSendHeld

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {table : Rw}

theorem RowsKept.of_rowsHeld (held : RowsHeld mem laws s table) : RowsKept mem s { s with rows := table } := by
  have same : ∀ {old row : conn.Conn Bf Rn}, SendHeld (bufLaw laws) old row → SameHolder old row := by
    rintro old _ ⟨_, rfl, _⟩
    exact .of_waiter (by keeps_row)
  exact ⟨fun _ _ slot => (held.slot_back slot).imp fun _ found => ⟨found.1, same found.2⟩,
    fun _ _ slot => (held.slot_fwd slot).imp fun _ found => ⟨found.1, same found.2⟩, held.count⟩

end TcpLayerTopJoin
