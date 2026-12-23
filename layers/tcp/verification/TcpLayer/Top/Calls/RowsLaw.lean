import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Frame.SendHeldHost

/-! # Top projections for TCP storage rows and MTU-invariant held rows -/

open Aeneas Aeneas.Std fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- The row-storage law carried by `TcpStorageLaws`. -/
theorem storage_rows {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpLayerTopInv.TcpStorageLaws mem) :
    Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst :=
  laws.rows

/-- `RowsHeld` depends only on the host's rows, not on its `device_mtu` field. -/
theorem rowsHeld_with_mtu {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {rows' : Rw}
    (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws s rows') (mtu : U32) :
    TcpLayerTopFrameSendHeld.RowsHeld mem laws { s with device_mtu := mtu } rows' :=
  ⟨held.1, held.2, held.3⟩

#print axioms storage_rows
#print axioms rowsHeld_with_mtu

end TcpTop
