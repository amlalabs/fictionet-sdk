import TcpLayer.Lemmas.Start.RowPlaces

/-! # The memory of a place, by the row on it -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (MemoryHas rowPlaces)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The memory of a place is that of the row on it. -/
theorem row_has_places (laws : TcpLayerTopInv.TcpStorageLaws mem) {rows : Rw} {at_ : Usize} {row places}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_ = ok (some row))
    (has : MemoryHas mem row.recv_buffer.storage row.send_buffer.storage row.early.rows row.sacked.rows places) :
    rowPlaces mem rows at_.val = places :=
  (TcpLayerTopStart.rowPlaces_of_read laws read).trans (has.eq_placesOf laws).symm

end TcpTop
