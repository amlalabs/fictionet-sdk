import StorageLaws
import UdpLayer.Inv.Sim

/-! # What the proofs of UDP ask of its rows follows from the storage laws -/

open Aeneas Aeneas.Std Result fictionet_layer_udp Machines.Storage

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type}

theorem rows_ok {mem : memory.Memory X M P R AD} (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) :
    UdpLayerSim.RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst :=
  ⟨.of_chain _ ⟨rows.1, rows.2.1⟩, rows.2.2.1, rows.2.2.2⟩

end UdpLayerTop

/-- A place that holds a row is one of those counted. -/
theorem UdpLayerSim.RowsOk.inside {R M P : Type} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    (rows : UdpLayerSim.RowsOk rowsI) {t : R} {n i : Usize} {sock : Socket M P} (count : rowsI.count t = ok n)
    (read : rowsI.row t i = ok (some sock)) : i.val < n.val := by
  by_contra past
  cases Library.ok_inj (read.symm.trans (rows.past t n i count (Nat.le_of_not_lt past)))
