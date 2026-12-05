import FictionetLayerTcp
import StorageLaws
import TcpLayer.Effect.Tcp.FindFor

/-! # `Tcp.find_for` reads only the rows

Two hosts whose rows read the same in every slot, with the same count,
select the same row: a corollary of `TcpLayerFindFor.find_for_effect`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeSpecs

variable {M Bf Rn Rw Ow : Type}

/-- Hosts whose rows read the same, with the same count, select the same row. -/
theorem find_for_congr {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hcnt : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for mem s' net sp dp = Tcp.find_for mem s net sp dp := by
  obtain ⟨n, hn⟩ := hcnt
  obtain ⟨res, hres⟩ := TcpLayerFindFor.find_for_ok hRows s net sp dp hn
  rw [hres]
  exact TcpLayerFindFor.find_for_congr_answers hcount (TcpLayerFindFor.answers_of_rows hrow) hres

end TcpLayerTopHandshakeSpecs

#print axioms TcpLayerTopHandshakeSpecs.find_for_congr
