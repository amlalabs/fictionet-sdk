import FictionetLayerTcpCounted.Tcp_choose_rows_cold_loop
import TcpWork.Calls.TcpOffer
import TcpWork.Calls.TcpRowWaits
import TcpWork.Keeps.OwedPlaces
import TcpWork.Keeps.TcpOffer
import TcpWork.Loops.TcpChooseRowsColdLoop

/-! # Work of `Tcp.choose_rows_cold`

One step, the count, and the walk over the `n` rows
(`Tcp.choose_rows_cold_loop_rounds_le`): at most two `Tcp.offer`s a row, each
within `offerWorkOf` on a table whose rows have `RowWork`, and one
`Tcp.row_waits`, within `rowWaitsWorkOf` on a ring of `O` places. Each offer
keeps both (`Tcp.offer.keeps`, `Tcp.offer.keeps_places`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpLayerTopInv.TcpStorageLaws mem)

include laws in
theorem Tcp.choose_rows_cold.work (self : Tcp M Bf Rn Rw Ow) (now : Std.U64) (reply : Bool) {n : Std.Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
    {O R E' F S : Nat} (hO : TcpLayerNoHangs.owedPlaces mem self ≤ O) (hW : RowsWork mem R E' F S self) :
    Bounded (Tcp.choose_rows_cold mem self now reply)
      (2 + n.val * (1 + rowWaitsWorkOf O + 2 * offerWorkOf R E' F S)) := by
  have hloop : ∀ «at», Bounded (Tcp.choose_rows_cold_loop mem self now reply n «at» 0#usize)
      (n.val * (1 + rowWaitsWorkOf O + 2 * offerWorkOf R E' F S)) := by
    intro «at»
    refine (Tcp.choose_rows_cold_loop_rounds_le mem self now reply n «at» 0#usize (offerWorkOf R E' F S)
      (rowWaitsWorkOf O) (fun s => RowsWork mem R E' F S s ∧ TcpLayerNoHangs.owedPlaces mem s ≤ O)
      (fun s a h => Tcp.offer.work mem laws.rows s a now h.1)
      (fun s a h => Tcp.row_waits.work mem s a fun _ lent => TcpLayerNoHangs.owedPlaces_of_eq mem lent ▸ h.2)
      (fun s a p c h hr => ⟨RowsWork.table h.1 (Tcp.offer.keeps laws.rows hr),
        (Tcp.offer.keeps_places laws hr).trans_le h.2⟩) (fun s q h => h) ⟨hW, hO⟩).mono ?_
    simp
  unfold Tcp.choose_rows_cold
  generalize Tcp.choose_rows_cold_loop mem = loopF at hloop ⊢
  bound_done

end fictionet_layer_tcp.Counted
