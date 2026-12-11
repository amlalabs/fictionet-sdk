import FictionetLayerTcpCounted.Tcp_choose_rows_cold_loop
import TcpWork.Calls.TcpOffer
import TcpWork.Keeps.TcpOffer
import TcpWork.Loops.TcpChooseRowsColdLoop

/-! # Work of `Tcp.choose_rows_cold`

One step, the count, and the walk over the `n` rows
(`Tcp.choose_rows_cold_loop_rounds_le`): at most two `Tcp.offer`s a row, each
within `offerWorkOf` on a table whose rows have `RowWork`, which each offer
keeps (`Tcp.offer.keeps`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem Tcp.choose_rows_cold.work (self : Tcp M Bf Rn Rw Ow) (now : Std.U64) {n : Std.Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
    {R E' F S : Nat} (hW : RowsWork mem R E' F S self) :
    Bounded (Tcp.choose_rows_cold mem self now) (2 + n.val * (1 + 2 * offerWorkOf R E' F S)) := by
  have hloop : ∀ «at», Bounded (Tcp.choose_rows_cold_loop mem self now n «at» 0#usize)
      (n.val * (1 + 2 * offerWorkOf R E' F S)) := by
    intro «at»
    refine (Tcp.choose_rows_cold_loop_rounds_le mem self now n «at» 0#usize (offerWorkOf R E' F S)
      (RowsWork mem R E' F S) (fun s a h => Tcp.offer.work mem hRows s a now h)
      (fun s a p c h hr => RowsWork.table h (Tcp.offer.keeps hRows hr)) (fun s q h => h) hW).mono ?_
    simp
  unfold Tcp.choose_rows_cold
  generalize Tcp.choose_rows_cold_loop mem = loopF at hloop ⊢
  bound_done

end fictionet_layer_tcp.Counted
