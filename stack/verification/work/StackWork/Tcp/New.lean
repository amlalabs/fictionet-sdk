import TcpWork.Calls.TcpNew
import StackWork.Tcp.Bounds

/-! # The work of `new`

`new` checks the configuration, checks the arenas the caller hands in (one
scan of their `n` rows) and resets every row (a second scan). `n` is the
rows' `count` on the arenas given. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem tcp_new_work (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Array U8 32#usize) {n : Usize}
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.new mem config arenas key) (newBound n.val) :=
  (fictionet_layer_tcp.Counted.Tcp.new.work mem config arenas key hc).mono
    (by unfold newBound; bound_le)

end StackWork.Tcp
