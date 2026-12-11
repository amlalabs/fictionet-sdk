import TcpWork.Calls.TcpHostCallWithMtu
import TcpWork.Keeps.TcpStepClock
import StackWork.Tcp.Facts.Owed

/-! # The rows and the owed ring after `step_clock`

A host call first steps the host's clock (`Tcp.step_clock`), which keeps the
rows and the owed ring: their `n` rows and `O` places are the state's own. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- After `step_clock` the rows count `n`, as before. -/
theorem step_clock_count {s : Tcp M Bf Rn Rw Ow} {now : U64} {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) :
    ∀ now1 self1 c, (fictionet_layer_tcp.Counted.Tcp.step_clock mem s now).run =
      ok ((now1, self1), c) →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self1.rows = ok n := by
  intro now1 self1 c h
  rw [(fictionet_layer_tcp.Counted.Tcp.step_clock.keeps h).1]
  exact hn

/-- After `step_clock` the owed ring has the state's `O` places. -/
theorem step_clock_owed (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {now : U64} :
    ∀ now1 self1 c, (fictionet_layer_tcp.Counted.Tcp.step_clock mem s now).run =
      ok ((now1, self1), c) →
      ∀ p, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self1.owed = ok p →
        p.length ≤ ((owedLaw laws).view s.owed).length := by
  intro now1 self1 c h p hp
  rw [(fictionet_layer_tcp.Counted.Tcp.step_clock.keeps h).2] at hp
  exact (owed_places laws s.owed p hp).le

end StackWork.Tcp
