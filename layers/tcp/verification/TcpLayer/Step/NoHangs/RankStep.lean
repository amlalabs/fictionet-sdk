import TcpLayer.Lemmas.NoHangs.Rank
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import LayerNoHangs

/-! # No silent move of a due TCP raises `nhRank`

`rank_step_le`: `unsent` and `deferred` step the clock to `now`; with the
clock moved on `2 * (FAR - clock)` falls by 2, and with it kept the clock
was at or past `now`, so the wake that came was on the clock and counted. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false
-- While `sorry` stands (work in progress): a `sorry` must not stop the modules after it.
set_option warningAsError false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem rank_step_le {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {w : U64}
    (early : now.val < U64.max / 2)
    (p : ∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h)
    (ew : (tcpTakes mem).LayerInst.wake s = ok w) (le : w.val ≤ now.val)
    (st : Machines.Calls.Step (tcpTakes mem) now s false s') : nhRank mem s' ≤ nhRank mem s := by
  sorry

#print axioms rank_step_le

end TcpLayerNoHangs
