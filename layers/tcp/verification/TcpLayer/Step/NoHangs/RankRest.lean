import TcpLayer.Lemmas.NoHangs.Rank
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import LayerNoHangs

/-! # A due TCP's rest does not raise `nhRank`, and a quiet run ending in a
rest with a later wake lowers it

`rank_rest_le`, `rank_rest_lt`. -/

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

theorem rank_rest_le {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {w : U64}
    (early : now.val < U64.max / 2)
    (p : ∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h)
    (ew : (tcpTakes mem).LayerInst.wake s = ok w) (le : w.val ≤ now.val)
    (rest : Rest (tcpTakes mem) now s s') : nhRank mem s' ≤ nhRank mem s := by
  sorry

theorem rank_rest_lt {now : U64} {s s₁ s' : Tcp M Bf Rn Rw Ow} {n : Nat} {w w' : U64}
    (early : now.val < U64.max / 2)
    (p : ∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h)
    (ew : (tcpTakes mem).LayerInst.wake s = ok w) (le : w.val ≤ now.val)
    (run : Quiet (tcpTakes mem) now s n s₁) (rest : Rest (tcpTakes mem) now s₁ s')
    (ew' : (tcpTakes mem).LayerInst.wake s' = ok w') (lt : now.val < w'.val) :
    w'.val = U64.max ∨ nhRank mem s' < nhRank mem s := by
  sorry

#print axioms rank_rest_le
#print axioms rank_rest_lt

end TcpLayerNoHangs
