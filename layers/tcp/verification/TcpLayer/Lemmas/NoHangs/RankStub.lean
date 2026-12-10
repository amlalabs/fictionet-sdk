import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import LayerNoHangs

/-! # Unit HT-R's lemmas, stated until its branch merges

Unit HT-R (branch `rebuild/opus-tcp-safety-htr`, `TcpLayer/Lemmas/NoHangs/Rank.lean`)
proves these. This file states them under HT-R's names, with `sorry`, so
`tcp_no_hangs` builds meanwhile; it is deleted when that branch merges. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false
-- While `sorry` stands (work in progress): a `sorry` must not stop the modules after it.
set_option warningAsError false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The rank of TCP's no-hang proof (HT-R's `Rank.lean`): `2 * (FAR - clock)`, and one
while the wake has come on the clock and is before `FAR - 1`. -/
noncomputable def nhRank (s : Tcp M Bf Rn Rw Ow) : Nat := by
  classical
  exact 2 * (seq.FAR.val - s.clock.val) +
    (if ∃ w, (tcpTakes mem).LayerInst.wake s = ok w ∧ w.val ≤ s.clock.val ∧
        w.val < seq.FAR.val - 1 then 1 else 0)

variable {mem} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize}

theorem rest_wake_after {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {w : U64}
    (early : now.val < U64.max / 2)
    (p : ∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h)
    (rest : Rest (tcpTakes mem) now s s') (ew : (tcpTakes mem).LayerInst.wake s' = ok w) :
    w.val = U64.max ∨ now.val < w.val := by
  sorry

theorem pull_not_taken {now : U64} {s s' : Tcp M Bf Rn Rw Ow}
    (p : ∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h) :
    (tcpTakes mem).pull s now ≠ ok (.Taken, s') := by
  sorry

theorem rank_step_le {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {w : U64}
    (early : now.val < U64.max / 2)
    (p : ∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h)
    (ew : (tcpTakes mem).LayerInst.wake s = ok w) (le : w.val ≤ now.val)
    (st : Machines.Calls.Step (tcpTakes mem) now s false s') : nhRank mem s' ≤ nhRank mem s := by
  sorry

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

end TcpLayerNoHangs
