import TcpLayer.Inv.TopInv.OfFrame

/-! # The rank of TCP's no-hang proof

`nhRank mem s`: twice the time left before `seq.FAR` on the host's clock,
and one while the host's own wake has come on its clock and is before
`seq.FAR - 1`. It is the `rank` of `Machines.Calls.NoHangs.wakes` for TCP,
the `rank` that `crates/layers/tcp/tests/suite/no_hangs.rs` checks.

A wake of `seq.FAR - 1` is not counted. A host whose clock is `seq.FAR - 1`
(a call at `u64::MAX - 1` or later) with a TIME-WAIT row whose 2 MSL
deadline saturated at `seq.FAR` has the wake `seq.FAR - 1`
(`Tcp::earliest_near_max`), on its clock, after every rest. Counted, a due
rest at a time before `U64.max / 2` would keep the rank
(`no_hangs.rs`, `due_rest_at_far_clock_keeps_rank`: 3 before and after). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type}

open Classical in
/-- The rank of TCP's no-hang proof: `2 * (FAR - clock)`, and one while the
wake has come on the clock and is before `FAR - 1`. -/
noncomputable def nhRank (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Nat :=
  2 * (seq.FAR.val - s.clock.val) +
    (if ∃ w, (tcpTakes mem).LayerInst.wake s = ok w ∧ w.val ≤ s.clock.val ∧
        w.val < seq.FAR.val - 1 then 1 else 0)

end TcpLayerNoHangs
