import FictionetLayerTcp
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64

/-! # `timer_resent`, the one place proofs read it

`timer_resent run una start end` is the run of what the timer sent again, once `start..end` went again
too: joined to `run`, or a new run when all of `run` is acknowledged. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The run after `start..«end»` went again. -/
def joinedRun (run : assemble.Run) (una start «end» : U64) : assemble.Run :=
  if run.end ≤ una then { start, «end» }
  else { start := lesser run.start start, «end» := greater run.end «end» }

theorem timer_resent_eq (run : assemble.Run) (una start «end» : U64) :
    output.timer_resent run una start «end» = ok (joinedRun run una start «end») := by
  unfold output.timer_resent joinedRun
  split <;> simp only [min64_eq, max64_eq, bind_ok]

end TcpEffect
