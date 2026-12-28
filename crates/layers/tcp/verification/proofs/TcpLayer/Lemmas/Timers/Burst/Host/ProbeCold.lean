import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # A row that probes a closed window plans on the cold path -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersBurstSent (ProbeCold)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstHost

/-- Outside SYN-SENT a closed window sets `COLD_TX`. -/
theorem probeCold_of_sound {B E : Type} {row : conn.Conn B E} (sound : ColdTxSound row)
    (four : HasFourTuple row.state) (opened : row.state ≠ .SynSent) : ProbeCold row := fun probing clear => by
  have shut : row.send.window = 0#u64 := (TcpEffect.probing_iff.mp probing).1
  refine sound ?_ ((UScalar.val_and _ _).symm.trans (congrArg UScalar.val clear))
  unfold coldTx
  cases state : row.state <;> simp_all [HasFourTuple]

end TcpLayerTopTimersBurstHost
