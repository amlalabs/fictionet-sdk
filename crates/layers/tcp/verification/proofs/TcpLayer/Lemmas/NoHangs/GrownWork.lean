import TcpLayer.Lemmas.NoHangs.Deferred.WorkLe
import TcpLayer.Lemmas.NoHangs.MssLeft
import TcpLayer.Lemmas.Timers.Burst.Grown

/-! # `Tcp::grow_sent` leaves the work of a call and its silent moves -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerFlight TcpLayerTopInv TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s refused after : Tcp M Bf Rn Rw Ow}
  {chosen : Prepared}

theorem WorkLt.of_grow_sent (laws : TcpStorageLaws mem) (run : Tcp.grow_sent mem refused chosen = ok after)
    (lt : WorkLt mem refused s) : WorkLt mem after s := by
  have head : tailHead mem after = tailHead mem refused := by
    rw [Tcp.grow_sent_rest mem run]
    unfold tailHead owedLive coldOwes L2
    dsimp only
    rw [grow_sent_sumRows laws run resetBit, grow_sent_sumRows laws run coldOwesBit]
    rfl
  unfold WorkLt
  rwa [grow_sent_retryBurst laws run, head]

theorem grow_sent_silentMss (laws : TcpStorageLaws mem) (now : U64)
    (run : Tcp.grow_sent mem refused chosen = ok after) : nhSilentMss mem now after = nhSilentMss mem now refused := by
  rw [Tcp.grow_sent_rest mem run]
  have silent : nhSilent mem now { refused with rows := after.rows } = nhSilent mem now refused :=
    congrArg (replyPart (effAt now refused) refused + ·)
      (grow_sent_sumRows laws run (rowSilent (effAt now refused) (marksAt (effAt now refused) refused)))
  unfold nhSilentMss mssLeft
  rw [silent, grow_sent_sumRows laws run rowMssLeft]

end TcpLayerNoHangs
