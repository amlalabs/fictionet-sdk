import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal

/-! # TCP's `pull` takes nothing on the way

`pull_not_taken`: TCP's `pull` answers a row's report (`Up`) or `Nothing`,
never `Taken` (`TcpLayerTopTimersPlan.pull_ne_taken`). So a `Quiet` run of
TCP has no `taken` move. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpProtoSpec.HostCalls (TcpHostConfig)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- TCP's `pull` never answers `Taken`. -/
theorem pull_not_taken {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (_ : ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    (tcpTakes mem).pull s now ≠ ok (.Taken, s') :=
  fun taken => TcpLayerTopTimersPlan.pull_ne_taken mem taken

#print axioms pull_not_taken

end TcpLayerNoHangs
