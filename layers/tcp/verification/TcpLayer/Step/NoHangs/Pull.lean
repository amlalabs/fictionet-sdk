import TcpLayer.Lemmas.NoHangs.Measure

/-! # A report handed up lowers `nhWork`

`pull` answering `Up` steps the clock (`pull_report_at`), which lowers
`retryBurst` when it moves, and takes one report off a row
(`take_report`), which changes nothing `retryBurst`, `owedLive` or
`coldOwes` read: `reportsOwed` falls by one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false
-- While `sorry` stands (work in progress): a `sorry` must not stop the modules after it.
set_option warningAsError false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem up_work_lt {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hpull : ∃ x, (tcpTakes mem).pull s now = ok (.Up x, s')) :
    nhWork mem now s' < nhWork mem now s := by
  sorry

#print axioms up_work_lt

end TcpLayerNoHangs
