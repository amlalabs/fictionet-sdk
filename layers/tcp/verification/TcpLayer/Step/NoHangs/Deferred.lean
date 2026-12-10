import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.NoHangs.PrepareSilent
import TcpLayer.Lemmas.NoHangs.DeferredMove

/-! # `deferred` lowers `nhWork` and `nhSilent`

`deferred_work_lt`: a segment `prepare` answered and the layer below
answered "later" for. `prepare` does not raise `retryBurst`; when it cleared
older deferral marks the clock moved on or `L5` fell, so `retryBurst` fell.
Otherwise a row's deferral marks it `COLD_DEFERRED`: a row not marked
before was not closed (a closed row offers no segment of its own) and its
`tickingCount` falls to 0, lowering `retryBurst`; a row marked before owed
again and owes no more (`coldOwes`). The owed head's deferral sets
`DEFERRED_OWED` (`owedLive`).

`deferred_silent_lt`: it lowers `nhSilent now`: the row's deferral bit (or
the head's) falls with the mark set at the time the moves run, and the
mark stops its timers (`tickingAt`, the retransmission timeout's flight).
Native check: `layers/tcp/tests/suite/no_hangs.rs` (`check_work`,
`check_silent`). -/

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

theorem deferred_work_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey s₁ (l ++ es) h)
    (hdef : (tcpTakes mem).LayerInst.deferred s₁ now = ok s') :
    nhWork mem now s' < nhWork mem now s := by
  sorry

theorem deferred_silent_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey s₁ (l ++ es) h)
    (hdef : (tcpTakes mem).LayerInst.deferred s₁ now = ok s') :
    nhSilent mem now s' < nhSilent mem now s :=
  Nat.lt_of_lt_of_le (deferred_move_silent_lt now early rel hprep nextRel hdef)
    (prepare_silent_le now early rel hprep)

#print axioms deferred_work_lt
#print axioms deferred_silent_lt

end TcpLayerNoHangs
