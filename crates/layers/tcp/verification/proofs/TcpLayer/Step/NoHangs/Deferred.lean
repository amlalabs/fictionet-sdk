import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.NoHangs.PrepareSilent
import TcpLayer.Lemmas.NoHangs.DeferredMove
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareWork
import TcpLayer.Lemmas.NoHangs.Deferred.WorkMove

/-! # `deferred` lowers `nhWork` and `nhSilent`

`deferred_workLt`: a segment `prepare` answered and the layer
below answered "later" for, when it is a row's, or a reset with the time the
move runs at (`effNow s₁ now`) below the clock's ceiling. `prepare` keeps `WorkLe`
(`prepare_work_le`): it does not raise `retryBurst`, and raises
`tailHead` (the owed replies not passed over, the rows marked deferred that owe
again) only when `retryBurst` falls; clearing older deferral marks lowers
`retryBurst` (`L5`, or the clock moved on). The deferral then lowers
`retryBurst`, or `tailHead` (`deferred_move_work_lt`): a row not marked
before was not closed (a closed row offers no segment of its own) and its
`tickingCount` falls to 0; a row marked before owed again and owes no more
(`coldOwes`); a reset's passes it over (`owedLive`).

`deferred_silent_lt_of_below`: it lowers `nhSilent now`: the row's deferral
bit falls (or the reset is passed over) with the mark set at the time the moves run, and
the mark stops its timers but the idle one (`tickingAt`, the retransmission timeout's flight).

At the ceiling `deferred` drops the reset as `unsent` does.
`Top/NoHangs.lean` uses `deferred_eq_unsent_ceiling` to take that case to
`unsent`'s lemmas. Native check: `crates/layers/tcp/tests/suite/no_hangs.rs`
(`check_work`, `check_silent`, `deferred_reset_at_far_clock_ends`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem deferred_workLt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (hdef : (tcpTakes mem).LayerInst.deferred s₁ now = ok s')
    (below : s₁.prepared = .Reset → (effNow s₁ now).val < seq.FAR.val - 1) :
    WorkLt mem s' s :=
  (deferred_move_work_lt now rel hprep nextRel (.inl rfl) hdef below).trans_le mem (prepare_work_le mem rel hprep)

theorem deferred_silent_lt_of_below {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (hdef : (tcpTakes mem).LayerInst.deferred s₁ now = ok s')
    (below : s₁.prepared = .Reset → (effNow s₁ now).val < seq.FAR.val - 1) :
    nhSilent mem now s' < nhSilent mem now s :=
  Nat.lt_of_lt_of_le (deferred_move_silent_lt_of_below now rel hprep nextRel hdef below)
    (prepare_silent_le now early rel hprep)

#print axioms deferred_workLt
#print axioms deferred_silent_lt_of_below

end TcpLayerNoHangs
