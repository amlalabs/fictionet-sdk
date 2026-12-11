import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.NoHangs.PrepareSilent
import TcpLayer.Lemmas.NoHangs.DeferredMove
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareWork
import TcpLayer.Lemmas.NoHangs.Deferred.WorkMove

/-! # `deferred` lowers `nhWork` and `nhSilent`

`deferred_work_lt_of_fresh`: a segment `prepare` answered and the layer
below answered "later" for, when it is a row's or a reset not already
deferred (`DEFERRED_OWED` clear). `prepare` keeps `WorkLe`
(`prepare_work_le`): it does not raise `retryBurst`, and raises
`tailHead` (the owed head not deferred, the rows marked deferred that owe
again) only when `retryBurst` falls; clearing older deferral marks lowers
`retryBurst` (`L5`, or the clock moved on). The deferral then lowers
`retryBurst`, or `tailHead` (`deferred_move_work_lt`): a row not marked
before was not closed (a closed row offers no segment of its own) and its
`tickingCount` falls to 0; a row marked before owed again and owes no more
(`coldOwes`); the owed head's deferral sets `DEFERRED_OWED` (`owedLive`).

`deferred_work_lt_below`: that holds when the time the moves run at is below
the clock's ceiling (`prepare_reset_fresh_below`). At the ceiling `prepare`
offers the head reset again with `DEFERRED_OWED` set at that time,
`deferred` leaves the host as it was and `nhWork` is kept:
`layers/tcp/tests/suite/no_hangs.rs` (`deferred_reset_at_far_clock_repeats`).
That case waits for #442.

`deferred_silent_lt_of_fresh`, `deferred_silent_lt_below`: it lowers
`nhSilent now`: the row's deferral bit (or
the head's) falls with the mark set at the time the moves run, and the
mark stops its timers (`tickingAt`, the retransmission timeout's flight).
Native check: `layers/tcp/tests/suite/no_hangs.rs` (`check_work`,
`check_silent`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem deferred_work_lt_of_fresh {s s₁ s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hdef : (tcpTakes mem).LayerInst.deferred s₁ now = ok s')
    (fresh : s₁.prepared = .Reset → (s₁.deferred_mask &&& DEFERRED_OWED) = 0#u8) :
    nhWork mem now s' < nhWork mem now s := by
  have hp := prepare_work_le mem rel hprep
  rcases deferred_move_work_lt now rel hprep hdef fresh with h1 | ⟨h1, t1⟩
  · exact nhWork_lt_of_burst mem (lt_of_lt_of_le h1 (WorkLe.le mem hp))
  · rcases hp with h2 | ⟨h2, t2⟩
    · exact nhWork_lt_of_burst mem (lt_of_le_of_lt h1 h2)
    · exact nhWork_lt_of_tail mem (h1.trans h2) (tail_lt_of_tailHead mem (lt_of_lt_of_le t1 t2))

theorem deferred_silent_lt_of_fresh {s s₁ s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hdef : (tcpTakes mem).LayerInst.deferred s₁ now = ok s')
    (fresh : s₁.prepared = .Reset → (s₁.deferred_mask &&& DEFERRED_OWED) = 0#u8) :
    nhSilent mem now s' < nhSilent mem now s :=
  Nat.lt_of_lt_of_le (deferred_move_silent_lt_of_fresh now rel hprep hdef fresh)
    (prepare_silent_le now early rel hprep)

theorem deferred_work_lt_below {s s₁ s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (below : (effNow s now).val < seq.FAR.val - 1)
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hdef : (tcpTakes mem).LayerInst.deferred s₁ now = ok s') :
    nhWork mem now s' < nhWork mem now s :=
  deferred_work_lt_of_fresh now rel hprep hdef (prepare_reset_fresh_below rel hprep below)

theorem deferred_silent_lt_below {s s₁ s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (early : now.val < U64.max / 2) (below : (effNow s now).val < seq.FAR.val - 1)
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hdef : (tcpTakes mem).LayerInst.deferred s₁ now = ok s') :
    nhSilent mem now s' < nhSilent mem now s :=
  Nat.lt_of_lt_of_le (deferred_move_silent_lt_below now below rel hprep hdef)
    (prepare_silent_le now early rel hprep)

#print axioms deferred_work_lt_of_fresh
#print axioms deferred_silent_lt_of_fresh
#print axioms deferred_work_lt_below
#print axioms deferred_silent_lt_below

end TcpLayerNoHangs
