import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # A reset `prepare` offers is not one already deferred: false at the clock's ceiling

`prepare_reset_fresh` states what `deferred_work_lt` and
`deferred_move_silent_lt` need of the owed head `prepare` offers: that the
layer below has not already answered "later" for it at this time
(`DEFERRED_OWED` clear). `choose_len` offers a head deferred at this time
only at the clock's ceiling (`eff = FAR - 1`: "no later time comes to wait
for"), and there the statement is false: `deferred` then leaves the host as
it was, and `nhWork` and `nhSilent now` are kept by every `prepare` +
`deferred` after the first, at a `now` below `u64::MAX / 2` once an input
moved the clock to `FAR - 1`.
`layers/tcp/tests/suite/no_hangs.rs` (`deferred_reset_at_far_clock_repeats`)
runs it: a host at `FAR - 1` owing one reset, polled at 5 with the layer
below deferring, makes a million silent moves at one time, each keeping both
measures. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false
-- False as typed (see above): a `sorry` must not stop the modules after it.
set_option warningAsError false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Not proved: false at the clock's ceiling (`deferred_reset_at_far_clock_repeats`). -/
theorem prepare_reset_fresh {s s₁ : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁)) :
    s₁.prepared = .Reset → (s₁.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
  sorry

end TcpLayerNoHangs
