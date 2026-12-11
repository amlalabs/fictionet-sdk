import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareChosen
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFresh

/-! # Below the clock's ceiling, a reset `prepare` offers is not one already deferred

`prepare_reset_fresh_below`: what `deferred_work_lt_below` and
`deferred_move_silent_lt_below` need of the owed head `prepare` offers: when
the time the moves run at (`effNow s now`) is below `FAR - 1`, the layer
below has not already answered "later" for it at this time (`DEFERRED_OWED`
clear, `choose_len_reset_fresh`).

At the clock's ceiling (`effNow s now = FAR - 1`) `choose_len` offers the
deferred head again ("no later time comes to wait for"), `deferred` leaves
the host as it was, and `nhWork` and `nhSilent now` are kept:
`layers/tcp/tests/suite/no_hangs.rs` (`deferred_reset_at_far_clock_repeats`)
runs a host at `FAR - 1` owing one reset, polled at 5 with the layer below
deferring, through a million silent moves at one time. That case waits for
the native change of #442. -/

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

/-- **Below the clock's ceiling, the reset `prepare` offers is not deferred.** -/
theorem prepare_reset_fresh_below {s s₁ : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (below : (effNow s now).val < seq.FAR.val - 1) :
    s₁.prepared = .Reset → (s₁.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
  intro hreset
  obtain ⟨len, hcl⟩ := prepare_choose_len hprep
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  exact TcpLayerTopTimersColdReset.choose_len_reset_fresh mem laws s s₁ now len count hcnt
    rel.host_queue.deferred_owed_imp below hcl hreset

#print axioms prepare_reset_fresh_below

end TcpLayerNoHangs
