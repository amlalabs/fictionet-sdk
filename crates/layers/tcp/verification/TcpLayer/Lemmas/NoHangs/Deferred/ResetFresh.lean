import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareChosen
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFresh
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3

/-! # Below the clock's ceiling, a reset `prepare` offers is not one already deferred

`prepare_reset_fresh_below`: when the time the moves run at (`effNow s now`)
is below `FAR - 1`, the layer below has not already answered "later" for
the owed head `prepare` offers at this time (`DEFERRED_OWED` clear,
`choose_len_reset_fresh`). `prepare_reset_fresh_at`: the same read at the
time the prepared host runs its next move at (`effNow s₁ now`), which is
not before `effNow s now` (`prepare_effNow_le`).

At the clock's ceiling `choose_len` offers the deferred head again, and
`deferred` drops it as `unsent` does. See `deferred_chosen_reset_ceiling`. -/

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
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Below the clock's ceiling, the reset `prepare` offers is not deferred.** -/
theorem prepare_reset_fresh_below {s s₁ : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (below : (effNow s now).val < seq.FAR.val - 1) :
    s₁.prepared = .Reset → (s₁.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
  intro hreset
  obtain ⟨len, hcl⟩ := prepare_choose_len hprep
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  exact TcpLayerTopTimersColdReset.choose_len_reset_fresh mem laws s s₁ now len count hcnt
    rel.host_queue.deferred_owed_imp below hcl hreset

/-- `prepare` does not move the time the moves run at back. -/
theorem prepare_effNow_le {s s₁ : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁)) :
    (effNow s now).val ≤ (effNow s₁ now).val := by
  obtain ⟨len, hcl⟩ := prepare_choose_len hprep
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  obtain ⟨hle, _⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s₁ now
    (some len) count hcnt rel.clock_inv.clock_lt_far hcl
  rw [TcpLayerStepClock.effNow_val, TcpLayerStepClock.effNow_val]
  omega

/-- **Below the clock's ceiling at the prepared host's time, the reset
`prepare` offers is not deferred.** -/
theorem prepare_reset_fresh_at {s s₁ : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hreset : s₁.prepared = .Reset) (below : (effNow s₁ now).val < seq.FAR.val - 1) :
    (s₁.deferred_mask &&& DEFERRED_OWED) = 0#u8 :=
  prepare_reset_fresh_below rel hprep
    (Nat.lt_of_le_of_lt (prepare_effNow_le rel hprep) below) hreset

#print axioms prepare_reset_fresh_below
#print axioms prepare_effNow_le
#print axioms prepare_reset_fresh_at

end TcpLayerNoHangs
