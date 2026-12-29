import LayerTcpAcceptance.SendBuffers
import LayerTcpAcceptance.StackCalls
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Top.Calls.DeferredWaits
import TcpLayer.Top.Calls.SetDeviceMtu
import TcpLayer.Top.Calls.SingleRowIdleWake
import TcpLayer.Top.Calls.WaitsBelow

/-! # What waits for the layers below, the quick wake, and the MTU the host started on

Clauses of `ReadsOk` and `BelowOk` (`StackCalls`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem SizedRel.setMtu (given : SizedRel mem laws c s l h) :
    ∃ s', Tcp.set_device_mtu mem s c.deviceMtu.val = ok s' ∧ SizedRel mem laws c s' l h :=
  ⟨s, setDeviceMtu given.1.1, given⟩

theorem SizedRel.idleWake (given : SizedRel mem laws c s l h) :
    ∃ w, Tcp.single_row_idle_wake mem s = ok w ∧ (w.val ≠ 0 → (tcpTakes mem).LayerInst.wake s = ok w) := by
  obtain ⟨w, run, wake, -⟩ := singleRowIdleWake given.1.1
  exact ⟨w, run, wake⟩

/-- `waits_below` is false once the layers below let go, and where it was false nothing changes. -/
theorem SizedRel.waitsBelow (given : SizedRel mem laws c s l h) :
    ∃ said s₁, Tcp.waits_below mem s = ok said ∧ (tcpTakes mem).LayerInst.unblocked s = ok s₁ ∧
      (said = false → s₁ = s) ∧ Tcp.waits_below mem s₁ = ok false := by
  obtain ⟨⟨⟨-, _, base, -⟩, -⟩, -⟩ := given
  obtain ⟨s₁, run, -⟩ := TcpLayerTopTimersDeferred.unblocked_step base.toRel
  refine ⟨_, s₁, TcpEffect.Tcp.waits_below_eq mem s, run, fun none_ => ?_, ?_⟩
  · change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = _ at run
    rw [TcpEffect.Tcp.layer_unblocked_eq, none_] at run
    exact (Library.ok_inj run).symm
  · rw [TcpEffect.Tcp.waits_below_eq, TcpEffect.Tcp.layer_unblocked_free run]
    rfl

/-- What the layers below put off waits. -/
theorem SizedRel.deferredWaits (given : SizedRel mem laws c s l h) {now : U64}
    {hd : fictionet_core.layer.Header Rd} {s₁ s₂ : Tcp M Bf Rn Rw Ow}
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (early : Tcp.prepared_is_row mem s₁ = ok true ∨ (formOf mem c).clock l now + 2 < 2 ^ 64)
    (deferred : (tcpTakes mem).LayerInst.deferred s₁ now = ok s₂) : Tcp.waits_below mem s₂ = ok true :=
  TcpTop.deferredWaits given.1.1 prepared deferred (by
    rwa [show (formOf mem c).clock l now = _ from settleForm_clock l now] at early)

end TcpLayerAcceptance
