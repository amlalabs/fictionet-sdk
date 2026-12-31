import TcpLayer.Effect.Tcp.PreparedIsRow
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Calls.WaitsBelow

/-! # `Tcp::waits_below` after the layers below put a segment off

A connection then waits for the layer below at any time. So does the first owed reset, but in the last
two milliseconds of the host's 64-bit clock no later time comes to wait for, and it is dropped instead. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerStepClock (effNow)
open TcpLayerTopTimersChosen

set_option autoImplicit false

namespace TcpTop

private theorem or_ne_zero (mask : U8) {bit : U8} (set : bit.val ≠ 0) : ((mask ||| bit) != 0#u8) = true := by
  rw [bne_iff_ne]
  intro zero
  have none_ : mask.val ||| bit.val = 0 := by rw [← UScalar.val_or, zero]; rfl
  exact set (Nat.or_eq_zero_iff.mp none_).2

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

theorem deferredWaits {chosen next : Tcp M Bf Rn Rw Ow} {now : U64} {hd : fictionet_core.layer.Header Rd}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen))
    (deferred : (tcpTakes mem).LayerInst.deferred chosen now = ok next)
    (early : Tcp.prepared_is_row mem chosen = ok true ∨
      (tcpForm config key cookieKey deviceMtu).clock log now + 2 < 2 ^ 64) :
    Tcp.waits_below mem next = ok true := by
  obtain ⟨kept, _, base⟩ := rel
  obtain ⟨_, _, es, read, ready, at_, -⟩ :=
    (tcp_meets_open_resolution (lasting_settledBefore log)).prepare now base
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (read.symm.trans prepared)
  obtain ⟨-, -, selected⟩ :=
    TcpLayerTopTimersBurstHost.prepare_retry_flight_spec now base.1.toRel prepared
  change Tcp.deferred_chosen mem _ now = ok next at deferred
  rw [TcpEffect.Tcp.waits_below_eq]
  rcases selected hd rfl with reset | ⟨i, row, chose, ⟨count, counted, inside, found⟩, -⟩
  · have clock := (TcpLayerTopTimersReset.effNow_eq_clock now ready.1.toRel.clock_inv).trans
      ((resolution_clock (sackRuns := (config.after log).runs) _ now).trans (strict_clock (settled := SettledBefore log) _ now)).symm
    have early := early.resolve_left fun isRow => by
      obtain ⟨_, said, iff⟩ := TcpEffect.Tcp.prepared_is_row_spec mem _
      obtain ⟨_, row⟩ := iff.mp (Library.ok_inj (said.symm.trans isRow))
      cases reset.symm.trans row
    rw [settle_clock_eq kept.allowed.2] at early
    have same := clock_append_at at_
    rw [deferred_chosen_reset mem _ now reset (by
      have := seq.FAR_val
      have now_ := clock.trans same
      rw [← now_] at early
      omega)] at deferred
    obtain rfl := Library.ok_inj deferred
    exact congrArg ok (or_ne_zero _ (by rw [DEFERRED_OWED_val]; decide))
  · obtain ⟨armed, arm, -⟩ := TcpEffect.arm_deferred_first_cases _ _ _ _ row _ (effNow _ now)
    obtain ⟨_, _, run, -⟩ := deferred_chosen_row mem laws.rows _ now i row armed count chose counted inside found arm
    obtain rfl := Library.ok_inj (run.symm.trans deferred)
    exact congrArg ok (or_ne_zero _ (by rw [DEFERRED_ROWS_val]; decide))

end TcpTop
