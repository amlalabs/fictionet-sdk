import TcpLayer.Lemmas.Row.DeferredOrigin.Native
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.WaitClock
import TcpLayer.Lemmas.Timers.Tick.Residual.DeferredHostInputsOfRowsInvPlus
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval

/-! # The clocks of a held row (`QuietClocks`) -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem QuietClocks.of_slot {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) (live : HasFourTuple row.state) :
    QuietClocks row := by
  obtain ⟨_, reads, rows, _, _⟩ := rel.witness
  have wf := (rows.1.slot_wf i row slot).connected live
  obtain ⟨inc, last, matched, _⟩ := wf.matched
  have unaMax := wf.una_le_next.trans wf.next_le_max
  refine ⟨(TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rows slot last).unheld_deferred live,
    fun open_ closed acked landed => ?_,
    fun open_ probed => (matched.window_probe_sync.asks live open_).probing (.inl probed)⟩
  obtain ⟨none, rest⟩ := not_or.mp (landed ∘ TcpEffect.undelivered_iff.mpr)
  obtain ⟨unmarked, unprobed⟩ := not_or.mp rest
  have shut : Shut inc.agreed (entries inc.log) :=
    ⟨(TcpLayerTopTimersTickDeferredReceipt.zeroWindowRegime_iff_window_zero matched live open_ acked.le unaMax
        fun same => acked.ne (congrArg UScalar.val same).symm).mpr closed, by
      have empty := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched live acked.le unaMax
        (span_of_room wf.send_room)
      rw [ite_eq_right none] at empty
      exact Option.isNone_iff_eq_none.mpr empty⟩
  have stall := matched.window_probe_sync.stall live open_ shut
  have handoff : row.incarnation.retrans.first_handoff = .None := by
    cases mark : row.incarnation.retrans.first_handoff
    · rfl
    · exact absurd mark unmarked
  by_contra started
  exact nomatch (stall.unprobed handoff (not_not.mp unprobed)).symm.trans (stall.first.trans (ite_eq_right started))

end TcpLayerTopTimersBurstSent
