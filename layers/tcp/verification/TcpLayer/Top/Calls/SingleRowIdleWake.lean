import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Effect.Tcp.SingleRowIdleWake
import TcpLayer.Top.Calls.Relation

/-! # `Tcp::single_row_idle_wake`

The stack reads it after a poll, to save the walk of `Layer::wake`: 0 says nothing, any other answer is
the wake. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- A quick wake that is not 0 is the wake. -/
theorem single_row_idle_wake_eq_wake
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {count : Usize} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) :
    ∃ w, Tcp.single_row_idle_wake mem s = ok w ∧
      (w ≠ 0#u64 → (tcpTakes mem).LayerInst.wake s = ok w) := by
  obtain ⟨w, run, timer⟩ := TcpEffect.Tcp.single_row_idle_wake_spec mem rows s counted
  refine ⟨w, run, fun nonzero => ?_⟩
  obtain ⟨owed, mask, rfl, early, row, present, quiet, rfl⟩ := timer nonzero
  obtain ⟨next, added, nextVal⟩ := TcpLayerScoreboard.ok_of_spec
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have least : TcpLayerTopTimersWake.lessWake row seq.FAR = row.incarnation.timers.wake := by
    unfold TcpLayerTopTimersWake.lessWake
    split
    · rfl
    · have := seq.FAR_val
      scalar_tac
  have walked : TcpLayerHostWalks.walk mem s 1#usize seq.FAR 0#usize = ok row.incarnation.timers.wake := by
    rw [TcpLayerTopTimersWake.earliest_loop_cold mem s 1#usize 0#usize next seq.FAR row (by scalar_tac)
        present quiet added, least,
      TcpLayerTopTimersWake.walk_end mem s 1#usize next _ (by scalar_tac)]
    unfold TcpLayerTopTimersWake.walkEnd
    rw [ite_eq_right (by omega)]
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = _
  rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
  unfold TcpLayerHostWalks.walk at walked
  rw [owed, mask] at walked
  simp only [owed, mask, lift, bind_ok, counted]
  simpa using walked

/-- The quick wake returns in every state, and if it is not 0 it is the wake. -/
theorem singleRowIdleWake (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ w, Tcp.single_row_idle_wake mem s = ok w ∧
      (w.val ≠ 0 → (tcpTakes mem).LayerInst.wake s = ok w) := by
  obtain ⟨_, _, base, _⟩ := rel
  obtain ⟨_, _, rows, _⟩ := base.witness
  obtain ⟨_, counted, _⟩ := rows.1.count_ok
  obtain ⟨w, run, wake⟩ := single_row_idle_wake_eq_wake laws.rows counted
  exact ⟨w, run, fun nonzero => wake fun zero => nonzero (by rw [zero]; rfl)⟩

end TcpTop
