import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Effect.Tcp.SingleRowIdleWake
import TcpLayer.Top.Calls.Relation

/-! # `Tcp::single_row_idle_wake`

The stack reads it after a poll, to save the walk of `Layer::wake`: an answer that is not 0 is the wake,
and 0 has one of the reasons `TcpEffect.NoQuickWake` lists: the stack then asks for the wake itself. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- What a quick wake that is not 0 says of the host: it is the timer of the row at place 0, the only
place, which owes nothing; no reset is owed and nothing is put off. -/
theorem single_row_idle_wake_timer {w : U64} (run : Tcp.single_row_idle_wake mem s = ok w)
    (nonzero : w ≠ 0#u64) :
    s.owed_len = 0#usize ∧ s.deferred_mask = 0#u8 ∧ s.clock.val < seq.FAR.val / 2 ∧
      (∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count ∧
        count.val ≤ 1) ∧
      ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows 0#usize = ok (some row) ∧
        row.owes = false ∧ w = row.incarnation.timers.wake :=
  TcpEffect.Tcp.single_row_idle_wake_timer run nonzero

/-- A quick wake that is not 0 is the wake; 0 has a reason. -/
theorem single_row_idle_wake_eq_wake
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {count : Usize} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) :
    ∃ w, Tcp.single_row_idle_wake mem s = ok w ∧
      (w ≠ 0#u64 → (tcpTakes mem).LayerInst.wake s = ok w) ∧
      (w = 0#u64 → TcpEffect.NoQuickWake mem s count) := by
  obtain ⟨w, run, reason⟩ := TcpEffect.Tcp.single_row_idle_wake_spec mem rows s counted
  refine ⟨w, run, fun nonzero => ?_, reason⟩
  obtain ⟨owed, mask, early, ⟨n, counted', one⟩, row, present, quiet, rfl⟩ :=
    single_row_idle_wake_timer run nonzero
  obtain rfl := Library.ok_inj (counted.symm.trans counted')
  have some_place : count ≠ 0#usize := by
    intro empty
    have := rows.2.2.1 s.rows count 0#usize counted (by rw [empty])
    rw [present] at this
    cases Library.ok_inj this
  obtain rfl : count = 1#usize := by scalar_tac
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

/-- The quick wake returns in every state; if it is not 0 it is the wake, and 0 has a reason. -/
theorem singleRowIdleWake (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ w, Tcp.single_row_idle_wake mem s = ok w ∧
      (w.val ≠ 0 → (tcpTakes mem).LayerInst.wake s = ok w) ∧
      (w = 0#u64 → ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count ∧
        TcpEffect.NoQuickWake mem s count) := by
  obtain ⟨_, _, base, _⟩ := rel
  obtain ⟨_, _, rows, _⟩ := base.witness
  obtain ⟨_, counted, _⟩ := rows.1.count_ok
  obtain ⟨w, run, wake, reason⟩ := single_row_idle_wake_eq_wake laws.rows counted
  exact ⟨w, run, fun nonzero => wake fun zero => nonzero (by rw [zero]; rfl), fun zero => ⟨_, counted, reason zero⟩⟩

end TcpTop
