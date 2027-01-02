import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Top.Join.SettleWith

/-! # A settlement leaves the reports, the clock and what is put off

`Tcp.reports_owed` says that a row may have a report to pull. No settlement sets or clears it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)}
  {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize} {did : Bool} {sizes : Option RowPlaces}

private theorem flush_row_reset_reports (run : Tcp.flush_row_reset mem s at_ = ok t) :
    t.reports_owed = s.reports_owed ∧ t.clock = s.clock ∧ t.deferred_mask = s.deferred_mask := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ t).mp run with
  | vacant | quiet => exact ⟨rfl, rfl, rfl⟩
  | owed _ _ owe => obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe; exact ⟨rfl, rfl, rfl⟩

private theorem settle_reports (run : Tcp.settle mem s at_ = ok (did, t)) :
    t.reports_owed = s.reports_owed ∧ t.clock = s.clock ∧ t.deferred_mask = s.deferred_mask := by
  rw [TcpEffect.Tcp.settle_eq] at run
  walk_lesson with_reducible (first
    | (cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩)
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound
       rw [← (flush_row_reset_reports call).1, ← (flush_row_reset_reports call).2.1, ← (flush_row_reset_reports call).2.2]))

theorem settleWith_reports (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (run : settleWith mem memoryOf s at_ sizes = ok (did, t)) :
    t.reports_owed = s.reports_owed ∧ t.clock = s.clock ∧ t.deferred_mask = s.deferred_mask := by
  rcases settleWith_cases laws run with ⟨-, rfl, -⟩ | ⟨mid, settle, rfl | ⟨-, step⟩⟩ | ⟨-, -, -, step⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact settle_reports settle
  · obtain ⟨_, rfl⟩ := step.host
    exact (settle_reports settle :)
  · obtain ⟨_, rfl⟩ := step.host
    exact ⟨rfl, rfl, rfl⟩

end TcpLayerTopJoin
