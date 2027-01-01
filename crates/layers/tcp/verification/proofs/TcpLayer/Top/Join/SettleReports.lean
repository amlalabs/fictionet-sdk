import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Top.Join.SettleWith

/-! # A settlement leaves the mark of reports as it was

`Tcp.reports_owed` says that a row may have a report to pull. No settlement sets or clears it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)}
  {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize} {did : Bool} {sizes : Option RowPlaces}

private theorem flush_row_reset_reports (run : Tcp.flush_row_reset mem s at_ = ok t) : t.reports_owed = s.reports_owed := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ t).mp run with
  | vacant | quiet => rfl
  | owed _ _ owe => obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe; rfl

private theorem settle_reports (run : Tcp.settle mem s at_ = ok (did, t)) : t.reports_owed = s.reports_owed := by
  rw [TcpEffect.Tcp.settle_eq] at run
  walk_lesson with_reducible (first
    | lesson_return
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound
       rw [← flush_row_reset_reports call]))

theorem settleWith_reports (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (run : settleWith mem memoryOf s at_ sizes = ok (did, t)) : t.reports_owed = s.reports_owed := by
  rcases settleWith_cases laws run with ⟨-, rfl, -⟩ | ⟨mid, settle, rfl | ⟨-, step⟩⟩ | ⟨-, -, -, step⟩
  · rfl
  · exact settle_reports settle
  · obtain ⟨_, rfl⟩ := step.host
    exact (settle_reports settle :)
  · obtain ⟨_, rfl⟩ := step.host
    rfl

end TcpLayerTopJoin
