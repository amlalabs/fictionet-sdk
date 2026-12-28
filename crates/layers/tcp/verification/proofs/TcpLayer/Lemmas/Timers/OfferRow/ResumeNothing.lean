import TcpLayer.Effect.Output.StartWait
import TcpLayer.Lemmas.Timers.OfferRow.ResumeOk
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Top.Wake.RowSound

/-! # A row with nothing to plan waits for nothing -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

open TcpLayerTopTimersWake (planOf)

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) {row : conn.Conn Bf Rn}

theorem waitedFrom_of_plan_nothing (sound : TcpTop.RowSound row) (owes : row.owes = true)
    (noReset : row.reset = .None) (nothing : planOf mem row = ok .Nothing) (since : U64) :
    TcpEffect.waitedFrom row since = row := by
  unfold TcpEffect.waitedFrom
  rcases TcpEffect.waitTimersFrom_cases row since with same | ⟨-, -, -, past, waits, -⟩
  · rw [same]
  · have opened := sound.waits.opened (fun closed => sound.waits.closed closed (.inl owes) noReset) past
      ((TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val row)).mp waits)
    exact (TcpLayerTopTimersPlan.plan_ne_nothing_of_waits _ _ _ _ row _ opened (conn.Conn.unsent_eq ..) waits
      nothing).elim

theorem waitedRow_of_plan_nothing (sound : TcpTop.RowSound row) (owes : row.owes = true)
    (noReset : row.reset = .None) (nothing : planOf mem row = ok .Nothing) : TcpEffect.waitedRow row = row := by
  unfold TcpEffect.waitedRow TcpEffect.waitTimers
  split
  · exact waitedFrom_of_plan_nothing mem sound owes noReset nothing row.now
  · rfl

theorem resume_wait_of_plan_nothing (sound : TcpTop.RowSound row) (owes : row.owes = true)
    (noReset : row.reset = .None) (nothing : planOf mem row = ok .Nothing) :
    output.Conn.resume_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row := by
  obtain ⟨out, run⟩ := resume_wait_ok mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst sound.room (sound.edge owes noReset)
  have effect := (TcpEffect.resume_wait_effect ..).mp run
  cases effect with
  | nothing | fits => exact run
  | closed | held => rwa [waitedFrom_of_plan_nothing mem sound owes noReset nothing] at run

#print axioms waitedRow_of_plan_nothing
#print axioms resume_wait_of_plan_nothing

end TcpLayerTopTimersOfferRow
