import TcpLayer.Effect.Tcp.HeldTextWaits
import TcpLayer.Lemmas.Timers.OfferRow.ResumeNothing
import TcpLayer.Lemmas.Timers.Plan.PlanNothingAnyTime

/-! # A row with nothing to send, at a later time

It has nothing to send then either, and `Tcp::held_text_waits` moves its clock alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) {row : conn.Conn Bf Rn}

local notation "plan" => output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
  mem.coreconvertAsMutSelf_RunsSliceRunInst

theorem plan_nothing_later (now : U64) (nothing : plan row = ok .Nothing) : plan { row with now } = ok .Nothing :=
  TcpLayerTopTimersPlan.plan_nothing_any_time now nothing

theorem heldRow_quiet (sound : RowSound row)
    (quiet : row.owes = true → row.reset = .None ∧ plan row = ok .Nothing) (clock : U64) :
    ∃ now, TcpEffect.heldRow clock row = { row with now } := by
  unfold TcpEffect.heldRow
  split
  · rename_i owes
    obtain ⟨noReset, nothing⟩ := quiet owes
    exact ⟨_, TcpLayerTopTimersOfferRow.waitedRow_of_plan_nothing mem (sound.frame id) owes noReset
      (plan_nothing_later mem _ nothing)⟩
  · exact ⟨row.now, rfl⟩

#print axioms plan_nothing_later
#print axioms heldRow_quiet

end TcpTop
