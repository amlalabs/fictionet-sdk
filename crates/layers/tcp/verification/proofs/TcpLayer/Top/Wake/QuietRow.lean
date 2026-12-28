import TcpLayer.Effect.Tcp.HeldTextWaits
import TcpLayer.Lemmas.Timers.OfferRow.ResumeNothing
import TcpLayer.Lemmas.Timers.Plan.PlanNothingAnyTime
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts

/-! # A row with nothing to send, at a later time

It has nothing to send then either, and `Tcp::held_text_waits` moves its clock alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) {row : conn.Conn Bf Rn}

local notation "plan" => output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
  mem.coreconvertAsMutSelf_RunsSliceRunInst

theorem plan_nothing_later (sound : RowSound row) (now : U64) (nothing : plan row = ok .Nothing) : plan { row with now } = ok .Nothing :=
  TcpLayerTopTimersPlan.plan_nothing_any_time now sound.open_edge nothing

theorem heldRow_quiet {key : Array U8 32#usize} {micros clock : U64} {next : conn.Conn Bf Rn} (sound : RowSound row)
    (quiet : row.owes = true → row.reset = .None ∧ plan row = ok .Nothing)
    (held : TcpEffect.HeldRow mem key micros clock row next) : ∃ now, next = { row with now } := by
  cases held with
  | still => exact ⟨row.now, rfl⟩
  | waits owes =>
    obtain ⟨noReset, nothing⟩ := quiet owes
    exact ⟨_, TcpLayerTopTimersOfferRow.waitedRow_of_plan_nothing mem (sound.frame id) owes noReset
      (plan_nothing_later mem sound _ nothing)⟩
  | opens owes due =>
    exact nomatch (TcpLayerTopTimersProgress.numbered_of_plan_nothing mem sound (quiet owes).2).symm.trans due

#print axioms plan_nothing_later
#print axioms heldRow_quiet

end TcpTop
