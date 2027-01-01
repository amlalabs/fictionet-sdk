import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Glue.PollNetTraceStepsMade
import StackProofs.Top.Glue.PollNetTraceWriteProducerPoll
import StackProofs.Top.Glue.PollNetTraceWriteProducerPosition

/-! # Which step of a call wrote each frame

The frames that a call shows as written are those its steps wrote, one for each call of a layer that writes, in order
(`steps_wrote`). The row of such a step has the models of the states it started from and ended in, and those go on from
the model before the call by what the call saw first (`rows_stand`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- `by_` wrote `frame` at some time. -/
def WroteFrame (p : PublicProfile) (by_ : IpStepKind p.TransportTurn × IpCallAt p.ip) (frame : List U8) : Prop :=
  ∃ now write, WroteBy p now by_ write ∧ write.operation.emitted.val = frame

/-- A step that wrote is a lower step or a step of a transport. -/
theorem _root_.StackGlue.Poll.WroteBy.lower_or_turn {now : fictionet_core.Time} {kind : IpStepKind p.TransportTurn}
    {by_ : IpCallAt p.ip} {write : DeviceTransmitFrame p.D} (wrote : WroteBy p now (kind, by_) write) :
    (∃ turn went, kind = .lower turn ∧
      LowerProduced turn.iface.stack turn.nextIface.stack now [by_] went [.wrote now write]) ∨
        ∃ turn, kind.turn = some turn := by
  obtain ⟨-, _, _, _, made⟩ := wrote
  cases made with
  | lower _ _ made => exact .inl ⟨_, _, rfl, made⟩
  | transport made => cases made <;> exact .inr ⟨_, rfl⟩

/-- **The steps of a call wrote the frames it shows**, in order. -/
theorem steps_wrote {steps : List (IpStepMade p.ip p.TransportTurn)} (listed : call.IpSteps steps) {step : Step}
    (ran : RunStepOf call step) : List.Forall₂ (WroteFrame p) (stepsWriting steps) step.wrote := by
  obtain ⟨_, device, order, _, walk, -⟩ := PublicCall.walked call listed
  obtain ⟨_, _, order', native, -, wrote, -⟩ := ran.run
  obtain rfl := order.unique order'
  have same : step.wrote = (deviceWrites device).map (·.2.operation.emitted.val) := by
    rw [wrote, (deviceLists_unique native walk.order.1).2.1, wroteIn, deviceWrites, List.map_filterMap]
    exact List.filterMap_congr fun e _ => by cases e <;> rfl
  rw [same, List.forall₂_map_right_iff]
  exact walk.writes.imp fun _ write wrote => ⟨_, write.2, wrote.2, rfl⟩

/-- A call of a layer that writes is one of the step of a row. -/
theorem row_of_writing {rows : List (PublicStepRow p)} {by_ : IpStepKind p.TransportTurn × IpCallAt p.ip}
    (writing : by_ ∈ stepsWriting (rows.map (·.step))) :
    ∃ row ∈ rows, by_.1 = row.step.kind ∧ by_.2 ∈ row.step.calls := by
  obtain ⟨_, listed, is⟩ := List.mem_flatMap.mp writing
  obtain ⟨row, inside, rfl⟩ := List.mem_map.mp listed
  obtain ⟨_, among, rfl⟩ := List.mem_map.mp is
  exact ⟨row, inside, rfl, (List.mem_filter.mp (List.mem_filter.mp among).1).1⟩

/-- The rows of a call are of states that a trace reached, after a first part of what the call saw, and a row saw what
follows it. -/
theorem rows_stand {rows : List (PublicStepRow p)} (models : PublicStepRows p rows m seen next) :
    ∀ row ∈ rows, row.Stands ∧ ∃ part during, part ++ during <+: seen ∧ m.Follows part row.before ∧
      row.before.Follows during row.after := by
  induction models with
  | done => exact fun _ no => nomatch no
  | step follows made stands _ _ _ _ _ _ ih =>
    intro row inside
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨stands, _, _, by rw [← List.append_assoc]; exact List.prefix_append .., follows, made⟩
    · obtain ⟨stands, part, during, within, more, last⟩ := ih row later
      exact ⟨stands, _, during, by simpa only [List.append_assoc, List.prefix_append_right_inj] using within,
        follows.trans (made.trans more), last⟩

#print axioms steps_wrote
#print axioms rows_stand

end StackAccept
