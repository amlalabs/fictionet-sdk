import TcpLayer.Inv.TopInv.TcpTopRel

/-! # A segment without a route is not lost

IP can get a route or a source address at any time, so TCP puts a segment refused for want of one off. `LossesDue`: no
segment that the log has as sent and lost was refused for that. Only a step that takes such a refusal from IP has to
show it (`LossesDue.of_crossed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersRowUnsentCond

/-- No segment of the log was lost for want of a route or of the source address. -/
def LossesDue (log : List (CallsEv Msg)) : Prop :=
  ∀ nm pair tx more why, .unsentSeg nm pair tx more (.refused why) true ∈ log → why ≠ .noRoute ∧ why ≠ .arguments

variable {log es : List (CallsEv Msg)}

theorem LossesDue.nil : LossesDue [] := fun _ _ _ _ _ here => (List.not_mem_nil here).elim

theorem LossesDue.append (before : LossesDue log) (added : LossesDue es) : LossesDue (log ++ es) :=
  fun nm pair tx more why here =>
    (List.mem_append.mp here).elim (before nm pair tx more why) (added nm pair tx more why)

/-- The error of a SEND comes from a refusal alone. -/
private theorem refusal_of_took {done crossed : List LayerEv} {why : StackBoundary.SendRefusal}
    (took : .sendError why ∈ tookBelow tcpReading done crossed) :
    ∃ f, .unsent f ∈ crossed ∧ .sendError why = ((tcpRefusalOf f).below : CallsBelow Msg) := by
  induction crossed generalizing done with
  | nil => cases took
  | cons e rest ih =>
    rcases List.mem_append.mp took with now | later
    · cases e with
      | unsent f => exact ⟨f, List.mem_cons_self, List.mem_singleton.mp now⟩
      | below b => rcases b with (_ | _ | _) | _ <;> cases List.mem_singleton.mp now
      | deferred => cases now
      | failed | waiting => cases List.mem_singleton.mp now
      | _ => cases now
    · exact (ih later).imp fun _ => .imp_left (List.mem_cons_of_mem _)

/-- The steps of a call that takes no refusal for want of a route lose no segment for that. -/
theorem LossesDue.of_crossed {r : Machines.Rfc (CallsEv Msg) (CallsBelow Msg) HostForm.Up HostForm.Above HostForm.Down}
    (reads : r.below = CallsEv.below) {h crossed : List LayerEv} (before : Kept r tcpReading log h)
    (after : Kept r tcpReading (log ++ es) (h ++ crossed))
    (due : ∀ f, .unsent f ∈ crossed → f ≠ .NoRoute ∧ f ≠ .Arguments) : LossesDue es := by
  intro nm pair tx more why here
  have took := after.below
  rw [List.flatMap_append, tookBelow_append, before.below, List.append_cancel_left_eq, reads] at took
  obtain ⟨f, crossed, is⟩ := refusal_of_took (took ▸ List.mem_flatMap.mpr ⟨_, here, List.mem_singleton_self _⟩)
  have := due f crossed
  cases f <;> cases is <;> simp_all [tcpIpRefusalOf]

#print axioms LossesDue.of_crossed

end TcpLayerTopTimersRowUnsentCond
