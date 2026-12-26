import TcpLayer.Inv.TopInv.TcpTopRel

/-! # What a lost segment was refused for

IP can get a route or a source address at any time, so TCP puts a segment refused for want of one off. `LossesDue`: no
segment that the log has as sent and lost was refused for that, and a lost SYN is short, so IP can have refused it for
its size only on a path below the least MTU. Only a step that takes a refusal from IP has to show it
(`LossesDue.of_crossed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersRowUnsentCond

/-- A SYN has no text, and at most 20 octets of options. -/
def ShortSyn (tx : Tx) : Prop := tx.seg.isSyn = true → tx.bytes.length ≤ 40

/-- What holds of a segment that the event logs as sent and lost. -/
def LossDue : CallsEv Msg → Prop
  | .unsentSeg _ _ tx _ why true => why ≠ .refused .noRoute ∧ why ≠ .refused .arguments ∧ ShortSyn tx
  | .pathLimited _ _ _ _ tx _ true => ShortSyn tx
  | _ => True

/-- No segment of the log was lost for want of a route or of the source address, and a lost SYN is short. -/
def LossesDue (log : List (CallsEv Msg)) : Prop := ∀ e ∈ log, LossDue e

variable {log es : List (CallsEv Msg)}

theorem LossesDue.append (before : LossesDue log) (added : LossesDue es) : LossesDue (log ++ es) :=
  fun e here => (List.mem_append.mp here).elim (before e) (added e)

/-- What TCP takes as the answer to a refused SEND came from a refusal. -/
private theorem refusal_of_took {done crossed : List LayerEv} {why : IpRefusal}
    (took : why.below ∈ tookBelow tcpReading done crossed) : ∃ f, .unsent f ∈ crossed := by
  induction crossed generalizing done with
  | nil => cases took
  | cons e rest ih =>
    rcases List.mem_append.mp took with now | later
    · cases e with
      | unsent f => exact ⟨f, List.mem_cons_self⟩
      | below b => rcases b with (_ | _ | _) | _ <;> cases why <;> cases List.mem_singleton.mp now
      | deferred => cases now
      | failed | waiting => cases why <;> cases List.mem_singleton.mp now
      | _ => cases now
    · exact (ih later).imp fun _ => List.mem_cons_of_mem _

/-- The steps of a call that takes no refusal lose no segment. -/
theorem LossesDue.of_crossed {r : Machines.Rfc (CallsEv Msg) (CallsBelow Msg) HostForm.Up HostForm.Above HostForm.Down}
    (reads : r.below = CallsEv.below) {h crossed : List LayerEv} (before : Kept r tcpReading log h)
    (after : Kept r tcpReading (log ++ es) (h ++ crossed)) (none_ : ∀ f, .unsent f ∉ crossed) : LossesDue es := by
  intro e here
  have took := after.below
  rw [List.flatMap_append, tookBelow_append, before.below, List.append_cancel_left_eq, reads] at took
  have quiet (why : IpRefusal) : why.below ∉ e.below := fun is =>
    let ⟨f, crossed⟩ := refusal_of_took (took ▸ List.mem_flatMap.mpr ⟨_, here, is⟩)
    none_ f crossed
  cases e with
  | unsentSeg _ _ _ _ why => exact (quiet why (List.mem_singleton_self _)).elim
  | pathLimited _ _ _ limit => exact (quiet (.tooLarge limit) (List.mem_singleton_self _)).elim
  | _ => trivial

#print axioms LossesDue.of_crossed

end TcpLayerTopTimersRowUnsentCond
