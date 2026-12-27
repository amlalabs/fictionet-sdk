import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceSawOne

/-! # A poll that answers that no socket changed

Its answer tells nothing (`PublicCall.Tells`), so TCP took no segment and neither transport handed anything
up in it: `NoSocketChanged` of the text, for the records of the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The items that UDP and the sockets passed are the model's own. -/
theorem UdpItemsOf.ups_nil {log : PublicUdpLog} {items : List UdpItem} (read : UdpItemsOf log items)
    (none_ : ∀ told, .model (.up told) ∉ log) : ups (ordinaryIn items) = [] := by
  induction read with
  | nil => rfl
  | model item =>
    cases item with
    | up t => exact (none_ t (by simp)).elim
    | _ => simp_all [ordinaryIn, Ev.asUp]
  | _ => simp_all [ordinaryIn]

/-- **No socket changed** in a poll whose answer says so. -/
theorem PublicCall.Saw.poll_unchanged {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} (saw : call.Saw m next seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (unchanged : (∃ asked, shownBy call = .poll asked .None) ∨ (∃ asked, shownBy call = .pollEgress asked .None) ∨
      (∃ asked, shownBy call = .pollOne asked .PacketProcessed)) :
    belows (PublicObservation.tcps seen) = [] ∧ (∀ nm, reportsOn nm (PublicObservation.tcps seen) = []) ∧
      ups (ordinaryIn items) = [] := by
  obtain ⟨polls, untold⟩ : call.isPoll = true ∧ ¬ call.Tells := by
    rcases unchanged with ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩ <;> cases call <;> cases is <;> exact ⟨rfl, (· rfl)⟩
  have silent := saw.unheard polls untold
  refine ⟨silent.taken, fun nm => List.filterMap_eq_nil_iff.mpr fun e here => ?_, read.ups_nil silent.udp⟩
  have := silent.reports e here
  split <;> first | exact (this trivial).elim | rfl

#print axioms PublicCall.Saw.poll_unchanged

end StackAccept
