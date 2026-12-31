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

/-- What more passed on both sides is the model's own too. -/
private theorem ups_add {log more : PublicUdpLog} {items later : List UdpItem}
    (old : ∀ told ∈ ups (ordinaryIn items), .model (.up told) ∈ log)
    (new : ∀ told ∈ ups (ordinaryIn later), .model (.up told) ∈ more) :
    ∀ told ∈ ups (ordinaryIn (items ++ later)), .model (.up told) ∈ log ++ more := by
  intro told here
  rw [ordinaryIn, List.filterMap_append, ups, List.filterMap_append] at here
  exact List.mem_append.mpr ((List.mem_append.mp here).imp (old told) (new told))

/-- The items that UDP and the sockets passed are the model's own. -/
theorem UdpItemsOf.ups {log : PublicUdpLog} {items : List UdpItem} (read : UdpItemsOf log items) :
    ∀ told ∈ ups (ordinaryIn items), .model (.up told) ∈ log := by
  induction read with
  | nil => exact fun _ here => (List.not_mem_nil here).elim
  | model item _ old =>
    refine ups_add old fun told here => ?_
    cases item with
    | up => cases List.mem_singleton.mp here; exact .head _
    | _ => cases here
  | expired _ _ old | quiet _ _ old => exact fun told here => List.mem_append_left _ (old told here)
  | _ => exact ups_add ‹_› fun _ here => (List.not_mem_nil here).elim

/-- **No socket changed** in a poll whose answer says so. -/
theorem PublicCall.Saw.poll_unchanged {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} (saw : call.Saw m next seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (unchanged : (∃ asked, shownBy call = .poll asked .None) ∨ (∃ asked, shownBy call = .pollEgress asked .None) ∨
      (∃ asked, shownBy call = .pollOne asked .PacketProcessed)) :
    belows (PublicObservation.tcps seen) = [] ∧ (∀ nm, reportsOn nm (PublicObservation.tcps seen) = []) ∧
      ∀ told ∈ ups (ordinaryIn items), told = .answer (.inl (.inr (.refitted true))) := by
  obtain ⟨polls, untold⟩ : call.isPoll = true ∧ ¬ call.Tells := by
    rcases unchanged with ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩ <;> cases call <;> cases is <;> exact ⟨rfl, (· rfl)⟩
  have silent := saw.unheard polls untold
  refine ⟨silent.taken, fun nm => List.filterMap_eq_nil_iff.mpr fun e here => ?_, fun told here => silent.udp told (read.ups told here)⟩
  have := silent.reports e here
  split <;> first | exact (this trivial).elim | rfl

#print axioms PublicCall.Saw.poll_unchanged

end StackAccept
