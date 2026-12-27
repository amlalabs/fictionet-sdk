import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Glue.PollNetTraceSawOne
import StackProofs.Top.Glue.PollNetTraceUdpSendAccept

/-! # A call on a UDP socket shows nothing of TCP -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- A call on a UDP socket: one `TellsUdp` has an arm for. -/
def onUdpSocket : ProgramCall → Bool
  | .udpAdd .. | .udpBind .. | .udpClose .. | .udpOptions .. | .udpSend .. | .udpRoom .. | .udpWritten ..
  | .udpRoomGivenUp .. | .udpShown .. | .udpOptionsShown .. | .udpTaken .. | .udpError .. | .udpPermission .. => true
  | _ => false

/-- **A call on the UDP table shows nothing of TCP.** -/
theorem _root_.StackGlue.Poll.PublicCall.Saw.udp_noTcp (saw : call.Saw m next seen)
    (on : onUdpSocket (shownBy call) = true) :
    PublicObservation.tcpSteps seen = [] ∧ PublicObservation.tcps seen = [] := by
  have noPoll : call.isPoll = false := by cases call <;> first | rfl | exact nomatch on
  have ran (run items) : PublicObservation.tcpSteps (udpRanSeen (p := p) run items) = [] ∧
      PublicObservation.tcps (udpRanSeen (p := p) run items) = [] := by
    obtain ⟨-, -, -, -, log, events, -⟩ := udpRan_seen_others (p := p) run items
    exact ⟨log, events⟩
  rcases saw.cases noPoll with ⟨_, rfl, _⟩ | ⟨_, _, named, _⟩ | ⟨record, named, _, rfl⟩ | set | made
  · exact ⟨rfl, rfl⟩
  · cases call <;> first | exact (named : False).elim | exact nomatch on
  · cases record <;> exact ran _ _
  · cases call <;> first | exact (set : False).elim | exact nomatch on
  · rcases made.step with ⟨_, _, _, _, _, _, _, ⟨-, -, -, steps, tcps, -⟩, step, rfl⟩ | ⟨_, run, added, _, _, _, _, _, rfl⟩
    · obtain ⟨-, run, items, rfl⟩ := step.udpRan
      rw [PublicObservation.tcpSteps_append, PublicObservation.tcps_append, steps, tcps]
      exact ran run items
    · obtain ⟨-, -, -, -, log, events, -⟩ := udpSendSeen_others (p := p) run added
      exact ⟨log, events⟩

#print axioms PublicCall.Saw.udp_noTcp

end StackAccept
