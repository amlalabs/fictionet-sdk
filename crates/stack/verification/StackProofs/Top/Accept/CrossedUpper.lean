import StackProofs.Top.Glue.TransportProtocolNumbers
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.UdpItemsCrossed
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The whole-stack statement, `RecordsHold.crossed.upper`: what IP handed up is what TCP and UDP took

The clause is `Crossed.upper` (Acceptance/Rules.lean). A reached state has it (`PublicCrossed.upper`)
in the words of the trace theorem for which IP calls are lessons and for the protocol of a datagram,
and of the list that crossed at UDP while it logged. The text's words say the same, and that list
is the items of the records that passed (`UdpItemsOf.of_crossing`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)

theorem isLesson_eq : isLesson = ipLessonCall := by
  funext call; cases call <;> rfl

theorem isLessonAnswer_eq : isLessonAnswer = ipLessonAnswer := by
  funext answer; cases answer <;> rfl

/-- The number the text reads off a datagram from IP is the one the translated code gives. -/
theorem byProtocol_eq : byProtocol = ipUpRouted :=
  congrArg fictionet_core.layer.Routed.mk (funext fun up => by rcases up with (_ | _) | _ <;> rfl)

/-- What IP handed up at a reached state is what TCP and UDP took, in the text's words. -/
theorem crossed_upper {p : PublicProfile} {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) :
    ∃ H, LinkedRecords (unlesson isLesson isLessonAnswer r.ipEvents) H ∧
      Merge byProtocol 6#u8 17#u8 H r.tcpEvents (passedIn r.udpLog) ∧ Answered H := by
  obtain ⟨crossed, H, crossing, sides⟩ := reached.crossed.upper
  obtain rfl := records.udpLog.crossed_eq crossing
  refine ⟨H, ?_, ?_, sides.2.2.2.pair⟩
  · rw [isLesson_eq, isLessonAnswer_eq, records.ipEvents]; exact sides.2.1
  · rw [byProtocol_eq, records.tcpEvents]
    have tcp := tcp_protocol_number
    have udp := udp_protocol_number
    rw [← tcp, ← udp]; exact sides.2.2.1

#print axioms crossed_upper

end StackAccept
