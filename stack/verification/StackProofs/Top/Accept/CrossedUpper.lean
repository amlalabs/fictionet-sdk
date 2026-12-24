import StackProofs.Top.Glue.TransportProtocolNumbers
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.UdpCrossedOnce
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The whole-stack statement, `RecordsHold.crossed.upper`: what IP handed up is what TCP and UDP took

The clause is `Crossed.upper` (Acceptance/Rules.lean). A reached state has it (`PublicCrossed.upper`)
in the words of the trace theorem for which IP calls are lessons and for the protocol of a datagram,
and of the list that crossed at UDP while it logged. The text's words say the same, and that list
is the items of the records that passed (`UdpCrossedOnce`). -/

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
theorem byProtocol_eq : byProtocol = ipUpRouted := by
  have same : ∀ up, ipUpRouted.protocol up = ok (protocolOf up) := by
    intro up
    rcases up with (_ | _) | _ <;> rfl
  calc byProtocol = ⟨ipUpRouted.protocol⟩ := by
        unfold byProtocol
        congr 1
        funext up
        exact (same up).symm
    _ = ipUpRouted := rfl

/-- What IP handed up at a reached state is what TCP and UDP took, in the text's words. -/
theorem crossed_upper {p : PublicProfile} {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) :
    ∃ H, LinkedRecords (unlesson isLesson isLessonAnswer r.ipEvents) H ∧
      Merge byProtocol 6#u8 17#u8 H r.tcpEvents (passedIn r.udpLog) := by
  obtain ⟨crossed, H, crossing, -, linked, merged⟩ := reached.crossed.upper
  obtain rfl : passedIn r.udpLog = crossed := (records.udpLog.crossing crossing.taken).unique crossing
  refine ⟨H, ?_, ?_⟩
  · rw [isLesson_eq, isLessonAnswer_eq, records.ipEvents]; exact linked
  · rw [byProtocol_eq, records.tcpEvents]
    have tcp := tcp_protocol_number
    have udp := udp_protocol_number
    rw [← tcp, ← udp]; exact merged

#print axioms crossed_upper

end StackAccept
