import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceUdpFinishPosition
import StackProofs.Top.Glue.PollTransportIpUnitOrder

/-! Read a sent UDP ordinal at the corresponding IP input in the reached run. -/

open Aeneas Aeneas.Std Machines Machines.Calls
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

private theorem udpReportFinish_ne_written {report : UdpLayerSim.Ab}
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {bytes : List U8} :
    udpReportFinish report ≠ some (.written request bytes) := by
  unfold udpReportFinish
  split <;> simp

theorem udp_finish_is_unit {item : PublicUdpHistoryItem}
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {bytes : List U8}
    (finish : item.finish = some (.written request bytes)) : item = .down (.unit request bytes) := by
  cases item with
  | down item =>
    cases item <;> simp_all [PublicUdpHistoryItem.finish]
  | up told =>
    cases told with
    | record report => exact False.elim (udpReportFinish_ne_written finish)
    | never _ => cases finish
    | answer answer =>
      rcases answer with (_ | pull) | _
      · cases finish
      · cases pull with
        | Up report => exact False.elim (udpReportFinish_ne_written finish)
        | _ => cases finish
      · cases finish
  | _ => cases finish

/-- Every sent ordinal is read at the IP input of its exact UDP unit. The
same crossed history and increasing index map work for every sent ordinal. -/
theorem PublicCrossed.udp_sent_positions {p : PublicProfile} {m : PublicModel p}
    (reached : PublicCrossed p m) :
    ∃ (crossed : List PublicUdpHistoryItem) (ipIndex : Nat → Nat), PublicUdpCrossing m.udp.log crossed ∧ StrictMono ipIndex ∧
      ∀ {rank id : Nat} {bytes : List U8}, m.ended[rank]? = some (id, .sent bytes) →
        ∃ entry request position, m.accepted[id]? = some entry ∧
          (UdpOutcome.sent bytes).Shown entry.accepted (.written request bytes) ∧
          PublicUdpHistoryItem.FinishAt crossed rank (.written request bytes) position ∧
          let rank := (writtenUnitsDown (crossed.take position)).length
          (writtenUnitsAbove (unlesson ipLessonCall ipLessonAnswer m.ipEvents))[ipIndex rank]? =
            some (request, bytes) := by
  obtain ⟨crossed, _, cross, reads, linked, merged⟩ := reached.upper
  obtain ⟨ipIndex, ordered, atIp⟩ := (linked.written_transport_units merged).second_positions
  refine ⟨crossed, ipIndex, cross, ordered, ?_⟩
  intro rank id bytes ended
  obtain ⟨entry, finish, accepted, shown, position, atFinish, _⟩ := reads.at_crossing ended
  cases shown with
  | @sent request _ addrs destination source permitted acquiring endpoints encodes =>
    obtain ⟨item, atFull, finishEq, finishRank⟩ := atFinish
    have unitAt : crossed[position]? = some (.down (.unit request bytes)) :=
      atFull.trans (congrArg some (udp_finish_is_unit finishEq))
    have down := writtenUnitsDown.at_crossing_index unitAt
    have within := (List.getElem?_eq_some_iff.mp down).1
    exact ⟨entry, request, position, accepted,
      .sent (addrs := addrs) destination source permitted acquiring endpoints encodes,
      ⟨item, atFull, finishEq, finishRank⟩, (atIp _ within).trans down⟩

#print axioms PublicCrossed.udp_sent_positions

end StackGlue.Poll
