import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceUdpFinishPosition
import StackProofs.Top.Glue.PollTransportIpUnitOrder

/-! Read a sent UDP ordinal at the corresponding IP input in the reached run. -/

open Aeneas Aeneas.Std Machines Machines.Calls
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

private theorem udpReportFinish_ne_written {report : UdpLayerSim.Ab}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {bytes : List U8} :
    udpReportFinish report ≠ some (.written request bytes) := by
  unfold udpReportFinish
  split <;> simp

theorem udp_finish_is_unit {item : PublicUdpHistoryItem}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {bytes : List U8}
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
      · rcases pull with (report | _) | _
        · exact False.elim (udpReportFinish_ne_written finish)
        all_goals cases finish
      · cases finish
  | _ => cases finish

end StackGlue.Poll
