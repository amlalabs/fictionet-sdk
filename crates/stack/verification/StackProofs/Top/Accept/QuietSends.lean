import StackProofs.Top.Accept.QuietSettings
import StackProofs.Top.Accept.UdpNoTcp

/-! # Only a poll sends for TCP

A call that is no poll puts no segment on TCP's log but the reset of an ABORT: the layers below ask for the
others in a poll. -/

open TcpLayerTopJoin (project)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

theorem _root_.StackGlue.Poll.PublicCall.Saw.onlyAborts (saw : call.Saw m next seen) (noPoll : call.isPoll = false) :
    TcpLayerTopRowsInvPlus.OnlyAborts (project (PublicObservation.tcpSteps seen)) := by
  have silent (none_ : PublicObservation.tcpSteps seen = []) :
      TcpLayerTopRowsInvPlus.OnlyAborts (project (PublicObservation.tcpSteps seen)) := by
    rw [none_]; exact fun _ here => (List.not_mem_nil here).elim
  have whole := saw
  cases saw with
  | nothing | receiveLimit => exact silent rfl
  | poll _ polls => cases noPoll.symm.trans polls
  | tcp _ calls _ steps _ _ onRecord => rw [tcpRanSeen_tcpSteps]; exact onRecord.sends
  | udp _ _ _ named | made _ _ _ _ named =>
    exact silent (whole.udp_noTcp (by cases call <;> first | rfl | exact (named : False).elim)).1
  | setting _ _ _ _ named =>
    exact silent (quiet_of_saw (by cases call <;> first | rfl | exact (named : False).elim) whole).tcpSteps

#print axioms PublicCall.Saw.onlyAborts

end StackAccept
