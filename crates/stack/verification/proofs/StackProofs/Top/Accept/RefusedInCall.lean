import StackProofs.Lemmas.RunRefused
import StackProofs.Top.Glue.PollDeadlineIp

/-! # The requests refused in a call are those of the messages it lost

At every reached state the memory of IP's messages, if it keeps a record, refused what it had refused at the start, and then one request for each
message lost since (`PublicReached.refused`). -/

open IpLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p}

theorem _root_.StackGlue.Poll.PublicReached.refused (reached : PublicReached p before m) (recorded : p.ip.Recorded) :
    p.ip.refused before.ifaceState.stack.ip = m.base.refused ++ m.ipLog.filterMap refusalOf := by
  obtain ⟨⟨_, _, _, _, _, _, at_⟩, -⟩ := reached.ipRel
  obtain ⟨_, start, same⟩ := routedRuns_refused at_.runs.runs
  exact ((at_.inv.icmpRoom.refused recorded).trans same).trans (by rw [m.base.ipRefused _ start.2.2.2.2.2.2.2.2])

theorem _root_.StackGlue.Poll.PublicReached.refused_since (reached : PublicReached p before m) (there : PublicReached p after next)
    {seen : List (PublicObservation p)} (follows : m.Follows seen next) (recorded : p.ip.Recorded) :
    p.ip.refused after.ifaceState.stack.ip =
      p.ip.refused before.ifaceState.stack.ip ++ (PublicObservation.ipSteps seen).filterMap refusalOf := by
  rw [there.refused recorded, reached.refused recorded, follows.base, follows.ipLog, List.filterMap_append, List.append_assoc]

end StackAccept
