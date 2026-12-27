import StackProofs.Top.Glue.PollNetTraceSawOne

/-! # The step of a quiet call adds nothing to Link's log and nothing to IP's

Fifty-eight of the public calls neither poll nor set a thing at IP or Link. The step the native code of such a
call made (`PublicCall.Saw`) has no event of Link's log and none of IP's, so no setting, no commit, no station
address and no neighbour. -/

set_option autoImplicit false

namespace StackGlue.Poll

/-- A public call that is no poll, not `setIpAddrs`, and none of the nine calls that have a law of their own
for what they add at Link and at IP (`syncSockets`, `setAnyIp`, the four group calls, `setReassemblyTimeout`,
`setHardwareAddr`, `learnNeighbour4`). -/
def PublicCall.IsQuietLower {p : PublicProfile} {before after : p.State} : PublicCall p before after → Prop
  | .poll .. | .pollIngressSingle .. | .pollEgress .. | .pollMaintenance ..
  | .syncSockets .. | .setIpAddrs .. | .setAnyIp ..
  | .joinGroup4 .. | .joinGroup6 .. | .leaveGroup4 .. | .leaveGroup6 ..
  | .setReassemblyTimeout .. | .setHardwareAddr .. | .learnNeighbour4 .. => False
  | _ => True

/-- The step the native code of a quiet call made added nothing to Link's log and nothing to IP's. -/
theorem PublicCall.Saw.no_lower {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {m next : PublicModel p} {seen : List (PublicObservation p)} (saw : call.Saw m next seen)
    (quiet : call.IsQuietLower) :
    PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = [] := by
  have noPoll : call.isPoll = false := by cases call <;> first | rfl | exact (quiet : False).elim
  rcases saw.cases noPoll with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨record, _, _, rfl⟩ | set | made
  · exact ⟨rfl, rfl⟩
  · exact tcpRanSeen_lower _ _
  · cases record <;> exact ⟨(udpRan_seen_others _ _).1, (udpRan_seen_others _ _).2.2.1⟩
  · cases call <;> first | exact (set : False).elim | exact (quiet : False).elim
  · exact made.others.2

#print axioms PublicCall.Saw.no_lower

end StackGlue.Poll
