import StackProofs.Top.Accept.QuietSends
import StackProofs.Top.Accept.TcpRunsKept
import StackProofs.Top.Glue.PollTcpHostRanShut
import StackProofs.Top.Glue.PollTcpSetsNamed

/-! # The options a call sets, on TCP's record

What a connection's record says it was given last is the option set last, when TCP refused no SET on it
(`given_of_calls`). It refuses one only on a connection that is over after the call (`PublicCall.Saw.made_calls`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The last option of one kind that TCP took is the one of the last SET, when TCP refused none. -/
theorem given_of_calls {A B : Type} {read : TcpTop.Given → Option A} {kind : fictionet_interface_streams.tcp.TcpSetting → Option B}
    {asked : B → A} (octets : ∀ sent, read (.octets sent) = none)
    (same : ∀ setting, (TcpTop.givenOf (tcpSettingAsk setting)).bind read = (kind setting).map asked)
    {nm : fictionet_interface_streams.tcp.TcpName} {made : List (TcpSettleCall × TcpSettleAnswer)}
    (taken : ∀ c ∈ made, ∀ setting data why out, c ≠ (.inl (.Set nm setting, data), .inl (.Refused why, out)))
    (start : B) : ((made.flatMap (TcpTop.givenBy (tcpNameId nm))).filterMap read).getLast?.getD (asked start) =
      asked (settingNow (userCalls (tcpHostEvents made)) nm kind start) := by
  induction made generalizing start with
  | nil => rfl
  | cons c rest ih =>
    have one : ((TcpTop.givenBy (tcpNameId nm) c).filterMap read).getLast?.getD (asked start) =
        asked (settingNow (userCalls (tcpHostEvents [c])) nm kind start) := by
      have taken := taken c List.mem_cons_self
      obtain ⟨⟨call, data⟩ | _, ⟨answer, out⟩ | _⟩ := c <;> try rfl
      rw [userCalls_tcpHostEvents_cons_inl]
      cases call <;> cases answer <;> try rfl
      case Set.Taken who setting _ =>
        have same := same setting
        by_cases here : who = nm
        · subst here
          cases given : TcpTop.givenOf (tcpSettingAsk setting) <;> cases kept : kind setting <;>
            simp_all [TcpTop.givenBy, tcpReading, settingNow, userCallOf, userCalls, tcpHostEvents]
        · have apart : tcpNameId who ≠ tcpNameId nm := fun is => here (tcpNameId_inj is)
          simp [TcpTop.givenBy, tcpReading, settingNow, userCallOf, userCalls, tcpHostEvents, here, apart]
      case Set.Refused who setting why _ =>
        have other : who ≠ nm := fun is => taken setting data why out (is ▸ rfl)
        cases why <;> simp [TcpTop.givenBy, settingNow, userCallOf, userCalls, tcpHostEvents, other]
      all_goals
        simp only [TcpTop.givenBy, tcpReading, TcpTop.givenOf]
        split <;> simp [octets, settingNow, userCallOf, userCalls, tcpHostEvents]
    rw [← List.singleton_append, userCalls_tcpHostEvents_append, settingNow_append,
      ← ih (fun c there => taken c (List.mem_cons_of_mem _ there)), ← one, List.flatMap_append, List.flatMap_singleton,
      List.filterMap_append, List.getLast?_append]
    cases ((rest.flatMap (TcpTop.givenBy (tcpNameId nm))).filterMap read).getLast? <;> simp

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- The host calls of a call that is no poll, on TCP's record. After a SET come only SETs, and a connection that refused
one is over after the call. -/
theorem _root_.StackGlue.Poll.PublicCall.Saw.made_calls (saw : call.Saw m next seen) (noPoll : call.isPoll = false)
    (reached : PublicReached p before m) (kept : PublicTcpTableKept p before.sockets.tcp) :
    ∃ made, PublicObservation.tcps seen = tcpHostEvents made ∧
      CallsOnRecord m.tcpLog made (PublicObservation.tcpSteps seen) ∧ SetsLast made ∧
      ∀ nm setting data why out, (.inl (.Set nm setting, data), .inl (.Refused why, out)) ∈ made →
        TcpTop.NameClosed p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host nm := by
  have none_ (steps : PublicObservation.tcpSteps seen = []) (events : PublicObservation.tcps seen = []) :
      ∃ made, PublicObservation.tcps seen = tcpHostEvents made ∧
        CallsOnRecord m.tcpLog made (PublicObservation.tcpSteps seen) ∧ SetsLast made ∧
        ∀ nm setting data why out, (.inl (.Set nm setting, data), .inl (.Refused why, out)) ∈ made →
          TcpTop.NameClosed p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host nm :=
    ⟨[], events, steps ▸ .nil, .nil, fun _ _ _ _ _ there => (List.not_mem_nil there).elim⟩
  have whole := saw
  cases saw with
  | nothing | receiveLimit => exact none_ rfl rfl
  | poll _ polls => cases noPoll.symm.trans polls
  | tcp _ made named steps _ _ onRecord _ ran =>
    have last := named.sets_last kept
    refine ⟨made, congrArg Records.tcpEvents (recordsSeen_tcpRanSeen steps made), by rwa [tcpRanSeen_tcpSteps], last, ?_⟩
    intro nm setting data why out there
    obtain ⟨row, slot, held⟩ := reached.set_held kept named there
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem there
    exact ran.1.closed_after_refused_set reached.tcp.1
      (fun c later => (List.pairwise_cons.mp (List.pairwise_append.mp last).2.1).1 c later ⟨_, _, _, rfl⟩) slot
      held.generation held.owned
  | udp _ _ _ named | made _ _ _ _ named =>
    have quiet := whole.udp_noTcp (by cases call <;> first | rfl | exact (named : False).elim)
    exact none_ quiet.1 quiet.2
  | setting _ _ _ _ named =>
    have quiet := quiet_of_saw (by cases call <;> first | rfl | exact (named : False).elim) whole
    exact none_ quiet.tcpSteps quiet.tcps

#print axioms given_of_calls
#print axioms PublicCall.Saw.made_calls

end StackAccept
