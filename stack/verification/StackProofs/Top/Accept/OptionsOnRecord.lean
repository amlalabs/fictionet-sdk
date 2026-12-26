import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.QuietSends
import StackProofs.Top.Accept.TcpRunsKept
import StackProofs.Top.Glue.PollTcpHostRanShut
import StackProofs.Top.Glue.PollTcpSetsNamed

/-! # The options a call sets, on TCP's record

What a connection's record says it was given last is the option set last, when TCP refused no SET on it
(`given_goes_on`). It refuses one only on a connection that is over after the call (`PublicCall.Saw.madeCalls`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- What each option a call sets is on record as. -/
theorem givenOf_ask (setting : fictionet_interface_streams.tcp.TcpSetting) :
    TcpTop.givenOf (tcpSettingAsk setting) = match setting with
      | .UserTimeoutMs ms => some (.limit (if ms.val = U64.max then none else some (tcpClampIdleMs ms.val)))
      | .KeepAliveMs ms => some (.probes (ms.val ≠ U64.max))
      | .Tos v => some (.service (v.val / 4))
      | _ => none := by
  cases setting with
  | KeepAliveMs ms => by_cases never : ms.val = U64.max <;> simp [tcpSettingAsk, never, TcpTop.givenOf]
  | HopLimit limit => cases limit <;> simp only [tcpSettingAsk] <;> first | rfl | (split <;> rfl)
  | _ => rfl

section Given

variable {A B : Type} {pick : TcpTop.Given → Option A} {kind : fictionet_interface_streams.tcp.TcpSetting → Option B}
  {asked : B → A} {nm : fictionet_interface_streams.tcp.TcpName} {made : List (TcpSettleCall × TcpSettleAnswer)}

/-- The last setting of a kind that TCP took is the one of the last SET, when TCP refused none. -/
theorem given_of_calls (sends : ∀ octets, pick (.octets octets) = none)
    (reads : ∀ setting, (TcpTop.givenOf (tcpSettingAsk setting)).bind pick = (kind setting).map asked)
    (taken : ∀ c ∈ made, ∀ setting data why out, c ≠ (.inl (.Set nm setting, data), .inl (.Refused why, out)))
    (start : B) : ((made.flatMap (TcpTop.givenBy (tcpNameId nm))).filterMap pick).getLast?.getD (asked start) =
      asked (settingNow (userCalls (tcpHostEvents made)) nm kind start) := by
  induction made generalizing start with
  | nil => rfl
  | cons c rest ih =>
    have one : ((TcpTop.givenBy (tcpNameId nm) c).filterMap pick).getLast?.getD (asked start) =
        asked (settingNow (userCalls (tcpHostEvents [c])) nm kind start) := by
      have taken := taken c List.mem_cons_self
      obtain ⟨⟨call, data⟩ | _, ⟨answer, out⟩ | _⟩ := c <;> try rfl
      rw [userCalls_tcpHostEvents_cons_inl]
      cases call with
      | Set who setting =>
        cases answer with
        | Taken =>
          by_cases same : who = nm
          · subst same
            have reads := reads setting
            cases given : TcpTop.givenOf (tcpSettingAsk setting) <;> cases is : kind setting <;>
              simp_all [TcpTop.givenBy, tcpReading, settingNow, userCallOf, userCalls, tcpHostEvents]
          · have apart : tcpNameId who ≠ tcpNameId nm := fun is => same (tcpNameId_inj is)
            simp [TcpTop.givenBy, tcpReading, settingNow, userCallOf, userCalls, tcpHostEvents, same, apart]
        | Refused why =>
          have other : who ≠ nm := fun is => taken setting data why out (is ▸ rfl)
          cases why <;> simp [TcpTop.givenBy, settingNow, userCallOf, userCalls, tcpHostEvents, other]
        | _ => rfl
      | _ =>
        cases answer <;> first
          | rfl
          | simp only [TcpTop.givenBy, tcpReading, TcpTop.givenOf]
            split <;> simp [sends, settingNow, userCallOf, userCalls, tcpHostEvents]
    rw [← List.singleton_append, userCalls_tcpHostEvents_append, settingNow_append,
      ← ih (fun c there => taken c (List.mem_cons_of_mem _ there)), ← one, List.flatMap_append, List.flatMap_singleton,
      List.filterMap_append, List.getLast?_append]
    cases ((rest.flatMap (TcpTop.givenBy (tcpNameId nm))).filterMap pick).getLast? <;> simp

/-- So the record goes on as the calls do. -/
theorem given_goes_on {start : B} {first : A} (starts : asked start = first)
    (sends : ∀ octets, pick (.octets octets) = none)
    (reads : ∀ setting, (TcpTop.givenOf (tcpSettingAsk setting)).bind pick = (kind setting).map asked)
    (taken : ∀ c ∈ made, ∀ setting data why out, c ≠ (.inl (.Set nm setting, data), .inl (.Refused why, out)))
    {old new : List TcpTop.Given} {events : List TcpLayerTopJoin.LayerEvSettle}
    (past : (old.filterMap pick).getLast?.getD first = asked (settingNow (userCalls events) nm kind start))
    (added : new = made.flatMap (TcpTop.givenBy (tcpNameId nm))) :
    ((old ++ new).filterMap pick).getLast?.getD first =
      asked (settingNow (userCalls (events ++ tcpHostEvents made)) nm kind start) := by
  subst starts
  rw [userCalls_append_tcpHostEvents, settingNow_append, ← given_of_calls sends reads taken, ← past, ← added,
    List.filterMap_append, List.getLast?_append]
  cases (new.filterMap pick).getLast? <;> rfl

end Given

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- The host calls of a call that is no poll, on TCP's record. After a SET come only SETs, and a connection that refused
one is over after the call. -/
theorem _root_.StackGlue.Poll.PublicCall.Saw.madeCalls (saw : call.Saw m next seen) (noPoll : call.isPoll = false)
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

/-- A poll makes no call of TCP's user. -/
theorem _root_.StackGlue.Poll.PublicCall.Saw.noTcpCall (saw : call.Saw m next seen) (polled : call.isPoll = true) :
    NoTcpCall (PublicObservation.tcps seen) := by
  cases saw with
  | poll _ _ _ _ _ kept =>
    exact ⟨fun _ here => kept.noUserCall _ here trivial, fun _ here => kept.noUserCall _ here trivial⟩
  | receiveLimit => exact nomatch (show false = true from polled)
  | nothing _ free => cases call <;> first | exact nomatch (show false = true from polled) | exact nomatch (show false = true from free)
  | tcp _ _ named | udp _ _ _ named | made _ _ _ _ named | setting _ _ _ _ named =>
    cases call <;> first | exact (named : False).elim | exact nomatch (show false = true from polled)

variable {s : Settings} {n : Nat} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
  {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- So it puts nothing on record as given to a connection. -/
theorem CallRan.poll_gives_nothing (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (polled : call.isPoll = true) (nm : Nat) : TcpTop.givenOn (recordOf (recordsSeen seen items) nm) = [] :=
  have with_ := c.stood.with_
  TcpTop.no_given_entry (tcpRel_of_reached with_.reached with_.records with_.holds)
    (tcpRel_of_reached c.there c.records c.holds) (c.saw.noTcpCall polled).calls nm

#print axioms given_goes_on
#print axioms PublicCall.Saw.madeCalls
#print axioms PublicCall.Saw.noTcpCall
#print axioms CallRan.poll_gives_nothing

end StackAccept
