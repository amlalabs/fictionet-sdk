import StackProofs.Acceptance.ProgramCall
import StackProofs.Top.Glue.PollNetTraceBootstrapKept
import StackProofs.Top.Glue.PollNetTraceHandsUp

/-! # Only the calls on the permission to send from 0.0.0.0 log one

What the native code of any call but the one that gives it showed of UDP holds no such call (`noPermit_of_saw`), and
of any call but the one that ends it and a close, no end of one (`noEnd_of_saw`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- The call asks for the permission. -/
def asksPermission : ProgramCall → Bool
  | .udpPermission _ true _ => true
  | _ => false

/-- The call ends a permission, or closes a socket and with it its permission. -/
def asksEnd : ProgramCall → Bool
  | .udpPermission _ false _ | .udpClose .. => true
  | _ => false

/-- Where the item is a call on a permission, `call` asks for it. -/
private def AskedBy (call : ProgramCall) : PublicUdpHistoryItem → Prop
  | .above (.call (.inl (.inl (.PermitBootstrap _, _)))) => asksPermission call = true
  | .above (.call (.inl (.inl (.EndBootstrap _, _)))) | .above (.call (.inl (.inl (.Close _, _)))) => asksEnd call = true
  | _ => True

private theorem ran_asked {asked : ProgramCall} (run : List RetainedUdpEvent) {items : List UdpPullHistoryItem}
    (each : ∀ item ∈ items, AskedBy asked (PublicUdpHistoryItem.layerEvent item)) :
    ∀ item ∈ (PublicObservation.udps (udpRanSeen (p := p) run items)).model, AskedBy asked item := by
  rw [(udpRan_seen_udp run items).2]
  simpa [PublicUdpLog.model, List.filterMap_map] using each

private theorem record_asked {record : UdpRecord} (named : call.UdpCallsOf m record) :
    ∀ item ∈ (PublicObservation.udps (record.seen (p := p))).model, AskedBy (shownBy call) item := by
  cases call with
  | permitBootstrap _ _ answer =>
    rcases answer with _ | (_ | _)
    · obtain ⟨_, _, _, _, rfl⟩ := named
      exact ran_asked _ (by simp [udpPermitItems, PublicUdpHistoryItem.layerEvent, AskedBy, shownBy, asksPermission])
    · cases (named : _ = _); exact ran_asked _ (fun _ h => nomatch h)
    · obtain ⟨_, _, rfl⟩ := named
      exact ran_asked _ (by simp [udpPermitItems, PublicUdpHistoryItem.layerEvent, AskedBy, shownBy, asksPermission])
  | addUdp =>
    obtain ⟨_, _, rfl⟩ := named
    split <;> exact ran_asked _ (fun _ h => nomatch h)
  | udpSendRoom | giveUpUdpRoom => cases (named : _ = _); exact ran_asked _ (fun _ h => nomatch h)
  | udpSendSlice _ _ _ _ answer | udpSendWritten _ _ answer =>
    cases answer with
    | Ok _ => exact (named : False).elim
    | Err _ => cases (named : _ = _); exact ran_asked _ (fun _ h => nomatch h)
  | closeUdp _ _ answer | removeUdp _ _ answer =>
    cases answer with
    | Ok _ =>
      obtain ⟨_, row, _, _, rfl⟩ := named
      exact ran_asked _ (by
        cases row <;> simp [udpCloseCalls, udpClosedCalls, PublicUdpHistoryItem.layerEvent, AskedBy, shownBy, asksEnd])
    | Err _ => cases (named : _ = _); exact ran_asked _ (fun _ h => nomatch h)
  | endBootstrap =>
    rcases named with ⟨_, rfl⟩ | ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩
    · exact ran_asked _ (fun _ h => nomatch h)
    · exact ran_asked _ (fun _ h => nomatch h)
    · exact ran_asked _ (by simp [udpEndItems, PublicUdpHistoryItem.layerEvent, AskedBy, shownBy, asksEnd])
  | udpRecv _ _ answer | udpRecvSlice _ _ _ answer =>
    cases answer with
    | Ok _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := named
      exact ran_asked _ (by simp [udpReceivedEvents, PublicUdpHistoryItem.layerEvent, AskedBy])
    | Err _ => cases (named : _ = _); exact ran_asked _ (fun _ h => nomatch h)
  | _ => exact (named : False).elim

private theorem made_asked (made : call.UdpMadeOf m next seen) :
    ∀ item ∈ (PublicObservation.udps seen).model, AskedBy (shownBy call) item := by
  rcases made.step with ⟨_, _, _, _, _, _, _, settings, step, rfl⟩ | ⟨_, run, added, _, _, events, _, _, rfl⟩
  · rw [PublicObservation.udps_append, PublicUdpLog.model_append, settings.2.2.2.2.2.2.model, List.nil_append]
    rcases step with ⟨-, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, -, rfl⟩
    · exact fun _ h => nomatch h
    · exact ran_asked _ (by simp [selectedBindItems, PublicUdpHistoryItem.layerEvent, AskedBy])
  · rw [(udpSendSeen_udp run added).2]
    rcases events.model with is_ | is_ <;> simp [is_, publicUdpReadySendItems, AskedBy]

private theorem asked_of_saw (saw : call.Saw m next seen) :
    ∀ item ∈ (PublicObservation.udps seen).model, AskedBy (shownBy call) item := by
  have unasked (none_ : ∀ item ∈ (PublicObservation.udps seen).model, ¬ UdpUserEvent item) :
      ∀ item ∈ (PublicObservation.udps seen).model, AskedBy (shownBy call) item := by
    intro item here
    have none_ := none_ item here
    unfold AskedBy
    split <;> first | exact (none_ trivial).elim | trivial
  cases saw with
  | nothing | receiveLimit => exact fun _ h => nomatch h
  | tcp => simp [tcpRanSeen, PublicObservation.udps, PublicUdpLog.model, List.filterMap_map]
  | poll _ _ _ _ _ quiet => exact unasked quiet.noUdpCall
  | taken _ _ _ gave tells => exact unasked (gave.transports tells.kept.transports).noUdpCall
  | udp _ _ _ named => exact record_asked named
  | made _ _ _ _ made => exact made_asked made
  | setting _ _ _ _ named =>
    rw [named.quiet.udpSilent.model]
    exact fun _ h => nomatch h

/-- **A call that does not ask for the permission logs no call for it.** -/
theorem noPermit_of_saw (no : asksPermission (shownBy call) = false) (saw : call.Saw m next seen) :
    ∀ item ∈ (PublicObservation.udps seen).model, NoPermitItem item := by
  intro item here
  have asked := asked_of_saw saw item here
  unfold NoPermitItem
  split
  · exact Bool.false_ne_true (no.symm.trans asked)
  · trivial

/-- **A call that asks for no end and no close logs none.** -/
theorem noEnd_of_saw (no : asksEnd (shownBy call) = false) (saw : call.Saw m next seen) :
    ∀ item ∈ (PublicObservation.udps seen).model, NoEndItem item := by
  intro item here
  have asked := asked_of_saw saw item here
  unfold NoEndItem
  split
  · exact Bool.false_ne_true (no.symm.trans asked)
  · exact Bool.false_ne_true (no.symm.trans asked)
  · trivial

#print axioms noPermit_of_saw
#print axioms noEnd_of_saw

end StackAccept
