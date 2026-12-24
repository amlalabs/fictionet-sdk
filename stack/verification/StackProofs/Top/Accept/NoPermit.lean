import StackProofs.Top.Accept.QuietSettings
import StackProofs.Top.Glue.PollNetTraceBootstrapKept

/-! # Only the call that gives the permission to send from 0.0.0.0 logs one

What the native code of any other call showed of UDP holds no such call (`noPermit_of_saw`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- The call asks for the permission. -/
def asksPermission : ProgramCall → Bool
  | .udpPermission _ true _ => true
  | _ => false

private theorem ran_noPermit (run : List RetainedUdpEvent) {items : List UdpPullHistoryItem}
    (none_ : ∀ item ∈ items, NoPermitItem (PublicUdpHistoryItem.layerEvent item)) :
    ∀ item ∈ (PublicObservation.udps (udpRanSeen (p := p) run items)).model, NoPermitItem item := by
  rw [(udpRan_seen_udp run items).2]
  simpa [PublicUdpLog.model, List.filterMap_map] using none_

private theorem record_noPermit {record : UdpRecord} (no : asksPermission (shownBy call) = false)
    (named : call.UdpCallsOf m record) :
    ∀ item ∈ (PublicObservation.udps (record.seen (p := p))).model, NoPermitItem item := by
  cases call with
  | permitBootstrap => cases no
  | addUdp | udpSendRoom => cases (named : _ = _); exact ran_noPermit _ (fun _ h => nomatch h)
  | bindUdp => obtain ⟨rfl, _⟩ := named; exact ran_noPermit _ (fun _ h => nomatch h)
  | udpSendSlice _ _ _ _ answer | udpSendWritten _ _ answer =>
    cases answer with
    | Ok _ => exact (named : False).elim
    | Err _ => cases (named : _ = _); exact ran_noPermit _ (fun _ h => nomatch h)
  | closeUdp _ _ answer | removeUdp _ _ answer =>
    cases answer with
    | Ok _ =>
      obtain ⟨_, row, _, _, rfl⟩ := named
      exact ran_noPermit _ (by
        cases row <;> simp [udpCloseCalls, udpClosedCalls, PublicUdpHistoryItem.layerEvent, NoPermitItem])
    | Err _ => cases (named : _ = _); exact ran_noPermit _ (fun _ h => nomatch h)
  | endBootstrap =>
    rcases named with ⟨_, rfl⟩ | ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩
    · exact ran_noPermit _ (fun _ h => nomatch h)
    · exact ran_noPermit _ (fun _ h => nomatch h)
    · exact ran_noPermit _ (by simp [udpEndItems, PublicUdpHistoryItem.layerEvent, NoPermitItem])
  | udpRecv _ _ answer | udpRecvSlice _ _ _ answer =>
    cases answer with
    | Ok _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := named
      exact ran_noPermit _ (by simp [udpReceivedEvents, PublicUdpHistoryItem.layerEvent, NoPermitItem])
    | Err _ => cases (named : _ = _); exact ran_noPermit _ (fun _ h => nomatch h)
  | _ => exact (named : False).elim

private theorem made_noPermit (made : call.UdpMadeOf m next seen) :
    ∀ item ∈ (PublicObservation.udps seen).model, NoPermitItem item := by
  have sent {s : PublicUdpSend} (made : UdpSendMade m s next seen) :
      ∀ item ∈ (PublicObservation.udps seen).model, NoPermitItem item := by
    obtain ⟨run, added, _, _, events, _, _, rfl⟩ := made
    rw [(udpSendSeen_udp run added).2]
    rcases events.model with is_ | is_ <;> simp [is_, publicUdpReadySendItems, NoPermitItem]
  cases call with
  | bindUdp =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := made
    exact ran_noPermit _ (by simp [selectedBindItems, PublicUdpHistoryItem.layerEvent, NoPermitItem])
  | udpSendSlice _ _ _ _ answer | udpSendWritten _ _ answer =>
    cases answer with
    | Ok result => cases result; exact sent made.choose_spec.2
    | Err _ => exact (made : False).elim
  | _ => exact (made : False).elim

/-- **A call that does not ask for the permission logs no call for it.** -/
theorem noPermit_of_saw (no : asksPermission (shownBy call) = false) (saw : call.Saw m next seen) :
    ∀ item ∈ (PublicObservation.udps seen).model, NoPermitItem item := by
  cases saw with
  | nothing | receiveLimit => exact fun _ h => nomatch h
  | tcp => simp [tcpRanSeen, PublicObservation.udps, PublicUdpLog.model, List.filterMap_map]
  | poll _ _ _ _ _ quiet =>
    intro item here
    have none_ := quiet.noUdpCall item here
    unfold NoPermitItem
    split
    · exact none_ trivial
    · trivial
  | udp _ _ _ named => exact record_noPermit no named
  | made _ _ _ _ made => exact made_noPermit made
  | setting _ _ _ _ named =>
    have sets : setsInterface (shownBy call) = true := by
      cases call <;> first | rfl | exact (named : False).elim
    rw [(quiet_of_saw sets (.setting _ _ _ _ named)).udps.model]
    exact fun _ h => nomatch h

#print axioms noPermit_of_saw

end StackAccept
