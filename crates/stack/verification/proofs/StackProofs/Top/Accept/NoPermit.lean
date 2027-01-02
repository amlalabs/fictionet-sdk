import StackProofs.Acceptance.ProgramCall
import StackProofs.Top.Glue.PollNetTraceBootstrapKept
import StackProofs.Top.Glue.PollNetTraceHandsUp

/-! # What a call logs of the permission to send from 0.0.0.0, and of the queues of the places

What the native code of a call showed of UDP holds calls on the permission only if the call asks for them
(`noPermit_of_saw`, `noEnd_of_saw`), and gives a place other queues only at an open, or takes them from a place without a
socket (`udpAsked_of_saw`).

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

/-- `call` opened `h` on queues of `octets`. -/
def OpenedOn (call : PublicCall p before after) (h : sockets.UdpHandle) (octets : Nat) : Prop :=
  ∃ buffers, shownBy call = .udpAdd buffers (.Ok h) ∧ octets = buffers.bytes.val

/-- Where the item is a call on a permission, `call` asks for it. Where it gives a place other queues, they are those of
the socket that `call` opened, or the place has none now, and either no socket is on it or a poll took them. -/
def AskedBy (call : PublicCall p before after) : PublicUdpHistoryItem → Prop
  | .above (.call (.inl (.inl (.PermitBootstrap _, _)))) => asksPermission (shownBy call) = true
  | .above (.call (.inl (.inl (.EndBootstrap _, _)))) | .above (.call (.inl (.inl (.Close _, _)))) =>
    asksEnd (shownBy call) = true
  | .above (.call (.inl (.inr (.refit slot size)))) => UdpRefitTold p.udp after.sockets.udp (OpenedOn call) slot size.octets ∨
    call.handsUp = true ∧ p.udp.AT_OPEN = ok true ∧ size.octets = 0
  | .up (.answer (.inl (.inr (.refitted done)))) => done = true
  | _ => True

private theorem ran_asked {asked : PublicCall p before after} (run : List RetainedUdpEvent) {items : List UdpPullHistoryItem}
    (each : ∀ item ∈ items, AskedBy asked (PublicUdpHistoryItem.layerEvent item)) :
    ∀ item ∈ (PublicObservation.udps (udpRanSeen (p := p) run items)).model, AskedBy asked item := by
  rw [(udpRan_seen_udp run items).2]
  simpa [PublicUdpLog.model, List.filterMap_map] using each

private theorem record_asked {record : UdpRecord} (named : call.UdpCallsOf m record) :
    ∀ item ∈ (PublicObservation.udps (record.seen (p := p))).model, AskedBy call item := by
  cases call with
  | permitBootstrap _ _ answer =>
    rcases answer with _ | (_ | _)
    · obtain ⟨_, _, _, _, rfl⟩ := named
      exact ran_asked _ (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_cons.mpr ⟨trivial, List.forall_mem_nil _⟩⟩)
    · cases (named : _ = _); exact ran_asked _ (fun _ h => nomatch h)
    · obtain ⟨_, _, rfl⟩ := named
      exact ran_asked _ (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_cons.mpr ⟨trivial, List.forall_mem_nil _⟩⟩)
  | addUdp =>
    obtain ⟨_, _, _, _, refits, rfl⟩ := named
    exact ran_asked _ fun item here => by
      obtain ⟨_, _, ⟨gives, told⟩, rfl⟩ | rfl := refits.items item here
      · exact .inl ⟨gives, told.imp_right fun ⟨h, ⟨is, sized⟩, at_⟩ => ⟨h, ⟨_, by rw [shownBy, is], sized⟩, at_⟩⟩
      · rfl
  | udpSendRoom | giveUpUdpRoom => cases (named : _ = _); exact ran_asked _ (fun _ h => nomatch h)
  | udpSendSlice _ _ _ _ answer | udpSendWritten _ _ answer =>
    cases answer with
    | Ok _ => exact (named : False).elim
    | Err _ => cases (named : _ = _); exact ran_asked _ (fun _ h => nomatch h)
  | closeUdp _ _ answer | removeUdp _ _ answer =>
    cases answer with
    | Ok _ =>
      obtain ⟨_, row, _, _, _, _, _, _, refits, rfl⟩ := named
      refine ran_asked _ fun item here => (List.mem_append.mp here).elim (fun here => ?_) fun here => ?_
      · cases row <;> simp_all [udpCloseCalls, udpClosedCalls]
        rcases here with rfl | rfl <;> trivial
      · obtain ⟨_, _, ⟨gives, told⟩, rfl⟩ | rfl := refits.items item here
        · exact .inl ⟨gives, told.imp_right fun ⟨_, no, _⟩ => no.elim⟩
        · rfl
    | Err _ => cases (named : _ = _); exact ran_asked _ (fun _ h => nomatch h)
  | endBootstrap =>
    rcases named with ⟨_, rfl⟩ | ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩
    · exact ran_asked _ (fun _ h => nomatch h)
    · exact ran_asked _ (fun _ h => nomatch h)
    · exact ran_asked _ (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_cons.mpr ⟨trivial, List.forall_mem_nil _⟩⟩)
  | udpRecv _ _ answer | udpRecvSlice _ _ _ answer =>
    cases answer with
    | Ok _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := named
      exact ran_asked _ (List.forall_mem_cons.mpr ⟨trivial, List.forall_mem_cons.mpr ⟨trivial, List.forall_mem_nil _⟩⟩)
    | Err _ => cases (named : _ = _); exact ran_asked _ (fun _ h => nomatch h)
  | _ => exact (named : False).elim

private theorem made_asked (made : call.UdpMadeOf m next seen) :
    ∀ item ∈ (PublicObservation.udps seen).model, AskedBy call item := by
  rcases made.step with ⟨_, _, _, _, _, _, _, settings, step, rfl⟩ | ⟨_, run, added, _, _, events, _, _, rfl⟩
  · rw [PublicObservation.udps_append, PublicUdpLog.model_append, settings.2.2.2.2.2.2.model, List.nil_append]
    rcases step with ⟨-, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, -, rfl⟩
    · exact fun _ h => nomatch h
    · exact ran_asked _ (List.forall_mem_cons.mpr ⟨trivial, List.forall_mem_cons.mpr ⟨trivial, List.forall_mem_nil _⟩⟩)
  · rw [(udpSendSeen_udp run added).2]
    rcases events.model with is_ | is_ <;> simp [is_, publicUdpReadySendItems, AskedBy]

/-- **What a call logs of the permission and of the queues.** -/
theorem udpAsked_of_saw (saw : call.Saw m next seen) :
    ∀ item ∈ (PublicObservation.udps seen).model, AskedBy call item := by
  have unasked (hands : call.handsUp = true) (none_ : ∀ item ∈ (PublicObservation.udps seen).model, ¬ UdpUserEvent p.udp item) :
      ∀ item ∈ (PublicObservation.udps seen).model, AskedBy call item := by
    intro item here
    have none_ := none_ item here
    unfold AskedBy
    split
    · exact (none_ trivial).elim
    · exact (none_ trivial).elim
    · exact (none_ trivial).elim
    · exact .inr ⟨hands, not_not.mp none_⟩
    · exact Bool.eq_true_of_not_eq_false none_
    · trivial
  cases saw with
  | nothing | receiveLimit => exact fun _ h => nomatch h
  | tcp => simp [tcpRanSeen, PublicObservation.udps, PublicUdpLog.model, List.filterMap_map]
  | poll _ _ _ _ _ quiet => exact unasked (PublicCall.handsUp_of_poll ‹_›) quiet.noUdpCall
  | taken _ _ _ gave tells => exact unasked rfl (gave.transports tells.kept.transports).noUdpCall
  | udp _ _ _ named => exact record_asked named
  | made _ _ _ _ made => exact made_asked made
  | setting _ _ _ _ named =>
    rw [named.quiet.udpSilent.model]
    exact fun _ h => nomatch h

/-- **A call that does not ask for the permission logs no call for it.** -/
theorem noPermit_of_saw (no : asksPermission (shownBy call) = false) (saw : call.Saw m next seen) :
    ∀ item ∈ (PublicObservation.udps seen).model, NoPermitItem item := by
  intro item here
  have asked := udpAsked_of_saw saw item here
  unfold NoPermitItem
  split
  · exact Bool.false_ne_true (no.symm.trans asked)
  · trivial

/-- **A call that asks for no end and no close logs none.** -/
theorem noEnd_of_saw (no : asksEnd (shownBy call) = false) (saw : call.Saw m next seen) :
    ∀ item ∈ (PublicObservation.udps seen).model, NoEndItem item := by
  intro item here
  have asked := udpAsked_of_saw saw item here
  unfold NoEndItem
  split
  · exact Bool.false_ne_true (no.symm.trans asked)
  · exact Bool.false_ne_true (no.symm.trans asked)
  · trivial

#print axioms noPermit_of_saw
#print axioms noEnd_of_saw

end StackAccept
