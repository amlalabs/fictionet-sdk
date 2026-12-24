import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.GivenOfHeld
import StackProofs.Top.Accept.ProgramOfUdpFrame
import StackProofs.Top.Accept.TellsUdpEntry

/-! # The ledger after a call on the UDP table

What the step laws of the UDP calls share: what such a call showed, and that the ledger stands after it, given its
UDP part.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- A SEND of UDP's user side, whole or in its two halves. -/
def onUdpSend : ProgramCall → Bool
  | .udpSend .. | .udpRoom .. | .udpWritten .. => true
  | _ => false

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {call : PublicCall p before after}
  {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {g told : Program}
  {r : Records} {step : Step} {tcpNow : Nat}

/-- **What a call on the UDP table showed**: steps of UDP with what passed at its upper side, which a SEND has none of,
or one datagram that was queued. -/
theorem _root_.StackGlue.Poll.PublicCall.Saw.udp_seen (saw : call.Saw m next seen)
    (on : onUdpSocket (shownBy call) = true) :
    (∃ run items, seen = udpRanSeen run items ∧ (onUdpSend (shownBy call) = true → items = [])) ∨
      ∃ run added sent, UdpSendEvents sent added ∧ seen = udpSendSeen run added := by
  have noPoll : call.isPoll = false := by cases call <;> first | rfl | exact nomatch on
  rcases saw.cases noPoll with ⟨_, rfl, _⟩ | ⟨_, _, named, _⟩ | ⟨record, named, _, rfl⟩ | set | made
  · exact .inl ⟨[], [], rfl, fun _ => rfl⟩
  · cases call <;> first | exact (named : False).elim | exact nomatch on
  · have none_ : onUdpSend (shownBy call) = true → record = .ran [] [] := fun send => by
      cases call <;> first
        | exact named
        | (rename_i answer _ _; cases answer <;> first | exact named | exact (named : False).elim)
        | exact nomatch send
    cases record with
    | ran => exact .inl ⟨_, _, rfl, fun send => (UdpRecord.ran.inj (none_ send)).2⟩
    | rewritten => exact .inl ⟨_, _, rfl, fun send => nomatch none_ send⟩
  · cases call <;> first | exact (set : False).elim | exact nomatch on
  · cases call with
    | bindUdp =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := made
      exact .inl ⟨_, _, rfl, fun send => nomatch send⟩
    | udpSendSlice _ _ _ _ answer | udpSendWritten _ _ answer =>
      cases answer with
      | Err _ => exact (made : False).elim
      | Ok _ =>
        first
          | obtain ⟨_, _, _, _, _, _, _, _, _, _, events, _, _, rfl⟩ := made; exact .inr ⟨_, _, _, events, rfl⟩
          | obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, events, _, _, rfl⟩ := made; exact .inr ⟨_, _, _, events, rfl⟩
    | _ => exact (made : False).elim

/-- The calls on the UDP table whose record is one of UDP's own: `add_udp`, whose record is empty, and those it has with
their answers, `bind`, `close`, a RECEIVE, and the two of the permission. -/
def onUdpRecord : ProgramCall → Bool
  | .udpAdd .. | .udpBind .. | .udpClose .. | .udpTaken .. | .udpPermission .. => true
  | _ => false

/-- Such a call added the record its native reads name, or it is a bind the layer heard. -/
theorem _root_.StackGlue.Poll.PublicCall.Saw.udp_record (saw : call.Saw m next seen)
    (noPoll : call.isPoll = false) (on : onUdpRecord (shownBy call) = true) :
    (∃ record, call.UdpCallsOf m record ∧ seen = record.seen) ∨ call.UdpMadeOf m next seen := by
  cases saw with
  | udp _ _ record named => exact .inl ⟨record, named, rfl⟩
  | made _ _ _ _ made => exact .inr made
  | poll _ polls => exact nomatch noPoll.symm.trans polls
  | receiveLimit => exact nomatch on
  | nothing _ free => cases call <;> first | (cases free; done) | cases on
  | tcp _ _ named | setting _ _ _ _ named =>
    cases call <;> first | exact (named : False).elim | exact nomatch on

/-- **The step of the ledger for a call on the UDP table**, given its UDP part. -/
theorem StandsWith.keeps_udp (stands : StandsWith o s n before m g r) (saw : call.Saw m next seen)
    (shown : StepOf call step) (on : onUdpSocket (shownBy call) = true)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) (tcp : after.sockets.tcp = before.sockets.tcp)
    (noError : ∀ mtu slot, errorsOn mtu slot (passedIn items) = []) (same : Program.SameTcp g told)
    (table : UdpTableOf after.sockets told (r.and (recordsSeen seen items))) :
    ProgramOf o s after (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have held : SettingsHeld after
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow) :=
    .step stands.reached stands.settings shown tells
  have noTcp : (recordsSeen seen items).tcpLog = [] ∧ (recordsSeen seen items).tcpEvents = [] := by
    rcases saw.udp_seen on with ⟨run, passed, rfl, -⟩ | ⟨run, added, _, -, rfl⟩
    · obtain ⟨-, -, -, -, log, events, -⟩ := udpRan_seen_others (p := p) run passed
      exact ⟨log, events⟩
    · obtain ⟨-, -, -, -, log, events, -⟩ := udpSendSeen_others (p := p) run added
      exact ⟨log, events⟩
  obtain ⟨_, ran, at_, onDevice⟩ := shown.device
  have noFrame : step.read = [] := by cases call <;> first | exact onDevice.1 | exact nomatch on
  rw [← shown.said] at on
  have quiet : step.noPoll ∧ polls step.call = false ∧
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow).settledAt = none := by
    unfold Step.noPoll
    simp only [Program.after]
    generalize step.call = c at on ⊢
    cases c <;> first | exact ⟨trivial, rfl, rfl⟩ | exact nomatch on
  obtain ⟨noPoll, unpolled, unsettled⟩ := quiet
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, unpolled] using clock
  have after := Program.after_unnoted o s told step (r.and (recordsSeen seen items)) (recordsSeen seen items) g.tcpNow
    noPoll noFrame noTcp.2 noError
  exact stands.program.frame_udp_records tcp (by simp [Records.and, noTcp.1]) (by simp [Records.and, noTcp.2])
    (same.then after) (table.same after) held.limit held.anyIp ⟨_, ran, at_⟩ ⟨_, shown.addressing, rfl⟩ held.givenOf
    (by rw [tcp]; exact stands.program.tcpNow) fun _ last => nomatch unsettled.symm.trans last

/-- **A call on the UDP table that told nothing**: a refused one. The entries stay, the queues only grew, and its
records say nothing new of any slot. -/
theorem StandsWith.keeps_udp_told_nothing (stands : StandsWith o s n before m g r) (saw : call.Saw m next seen)
    (shown : StepOf call step) (on : onUdpSocket (shownBy call) = true)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) (tcp : after.sockets.tcp = before.sockets.tcp)
    (noError : ∀ mtu slot, errorsOn mtu slot (passedIn items) = []) (same : told = g)
    (entries : after.sockets.udp.entries = before.sockets.udp.entries)
    (queues : UdpQueuesGrown before.sockets after.sockets)
    (records : ∀ slot,
      boundAt slot (udpCalls (ordinaryIn (r.udpLog ++ items))) = boundAt slot (udpCalls (ordinaryIn r.udpLog)) ∧
        permittedAt slot (ordinaryIn (r.udpLog ++ items)) false = permittedAt slot (ordinaryIn r.udpLog) false) :
    ProgramOf o s after (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  subst same
  exact stands.keeps_udp saw shown on tells clock tcp noError (.refl _)
    ((stands.program.udpTable.same_entries entries queues).same_records records (by simp [Records.and]))

end StackAccept
