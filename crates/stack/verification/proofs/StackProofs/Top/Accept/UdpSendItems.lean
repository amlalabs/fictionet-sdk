import StackProofs.Top.Accept.KeepsUdpRan
import StackProofs.Top.Accept.QuietRecords
import StackProofs.Top.Accept.UdpItemsCrossed

/-! # The records of a SEND keep what the ledger says of the UDP table

A SEND adds a datagram to the records, or nothing. It is no bind, no close and no permission, so what a slot is bound to
and may send by the calls on record stays.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {call : PublicCall p before after}
  {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {g told : Program}
  {r : Records} {step : Step} {tcpNow : Nat}

/-- The user side of UDP made no call but SEND, and no error of a socket came up. -/
structure SendItems (items : List UdpItem) : Prop where
  noCall : NoUdpCall (ordinaryIn items)
  noError : ∀ mtu slot, errorsOn mtu slot (passedIn items) = []

theorem _root_.StackGlue.Poll.UdpSendEvents.send_items {sent : PublicUdpSend} {log : PublicUdpLog}
    (events : UdpSendEvents sent log) (read : UdpItemsOf log items) : SendItems items := by
  have passed : passedIn items = log.model :=
    read.crossed_eq (old := []) (by simpa using events.crossed (.nil (old := [])))
  constructor
  · rw [read.ordinary_eq]
    rcases events.model with none_ | made
    · rw [none_]; constructor <;> simp
    · rw [made]; constructor <;> simp [publicUdpReadySendItems]
  · rw [passed]
    rcases events.model with none_ | made
    · rw [none_]; exact fun _ _ => rfl
    · rw [made]; exact fun _ _ => rfl

/-- A SEND showed nothing, as one that queued no datagram does, or the datagram it queued. -/
theorem _root_.StackGlue.Poll.PublicCall.Saw.send_seen (saw : call.Saw m next seen)
    (send : onUdpSend (shownBy call) = true) :
    (seen = [] ∧ call.UdpCallsOf m (.ran [] [])) ∨ call.UdpMadeOf m next seen := by
  cases saw with
  | made _ _ _ _ named => exact .inr named
  | nothing _ free => cases call <;> first | (cases send; done) | cases free
  | receiveLimit | taken => exact nomatch send
  | tcp _ _ named => cases call <;> first | exact (named : False).elim | exact nomatch send
  | poll _ polls => cases call <;> first | (cases send; done) | cases polls
  | setting _ _ _ _ named => cases call <;> first | exact (named : False).elim | exact nomatch send
  | udp _ _ record named =>
    obtain rfl : record = .ran [] [] := by
      cases call <;> first
        | exact named
        | (cases send; done)
        | (rename_i answer _ _; cases answer <;> first | exact named | exact (named : False).elim)
    exact .inl ⟨rfl, named⟩

theorem _root_.StackGlue.Poll.PublicCall.Saw.send_items (saw : call.Saw m next seen)
    (send : onUdpSend (shownBy call) = true) (read : UdpItemsOf (PublicObservation.udps seen) items) :
    SendItems items := by
  rcases saw.send_seen send with ⟨rfl, -⟩ | made
  · obtain rfl := no_items read rfl
    exact ⟨⟨fun _ => (nomatch ·), fun _ => (nomatch ·)⟩, fun _ _ => rfl⟩
  · obtain ⟨_, run, added, events, rfl⟩ : ∃ sent run added, UdpSendEvents sent added ∧ seen = udpSendSeen run added := by
      cases call with
      | udpSendSlice _ _ _ _ answer | udpSendWritten _ _ answer =>
        cases answer with
        | Err _ => exact (made : False).elim
        | Ok _ => obtain ⟨_, _, _, _, _, _, events, _, _, rfl⟩ := made; exact ⟨_, _, _, events, rfl⟩
      | bindUdp => exact nomatch send
      | _ => exact (made : False).elim
    rw [(udpSendSeen_udp run added).2] at read
    exact events.send_items read

/-- The UDP part of the ledger over records that grew by a SEND. -/
theorem UdpTableOf.and_send {set : p.Sockets} {more : Records} (table : UdpTableOf set g r)
    (send : SendItems more.udpLog) : UdpTableOf set g (r.and more) :=
  table.same_records (fun slot => by
    rw [show (r.and more).udpLog = r.udpLog ++ more.udpLog from rfl, ordinaryIn_append, send.noCall.udpCalls_append,
      send.noCall.permittedAt_append]
    exact ⟨rfl, rfl⟩) (by simp [Records.and])

/-- What a SEND tells the program changes no more of the ledger than its placed datagram. -/
theorem TellsUdp.send_told {addressing : iface.Addressing} {clock : Nat} {denied : Denied → Prop} {sends : List Datagram}
    {calls : List UdpCall}
    {said : ProgramCall} (tells : TellsUdp s r addressing clock denied sends calls g told said) (send : onUdpSend said = true) :
    ∃ draft drafted, told = { g with draft, drafted } := by
  cases said with
  | udpSend _ _ _ answer | udpWritten _ answer | udpRoom _ _ _ answer | udpRoomGivenUp _ answer =>
    cases answer <;> first
      | exact ⟨_, _, tells.2.1⟩
      | exact ⟨_, _, tells.2.2.1⟩
      | exact ⟨_, _, tells.2.2.2.2⟩
      | exact ⟨_, _, tells.2.2.2⟩
      | rcases tells.2.2.1 with is | is <;> exact ⟨_, _, is⟩
  | _ => exact nomatch send

/-- **The step of the ledger for a SEND**, given what it makes of the UDP part. -/
theorem StandsWith.keeps_send (stands : StandsWith o s n before m g r) (saw : call.Saw m next seen)
    (shown : StepOf call step) (send : onUdpSend (shownBy call) = true)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : TellsOne o s r (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) (tcp : after.sockets.tcp = before.sockets.tcp)
    (table : UdpTableOf before.sockets g (r.and (recordsSeen seen items)) →
      UdpTableOf after.sockets told (r.and (recordsSeen seen items))) :
    ProgramOf o s after (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have on : onUdpSocket (shownBy call) = true := by cases call <;> first | rfl | exact nomatch send
  have quiet := saw.send_items send read
  obtain ⟨draft, drafted, rfl⟩ := tells.2.1.send_told (by rw [shown.said]; exact send)
  exact stands.keeps_udp saw shown on tells clock tcp quiet.noError
    (Program.SameButUdpSockets.set g _ _ draft drafted).toSameTcp (table (stands.program.udpTable.and_send quiet))

end StackAccept
