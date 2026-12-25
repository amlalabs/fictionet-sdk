import StackProofs.Top.Accept.PolledInterface
import StackProofs.Top.Accept.PolledLeaving
import StackProofs.Top.Accept.PolledRoom
import StackProofs.Top.Accept.PolledTables
import StackProofs.Top.Accept.SettledKept
import StackProofs.Top.Accept.TcpOnClock

/-! # The ledger after a finished poll

A finished poll ends the rooms and sweeps the rows that sockets left. So the ledger that `Program.after` makes is true
after it (`StandsWith.program_finished`), but for what its frames and its wake decide.

NOT PROVED here, and asked of each poll: that a reset or octets that came in it for a connection the program watches are
on record, and that it left nothing to do at its time (`SettledOf`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {s : Settings} {n : Nat}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {g told : Program} {r : Records}
  {step : Step} {tcpNow : Nat}

theorem StandsWith.program_finished (stands : StandsWith codeOffsets s n before m g r)
    (finished : FinishesPoll (shownBy call)) (saw : call.Saw m next seen) (valid : call.Valid p m next seen)
    (reached : PublicReached p after next) (shown : StepOf call step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    let g' := told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow
    (∀ h, (∃ d ∈ g.dials, d.handle = h ∧ ResetCame s g step d) → ∀ nm, g.nm h = some nm →
      ConnectionNow codeOffsets s (r.and (recordsSeen seen items)) nm fun _ log => OverAs .reset log) →
    (∀ h, (∃ d ∈ g.dials, d.handle = h ∧ OctetsCame s g step d) →
      ShownWaits codeOffsets s (r.and (recordsSeen seen items)) (g.nm h) ((step.read.getLast?.getD []).drop 40)) →
    SettledOf after g' → ProgramOf codeOffsets s after g' (r.and (recordsSeen seen items)) := by
  intro g' reset octets settled
  have isPoll := finished.polls
  obtain ⟨limit, anyIp, now, addrs, given, clocked⟩ :=
    interface_polled stands.reached stands.settings isPoll shown tells clock
  have ends : FinishesPoll step.call := shown.said ▸ finished
  obtain rfl : told = g := tells.2.2 (by rw [shown.said]; revert finished; cases shownBy call <;> simp [FinishesPoll, onInterface])
  have kept := (saw.poll_kept (StackAcceptJoin.polls_shownBy call ▸ isPoll)).1
  have onTcp := stands.tcpTable_polled (step := step) (tcpNow := tcpNow) isPoll valid reached read kept
    (fun h e named => stands.program.tcp_room_polled stands.lent (tcp_aged call isPoll)
      (tcp_slot_polled call _ finished) named (by
        unfold Program.after; revert ends; cases step.call <;> simp [FinishesPoll]))
    (fun row e at_ leaves => by
      obtain ⟨x, held, waits, place⟩ := stands.leaving_polled isPoll
        (tcp_slot_polled call 0#usize finished).untouched valid reached read at_ leaves
      refine ⟨x, ?_, place⟩
      unfold Program.after; revert ends; cases step.call <;> simp [FinishesPoll, held, waits])
    reset octets
  have onUdp := stands.udpTable_polled (step := step) (tcpNow := tcpNow) isPoll read kept
  exact { onTcp, onUdp with limit, anyIp, now, addrs, given, tcpNow := clocked, settled }

#print axioms StandsWith.program_finished

end StackAccept
