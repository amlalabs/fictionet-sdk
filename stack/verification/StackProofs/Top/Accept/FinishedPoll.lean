import StackProofs.Top.Accept.DialOctets
import StackProofs.Top.Accept.DialReset
import StackProofs.Top.Accept.PolledInterface
import StackProofs.Top.Accept.PolledLeaving
import StackProofs.Top.Accept.PolledRoom
import StackProofs.Top.Accept.PolledTables
import StackProofs.Top.Accept.SettledKept
import StackProofs.Top.Accept.TcpOnClock

/-! # The ledger after a finished poll

A finished poll ends the rooms and sweeps the rows that sockets left. So the ledger that `Program.after` makes is true
after it (`StandsWith.program_finished`), but for what its wake decides: asked of each poll is that it left nothing to do
at its time (`SettledOf`).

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
    (reached : PublicReached p after next) (ran : RunStepOf call step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (settled : SettledOf after
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)) :
    ProgramOf codeOffsets s after
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have shown := ran.shown
  have isPoll := finished.polls
  obtain ⟨limit, anyIp, now, addrs, given, clocked⟩ :=
    interface_polled stands.reached stands.settings isPoll shown tells clock
  have ends : FinishesPoll step.call := shown.said ▸ finished
  obtain rfl := tells.of_finished shown finished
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
    (fun _ ⟨d, dialled, is, came⟩ _ has => by
      obtain rfl := Option.some.inj ((stands.dials.each d dialled).nm.symm.trans (is ▸ has))
      exact stands.reset_polled finished valid reached ran read dialled came)
    (fun _ ⟨_, dialled, is, came⟩ => is ▸ stands.octets_polled finished valid reached ran read dialled came)
  have onUdp := stands.udpTable_polled (step := step) (tcpNow := tcpNow) isPoll read kept
  exact { onTcp, onUdp with limit, anyIp, now, addrs, given, tcpNow := clocked, settled }

#print axioms StandsWith.program_finished

end StackAccept
