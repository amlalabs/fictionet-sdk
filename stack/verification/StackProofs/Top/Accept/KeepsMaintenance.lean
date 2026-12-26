import StackProofs.Top.Accept.PolledInterface
import StackProofs.Top.Accept.PolledLeaving
import StackProofs.Top.Accept.PolledRoom
import StackProofs.Top.Accept.PolledTables
import StackProofs.Top.Accept.SettledKept

/-! # The step law for `poll_maintenance`

It moves the clock, tells the transports of an address change and pulls what they have to say. It ends no room and does
not sweep, so the rooms and the rows left stand as they were. It reads no frame, so no reset and no octets came in it.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem keepsProgram_pollMaintenance {p : PublicProfile} {before : p.State} {s : Settings} (timestamp : time.Instant)
    (next : p.Iface) (nextSockets : p.Sockets)
    (ran : iface.InterfaceOf.poll_maintenance p.tcp p.udp before.ifaceState timestamp before.sockets =
      ok (next, nextSockets)) :
    KeepsProgram codeOffsets s (PublicCall.pollMaintenance (p := p) (before := before) timestamp next nextSockets ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ofRun read tells placed clock
  have shown := ofRun.shown
  obtain rfl : told = g := tells.2.2 (by rw [shown.said]; rfl)
  obtain ⟨limit, anyIp, now, addrs, given, clocked⟩ :=
    interface_polled stands.reached stands.settings rfl shown tells clock
  have noPoll : step.noPoll := by rw [Step.noPoll, shown.said]; trivial
  have noFrame : step.read = [] := shown.device.choose_spec.2.2.1
  have same := Program.after_tcp codeOffsets s told step (r.and (recordsSeen seen items)) (recordsSeen seen items)
    tcpNow noPoll noFrame
  have kept := (saw.poll_kept rfl).1
  have isPoll : polls (shownBy (.pollMaintenance (p := p) (before := before) timestamp next nextSockets ran)) = true := rfl
  have onTcp := stands.tcpTable_polled (step := step) (tcpNow := tcpNow) isPoll valid reached read kept
    (fun h e named => by
      rw [same.room]
      exact stands.program.tcp_room_kept (tcp_aged _ isPoll)
        (poll_maintenance_frame p.storage.tcpLayer p.storage.tcpEntries _ ran).toTcpSlotMarks named)
    (fun row e at_ leaves => by rw [same.leaving]; exact stands.left_before isPoll at_ leaves)
    (fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, came, _⟩ => by rw [noFrame] at came; cases came)
    (fun _ ⟨_, _, _, _, some_, _⟩ => (some_ noFrame).elim)
  have onUdp := stands.udpTable_polled (step := step) (tcpNow := tcpNow) isPoll read kept
  exact { onTcp, onUdp with
    limit, anyIp, now, addrs, given, tcpNow := clocked
    settled := settledOf_after_non_poll_of_tells _ rfl stands.program.settled shown tells }

#print axioms keepsProgram_pollMaintenance

end StackAccept
