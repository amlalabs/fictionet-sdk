import StackProofs.Top.Accept.KeepsSetters
import StackProofs.Top.Accept.PolledInterface
import StackProofs.Top.Accept.PolledLeaving
import StackProofs.Top.Accept.PolledRoom
import StackProofs.Top.Accept.PolledTables
import StackProofs.Top.Accept.SettledKept

/-! # The step law for `set_ip_addrs`

A list that is refused leaves everything. One that is taken gives the transports the time and the change, and pulls what
they have to say. It ends no room and does not sweep, so the rooms and the rows left stand as they were. It reads no
frame, so no reset and no octets came in it.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem keepsProgram_setIpAddrs {p : PublicProfile} {before : p.State} {s : Settings}
    (cidrs : Slice fictionet_core.addresses.Cidr) (answer : Bool) (next : p.Iface) (nextSockets : p.Sockets)
    (ran : iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState cidrs before.sockets =
      ok (answer, next, nextSockets)) :
    KeepsProgram codeOffsets s (PublicCall.setIpAddrs (p := p) (before := before) cidrs answer next nextSockets ran) := by
  cases answer with
  | false =>
    obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨no, -⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact keeps_setting (.setIpAddrs cidrs false next _ ran) rfl (.refl _)
    · cases no
  | true =>
  obtain ⟨_, -, heard⟩ := StackEffect.set_ip_addrs_taken ran
  intro n m nx seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ofRun read tells placed clock
  have shown := ofRun.shown
  obtain rfl : told = g := tells.2.2 (by rw [shown.said]; rfl)
  have up : setsTcpClock (shownBy (.setIpAddrs (p := p) (before := before) cidrs true next nextSockets ran)) = true := rfl
  obtain ⟨limit, anyIp, now, addrs, given, clocked⟩ :=
    interface_polled stands.reached stands.settings up shown tells clock
  have noPoll : step.noPoll := by rw [Step.noPoll, shown.said]; trivial
  have noFrame : step.read = [] := shown.device.choose_spec.2.2.1
  have same := Program.after_tcp codeOffsets s told step (r.and (recordsSeen seen items)) (recordsSeen seen items)
    tcpNow noPoll noFrame
  have kept := (saw.handed_up rfl).1
  have onTcp := stands.tcpTable_polled (step := step) (tcpNow := tcpNow) up valid reached read kept
    (fun h e named => by
      rw [same.room]
      exact stands.program.tcp_room_kept (tcp_aged _ up)
        (tell_ip_addrs_frame p.storage.tcpLayer p.storage.tcpEntries _ heard).toTcpSlotMarks named)
    (fun row e at_ leaves => by rw [same.leaving]; exact stands.left_before up at_ leaves)
    (fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, came, _⟩ => by rw [noFrame] at came; cases came)
    (fun _ ⟨_, _, _, _, some_, _⟩ => (some_ noFrame).elim)
  have onUdp := stands.udpTable_polled (step := step) (tcpNow := tcpNow) up read kept
  exact { onTcp, onUdp with
    limit, anyIp, now, addrs, given, tcpNow := clocked
    settled := settledOf_after_non_poll_of_tells _ rfl stands.program.settled shown tells }

#print axioms keepsProgram_setIpAddrs

end StackAccept
