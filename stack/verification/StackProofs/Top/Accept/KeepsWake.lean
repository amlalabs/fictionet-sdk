import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Glue.PollPublicWakeReads

/-! # The step law for `poll_at` and `poll_delay`

`KeepsProgram` for the two calls that ask when to poll next: they leave the state as it was, and the
ledger stays. Two of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

theorem keepsProgram_pollAt (timestamp : time.Instant) (answer : Option time.Instant) (next : p.Iface)
    (ran : iface.InterfaceOf.poll_at p.tcp p.udp before.ifaceState timestamp before.sockets = ok (answer, next)) :
    KeepsProgram o s (PublicCall.pollAt timestamp answer next ran) := by
  obtain rfl := (PollAtRead.of_run ran).2
  intro n m after seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  obtain rfl : g = told := (tells.2.2 (by rw [shown.said]; rfl)).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, shown.said, shownBy, polls] using clock
  obtain ⟨at_, now, micros, device⟩ := shown.device
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨at_, now, micros⟩ shown.addressing
    (by simp [Step.noPoll, shown.said, shownBy]) device.1 (by simp [shown.said, shownBy]) (by simp [shown.said, shownBy])
    (by simp [Step.givesNothing, shown.said, shownBy])
  exact program

theorem keepsProgram_pollDelay (timestamp : time.Instant) (answer : Option time.Duration) (next : p.Iface)
    (ran : iface.InterfaceOf.poll_delay p.tcp p.udp before.ifaceState timestamp before.sockets = ok (answer, next)) :
    KeepsProgram o s (PublicCall.pollDelay timestamp answer next ran) := by
  obtain rfl := (PollDelayRead.of_run ran).2
  intro n m after seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  obtain rfl : g = told := (tells.2.2 (by rw [shown.said]; rfl)).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, shown.said, shownBy, polls] using clock
  obtain ⟨at_, now, micros, device⟩ := shown.device
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨at_, now, micros⟩ shown.addressing
    (by simp [Step.noPoll, shown.said, shownBy]) device.1 (by simp [shown.said, shownBy]) (by simp [shown.said, shownBy])
    (by simp [Step.givesNothing, shown.said, shownBy])
  exact program

#print axioms keepsProgram_pollAt
#print axioms keepsProgram_pollDelay

end StackAccept
