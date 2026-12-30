import StackProofs.Top.Accept.ProgramOfTcpFrame
import StackProofs.Top.Accept.StandsStep

/-! # The step law for a TCP call that made no host call

`keepsProgram_no_call`: such a call saw nothing and left the state, so `KeepsProgram` asks one thing of it:
that the ledger it told is true of the state it left. For most refusals the ledger is the one before. A CLOSE
refused takes away the room its socket was given (`Program.ending`); `ProgramOf.ending_unheld` is that ledger
where the program does not hold the socket. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings}

/-- A TCP call is no poll, gives the interface nothing and leaves the device alone. -/
private theorem tcp_call_shown {before after : p.State} {call : PublicCall p before after} (tcp : call.TcpCallsOf [])
    {step : Step} (shown : StepOf call step) :
    step.noPoll ∧ (∀ asked, step.call ≠ .receiveLimit asked) ∧ (∀ on, step.call ≠ .anyIp on) ∧ step.givesNothing ∧
      setsTcpClock step.call = false ∧ step.read = [] := by
  have said := shown.said
  obtain ⟨_, -, -, device⟩ := shown.device
  cases call <;> first
    | exact tcp.elim
    | exact ⟨by simp [Step.noPoll, said, shownBy], by simp [said, shownBy], by simp [said, shownBy],
        by simp [Step.givesNothing, said, shownBy], by simp [setsTcpClock, polls, said, shownBy], device.1⟩

/-- `keeps`: whatever the call told, the ledger it told is true of the state. -/
theorem keepsProgram_no_call {before after : p.State} {call : PublicCall p before after} (same : after = before)
    (none_ : call.TcpCallsOf [])
    (keeps : ∀ {g told : Program} {r r' : Records} {step : Step}, ProgramOf o s before g r →
      TellsTcp o s r' step [] g told (shownBy call) → ProgramOf o s before told r) : KeepsProgram o s call := by
  subst same
  intro n m nx seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_no_call none_
  obtain rfl := no_items read rfl
  obtain ⟨noPoll, limit, anyIp, nothing, noClock, device⟩ := tcp_call_shown none_ shown
  have program := keeps stands.program (shown.said ▸ tells.1)
  obtain rfl : tcpNow = told.tcpNow := by
    rw [TcpClock, noClock] at clock
    exact clock.trans (stands.program.tcpNow.trans program.tcpNow.symm)
  obtain ⟨now, nowRan, at_, -⟩ := shown.device
  have stood : StandsAt o s n _ told r := ⟨_, stands.reached, stands.records, program, stands.table.ready⟩
  obtain ⟨_, _, _, after_, _⟩ :=
    stood.same_state ⟨now, nowRan, at_⟩ shown.addressing noPoll device limit anyIp nothing
  exact after_

/-- The ledger alone takes a room away, of a socket that had none or that the program does not hold. -/
theorem ProgramOf.no_room {state : p.State} {g : Program} {r : Records} (program : ProgramOf o s state g r)
    {h : sockets.TcpHandle} (none_ : h ∈ g.tcps → g.room h = []) :
    ProgramOf o s state { g with room := put g.room h [] } r := by
  refine program.frame_tcp rfl ⟨fun _ e at_ => ⟨e, at_, rfl, rfl, rfl, le_rfl⟩, fun _ e at_ => ⟨e, at_, rfl, rfl, rfl⟩⟩
    (.refl _) program.tcpPlaces
    { tcps := rfl, nm := rfl, shown := rfl, udps := rfl, port := rfl, bound := rfl,
      draft := rfl, drafted := rfl, next := rfl, udpOptions := rfl, leaving := rfl, tcpRows := rfl, udpRows := rfl,
      over := rfl, udpError := rfl, permitted := rfl, options := rfl } ?_ program.limit program.anyIp program.now
    program.addrs (program.given.frame rfl rfl rfl) program.tcpNow program.settled
  intro k e named
  have same : put g.room h [] k = g.room k := by
    unfold put
    split
    · next is => subst is; exact (none_ ((program.tcps k).mpr ⟨e, named⟩)).symm
    · rfl
  exact { program.tcp k e named with room := by simpa only [same] using (program.tcp k e named).room }

/-- To end the connection of a socket the program does not hold, in no way it records, changes nothing the
state shows. -/
theorem ProgramOf.ending_unheld {state : p.State} {g : Program} {r : Records} (program : ProgramOf o s state g r)
    {h : sockets.TcpHandle} (unheld : h ∉ g.tcps) : ProgramOf o s state (g.ending h none) r := by
  have over : (g.ending h none).over = g.over := by
    funext k
    simp only [Program.ending, put]
    split <;> simp_all
  exact (program.no_room fun held => absurd held unheld).frame rfl { Program.SameSockets.refl _ with over }
    program.limit program.anyIp program.now program.addrs (program.given.frame rfl rfl rfl) program.tcpNow
    program.settled

#print axioms keepsProgram_no_call
#print axioms ProgramOf.no_room
#print axioms ProgramOf.ending_unheld

end StackAccept
