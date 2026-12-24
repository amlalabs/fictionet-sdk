import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.StandsSameState
import StackProofs.Top.Accept.ProgramOfUdpWritten

/-! # The step law for `set_options` and `take_error` of a UDP socket

`KeepsProgram` for the two calls that write one UDP entry and reach no layer: the ledger the text names
after the call is true of the table the call left. Two of the calls of the step law, not a clause of the
whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- The ledger with one handle's options and error as the written entry has them, after a step that
only sets the options or takes the error, is true of the table with that entry written. -/
private theorem keeps_entry {n : Nat} {m : PublicModel p} {g : Program} {r : Records} {step : Step} {tcpNow : Nat}
    {next : p.UdpTable} {call : PublicCall p before (before.withUdp next)}
    (stands : StandsWith o s n before m g r) (shown : StepOf call step)
    (said : (∃ h a b, step.call = .udpOptions h a b) ∨ ∃ h a, step.call = .udpError h a)
    (device : step.read = []) (clock : TcpClock g step tcpNow)
    {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize} {entry entry' : sockets.UdpEntry}
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot))
    (written : UdpEntryWritten p.udp before.sockets.udp.entries next.entries slot entry entry')
    (tag : entry'.tag = entry.tag) (state_ : entry'.state = entry.state)
    (generation : entry'.generation = entry.generation) (pending : entry'.pending = entry.pending)
    {options' : sockets.UdpHandle → sockets.udp.UdpOptions}
    {error' : sockets.UdpHandle → Option sockets.udp.UdpError}
    (options : options' handle = ⟨entry'.hop_limit, entry'.df_mode⟩)
    (optionsElse : ∀ h, h ≠ handle → options' h = g.udpOptions h)
    (error : error' handle = entry'.error)
    (errorElse : ∀ h, h ≠ handle → error' h = g.udpError h) :
    ProgramOf o s (before.withUdp next)
      (({ g with udpOptions := options', udpError := error' } : Program).after o s step (r.and {}) {} tcpNow)
      (r.and {}) := by
  obtain ⟨now, ran, at_, -⟩ := shown.device
  have quiet : step.noPoll ∧ step.givesNothing ∧ polls step.call = false ∧
      ∀ (g' : Program) (R : Records) (t : Nat), (g'.after o s step R {} t).limit = g'.limit ∧
        (g'.after o s step R {} t).anyIp = g'.anyIp ∧ (g'.after o s step R {} t).settledAt = none := by
    rcases said with ⟨h, a, b, call⟩ | ⟨h, a, call⟩ <;>
      simp [Step.noPoll, Step.givesNothing, polls, Program.after, call]
  obtain ⟨noPoll, nothing, unpolled, fields⟩ := quiet
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, unpolled] using clock
  rw [Records.and_nothing]
  exact stands.program.udp_written minted selected written tag state_ generation pending
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    options optionsElse error errorElse
    (Program.after_sockets o s _ step r {} g.tcpNow noPoll device rfl rfl)
    ((fields _ _ _).1.trans stands.program.limit) ((fields _ _ _).2.1.trans stands.program.anyIp)
    ⟨now, ran, at_⟩ ⟨_, shown.addressing, rfl⟩
    ((stands.program.given.frame rfl rfl rfl : GivenOf before.ifaceState
      ({ g with udpOptions := options', udpError := error' } : Program)).after
        o s step r {} g.tcpNow nothing)
    stands.program.tcpNow (fields _ _ _).2.2

theorem keepsProgram_setUdpOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (asked : sockets.udp.UdpOptions) (answer : core.result.Result Unit sockets.udp.UdpOptionsError)
    (next : p.UdpTable)
    (ran : sockets.udp_calls.UdpSockets.set_options p.udp before.sockets.udp handle asked = ok (answer, next)) :
    KeepsProgram o s (PublicCall.setUdpOptions (p := p) (before := before) handle minted asked answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have device : step.read = [] := onDevice.1
  have told_ := tells.2.1
  rw [said] at told_
  have refused : ∀ (same : before.sockets.udp = next) (kept : told = g),
      ProgramOf o s (before.withUdp next)
        (told.after o s step (r.and (recordsSeen [] [])) (recordsSeen [] []) tcpNow) (r.and (recordsSeen [] [])) := by
    rintro rfl rfl
    have t : tcpNow = told.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
    subst t
    obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
      (by simp [Step.noPoll, said, shownBy]) device (by simp [said, shownBy]) (by simp [said, shownBy])
      (by simp [Step.givesNothing, said, shownBy])
    exact program
  obtain ⟨set, -⟩ := udp_set_options_of_run p.storage.udpEntries ran
  cases set with
  | stale _ same_ => exact refused same_.symm told_.2.2.1
  | zeroHop _ _ _ same_ => exact refused same_.symm told_.2.2.1
  | set slot entry selected nonzero _ written =>
    have same : told = _ := told_.2.2.2.2
    subst same
    obtain ⟨-, named⟩ := udp_written_named minted selected written
    exact keeps_entry stands shown (.inl ⟨_, _, _, said⟩) device clock minted selected written rfl rfl rfl rfl
      (options' := put g.udpOptions handle asked) (error' := g.udpError)
      (by first | exact if_pos rfl | simp [put])
      (fun h ne => by first | exact if_neg ne | simp [put, ne]) (stands.program.udp handle entry named).error
      (fun _ _ => rfl)

theorem keepsProgram_takeUdpError (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle) (next : p.UdpTable)
    (ran : sockets.udp_calls.UdpSockets.take_error p.udp before.sockets.udp handle = ok (answer, next)) :
    KeepsProgram o s (PublicCall.takeUdpError (p := p) (before := before) handle minted answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have device : step.read = [] := onDevice.1
  have told_ := tells.2.1
  rw [said] at told_
  obtain ⟨taken, -⟩ := udp_take_error_of_run p.storage.udpEntries ran
  cases taken with
  | stale _ same_ =>
    obtain rfl := same_
    have same : told = g := told_.2.2.2
    subst same
    have t : tcpNow = told.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
    subst t
    obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
      (by simp [Step.noPoll, said, shownBy]) device (by simp [said, shownBy]) (by simp [said, shownBy])
      (by simp [Step.givesNothing, said, shownBy])
    exact program
  | taken slot entry selected _ written =>
    have same : told = _ := told_.2.2.2.2
    subst same
    obtain ⟨-, named⟩ := udp_written_named minted selected written
    exact keeps_entry stands shown (.inr ⟨_, _, said⟩) device clock minted selected written rfl rfl rfl rfl
      (options' := g.udpOptions) (error' := put g.udpError handle none)
      (stands.program.udp handle entry named).options (fun _ _ => rfl)
      (by first | exact if_pos rfl | simp [put])
      (fun h ne => by first | exact if_neg ne | simp [put, ne])

#print axioms keepsProgram_setUdpOptions
#print axioms keepsProgram_takeUdpError

end StackAccept
