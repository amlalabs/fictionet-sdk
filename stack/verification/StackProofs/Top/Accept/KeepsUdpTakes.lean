import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.UdpEntryWrittenOf

/-! # The step law for `take_error` and `set_options` of a UDP socket

`KeepsProgram` for the two calls: the ledger the text names after the call is true of the table the
call left. Two of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- A ledger that differs from the one before in the options and the error of one handle, after a step
that only takes the error or sets the options, is true of the table with that handle's entry written. -/
private theorem keeps_written {n : Nat} {m : PublicModel p} {g told : Program} {r : Records} {step : Step}
    {tcpNow : Nat} {next : p.UdpTable} {call : PublicCall p before (before.withUdp next)}
    (stands : StandsWith o s n before m g r) (shown : StepOf call step)
    (said : (∃ h a, step.call = .udpError h a) ∨ ∃ h asked a, step.call = .udpOptions h asked a)
    (device : step.read = []) (clock : TcpClock g step tcpNow)
    {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize} {entry entry' : sockets.UdpEntry}
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot))
    (written : UdpEntryWritten p.udp before.sockets.udp.entries next.entries slot entry entry')
    (layer : next.udp = before.sockets.udp.udp) (tag : entry'.tag = entry.tag) (state_ : entry'.state = entry.state)
    (generation : entry'.generation = entry.generation) (pending : entry'.pending = entry.pending)
    (same : Program.SameSockets { g with udpOptions := told.udpOptions, udpError := told.udpError } told)
    (face : told.limit = g.limit ∧ told.anyIp = g.anyIp ∧ told.groups = g.groups ∧ told.asked = g.asked ∧
      told.routes = g.routes)
    (options : told.udpOptions handle = ⟨entry'.hop_limit, entry'.df_mode⟩) (error : told.udpError handle = entry'.error)
    (others : ∀ h, h ≠ handle → told.udpOptions h = g.udpOptions h ∧ told.udpError h = g.udpError h) :
    ProgramOf o s (before.withUdp next) (told.after o s step (r.and {}) {} tcpNow) (r.and {}) := by
  obtain ⟨now, ran, at_, -⟩ := shown.device
  have quiet : step.noPoll ∧ step.givesNothing ∧ polls step.call = false ∧
      ∀ (g' : Program) (R : Records) (t : Nat), (g'.after o s step R {} t).limit = g'.limit ∧
        (g'.after o s step R {} t).anyIp = g'.anyIp ∧ (g'.after o s step R {} t).settledAt = none ∧
        (g'.after o s step R {} t).tcpNow = t := by
    rcases said with ⟨h, a, call⟩ | ⟨h, asked, a, call⟩ <;>
      simp [Step.noPoll, Step.givesNothing, polls, Program.after, call]
  obtain ⟨noPoll, nothing, unpolled, fields⟩ := quiet
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, unpolled] using clock
  rw [Records.and_nothing]
  have after := Program.after_sockets o s told step r {} g.tcpNow noPoll device rfl rfl
  obtain ⟨limit, anyIp, groups, asked, routes⟩ := face
  refine stands.program.udp_written minted selected written layer tag state_ generation pending
    ⟨after.tcps.trans same.tcps, after.nm.trans same.nm, after.listens.trans same.listens,
      after.room.trans same.room, after.shown.trans same.shown, after.options.trans same.options,
      after.udps.trans same.udps, after.port.trans same.port, after.bound.trans same.bound,
      after.drafted.trans same.drafted, after.next.trans same.next, after.leaving.trans same.leaving,
      after.tcpRows.trans same.tcpRows, after.udpRows.trans same.udpRows, after.over.trans same.over,
      after.icmp.trans same.icmp, after.abandoned.trans same.abandoned, after.permitted.trans same.permitted⟩
    (after.draft.trans same.draft) (by rw [after.udpOptions]; exact options) (by rw [after.udpError]; exact error)
    (fun h ne => by rw [after.udpOptions, after.udpError]; exact others h ne)
    (((fields _ _ _).1.trans limit).trans stands.program.limit)
    (((fields _ _ _).2.1.trans anyIp).trans stands.program.anyIp)
    ⟨now, ran, at_⟩ ⟨_, shown.addressing, rfl⟩
    ((stands.program.given.frame groups asked routes : GivenOf before.ifaceState told).after
      o s step r {} g.tcpNow nothing)
    ((fields _ _ _).2.2.2.trans stands.program.tcpNow) (fields _ _ _).2.2.1

theorem keepsProgram_takeUdpError (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle) (next : p.UdpTable)
    (ran : sockets.udp_calls.UdpSockets.take_error p.udp before.sockets.udp handle = ok (answer, next)) :
    KeepsProgram o s (PublicCall.takeUdpError (p := p) (before := before) handle minted answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have device : step.read = [] := onDevice.1
  have told_ := tells.2.1
  rw [said] at told_
  cases (udp_take_error_of_run p.storage.udpEntries ran).1 with
  | stale refused same_ =>
    subst same_
    have same : g = told := told_.2.2.2.symm
    subst same
    have t : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
    subst t
    obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
      (by simp [Step.noPoll, said, shownBy]) device (by simp [said, shownBy]) (by simp [said, shownBy])
      (by simp [Step.givesNothing, said, shownBy])
    exact program
  | taken slot entry selected fields written =>
    have same : told = _ := told_.2.2.2.2
    subst same
    exact keeps_written stands shown (.inl ⟨_, _, said⟩) device clock minted selected written
      (congrArg (·.udp) (udp_take_error_of_run p.storage.udpEntries ran).2) rfl rfl rfl rfl
      (Program.SameSockets.refl _) ⟨rfl, rfl, rfl, rfl, rfl⟩
      (by
        obtain ⟨-, es, e, read₀, here₀, tag₀⟩ := udp_selected selected
        obtain ⟨old, -, ro, -, at', -⟩ := written
        have sameSlice : old = es := Library.ok_inj (ro.symm.trans read₀)
        subst sameSlice
        have sameEntry : entry = e := Option.some.inj (at'.symm.trans here₀)
        subst sameEntry
        have named : UdpNamed before.sockets handle entry :=
          ⟨minted, ⟨old, ro, by rw [← (udp_selected selected).1]; exact at'⟩, tag₀⟩
        simpa [put] using (stands.program.udp handle entry named).options)
      (by simp [put]) (fun h ne => by simp [put, ne])

theorem keepsProgram_setUdpOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (options : sockets.udp.UdpOptions) (answer : core.result.Result Unit sockets.udp.UdpOptionsError)
    (next : p.UdpTable)
    (ran : sockets.udp_calls.UdpSockets.set_options p.udp before.sockets.udp handle options = ok (answer, next)) :
    KeepsProgram o s (PublicCall.setUdpOptions (p := p) (before := before) handle minted options answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have device : step.read = [] := onDevice.1
  have told_ := tells.2.1
  rw [said] at told_
  have unchanged : ∀ {e : sockets.udp.UdpOptionsError}, answer = .Err e → next = before.sockets.udp →
      told = g → ProgramOf o s (before.withUdp next) (told.after o s step (r.and {}) {} tcpNow) (r.and {}) := by
    rintro e rfl rfl rfl
    have t : tcpNow = told.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
    subst t
    obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
      (by simp [Step.noPoll, said, shownBy]) device (by simp [said, shownBy]) (by simp [said, shownBy])
      (by simp [Step.givesNothing, said, shownBy])
    exact program
  cases (udp_set_options_of_run p.storage.udpEntries ran).1 with
  | stale refused same_ => exact unchanged rfl same_ told_.2.2.1
  | zeroHop slot selected zero same_ => exact unchanged rfl same_ told_.2.2.1
  | set slot entry selected nonzero fields written =>
    have same : told = _ := told_.2.2.2.2
    subst same
    exact keeps_written stands shown (.inr ⟨_, _, _, said⟩) device clock minted selected written
      (congrArg (·.udp) (udp_set_options_of_run p.storage.udpEntries ran).2) rfl rfl rfl rfl
      (Program.SameSockets.refl _) ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simp [put])
      (by
        obtain ⟨-, es, e, read₀, here₀, tag₀⟩ := udp_selected selected
        obtain ⟨old, -, ro, -, at', -⟩ := written
        have sameSlice : old = es := Library.ok_inj (ro.symm.trans read₀)
        subst sameSlice
        have sameEntry : entry = e := Option.some.inj (at'.symm.trans here₀)
        subst sameEntry
        have named : UdpNamed before.sockets handle entry :=
          ⟨minted, ⟨old, ro, by rw [← (udp_selected selected).1]; exact at'⟩, tag₀⟩
        exact (stands.program.udp handle entry named).error)
      (fun h ne => by simp [put, ne])

#print axioms keepsProgram_takeUdpError
#print axioms keepsProgram_setUdpOptions

end StackAccept
