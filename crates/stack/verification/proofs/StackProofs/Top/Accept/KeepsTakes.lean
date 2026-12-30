import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.Put
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.TcpReportsWritten

/-! # The step law for `take_icmp_error` and `take_abandoned`

`KeepsProgram` for the two calls that take a report of a TCP socket: the ledger the text names after
the call is true of the table the call left. Two of the calls of the step law, not a clause of the whole-stack
statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- The ledger with one handle's reports changed, after a step that only takes a report, is true of the
table with that entry written. -/
private theorem keeps_reports {n : Nat} {m : PublicModel p} {g : Program} {r : Records} {step : Step} {tcpNow : Nat}
    {next : p.TcpTable} {call : PublicCall p before (before.withTcp next)}
    (stands : StandsWith o s n before m g r) (shown : StepOf call step)
    (said : (∃ h a, step.call = .tcpError h a) ∨ ∃ h a, step.call = .tcpAbandoned h a)
    (device : step.read = []) (clock : TcpClock g step tcpNow)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize} {entry : sockets.TcpEntry}
    (selected : StackGlue.Poll.TcpEntryAt p.tcp before.sockets.tcp handle slot entry)
    {icmp' : Option fictionet_interface_datagrams.IcmpMessage} {abandoned' : U64} {count : Nat}
    (written : TcpEntryWritten p.tcp before.sockets.tcp next slot entry
      { entry with icmp := icmp', abandoned := abandoned' })
    (left : abandoned'.val = min count U64.max) :
    ProgramOf o s (before.withTcp next)
      (({ g with icmp := put g.icmp handle icmp', abandoned := put g.abandoned handle count } : Program).after
        o s step (r.and {}) {} tcpNow) (r.and {}) := by
  obtain ⟨now, ran, at_, -⟩ := shown.device
  have quiet : step.noPoll ∧ step.givesNothing ∧ setsTcpClock step.call = false ∧
      ∀ (g' : Program) (R : Records) (t : Nat), (g'.after o s step R {} t).limit = g'.limit ∧
        (g'.after o s step R {} t).anyIp = g'.anyIp ∧ (g'.after o s step R {} t).settledAt = none := by
    rcases said with ⟨h, a, call⟩ | ⟨h, a, call⟩ <;>
      simp [Step.noPoll, Step.givesNothing, setsTcpClock, polls, Program.after, call]
  obtain ⟨noPoll, nothing, unpolled, fields⟩ := quiet
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, unpolled] using clock
  rw [Records.and_nothing]
  exact stands.program.tcp_reports minted selected written left
    (Program.after_sockets o s _ step r {} g.tcpNow noPoll device rfl rfl)
    ((fields _ _ _).1.trans stands.program.limit) ((fields _ _ _).2.1.trans stands.program.anyIp)
    ⟨now, ran, at_⟩ ⟨_, shown.addressing, rfl⟩
    ((stands.program.given.frame rfl rfl rfl : GivenOf before.ifaceState
      ({ g with icmp := put g.icmp handle icmp', abandoned := put g.abandoned handle count } : Program)).after
        o s step r {} g.tcpNow nothing)
    stands.program.tcpNow (fields _ _ _).2.2

private theorem icmp_none (e : sockets.TcpEntry) (held : e.icmp = none) :
    ({ e with icmp := none, abandoned := e.abandoned } : sockets.TcpEntry) = e := by
  cases e; simp only at held; subst held; rfl

private theorem abandoned_zero (e : sockets.TcpEntry) (held : e.abandoned = 0#u64) :
    ({ e with icmp := e.icmp, abandoned := 0#u64 } : sockets.TcpEntry) = e := by
  cases e; simp only at held; subst held; rfl

theorem keepsProgram_takeTcpIcmpError (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle)
    (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.take_icmp_error p.tcp before.sockets.tcp handle = ok (answer, next)) :
    KeepsProgram o s (PublicCall.takeTcpIcmpError (p := p) (before := before) handle minted answer next ran) := by
  rw [StackEffect.tcp_view_take_icmp_error] at ran
  intro n m nx seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have device : step.read = [] := onDevice.1
  have told_ := tells.1
  rw [said] at told_
  obtain ⟨a, after, ran', did⟩ :=
    tcpSockets_take_icmp_error_returns p.storage.tcpEntries before.sockets.tcp handle
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran'.symm.trans ran))
  cases did with
  | invalid refused =>
    have same : g = told := told_.2.2.symm
    subst same
    have t : tcpNow = g.tcpNow := by simpa [TcpClock, setsTcpClock, said, shownBy, polls] using clock
    subst t
    obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
      (by simp [Step.noPoll, said, shownBy]) device (by simp [said, shownBy]) (by simp [said, shownBy])
      (by simp [Step.givesNothing, said, shownBy])
    exact program
  | empty selected held written =>
    have same : told = _ := told_.2.2.2
    subst same
    have named := tcpNamed_of_selected minted selected
    have result := keeps_reports stands shown (.inl ⟨_, _, said⟩) device clock minted selected
      (icmp' := none) (written := by rw [icmp_none _ held]; exact written) (stands.program.tcp handle _ named).abandoned
    rw [put_same] at result
    exact result
  | report selected held written =>
    have same : told = _ := told_.2.2.2
    subst same
    have named := tcpNamed_of_selected minted selected
    have result := keeps_reports stands shown (.inl ⟨_, _, said⟩) device clock minted selected
      (icmp' := none) (written := written) (stands.program.tcp handle _ named).abandoned
    rw [put_same] at result
    exact result

theorem keepsProgram_takeAbandoned (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result U64 sockets.InvalidHandle) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.take_abandoned p.tcp before.sockets.tcp handle = ok (answer, next)) :
    KeepsProgram o s (PublicCall.takeAbandoned (p := p) (before := before) handle minted answer next ran) := by
  rw [StackEffect.tcp_view_take_abandoned] at ran
  intro n m nx seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have device : step.read = [] := onDevice.1
  have told_ := tells.1
  rw [said] at told_
  obtain ⟨a, after, ran', did⟩ :=
    tcpSockets_take_abandoned_returns p.storage.tcpEntries before.sockets.tcp handle
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran'.symm.trans ran))
  cases did with
  | invalid refused =>
    have same : g = told := told_.2.2.symm
    subst same
    have t : tcpNow = g.tcpNow := by simpa [TcpClock, setsTcpClock, said, shownBy, polls] using clock
    subst t
    obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
      (by simp [Step.noPoll, said, shownBy]) device (by simp [said, shownBy]) (by simp [said, shownBy])
      (by simp [Step.givesNothing, said, shownBy])
    exact program
  | zero selected held written =>
    have same : told = _ := told_.2.2.2
    subst same
    have named := tcpNamed_of_selected minted selected
    have result := keeps_reports stands shown (.inr ⟨_, _, said⟩) device clock minted selected
      (abandoned' := 0#u64) (count := 0) (written := by rw [abandoned_zero _ held]; exact written) (by simp)
    rw [(stands.program.tcp handle _ named).icmp, put_same] at result
    exact result
  | count selected held owed written =>
    have same : told = _ := told_.2.2.2
    subst same
    have named := tcpNamed_of_selected minted selected
    have result := keeps_reports stands shown (.inr ⟨_, _, said⟩) device clock minted selected
      (abandoned' := 0#u64) (count := 0) (written := written) (by simp)
    rw [(stands.program.tcp handle _ named).icmp, put_same] at result
    exact result

#print axioms keepsProgram_takeTcpIcmpError
#print axioms keepsProgram_takeAbandoned

end StackAccept
