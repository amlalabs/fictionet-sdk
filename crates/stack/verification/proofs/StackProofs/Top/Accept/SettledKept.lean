import StackProofs.Top.Accept.StandsStep

/-! # `ProgramOf.settled` across the non-poll public calls

The two polls that send, whose ledger sets `settledAt`, are in `SettledPoll.lean`.

PROVED HERE: `ProgramOf.settled` (`SettledOf`) at start and across every non-sending-poll public
call — every call whose `Program.after` clears `settledAt` to `none`, every read call, `poll_at`,
`poll_delay`, `draw_port` and `udp_max_sizes` — together with `KeepsProgram` for `poll_at` and
`poll_delay`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The settled-poll invariant of `ProgramOf.settled`: when the ledger records that the last
sending poll settled at `polled`, that time is the interface's clock and the wake the stack
selects is strictly past the stack's millisecond clock. -/
def SettledOf (state : p.State) (g : Program) : Prop :=
  ∀ polled, g.settledAt = some polled →
    polled = state.ifaceState.now.micros.val ∧
    ∀ wake, PublicWakeSelected p.tcp p.udp state.ifaceState state.sockets wake →
      state.ifaceState.stack.last_now.val < wake.val

/-- Extract `SettledOf` from `ProgramOf`. -/
theorem ProgramOf.settledOf {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r : Records}
    (program : ProgramOf o s state g r) : SettledOf state g :=
  program.settled

/-- Any ledger with `settledAt = none` satisfies `SettledOf`. -/
theorem settledOf_of_none {state : p.State} {g : Program} (cleared : g.settledAt = none) :
    SettledOf state g := by
  intro polled last
  rw [cleared] at last
  cases last

/-- The starting ledger has `settledAt = none`, so `SettledOf` holds at start. -/
theorem settledOf_start {state : p.State} (limit : Usize) (started : Int) :
    SettledOf state { limit, now := started } :=
  settledOf_of_none rfl

/-- Whether a public call is one of the two polls that send frames (`poll` or `poll_egress`),
the only calls whose `Program.after` can set `settledAt` to `some _`. -/
def PublicCall.isSendingPoll {before after : p.State} : PublicCall p before after → Bool
  | .poll .. | .pollEgress .. => true
  | _ => false

/-- `SettledOf` is preserved across every non-sending-poll public call whose `told` ledger keeps
`settledAt` (true whenever `Tells` holds). -/
theorem settledOf_after_non_poll {o : Offsets} {s : Settings} {before after : p.State}
    (call : PublicCall p before after) (notSending : PublicCall.isSendingPoll call = false)
    {g told : Program} {r' more : Records} {step : Step} {tcpNow : Nat}
    (beforeSettled : SettledOf before g) (shown : StepOf call step)
    (kept : (onInterface step.call || onListener step.call) = true → told.settledAt = g.settledAt) :
    SettledOf after (told.after o s step r' more tcpNow) := by
  have said := shown.said
  cases call with
  | poll => cases notSending
  | pollEgress => cases notSending
  | pollAt _ _ ran =>
    intro polled last
    have h : g.settledAt = some polled := by
      have onIface : (onInterface step.call || onListener step.call) = true := by rw [said]; rfl
      simpa [Program.after, said, shownBy, kept onIface] using last
    exact beforeSettled polled h
  | pollDelay _ _ ran =>
    intro polled last
    have h : g.settledAt = some polled := by
      have onIface : (onInterface step.call || onListener step.call) = true := by rw [said]; rfl
      simpa [Program.after, said, shownBy, kept onIface] using last
    exact beforeSettled polled h
  | sourceFor | readNow | readAddressing | readIpAddrs
  | readRoutes | readHardwareAddr | readMedium | readReceiveLimit | readReassemblyTimeout
  | readAnyIp | hasGroup4 | hasGroup6 | udpMaxSizes | tcpOptions | tcpStatus | udpOptions
  | udpStatus | listenerStatus | listenerOptions =>
    intro polled last
    have h : g.settledAt = some polled := by
      have onIface : (onInterface step.call || onListener step.call) = true := by rw [said]; rfl
      simpa [Program.after, said, shownBy, kept onIface] using last
    exact beforeSettled polled h
  | _ =>
    intro polled last
    simp [Program.after, said, shownBy] at last

/-- `SettledOf` is preserved across every non-sending-poll public call under `Tells`. -/
theorem settledOf_after_non_poll_of_tells {o : Offsets} {s : Settings} {before after : p.State}
    (call : PublicCall p before after) (notSending : PublicCall.isSendingPoll call = false)
    {g told : Program} {r' more : Records} {step : Step} {tcpNow : Nat}
    (beforeSettled : SettledOf before g) (shown : StepOf call step)
    {shown_ : Records} (tells : TellsOne o s shown_ more g told step) :
    SettledOf after (told.after o s step r' more tcpNow) :=
  settledOf_after_non_poll call notSending beforeSettled shown
    (fun h => congrArg Program.settledAt (tells.2.2 h))

/-- `KeepsProgram` for `poll_at`: it leaves the state unchanged and calls no layer. -/
theorem keepsProgram_pollAt {o : Offsets} {s : Settings} {before : p.State}
    (asked : fictionet_core.Time) (due : Option fictionet_core.Time)
    (ran : iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets = ok due) :
    KeepsProgram o s (PublicCall.pollAt (p := p) (before := before) asked due ran) := by
  intro n m nx seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ofRun read tells placed clock
  have shown := ofRun.shown
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain rfl : g = told := (tells.2.2 (by rw [said]; rfl)).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, setsTcpClock, said, shownBy, polls] using clock
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
    (by simp [Step.noPoll, said, shownBy]) onDevice.1
    (by simp [said, shownBy]) (by simp [said, shownBy])
    (by simp [Step.givesNothing, said, shownBy])
  exact program

/-- `KeepsProgram` for `poll_delay`: it leaves the state unchanged and calls no layer. -/
theorem keepsProgram_pollDelay {o : Offsets} {s : Settings} {before : p.State}
    (asked : fictionet_core.Time) (wait : Option core.time.Duration)
    (ran : iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets = ok wait) :
    KeepsProgram o s (PublicCall.pollDelay (p := p) (before := before) asked wait ran) := by
  intro n m nx seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ofRun read tells placed clock
  have shown := ofRun.shown
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain rfl : g = told := (tells.2.2 (by rw [said]; rfl)).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, setsTcpClock, said, shownBy, polls] using clock
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
    (by simp [Step.noPoll, said, shownBy]) onDevice.1
    (by simp [said, shownBy]) (by simp [said, shownBy])
    (by simp [Step.givesNothing, said, shownBy])
  exact program

end StackAccept
