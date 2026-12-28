import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Top.GivenTime.IpClock
import StackProofs.Top.Glue.PollNetTraceIpClockedPolls
import StackProofs.Top.Glue.PollNetTraceIpPollsRan
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicConfigureReachedFields
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNativePublicConfigure
import StackProofs.Top.Glue.PollPublicSetsStack
import StackProofs.Top.Glue.PollPublicWakeReads
import StackProofs.Effect.Facade.Clock

/-! # What one public call does to the clock

At a state a program can reach, a poll moves the stack's clock to the later of the clock and the time
it was given, and gives every call of IP that clock. No other call moves the clock, and one that calls
IP gives it the clock as it is. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The milliseconds the native clock reads in a time are the whole milliseconds of it. -/
theorem microsToMsVal_whole (at_ : time.Instant) : microsToMsVal at_.micros = wholeMillis at_ := by
  unfold microsToMsVal wholeMillis
  split <;> omega

variable {p : PublicProfile}

/-- The clock a poll's first step leaves: the later of the clock and the time given. -/
private theorem poll_clock {before timed : p.Iface} {m : PublicModel p} (reached : PublicLowerReached p before m)
    {timestamp eff : time.Instant} (advance : iface.InterfaceOf.advance_time before timestamp = ok (eff, timed)) :
    timed.stack.last_now.val = max before.stack.last_now.val (wholeMillis timestamp) := by
  rw [← microsToMsVal_whole]
  exact ((maintenanceClock_iff.mp ⟨eff, advance⟩).times reached.maxTime reached.timeRead).1

/-- Two reached interfaces with the same time have the same clock. -/
private theorem same_clock {before after : p.Iface} {m next : PublicModel p} (reached : PublicLowerReached p before m)
    (reached' : PublicLowerReached p after next) (now : after.now = before.now) :
    after.stack.last_now = before.stack.last_now := by
  have read := reached'.timeRead
  rw [now] at read
  exact Library.ok_inj (read.symm.trans reached.timeRead)

private theorem no_steps {steps : List (IpStepMade p.R p.MB p.TransportTurn)} (none_ : steps = []) (tick : Nat) :
    ∀ one ∈ ipCallsOf steps, one.now.val = tick := by
  subst none_
  intro _ here
  simp [ipCallsOf] at here

/-- A public call that is one call of IP gives it the stack's clock. -/
private theorem own_step {steps : List (IpStepMade p.R p.MB p.TransportTurn)} {op : IpOp} {before after : Stack p.R p.MB}
    (made : steps = [⟨.own, [stackCall op before after]⟩]) : ∀ one ∈ ipCallsOf steps, one.now.val = before.last_now.val := by
  subst made
  intro one here
  simp only [ipCallsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at here
  rw [here]; rfl

/-- **One public call, at a reached state**: every call of IP it lists is given the later of the stack's
clock and the time the call gave, and the stack it leaves has that clock. -/
theorem call_clock {before after : p.State} (call : PublicCall p before after) {m next : PublicModel p}
    (reached : PublicReached p before m) (reached' : PublicReached p after next) :
    (∀ steps, call.IpSteps steps → ∀ one ∈ ipCallsOf steps,
      one.now.val = laterOf before.ifaceState.stack.last_now.val (givenTime call)) ∧
    after.ifaceState.stack.last_now.val = laterOf before.ifaceState.stack.last_now.val (givenTime call) := by
  have ready := reached.lower.ready
  have sets := call.sets_stack
  cases call with
  | poll timestamp answer next ran =>
    obtain ⟨_, listed, _⟩ := poll_steps ran
    refine ⟨fun steps made one here => ?_, ?_⟩
    · obtain ⟨eff, timed, advance, calls, _⟩ := PollSteps.clocked made ready
      exact (congrArg (·.val) (calls one here)).trans (poll_clock reached.lower advance)
    · obtain ⟨eff, timed, advance, _, final⟩ := PollSteps.clocked listed ready
      exact (congrArg (·.val) (final answer _ ran)).trans (poll_clock reached.lower advance)
  | pollEgress timestamp answer next ran =>
    obtain ⟨_, listed, _⟩ := poll_egress_steps ran
    refine ⟨fun steps made one here => ?_, ?_⟩
    · obtain ⟨eff, timed, advance, calls, _⟩ := PollEgressSteps.clocked made ready
      exact (congrArg (·.val) (calls one here)).trans (poll_clock reached.lower advance)
    · obtain ⟨eff, timed, advance, _, final⟩ := PollEgressSteps.clocked listed ready
      exact (congrArg (·.val) (final answer _ ran)).trans (poll_clock reached.lower advance)
  | pollIngressSingle timestamp answer next ran =>
    obtain ⟨_, listed, _⟩ := poll_ingress_single_steps ran
    refine ⟨fun steps made one here => ?_, ?_⟩
    · obtain ⟨eff, timed, advance, calls, _⟩ := PollIngressSingleSteps.clocked made ready
      exact (congrArg (·.val) (calls one here)).trans (poll_clock reached.lower advance)
    · obtain ⟨eff, timed, advance, _, final⟩ := PollIngressSingleSteps.clocked listed ready
      exact (congrArg (·.val) (final answer _ ran)).trans (poll_clock reached.lower advance)
  | pollMaintenance timestamp next nextSockets ran =>
    obtain ⟨_, listed, _⟩ := poll_maintenance_steps (p := p) ran
    refine ⟨fun steps made one here => ?_, ?_⟩
    · obtain ⟨eff, timed, advance, calls, _⟩ := PollMaintenanceSteps.clocked made ready
      exact (congrArg (·.val) (calls one here)).trans (poll_clock reached.lower advance)
    · obtain ⟨eff, timed, advance, _, final⟩ := PollMaintenanceSteps.clocked listed ready
      exact (congrArg (·.val) (final _ _ _ ran)).trans (poll_clock reached.lower advance)
  | pollAt timestamp answer next ran =>
    obtain ⟨_, rfl⟩ := PollAtRead.of_run ran
    exact ⟨fun steps made => no_steps made _, rfl⟩
  | pollDelay timestamp answer next ran =>
    obtain ⟨_, rfl⟩ := PollDelayRead.of_run ran
    exact ⟨fun steps made => no_steps made _, rfl⟩
  | setRoutes routes answer next ran =>
    exact ⟨fun steps made => no_steps made _, congrArg (·.last_now.val) (set_routes_frame ran).1⟩
  | setIpAddrs cidrs answer next _ ran =>
    have clock : next.stack.last_now = before.ifaceState.stack.last_now := by
      rcases set_ip_addrs_made (StackEffect.set_ip_addrs_ran ran).1 with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, mid, _, _, _, _, ⟨_, rfl, rfl⟩ | ⟨_, configured⟩, rfl⟩
      · rfl
      · rfl
      · have fields := (native_interface_configure_of_run configured).reached_fields ready
          ⟨reached.lower.maxTime, reached.lower.timeRead, ready.linkDue⟩ reached.lower.installed
        rw [← fields.clock]
        split <;> rfl
    refine ⟨fun steps made => ?_, congrArg (·.val) clock⟩
    rcases made with ⟨_, none_⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, none_⟩ | ⟨_, own⟩⟩
    · exact no_steps none_ _
    · exact no_steps none_ _
    · exact own_step own
  | setAnyIp _ _ _ ran =>
    have now := congrArg (·.now) (StackEffect.set_any_ip_ran ran).2.1
    exact ⟨fun steps made => own_step made, congrArg (·.val) (same_clock reached.lower reached'.lower now)⟩
  | setReassemblyTimeout | joinGroup4 | joinGroup6 | leaveGroup4 | leaveGroup6 | learnNeighbour4 =>
    exact ⟨fun steps made => own_step made,
      congrArg (·.val) (same_clock reached.lower reached'.lower (congrArg (·.now) sets))⟩
  | setReceiveLimit | setHardwareAddr =>
    exact ⟨fun steps made => no_steps made _,
      congrArg (·.val) (same_clock reached.lower reached'.lower (congrArg (·.now) sets))⟩
  | connect _ _ _ _ _ _ _ ran =>
    exact ⟨fun steps made => no_steps made _, congrArg (·.val)
      (same_clock reached.lower reached'.lower (congrArg (·.now) (StackEffect.tcpSockets_connect_frame ran)))⟩
  | _ => exact ⟨fun steps made => no_steps made _, congrArg (·.val) (same_clock reached.lower reached'.lower rfl)⟩

#print axioms call_clock

end StackAccept
