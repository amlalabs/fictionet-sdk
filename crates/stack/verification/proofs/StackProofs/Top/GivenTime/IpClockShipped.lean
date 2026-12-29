import StackProofs.Top.Glue.PollNetStartInterface
import StackProofs.Top.GivenTime.IpClockCall
import StackProofs.Top.GivenTime.IpSettingsShipped
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceStartReached

/-! # The stack that ships gives IP the latest time

`shipped_meets` is `MeetsIpClock shippedCaller`: in every run of public calls from the constructors,
each call of IP is given the latest time the program gave, and the settings hand IP the stack's clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The constructor leaves the stack's clock at the time it was given. -/
private theorem start_clock {fresh : p.State} (start : PublicNetStart p fresh) {m : PublicModel p}
    (reached : PublicReached p fresh m) :
    fresh.ifaceState.stack.last_now.val = clockAfter start.now ([] : Past p) := by
  have facts := iface_new_initial_facts p.driver start.address start.linkSources start.ports start.ipv4Ids
    start.device fresh.dev start.now start.fresh start.ifaceNew
  have now : fresh.ifaceState.now = start.now := (congrArg (·.now) start.iface).trans facts.nowEq
  obtain ⟨ms, read, value, _⟩ := micros_to_ms_spec start.now.micros
  have time := reached.lower.timeRead
  rw [now] at time
  obtain rfl := Library.ok_inj (read.symm.trans time)
  rw [value]
  exact microsToMsVal_whole _

/-- One public call at a reached state whose clock is that of the calls so far. -/
theorem IpClockAt.shipped {begun : time.Instant} {past : Past p} {before after : p.State} (call : PublicCall p before after)
    {m : PublicModel p} (reached : PublicReached p before m)
    (clock : before.ifaceState.stack.last_now.val = clockAfter begun past) :
    IpClockAt shippedCaller begun past call ∧ ∃ next, PublicReached p after next := by
  obtain ⟨next, seen, valid, reached'⟩ := public_call_steps call reached
  obtain ⟨rows, steps_, made⟩ := valid.ipSteps
  obtain ⟨timed, kept⟩ := call_clock call reached reached'
  have later : clockAfter begun (⟨_, _, call⟩ :: past) =
      laterOf before.ifaceState.stack.last_now.val (givenTime call) := by
    rw [clock]; rfl
  refine ⟨{ listed := ⟨_, show ∃ steps, call.IpSteps steps ∧ _ = ipCallsOf steps from ⟨_, steps_, rfl⟩⟩,
            ran := ?_, timed := ?_, kept := kept.trans later.symm }, next, reached'⟩
  · intro made_ listed
    obtain ⟨steps, listed, rfl⟩ : ∃ steps, call.IpSteps steps ∧ made_ = ipCallsOf steps := listed
    obtain rfl := listed.one steps_
    have ran := made.ran.ran
    rw [reached.lower.owed.layer, reached'.lower.owed.layer] at ran
    exact ran
  · intro made_ listed one here
    obtain ⟨steps, listed, rfl⟩ : ∃ steps, call.IpSteps steps ∧ made_ = ipCallsOf steps := listed
    exact (timed steps listed one here).trans later.symm

/-- Every call of a run from a reached state whose clock is that of the calls so far. -/
theorem IpClockThrough.shipped {begun : time.Instant} {before after : p.State} (run : PublicTrace p before after) :
    ∀ {past : Past p} {m : PublicModel p}, PublicReached p before m →
      before.ifaceState.stack.last_now.val = clockAfter begun past → IpClockThrough shippedCaller begun past run := by
  induction run with
  | nil => intro _ _ _ _; exact True.intro
  | cons call rest ih =>
    intro past m reached clock
    obtain ⟨here, next, reached'⟩ := IpClockAt.shipped call reached clock
    exact And.intro here (ih reached' here.kept)

/-- **The stack that ships meets the statement**: in every run of public calls from the constructors,
each call of IP is given the latest time the program gave. -/
theorem shipped_meets : MeetsIpClock shippedCaller := by
  refine And.intro (fun _ => shipped_passes) fun p fresh last start run => ?_
  obtain ⟨m, _, reached⟩ := public_net_constructed_reached start
  exact IpClockThrough.shipped run reached (start_clock start reached)

/-- Under the statement, at a call whose stack has the clock of the calls so far: no call of IP it
makes is given a time before the stack's clock, and each is given the clock the call leaves. -/
theorem IpClockAt.between {stack : IpCaller} {begun : time.Instant} {past : Past p} {before after : p.State}
    {call : PublicCall p before after} (held : IpClockAt stack begun past call)
    (clock : before.ifaceState.stack.last_now.val = clockAfter begun past) {made : List (IpCallAt p.R p.MB)}
    (listed : stack.calls begun past call made) :
    ∀ one ∈ made, before.ifaceState.stack.last_now.val ≤ one.now.val ∧
      one.now.val = after.ifaceState.stack.last_now.val := by
  intro one here
  have given := held.timed made listed one here
  refine ⟨?_, given.trans held.kept.symm⟩
  rw [given, clock]
  exact le_laterOf ..

/-- The same of the stack that ships, at any state a program can reach. -/
theorem shipped_between {before after : p.State} (call : PublicCall p before after) {m : PublicModel p}
    (reached : PublicReached p before m) {steps : List (IpStepMade p.R p.MB p.TransportTurn)} (listed : call.IpSteps steps) :
    ∀ one ∈ ipCallsOf steps, before.ifaceState.stack.last_now.val ≤ one.now.val ∧
      one.now.val = after.ifaceState.stack.last_now.val := by
  obtain ⟨_, _, _, reached'⟩ := public_call_steps call reached
  obtain ⟨timed, kept⟩ := call_clock call reached reached'
  intro one here
  have given := timed steps listed one here
  refine ⟨?_, given.trans kept.symm⟩
  rw [given]
  exact le_laterOf ..

#print axioms shipped_meets
#print axioms shipped_between

end StackAccept
