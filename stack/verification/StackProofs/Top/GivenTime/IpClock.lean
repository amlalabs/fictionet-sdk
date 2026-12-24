import StackProofs.Top.GivenTime.IpSettings
import StackProofs.Top.Glue.PollNetTraceIpSteps
import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollNetTraceStart

/-! # The time the stack gives IP

IP counts its deadlines from the time it is given: a reassembly ends 60 seconds after its first
fragment (RFC 8200 section 4.5), a learned path MTU is kept for a time (RFC 8201 section 4). So
the time must not go back. A program may pass any time to a poll, an earlier one too.

On Linux a program passes no time. The kernel reads its own monotonic clock, which does not go
back. Here the program is that clock, so an earlier time is no time at all: the network keeps the
latest one it was given, and refuses nothing. The code says the same (`Stack::advance_clock`).

`MeetsIpClock`: in every run of a program's calls, from the constructors on, each call of IP that a
public call makes is given the latest time, in milliseconds, of those the program gave the
constructor and the polls up to then, that public call included. A setting is one call in that list,
the stack's own function at the stack's clock; `PassesClock` says that it hands IP that clock.
`poll_at` and `poll_delay` only ask, so the time given to them does not count. `never_back` reads it as the plain fact: the times
IP gets, in order, never go down. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The time a call gives the network. A setting, a send or a read gives none. -/
def givenTime {p : PublicProfile} {before after : p.State} : PublicCall p before after → Option time.Instant
  | .poll timestamp .. | .pollIngressSingle timestamp .. | .pollEgress timestamp .. | .pollMaintenance timestamp .. =>
    some timestamp
  | _ => none

/-- Whole milliseconds, which IP counts in. A time before zero counts as zero. -/
def wholeMillis (at_ : time.Instant) : Nat := (at_.micros.val / 1000).toNat

/-- The clock after a call: the later of the clock and the time given. -/
def laterOf (clock : Nat) : Option time.Instant → Nat
  | none => clock
  | some at_ => max clock (wholeMillis at_)

/-- The public calls made so far, the last one first. -/
abbrev Past (p : PublicProfile) : Type := List (Σ before after : p.State, PublicCall p before after)

/-- The clock after those calls, on a network built at `begun`. -/
def clockAfter {p : PublicProfile} (begun : time.Instant) : Past p → Nat
  | [] => wholeMillis begun
  | ⟨_, _, call⟩ :: past => laterOf (clockAfter begun past) (givenTime call)

/-- Which calls of IP a stack makes in a public call, in order, each with the time it was given, and
its two settings that hand IP a time. -/
structure IpCaller extends Setters where
  calls : ∀ {p : PublicProfile} (_begun : time.Instant) (_past : Past p) {before after : p.State},
    PublicCall p before after → List (IpCallAt p.R p.MB) → Prop

/-- The stack that ships. `PublicCall.IpSteps` follows the native code, and has one list a call. -/
def shippedCaller : IpCaller where
  toSetters := shippedSetters
  calls _ _ _ _ call made := ∃ steps, call.IpSteps steps ∧ made = ipCallsOf steps

/-- What is asked of one public call, made after those of `past`. -/
structure IpClockAt (stack : IpCaller) {p : PublicProfile} (begun : time.Instant) (past : Past p)
    {before after : p.State} (call : PublicCall p before after) : Prop where
  /-- The calls it makes of IP are known. -/
  listed : ∃ made, stack.calls begun past call made
  /-- They are all of them: native calls, with those times, that take IP from its state before the
  public call to its state after it. -/
  ran : ∀ made, stack.calls begun past call made →
    IpCallsRan made before.ifaceState.stack.ip after.ifaceState.stack.ip
  /-- Each is given the latest time the program gave. -/
  timed : ∀ made, stack.calls begun past call made →
    ∀ one ∈ made, one.now.val = clockAfter begun (⟨_, _, call⟩ :: past)
  /-- So does the stack's own clock, which every later call passes on. `udp_max_sizes` does too: it
  asks IP for the longest datagram, a read that is no step and is not listed. -/
  kept : after.ifaceState.stack.last_now.val = clockAfter begun (⟨_, _, call⟩ :: past)

/-- The same of each call of a run. -/
def IpClockThrough (stack : IpCaller) {p : PublicProfile} (begun : time.Instant) :
    Past p → {before after : p.State} → PublicTrace p before after → Prop
  | _, _, _, .nil _ => True
  | past, _, _, .cons call rest =>
    IpClockAt stack begun past call ∧ IpClockThrough stack begun (⟨_, _, call⟩ :: past) rest

/-- **The statement**, for every device, memory and size a network can have, and every run. -/
def MeetsIpClock (stack : IpCaller) : Prop :=
  PassesClock stack.toSetters ∧
    ∀ (p : PublicProfile) (fresh last : p.State) (start : PublicNetStart p fresh) (run : PublicTrace p fresh last),
      IpClockThrough stack start.now [] run

/-- The times IP is given in a run, in order. -/
inductive IpTimes (stack : IpCaller) {p : PublicProfile} (begun : time.Instant) :
    Past p → {before after : p.State} → PublicTrace p before after → List Nat → Prop
  | nil (past : Past p) (state : p.State) : IpTimes stack begun past (.nil state) []
  | cons {past : Past p} {before middle after : p.State} {call : PublicCall p before middle}
      {rest : PublicTrace p middle after} {made : List (IpCallAt p.R p.MB)} {times : List Nat}
      (first : stack.calls begun past call made) (then_ : IpTimes stack begun (⟨_, _, call⟩ :: past) rest times) :
      IpTimes stack begun past (.cons call rest) (made.map (·.now.val) ++ times)

theorem le_laterOf (clock : Nat) (given : Option time.Instant) : clock ≤ laterOf clock given := by
  cases given with
  | none => exact Nat.le_refl _
  | some => exact Nat.le_max_left ..

/-- From a clock on, no time is before it, and none is before the one it follows. -/
theorem IpClockThrough.times {stack : IpCaller} {p : PublicProfile} {begun : time.Instant} {past : Past p}
    {before after : p.State} {run : PublicTrace p before after} {times : List Nat}
    (given : IpTimes stack begun past run times) (held : IpClockThrough stack begun past run) :
    (clockAfter begun past :: times).Pairwise (· ≤ ·) := by
  induction given with
  | nil => exact List.pairwise_singleton ..
  | @cons past _ _ _ call _ made times first _ ih =>
    obtain ⟨here, later⟩ := held
    have rest := List.pairwise_cons.mp (ih later)
    have grown : clockAfter begun past ≤ clockAfter begun (⟨_, _, call⟩ :: past) := le_laterOf ..
    have same : ∀ t ∈ made.map (·.now.val), t = clockAfter begun (⟨_, _, call⟩ :: past) := by
      intro t among
      obtain ⟨one, one_, rfl⟩ := List.mem_map.mp among
      exact here.timed _ first one one_
    refine List.pairwise_cons.mpr ⟨fun t among => ?_, List.pairwise_append.mpr ⟨?_, rest.2, fun a ha b hb => ?_⟩⟩
    · rcases List.mem_append.mp among with among | among
      · exact same t among ▸ grown
      · exact grown.trans (rest.1 t among)
    · exact List.pairwise_iff_forall_sublist.mpr fun {a b} pair =>
        le_of_eq ((same a (pair.subset (by simp))).trans (same b (pair.subset (by simp))).symm)
    · exact same a ha ▸ rest.1 b hb

/-- **The times never go back**: none is before the one IP was given last, or before the time the
network was built with. -/
theorem MeetsIpClock.never_back {stack : IpCaller} (meets : MeetsIpClock stack) {p : PublicProfile}
    {fresh last : p.State} (start : PublicNetStart p fresh) (run : PublicTrace p fresh last)
    {times : List Nat} (given : IpTimes stack start.now [] run times) :
    (wholeMillis start.now :: times).Pairwise (· ≤ ·) :=
  (meets.2 p fresh last start run).times given

end StackAccept
