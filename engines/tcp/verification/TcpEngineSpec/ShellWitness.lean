import TcpEngineSpec.ShellEnabled

/-!
Witnesses for the two round 1B examples (Fable's check of round 9, finding 3).

1. `init_least`: for every socket pair there is a start state satisfying the
   machine's `init` whose capacities are `Sized`'s least values
   (`batchReserve + 24` toward IP, 24 toward the application), built from
   the default settings (`initial_default_valid`).
2. `full_run`: from that start, one machine step that takes the command
   `setNagle false` (RFC 9293 section 3.7.4, Nagle off) queues its result
   for the application and leaves a reachable state that has no room for
   input and is not spent.

The two examples are then stated over these states, so neither rests on a
hypothesis without a witness. `start_takes` and `start_takes_above` keep
the universal form: every start satisfying `init` takes its first input
and its first command.
-/

namespace TcpSpec

open Machines Aeneas.Std

/-- The start state at `Sized`'s least capacities, default settings. -/
def leastStart (pair : SocketPair) : Shell where
  engine := { pair, tcb := initial {}, ipCapacity := 16 + 24, userCapacity := 24 }
  choice := {}

theorem leastStart_init (src : IssSource) (pair : SocketPair) :
    (shell src engineReserve (leastStart pair)).init (leastStart pair) := by
  refine ⟨rfl, ⟨{}, false, rfl⟩, initial_default_valid, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
    by norm_num [leastStart, initial], by norm_num [leastStart, initial]⟩
  · intro d h
    cases h
  · show 16 + 8 + 4 * 4 ≤ 16 + 24 ∧ 8 + 4 * 4 ≤ 24
    decide

/-- Finding 3, first fix: `init` is inhabited at the least capacities. -/
theorem init_least (src : IssSource) (pair : SocketPair) :
    ∃ start, (shell src engineReserve start).init start ∧
      start.engine.ipCapacity = start.engine.batchReserve + 24 ∧
      start.engine.userCapacity = 24 :=
  ⟨leastStart pair, leastStart_init src pair, rfl, rfl⟩

/-- Every start satisfying `init` has room for input, from IP and from the
application: its queues are empty, it holds no deferred segment and no
pending batch, and `Sized` leaves the input reserve free. -/
theorem start_room (src : IssSource) (start : Shell)
    (init : (shell src engineReserve start).init start) :
    (shell src engineReserve start).roomBelow start ∧
      (shell src engineReserve start).roomAbove start := by
  have live := (shell_progress src engineReserve start (by decide)).live init
  obtain ⟨_, ⟨cfg, recovery, tcb⟩, _, _, _, sized, ip, user, _⟩ := init
  have deferred : start.engine.tcb.deferredSegments = [] := by rw [tcb]; rfl
  have batch : start.engine.tcb.batchPending = false := by rw [tcb]; rfl
  have room : start.engine.Room engineReserve := by
    unfold Engine.Room Engine.Free
    unfold Engine.Sized at sized
    rw [ip, user, deferred]
    simp only [List.length_nil, engineReserve] at sized ⊢
    omega
  exact ⟨⟨live, room⟩, ⟨live, batch, room⟩⟩

/-- Every start satisfying `init` takes its first input from IP, whatever
the input and the time. -/
theorem start_takes (src : IssSource) (start : Shell)
    (init : (shell src engineReserve start).init start) (now : U64) (x : Below) :
    ∃ did s', (shell src engineReserve start).takeBelow start now [x] did s' :=
  takeBelow_enabled src ((shell_laws src start).inv_init init) (start_room src start init).1 now x

/-- Every start satisfying `init` takes its first command, whatever the
command and the time. -/
theorem start_takes_above (src : IssSource) (start : Shell)
    (init : (shell src engineReserve start).init start) (now : U64) (w : Command) :
    ∃ did s', (shell src engineReserve start).takeAbove start now [w] did s' :=
  takeAbove_enabled src ((shell_laws src start).inv_init init) (start_room src start init).2 now w

/-- Round 1B's first example, at a start that exists: a machine whose
capacities are at `Sized`'s least values takes an input at its start,
whatever the input and time (`init_least` with `start_takes`). -/
theorem least_takes (src : IssSource) (pair : SocketPair) :
    ∃ start, (shell src engineReserve start).init start ∧
      start.engine.ipCapacity = start.engine.batchReserve + 24 ∧
      start.engine.userCapacity = 24 ∧
      ∀ (now : U64) (x : Below), ∃ did s', (shell src engineReserve start).takeBelow start now [x] did s' := by
  obtain ⟨start, init, least⟩ := init_least src pair
  exact ⟨start, init, least.1, least.2, start_takes src start init⟩

/-! ## A reachable state with no room for input, not spent -/

/-- The engine after the clock part of a step at time 0 from the start:
the default TCB has no deadline, so the clock rests at 0. -/
def leastClocked (pair : SocketPair) : Engine :=
  { (leastStart pair).engine with tcb := advance (initial {}) 0 }

/-- The engine after `setNagle false`. -/
def leastNagle (pair : SocketPair) : Engine :=
  enqueue (leastClocked pair)
    (step (leastClocked pair).tcb {} (leastClocked pair).tcb.now ((Command.setNagle false).event 0))

/-- The state after that step (the settle does nothing more). -/
def leastFull (pair : SocketPair) : Shell where
  engine := leastNagle pair
  choice := {}
  owed := false
  trace := ⟨[], [], [.setNagle false], []⟩

theorem leastNagle_userQueue (pair : SocketPair) : (leastNagle pair).userQueue = [.ok] := rfl

theorem leastNagle_ipQueue (pair : SocketPair) : (leastNagle pair).ipQueue = [] := rfl

theorem leastNagle_tcb_batch (pair : SocketPair) : (leastNagle pair).tcb.batchPending = false :=
  rfl

theorem leastNagle_tcb_unsent (pair : SocketPair) : (leastNagle pair).tcb.unsent = [] := rfl

theorem leastNagle_tcb_quiet (pair : SocketPair) : (leastNagle pair).tcb.quietUntil = none := rfl

theorem leastNagle_finReady (pair : SocketPair) : finReady (leastNagle pair).tcb = false := rfl

theorem leastNagle_sending (pair : SocketPair) :
    sending (restarted (leastNagle pair).tcb {}) = false := rfl

theorem leastNagle_deliverable (pair : SocketPair) : ¬ Deliverable (leastNagle pair).tcb := by
  have ready : (leastNagle pair).tcb.ready = [] := rfl
  have fin : (leastNagle pair).tcb.peerFin = false := rfl
  unfold Deliverable
  rw [ready, fin]
  simp

theorem leastNagle_notSpent (pair : SocketPair) : ¬ (leastNagle pair).Spent := by
  unfold Engine.Spent
  have a : (leastNagle pair).tcb.sndNext = (initial {}).sndNext := rfl
  have b : (leastNagle pair).tcb.rcvNext = (initial {}).rcvNext := rfl
  have c : (leastNagle pair).tcb.delivered = (initial {}).delivered := rfl
  have d : (leastNagle pair).tcb.congestion = (initial {}).congestion := rfl
  have e : (leastNagle pair).tcb.probeInterval = (initial {}).probeInterval := rfl
  have f : (leastNagle pair).tcb.outstanding = (initial {}).outstanding := rfl
  rw [a, b, c, d, e, f]
  decide

theorem leastStart_deadlines (pair : SocketPair) :
    deadlines (leastStart pair).engine.tcb = [] := rfl

/-- Finding 3, second fix: a machine step from the least start, taking the
command `setNagle false` at time 0, reaches `leastFull`. -/
theorem least_step (src : IssSource) (pair : SocketPair) :
    (shell src engineReserve (leastStart pair)).takeAbove (leastStart pair) 0#u64
      [.setNagle false] true (leastFull pair) := by
  have live : ¬ (leastStart pair).engine.Spent :=
    (shell_progress src engineReserve (leastStart pair) (by decide)).live (leastStart_init src pair)
  have room : (leastStart pair).engine.Room engineReserve := by
    show [].length + (initial {}).deferredSegments.length + 16 + (8 + 4 * 4) ≤ 16 + 24 ∧
      ([] : List Effect).length + (8 + 4 * 4) ≤ 24
    decide
  have ownStop : ¬ ((leastNagle pair).WorkRoom engineReserve ∧
      ownWould (leastNagle pair).tcb {}) := by
    rintro ⟨-, would | ⟨send, -⟩⟩
    · rw [leastNagle_finReady] at would
      cases would
    · rw [leastNagle_sending] at send
      cases send
  refine ⟨{ leastFull pair with trace := ⟨[], [], [], []⟩ }, ?_, rfl⟩
  have target0 : target (leastStart pair).engine.tcb.now (0#u64 : U64).val = 0 := rfl
  refine ⟨false, leastClocked pair, leastNagle pair, ?_, ?_, ?_, ?_⟩
  · rw [target0]
    exact Clock.rest (by rw [leastStart_deadlines]; intro d h; cases h)
  · exact ⟨⟨live, rfl, room⟩, leastNagle pair, ⟨0, trivial, trivial, rfl⟩, .nil⟩
  · intro _
    refine ⟨rfl, leastNagle pair, leastNagle pair, ?_, .stop ?_, rfl, rfl, rfl, ?_⟩
    · simp only [leastNagle_tcb_batch, leastNagle_tcb_quiet, Bool.false_eq_true, ↓reduceIte,
        Option.any_none]
      exact .stop ownStop
    · rintro ⟨ready, -⟩
      exact leastNagle_deliverable pair ready
    · show false = true ↔ _
      constructor
      · intro h
        cases h
      rintro ⟨-, unsent | fin | ready⟩
      · exact (unsent (leastNagle_tcb_unsent pair)).elim
      · rw [leastNagle_finReady] at fin
        cases fin
      · exact (leastNagle_deliverable pair ready).elim
  · intro ran
    exact absurd (Or.inr (Or.inl (List.cons_ne_nil _ _))) ran

/-- The reached state has no room for input and is not spent. -/
theorem leastFull_full (src : IssSource) (pair : SocketPair) :
    ¬ (shell src engineReserve (leastStart pair)).roomBelow (leastFull pair) ∧
      ¬ (shell src engineReserve (leastStart pair)).roomAbove (leastFull pair) ∧
      ¬ (leastFull pair).engine.Spent := by
  have full : ¬ (leastFull pair).engine.Room engineReserve := by
    intro room
    have user := room.2
    change (leastNagle pair).userQueue.length + _ ≤ 24 at user
    rw [leastNagle_userQueue] at user
    simp [engineReserve] at user
  exact ⟨fun h => full h.2, fun h => full h.2.2, leastNagle_notSpent pair⟩

/-- Round 1B's second example, at a state that exists: from the least
start, one step reaches a state with no room for input that is not spent.
There a step takes no input from IP and no command; after a neighbor pulls
every output, a step takes the input and a step takes the command. -/
theorem full_run (src : IssSource) (pair : SocketPair) :
    ∃ start s, (shell src engineReserve start).init start ∧
      (shell src engineReserve start).Run start s ∧
      ¬ (shell src engineReserve start).roomBelow s ∧
      ¬ (shell src engineReserve start).roomAbove s ∧ ¬ s.engine.Spent ∧
      ∀ (now : U64) (x : Below) (w : Command),
        (∀ did s', ¬ (shell src engineReserve start).takeBelow s now [x] did s') ∧
        (∀ did s', ¬ (shell src engineReserve start).takeAbove s now [w] did s') ∧
        ∃ s₁ s₂, Gives (shell src engineReserve start).up.give s s.engine.userQueue s₁ ∧
          Gives (shell src engineReserve start).down.give s₁ s.engine.ipQueue s₂ ∧
          (∃ did s₃, (shell src engineReserve start).takeBelow s₂ now [x] did s₃) ∧
          (∃ did s₃, (shell src engineReserve start).takeAbove s₂ now [w] did s₃) := by
  have init := leastStart_init src pair
  have run : (shell src engineReserve (leastStart pair)).Run (leastStart pair) (leastFull pair) :=
    .fromAbove (.start _) (least_step src pair)
  obtain ⟨noBelow, noAbove, fresh⟩ := leastFull_full src pair
  have laws := shell_laws src (leastStart pair)
  have inv := laws.run_inv (laws.inv_init init) run
  have inv₂ := (laws.givesDown (pull_down _)).2 ((laws.givesUp (pull_up (leastFull pair))).2 inv)
  obtain ⟨-, -, sized, -, -, -, batch, deferred, -⟩ := inv
  have drained := drained_room (leastFull pair).engine sized ⟨batch, deferred⟩
  exact ⟨leastStart pair, leastFull pair, init, run, noBelow, noAbove, fresh,
    fun now x w => ⟨fun did s' h => takeBelow_needs_room noBelow h,
      fun did s' h => takeAbove_needs_room noAbove h, _, _, pull_up _, pull_down _,
      takeBelow_enabled src inv₂ ⟨fresh, drained⟩ now x,
      takeAbove_enabled src inv₂ ⟨fresh, batch, drained⟩ now w⟩⟩

#print axioms init_least
#print axioms start_takes
#print axioms start_takes_above
#print axioms least_takes
#print axioms full_run

end TcpSpec
