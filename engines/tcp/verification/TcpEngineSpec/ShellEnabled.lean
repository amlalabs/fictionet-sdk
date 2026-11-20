import TcpEngineSpec.ShellSound

/-!
The machine takes input whenever it says it has room (Fable's completion
plan, round 1B's two examples): every part of a step exists. The clock
part polls at most `polls` times; the settle's sends end because each one
moves SND.NXT, which stays below the limit while the engine's own work has
room (`Engine.Spent`); its deliveries end because each one shortens the
ready text or gives the end of the stream once.

`takeBelow_enabled` and `takeAbove_enabled`: from any state of the
invariant with room, a step at any time takes an offered input. The two
examples follow: capacities at `Sized`'s least values take an input from
the start; and a machine with no room takes nothing, and after its outputs
are pulled takes the input.
-/

namespace TcpSpec

open Machines Aeneas.Std

/-! ## The clock part exists -/

theorem nextDeadline_cases (t : Tcb) :
    (nextDeadline t = none ∧ deadlines t = []) ∨
      ∃ d, nextDeadline t = some d ∧ ∀ d' ∈ deadlines t, d ≤ d' := by
  obtain ⟨m, eq, facts⟩ := nextDeadline_fold (deadlines t) none
  unfold nextDeadline
  rw [eq]
  by_cases empty : deadlines t = []
  · exact Or.inl ⟨by simp [empty], empty⟩
  · simp only [empty, ↓reduceIte]
    exact Or.inr ⟨m, rfl, (facts empty).1⟩

theorem clock_exists (k : Reserve) (c : Choice) (n : Nat) (s : Engine) (target : Tick) :
    ∃ did e, Clock k c n s target did e := by
  induction n generalizing s with
  | zero => exact ⟨false, s, .out⟩
  | succ n ih =>
    rcases nextDeadline_cases s.tcb with ⟨-, empty⟩ | ⟨d, next, least⟩
    · exact ⟨false, _, .rest (by simp [empty])⟩
    · by_cases due : d ≤ target
      · by_cases room : s.WorkRoom k
        · obtain ⟨did, e, more⟩ := ih (enqueue s (step s.tcb c target .poll))
          exact ⟨true, e, .service next due room more⟩
        · exact ⟨false, s, .stall next due room⟩
      · exact ⟨false, _, .rest (fun d' m => Nat.lt_of_lt_of_le (Nat.lt_of_not_le due) (least d' m))⟩

/-! ## The settle's sends end -/

theorem sends_exists_below (k : Reserve) (c : Choice) :
    ∀ n (s : Engine), ((horizon : Int) - s.tcb.sndNext).toNat = n → ∃ s', Sends k c s s' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn
    by_cases go : s.WorkRoom k ∧ ownWould s.tcb c
    · by_cases grew : s.tcb.sndNext <
          (enqueue s (step s.tcb c s.tcb.now (.dispatch (ownCount s.tcb c)))).tcb.sndNext
      · have notSpent := go.1.1
        unfold Engine.Spent at notSpent
        simp only [not_or, not_le] at notSpent
        have lt := notSpent.1
        have dec : ((horizon : Int) - (enqueue s (step s.tcb c s.tcb.now
            (.dispatch (ownCount s.tcb c)))).tcb.sndNext).toNat < n := by
          rw [← hn]
          unfold horizon at lt ⊢
          omega
        obtain ⟨s', more⟩ := ih _ dec _ rfl
        exact ⟨s', .grew go.1 go.2 grew more⟩
      · exact ⟨_, .flat go.1 go.2 grew⟩
    · exact ⟨s, .stop go⟩

theorem sends_exists (k : Reserve) (c : Choice) (s : Engine) : ∃ s', Sends k c s s' :=
  sends_exists_below k c _ s rfl

/-! ## The settle's deliveries end -/

theorem finishEffects_ready (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.ready = t.ready ∧
      (finishEffects before t effects).1.endSent = t.endSent := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.ready = t.ready ∧ acc.1.endSent = t.endSent)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact ⟨rfl, rfl⟩

theorem finalize_ready (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) :
    (finalize before c refresh after effects).1.ready = after.ready ∧
      (finalize before c refresh after effects).1.endSent = after.endSent := by
  unfold finalize
  dsimp only
  exact finishEffects_ready before _ _

/-- What a delivery uses up: twice the ready text, and one for the end of
the stream not yet given. -/
def deliverMeasure (t : Tcb) : Nat := 2 * t.ready.length + (if t.endSent then 0 else 1)

theorem deliver_measure (t : Tcb) (d : Deliverable t) :
    deliverMeasure (deliver t).1 < deliverMeasure t := by
  unfold deliver deliverMeasure
  dsimp only
  split
  · rename_i zero
    split
    · rename_i fin
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at fin
      simp [fin.2]
    · rename_i fin
      exfalso
      rcases d with ⟨ready, limit⟩ | ⟨peer, empty, sent⟩
      · have : 0 < t.ready.length := List.length_pos_iff.mpr ready
        omega
      · simp [peer, empty, sent] at fin
  · rename_i nonzero
    simp only [List.length_drop]
    have : t.ready.length ≠ 0 := by
      intro h
      apply nonzero
      omega
    split <;> omega

theorem step_deliver_measure (t : Tcb) (c : Choice) (d : Deliverable t) :
    deliverMeasure (step t c t.now .deliver).1 < deliverMeasure t := by
  have frame := finalize_ready (advance t t.now) c false (deliver (advance t t.now)).1
    (deliver (advance t t.now)).2
  have core : step t c t.now .deliver = finalize (advance t t.now) c false
      (deliver (advance t t.now)).1 (deliver (advance t t.now)).2 := rfl
  have m := deliver_measure t d
  rw [advance_self] at frame core
  rw [core]
  unfold deliverMeasure at m ⊢
  rw [frame.1, frame.2]
  exact m

theorem delivers_exists_below (k : Reserve) (c : Choice) (off : c.reopenTimeWait = false) :
    ∀ n (s : Engine), s.previousTimeWait = none → deliverMeasure s.tcb = n →
      ∃ s', Delivers k c s s' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s clear hn
    by_cases go : Deliverable s.tcb ∧ s.WorkRoom k
    · have tcb := enqueue_tcb_clear s (step s.tcb c s.tcb.now .deliver) clear
      have lt := step_deliver_measure s.tcb c go.1
      have dec : deliverMeasure (enqueue s (step s.tcb c s.tcb.now .deliver)).tcb < n := by
        rw [tcb, ← hn]
        exact lt
      obtain ⟨s', more⟩ := ih _ dec _ (enqueue_noReopen s c _ _ clear off) rfl
      exact ⟨s', .deliver go.1 go.2 more⟩
    · exact ⟨s, .stop go⟩

/-! ## A settle exists -/

theorem settle_exists {P : SocketPair} {L : UInt64} (s : Shell)
    (off : s.choice.reopenTimeWait = false) (h : Mid P L s.choice s.engine)
    (st : EStamp s.engine) :
    ∃ s', Settle engineReserve s s' := by
  classical
  have first : (Mid P L s.choice (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) ∧ (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine).tcb.Clear) ∧ EStamp (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) := by
    split
    · have m := h.endBatch off
      exact ⟨m, st.queue m.1.fits⟩
    · rename_i b
      exact ⟨⟨h, h.batched.clear (by simpa using b)⟩, st⟩
  unfold Settle
  dsimp only
  generalize (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) = e₁ at first ⊢
  have sent : ∃ e₂, (if e₁.tcb.quietUntil.any (fun d => decide (e₁.tcb.now < d)) = true then
      e₂ = e₁ else Sends engineReserve s.choice e₁ e₂) ∧ Mid P L s.choice e₂ := by
    split
    · exact ⟨e₁, rfl, first.1.1⟩
    · obtain ⟨e₂, sends⟩ := sends_exists engineReserve s.choice e₁
      exact ⟨e₂, sends, (sends.mid off first.1.1 first.1.2 first.2).1.1⟩
  obtain ⟨e₂, sends, m₂⟩ := sent
  obtain ⟨e₃, delivers⟩ := delivers_exists_below engineReserve s.choice off _ e₂ m₂.clear rfl
  exact ⟨⟨e₃, s.choice, decide (¬ e₃.WorkRoom engineReserve ∧
      (e₃.tcb.unsent ≠ [] ∨ finReady e₃.tcb = true ∨ Deliverable e₃.tcb)), s.trace⟩,
    e₂, e₃, sends, delivers, rfl, rfl, rfl, by simp⟩

/-! ## Input is taken whenever there is room -/

/-- A step that offers one input from IP to a machine with room takes it,
at any time the caller gives. -/
theorem takeBelow_enabled (src : IssSource) {start s : Shell}
    (inv : (shell src engineReserve start).Inv s) (room : (shell src engineReserve start).roomBelow s)
    (now : U64) (x : Below) :
    ∃ did s', (shell src engineReserve start).takeBelow s now [x] did s' := by
  obtain ⟨mid, clear, off⟩ := inv_mid inv
  have st := inv_stamp inv
  obtain ⟨ticked, e₁, clock⟩ := clock_exists engineReserve s.choice engineReserve.polls s.engine
    (target s.engine.tcb.now now.val)
  obtain ⟨m₁, -⟩ := clock.mid off mid clear st
  have st₁ := clock.stamp off mid clear st
  let iss := (src.forPair e₁.pair).at e₁.tcb.now % 2 ^ 32 + 2 ^ 32
  have fresh : (x.event iss).freshIss (src.forPair e₁.pair) e₁.tcb.now := by
    cases x <;> simp [Below.event, Event.freshIss, iss, wireSeq, modulus,
      SerialArithmetic.modulus, SerialArithmetic.tcpBits]
  have cycle : (x.event iss).IssInCycle := by
    have lo := Int.emod_nonneg ((src.forPair e₁.pair).at e₁.tcb.now) (by norm_num : (2 : Int) ^ 32 ≠ 0)
    have hi := Int.emod_lt_of_pos ((src.forPair e₁.pair).at e₁.tcb.now) (by norm_num : (0 : Int) < 2 ^ 32)
    cases x <;> simp only [Below.event, Event.IssInCycle]
    dsimp [iss]
    omega
  obtain ⟨a', take⟩ : ∃ a', TakeBelow src s.choice e₁ x a' := ⟨_, iss, fresh, cycle, rfl⟩
  have near := (clock.within off mid clear st
    ((Engine.within_of_live room.1).mono (by norm_num))).mono (show 1 ≤ 2 by norm_num)
  have words := (clock.words off mid clear st
    ((Engine.wordsWithin_of_live room.1 mid.carried).mono (by norm_num))).mono
      (show 1 ≤ 2 by norm_num)
  have free := clock_keeps_room mid.clear off room.2 clock
  have m₂ := take.mid off m₁ near words free st₁
  obtain ⟨s₁, settle⟩ := settle_exists { s with engine := a' } off m₂ (take.stamp off m₁ free st₁)
  refine ⟨true, { s₁ with trace := { s.trace with below := s.trace.below ++ [x] } }, s₁,
    ⟨ticked, e₁, a', clock, ⟨room, a', take, .nil⟩, fun _ => ⟨rfl, settle⟩,
      fun ran => absurd (Or.inr (Or.inl (List.cons_ne_nil _ _))) ran⟩, rfl⟩

/-- The same for a command. -/
theorem takeAbove_enabled (src : IssSource) {start s : Shell}
    (inv : (shell src engineReserve start).Inv s) (room : (shell src engineReserve start).roomAbove s)
    (now : U64) (x : Command) :
    ∃ did s', (shell src engineReserve start).takeAbove s now [x] did s' := by
  obtain ⟨mid, clear, off⟩ := inv_mid inv
  have st := inv_stamp inv
  obtain ⟨ticked, e₁, clock⟩ := clock_exists engineReserve s.choice engineReserve.polls s.engine
    (target s.engine.tcb.now now.val)
  obtain ⟨m₁, c₁⟩ := clock.mid off mid clear st
  have st₁ := clock.stamp off mid clear st
  let iss := (src.forPair e₁.pair).at e₁.tcb.now % 2 ^ 32 + 2 ^ 32
  have fresh : (x.event iss).freshIss (src.forPair e₁.pair) e₁.tcb.now := by
    cases x <;> simp [Command.event, Event.freshIss, iss, wireSeq, modulus,
      SerialArithmetic.modulus, SerialArithmetic.tcpBits]
  have cycle : (x.event iss).IssInCycle := by
    have lo := Int.emod_nonneg ((src.forPair e₁.pair).at e₁.tcb.now) (by norm_num : (2 : Int) ^ 32 ≠ 0)
    have hi := Int.emod_lt_of_pos ((src.forPair e₁.pair).at e₁.tcb.now) (by norm_num : (0 : Int) < 2 ^ 32)
    cases x <;> simp only [Command.event, Event.IssInCycle] <;> dsimp [iss] <;> omega
  obtain ⟨a', take⟩ : ∃ a', TakeAbove src s.choice e₁ x a' := ⟨_, iss, fresh, cycle, rfl⟩
  have near := (clock.within off mid clear st
    ((Engine.within_of_live room.1).mono (by norm_num))).mono (show 1 ≤ 2 by norm_num)
  have words := (clock.words off mid clear st
    ((Engine.wordsWithin_of_live room.1 mid.carried).mono (by norm_num))).mono
      (show 1 ≤ 2 by norm_num)
  have free := clock_keeps_room mid.clear off room.2.2 clock
  have m₂ := (take.mid off m₁ c₁ near words free st₁).1
  obtain ⟨s₁, settle⟩ := settle_exists { s with engine := a' } off m₂ (take.stamp m₁ free st₁)
  refine ⟨true, { s₁ with trace := { s.trace with above := s.trace.above ++ [x] } }, s₁,
    ⟨ticked, e₁, a', clock, ⟨room, a', take, .nil⟩, fun _ => ⟨rfl, settle⟩,
      fun ran => absurd (Or.inr (Or.inl (List.cons_ne_nil _ _))) ran⟩, rfl⟩

/-- Without room, a step takes no input. -/
theorem takeBelow_needs_room {src : IssSource} {start s s' : Shell} {now : U64} {x : Below}
    {xs : List Below} {did : Bool} (full : ¬ (shell src engineReserve start).roomBelow s)
    (h : (shell src engineReserve start).takeBelow s now (x :: xs) did s') : False := by
  obtain ⟨_, ⟨_, _, _, _, ⟨room, _⟩, _⟩, _⟩ := h
  exact full room

/-- Without room, a step takes no command. -/
theorem takeAbove_needs_room {src : IssSource} {start s s' : Shell} {now : U64} {x : Command}
    {ws : List Command} {did : Bool} (full : ¬ (shell src engineReserve start).roomAbove s)
    (h : (shell src engineReserve start).takeAbove s now (x :: ws) did s') : False := by
  obtain ⟨_, ⟨_, _, _, _, ⟨room, _⟩, _⟩, _⟩ := h
  exact full room

/-! ## Pulling every output -/

/-- Pulling the application's results one by one gives them all, in order. -/
theorem pull_up (s : Shell) :
    Gives upOut.give s s.engine.userQueue
      { s with engine := { s.engine with userQueue := [] },
               trace := { s.trace with up := s.trace.up ++ s.engine.userQueue } } := by
  obtain ⟨e, c, owed, tr⟩ := s
  obtain ⟨pair, tcb, ipq, uq, prev, ic, uc, br⟩ := e
  induction uq generalizing tr with
  | nil => simpa using Gives.nil _
  | cons u us ih =>
    refine Gives.some ⟨rfl, rfl⟩ ?_
    simpa using ih { tr with up := tr.up ++ [u] }

/-- Pulling the requests for IP one by one gives them all, in order. -/
theorem pull_down (s : Shell) :
    Gives downOut.give s s.engine.ipQueue
      { s with engine := { s.engine with ipQueue := [] },
               trace := { s.trace with down := s.trace.down ++ s.engine.ipQueue } } := by
  obtain ⟨e, c, owed, tr⟩ := s
  obtain ⟨pair, tcb, ipq, uq, prev, ic, uc, br⟩ := e
  induction ipq generalizing tr with
  | nil => simpa using Gives.nil _
  | cons o os ih =>
    refine Gives.some ⟨rfl, rfl⟩ ?_
    simpa using ih { tr with down := tr.down ++ [o] }

/-- Round 1B's second example, for any state: a machine with no room for
input, not spent, takes no input; after a neighbor pulls every output it
has room again, and a step takes the input. `ShellWitness.full_run` reaches
such a state from a start that satisfies `init` and states the same for
commands; `ShellWitness.least_takes` is the first example. -/
example (src : IssSource) (start s : Shell) (inv : (shell src engineReserve start).Inv s)
    (full : ¬ (shell src engineReserve start).roomBelow s) (fresh : ¬ s.engine.Spent)
    (now : U64) (x : Below) :
    (∀ did s', ¬ (shell src engineReserve start).takeBelow s now [x] did s') ∧
      ∃ s₁ s₂, Gives (shell src engineReserve start).up.give s s.engine.userQueue s₁ ∧
        Gives (shell src engineReserve start).down.give s₁ s.engine.ipQueue s₂ ∧
        ∃ did s₃, (shell src engineReserve start).takeBelow s₂ now [x] did s₃ := by
  refine ⟨fun did s' h => takeBelow_needs_room full h, _, _, pull_up s, pull_down _, ?_⟩
  have laws := shell_laws src start
  have inv₁ := (laws.givesUp (pull_up s)).2 inv
  have inv₂ := (laws.givesDown (pull_down _)).2 inv₁
  obtain ⟨-, -, sized, -, -, -, batch, deferred, -⟩ := inv
  refine takeBelow_enabled src inv₂ ⟨fresh, ?_⟩ now x
  exact drained_room s.engine sized ⟨batch, deferred⟩

#print axioms takeBelow_enabled
#print axioms takeAbove_enabled

end TcpSpec
