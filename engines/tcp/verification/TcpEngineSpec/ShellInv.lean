import TcpEngineSpec.Promises
import TcpEngineSpec.WordsStep
import TcpEngineSpec.ShellBounds
import TcpEngineSpec.StepMoves
import TcpEngineSpec.DuplicateAcks
import TcpEngineSpec.CarriedStep

/-!
The machine's invariant is kept by every part of a step (Fable's
completion plan, `shell_laws`'s `inv_take*`). `Mid` is what holds between
the parts of one step: everything `Inv` says except that a batch of
arrivals may be pending, with its deferred segments, while the inputs of a
step are taken (RFC 9293 section 3.10.7.4); the settle ends it. Each part
keeps `Mid`: a poll, send or delivery with room for its own work
(`work_fits`), an input with room for one input (`room_fits`,
`takeBelow_fits`), and the end of a batch, which adds nothing
(`finishBatch_bound`).

The margin is also carried between these parts. Polls read the live test
before each event. The first input reads it before the clock runs, so it
starts within one cycle and ends within two. Later inputs read it again.
Ending a batch moves no position, and the settle's own work reads the live
test before each send or delivery. Three cycles therefore cover every
intermediate state.

The counting words are carried the same way, one event's growth at a time
(`Tcb.WordsWithin`, `step_grows`): each event starts within two events of
the margin a passing live test gives, so `Mid.words` (`Tcb.WordsNear`)
holds after it. The growth reads the flight, which E10 bounds
(`Mid.stepSized`), so the parts of a step take E10 with `Mid`.
-/

namespace TcpSpec

open Machines Aeneas.Std

/-! ## Queueing a result -/

theorem foldl_keeps_mem {α β : Type} (P : β → Prop) (f : β → α → β) (Q : α → Prop)
    (step : ∀ b a, Q a → P b → P (f b a)) (l : List α) (hl : ∀ a ∈ l, Q a) (init : β)
    (start : P init) : P (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact start
  | cons a rest ih =>
    exact ih (fun x m => hl x (List.mem_cons_of_mem _ m)) (f init a)
      (step init a (hl a (List.mem_cons_self ..)) start)

/-- Queueing a result keeps the socket pair; each new request for IP names
it, and a send forbids fragmentation; each new application result is one
of the result's. -/
theorem enqueue_queues (before : Engine) (result : Tcb × List Effect) :
    (enqueue before result).pair = before.pair ∧
      (∀ o ∈ (enqueue before result).ipQueue, o ∈ before.ipQueue ∨ o.Promised before.pair) ∧
      (∀ u ∈ (enqueue before result).userQueue, u ∈ before.userQueue ∨ u ∈ result.2) := by
  unfold enqueue
  dsimp only
  repeat' split
  all_goals
    refine foldl_keeps_mem (fun out : Engine => out.pair = before.pair ∧
        (∀ o ∈ out.ipQueue, o ∈ before.ipQueue ∨ o.Promised before.pair) ∧
        (∀ u ∈ out.userQueue, u ∈ before.userQueue ∨ u ∈ result.2)) _ (fun u => u ∈ result.2)
      ?_ _ (fun _ m => m) _ ⟨rfl, fun o m => Or.inl m, fun u m => Or.inl m⟩
    intro out effect mem kept
    obtain ⟨pair, ip, user⟩ := kept
    cases effect
    all_goals
      dsimp only
      refine ⟨pair, fun o m => ?_, fun u m => ?_⟩
      all_goals
        try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
        first
          | exact ip o m
          | exact user u m
          | (rcases m with m | rfl
             · first | exact ip o m | exact user u m
             · first
                 | exact Or.inr mem
                 | exact Or.inr ⟨rfl, fun p h => by cases h; rfl⟩
                 | exact Or.inr ⟨rfl, fun p h => by cases h⟩)

/-! ## The batch -/

/-- No batch pending and nothing deferred. -/
def Tcb.Clear (t : Tcb) : Prop := t.batchPending = false ∧ t.deferredSegments = []

/-- Segments are deferred only while a batch is pending. -/
def Tcb.Batched (t : Tcb) : Prop := t.batchPending = false → t.deferredSegments = []

theorem Tcb.Clear.batched {t : Tcb} (h : t.Clear) : t.Batched := fun _ => h.2

theorem Tcb.Batched.clear {t : Tcb} (h : t.Batched) (b : t.batchPending = false) : t.Clear :=
  ⟨b, h b⟩

theorem holdAcks_batched (more : Bool) (r : Tcb × List Effect × Bool) :
    (holdAcks more r).1.Batched := by
  cases more with
  | true => intro h; simp [holdAcks] at h
  | false => intro _; rfl

/-- An arrival leaves deferred segments only with a batch pending. -/
theorem step_segment_batched (t : Tcb) (c : Choice) (time : Tick) (a : Arrival) (iss : Int)
    (h : t.Batched) : (step t c time (.segment a iss)).1.Batched := by
  unfold step
  dsimp only
  have fin := finalize_batch (advance t time)
    (if quietBlocked (advance t time) (.segment a iss) = true then (advance t time, [], false)
      else stepCore (advance t time) c (.segment a iss)).1 c
    (if quietBlocked (advance t time) (.segment a iss) = true then (advance t time, [], false)
      else stepCore (advance t time) c (.segment a iss)).2.2
    (if quietBlocked (advance t time) (.segment a iss) = true then (advance t time, [], false)
      else stepCore (advance t time) c (.segment a iss)).2.1
  intro b
  rw [fin.2] at b
  rw [fin.1]
  revert b
  split
  · exact h
  · simp only [stepCore]
    split
    · exact holdAcks_batched _ _
    · exact holdAcks_batched _ _
/-- Ending a batch leaves none pending and nothing deferred. -/
theorem step_finishBatch_clear (t : Tcb) (c : Choice) (time : Tick) :
    (step t c time .finishBatch).1.Clear := by
  have blocked : quietBlocked (advance t time) .finishBatch = false := rfl
  have core : stepCore (advance t time) c .finishBatch =
      holdAcks false (advance t time, [], false) := rfl
  unfold step
  simp only [blocked, Bool.false_eq_true, ↓reduceIte, core]
  rw [Tcb.Clear, (finalize_batch _ _ _ _ _).1, (finalize_batch _ _ _ _ _).2]
  exact ⟨rfl, rfl⟩

/-- Any event but an arrival and the end of a batch keeps a clear TCB
clear. -/
theorem step_other_clear (t : Tcb) (c : Choice) (time : Tick) (e : Event)
    (batch : e ≠ .finishBatch) (arrival : ∀ a iss, e ≠ .segment a iss) (h : t.Clear) :
    (step t c time e).1.Clear := by
  have calm : Tcb.Calm (advance t time) (if quietBlocked (advance t time) e
      then (advance t time, [], false) else stepCore (advance t time) c e).1 := by
    split
    · exact Tcb.Calm.same rfl rfl
    · exact (stepCore_other (advance t time) c e batch arrival).2
  have fin := finalize_batch (advance t time) (if quietBlocked (advance t time) e
      then (advance t time, [], false) else stepCore (advance t time) c e).1 c
    (if quietBlocked (advance t time) e then (advance t time, [], false)
      else stepCore (advance t time) c e).2.2
    (if quietBlocked (advance t time) e then (advance t time, [], false)
      else stepCore (advance t time) c e).2.1
  show (finalize _ _ _ _ _).1.batchPending = false ∧ (finalize _ _ _ _ _).1.deferredSegments = []
  rw [fin.1, fin.2]
  obtain ⟨d, b, -⟩ := calm
  have hb : (advance t time).batchPending = false := h.1
  have hd : (advance t time).deferredSegments = [] := h.2
  rw [hd, List.length_nil] at d
  refine ⟨?_, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp d)⟩
  cases e' : (if quietBlocked (advance t time) e then (advance t time, [], false)
      else stepCore (advance t time) c e).1.batchPending with
  | false => rfl
  | true => rw [e'] at b; rw [b rfl] at hb; cases hb

/-! ## Between the parts of a step -/

/-- What holds between the parts of a step, for socket pair `P`, delivery
limit `L` and choice `c`. A TIME-WAIT TCB saved for reuse (RFC 9293
section 3.6) is held only in SYN-RECEIVED and meets `SavedOk`. The last
three: the machine's buffer limits, which no step writes, and the counting
words near their limit (T0 07:44 ruling 5 (d), 07:48 (B)). -/
structure Mid (P : SocketPair) (L : UInt64) (c : Choice) (e : Engine) : Prop where
  wf : e.Wf
  fits : e.Fits
  sized : e.Sized engineReserve
  allowed : Allowed e.tcb c
  saved : ∀ old, e.previousTimeWait = some old → e.tcb.state = .synReceived ∧ SavedOk L c old
  pair : e.pair = P
  limit : e.tcb.deliveryLimit = L
  down : ∀ o ∈ e.ipQueue, o.Promised P
  up : ∀ u ∈ e.userQueue, u.Promised L
  batched : e.tcb.Batched
  carried : e.tcb.Carried
  limits : PositionLimits e.tcb
  within : e.tcb.Within 3
  sendSize : e.tcb.sendCapacity < 2 ^ 40
  receiveSize : e.tcb.receiveCapacity < 2 ^ 32
  words : e.tcb.WordsNear

/-! ## The saved TIME-WAIT TCB -/

/-- An event other than an arrival. -/
theorem own_notSeg {ev : Event} (own : ev = .poll ∨ (∃ n, ev = .dispatch n) ∨ ev = .deliver) :
    ∀ a iss, ev ≠ .segment a iss := by
  intro a iss h
  rcases own with rfl | ⟨n, rfl⟩ | rfl <;> cases h

/-- The cores' invariants of a TIME-WAIT TCB hold of it restored at any
clock with nothing deferred. -/
theorem restore_carried (old : Tcb) (now : Tick) (tw : old.state = .timeWait) (h : old.Carried) :
    (enterTimeWait { old with now, deferredSegments := [] }).Carried := by
  obtain ⟨opened, unacked, mss, segments, iss, sack, -, scale, -, -, mtu, probe, facts⟩ := h
  obtain ⟨⟨mssWord, text, high⟩, sep, allowance, order, up⟩ := facts
  have holds : holdsSequence old.state = true := by rw [tw]; rfl
  have u : ({ old with now, deferredSegments := [] } : Tcb).SendFacts :=
    ⟨⟨mssWord, ⟨text.1, fun p m => by simp at m⟩, fun _ => high (Or.inl holds)⟩, sep, allowance,
      order, up⟩
  exact ⟨enterTimeWait_opened _, enterTimeWait_unacked _ unacked, mss, segments,
    fun _ => iss holds, ⟨sack.1, fun p m => by simp [enterTimeWait] at m⟩,
    fun p m => by simp [enterTimeWait] at m, scale, enterTimeWait_synText _,
    enterTimeWait_pendingSyn _, mtu, probe, SendFacts.enterTimeWait _ holds u⟩

/-- A saved TIME-WAIT TCB restored at any clock, with nothing deferred,
meets `SavedOk` again: restoring it keeps the invariant's TCB clauses. -/
theorem SavedOk.restore {L : UInt64} {c : Choice} {old : Tcb} (h : SavedOk L c old)
    (now : Tick) : SavedOk L c (enterTimeWait { old with now, deferredSegments := [] }) where
  timeWait := rfl
  allowed := h.allowed
  limit := h.limit
  carried := restore_carried old now h.timeWait h.carried
  limits := ⟨h.limits.base, h.limits.peerWindow⟩
  within := h.within
  sendSize := h.sendSize
  receiveSize := h.receiveSize
  words := h.words

/-- What `Mid` says of the TCB a step leaves, a saved TIME-WAIT TCB
included. -/
theorem Mid.savedOk {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine} (h : Mid P L c e)
    (tw : e.tcb.state = .timeWait) : SavedOk L c e.tcb :=
  ⟨tw, h.allowed, h.limit, h.carried, h.limits, h.within, h.sendSize, h.receiveSize, h.words⟩

/-- Queueing a result keeps the saved TCB's clauses: a TCB is saved only
while the result is in SYN-RECEIVED, and it is the TIME-WAIT TCB the
event started from or the one saved before. -/
theorem Mid.enqueue_saved {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine}
    (h : Mid P L c e) (result : Tcb × List Effect) :
    ∀ old, (enqueue e result).previousTimeWait = some old →
      (enqueue e result).tcb.state = .synReceived ∧ SavedOk L c old := by
  obtain ⟨tcbEq, prevEq⟩ := ReceiveReach.enqueue_shape e result
  intro old hp
  rw [prevEq] at hp
  split at hp
  · rename_i syn
    refine ⟨by rw [tcbEq]; exact syn, ?_⟩
    unfold ReceiveReach.savedOf at hp
    split at hp
    · rename_i tw
      cases hp
      exact h.savedOk tw.1
    · exact (h.saved old hp).2
  · cases hp

theorem advance_wf {t : Tcb} (h : t.Wf) (time : Tick) : (advance t time).Wf :=
  h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Moving the clock keeps `Mid`. -/
theorem Mid.advance {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine} (h : Mid P L c e)
    (time : Tick) : Mid P L c { e with tcb := advance e.tcb time } where
  wf := ⟨advance_wf h.wf.1 time, h.wf.2⟩
  fits := h.fits
  sized := h.sized
  allowed := h.allowed
  saved := h.saved
  pair := h.pair
  limit := h.limit
  down := h.down
  up := h.up
  batched := h.batched
  carried := advance_carried _ time h.carried
  limits := ⟨h.limits.base, h.limits.peerWindow⟩
  within := h.within
  sendSize := h.sendSize
  receiveSize := h.receiveSize
  words := h.words

/-- What `step_grows` reads of the TCB a step starts from, from `Mid` and
E10: the flight is at most `sendCapacity + 2` (`Side.flight`), the ready
text at most `receiveCapacity` (`Tcb.WindowFits`), and `Tcb.Carried` holds
the MSS word and the queue's order. -/
theorem Mid.stepSized {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine} (h : Mid P L c e)
    (st : EStamp e) : e.tcb.StepSized where
  flight := by
    obtain ⟨-, S, Y, side⟩ := st
    have f := SendReach.Side.flight side.1
    have cap : e.tcb.sendCapacity = S := side.1.cap
    have := h.sendSize
    omega
  ready := by
    have fits : e.tcb.WindowFits := h.wf.1.2.2.1.2.2.1
    have := h.receiveSize
    unfold Tcb.WindowFits at fits
    omega
  mss := h.carried.sendFacts.1.1
  order := h.carried.sendFacts.sentOrder.1

/-- Queueing a step's result keeps `Mid` when it fits and leaves deferred
segments only with a batch pending. The words before the event are within
two events of the margin (or the event is the end of a batch, which grows
none), and E10 bounds the flight. -/
theorem Mid.queue {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine} (h : Mid P L c e)
    (time : Tick) (ev : Event)
    (cycle : ev.IssInCycle)
    (near : ev = .finishBatch ∨ e.tcb.Within 2)
    (words : ev = .finishBatch ∨ (e.tcb.WordsWithin 2 ∧ EStamp e))
    (fits : (enqueue e (step e.tcb c time ev)).Fits)
    (batched : (step e.tcb c time ev).1.Batched) :
    Mid P L c (enqueue e (step e.tcb c time ev)) := by
  have frame := step_framed e.tcb c time ev
  have caps := enqueue_capacity e (step e.tcb c time ev)
  obtain ⟨pair, ip, user⟩ := enqueue_queues e (step e.tcb c time ev)
  have good := step_good e.tcb c time ev
  have wf := enqueue_wf e _ h.wf (step_wf e.tcb c time ev h.wf.1)
  have sized : (enqueue e (step e.tcb c time ev)).Sized engineReserve := by
    obtain ⟨s1, s2⟩ := h.sized
    exact ⟨by rw [caps.1, caps.2.2]; exact s1, by rw [caps.2.1]; exact s2⟩
  have down : ∀ o ∈ (enqueue e (step e.tcb c time ev)).ipQueue, o.Promised P := by
    intro o m
    rcases ip o m with m | p
    · exact h.down o m
    · rw [← h.pair]
      exact p
  have up : ∀ u ∈ (enqueue e (step e.tcb c time ev)).userQueue, u.Promised L := by
    intro u m
    rcases user u m with m | m
    · exact h.up u m
    · rw [← h.limit]
      exact good u m
  rcases enqueue_tcb_cases e (step e.tcb c time ev) with tcb | ⟨old, hold, -, -, tcb⟩
  · refine ⟨wf, fits, sized, ?_, h.enqueue_saved _, pair.trans h.pair, ?_, down, up, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · intro d hd
      rw [tcb, frame.2.1]
      exact h.allowed d hd
    · rw [tcb, frame.2.2]
      exact h.limit
    · rw [tcb]
      exact batched
    · rw [tcb]
      exact step_carried e.tcb c time ev h.wf.1 h.carried cycle
    · rw [tcb]
      have m := step_moves c time h.wf.1 h.limits cycle
      exact ⟨m.base, m.sndWindow⟩
    · rw [tcb]
      rcases near with rfl | near
      · exact finishBatch_within c time h.within
      · exact near.move (step_moves c time h.wf.1 h.limits cycle)
    · rw [tcb, (step_moves c time h.wf.1 h.limits cycle).sendCapacity]
      exact h.sendSize
    · rw [tcb, (ReceiveReach.step_keeps e.tcb c time ev).1]
      exact h.receiveSize
    · rw [tcb]
      rcases words with rfl | ⟨w, st⟩
      · exact (step_finishBatch_same e.tcb c time).grows.near h.words
      · exact (w.grow (step_grows e.tcb c time ev (h.stepSized st))).near (by norm_num)
  · have ok := (h.saved old hold).2.restore (step e.tcb c time ev).1.now
    rw [← tcb] at ok
    refine ⟨wf, fits, sized, ok.allowed, h.enqueue_saved _, pair.trans h.pair, ok.limit, down, up,
      ?_, ok.carried, ok.limits, ok.within, ok.sendSize, ok.receiveSize, ok.words⟩
    intro _
    rw [tcb]
    rfl

/-- Ending a batch keeps `Mid` and clears the batch. -/
theorem Mid.endBatch {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine} (h : Mid P L c e) :
    Mid P L c (enqueue e (step e.tcb c e.tcb.now .finishBatch)) ∧
      (enqueue e (step e.tcb c e.tcb.now .finishBatch)).tcb.Clear := by
  have ended := step_finishBatch_clear e.tcb c e.tcb.now
  refine ⟨h.queue _ _ trivial (Or.inl rfl) (Or.inl rfl) (finishBatch_fits e c h.fits)
    ended.batched, ?_⟩
  rw [enqueue_tcb_step _ _ _ _ (fun a iss h => by cases h)]
  exact ended

/-- Ending a batch keeps the words where they were. -/
theorem Mid.endBatch_words {e : Engine} {c : Choice} {n : Nat} (w : e.tcb.WordsWithin n) :
    (enqueue e (step e.tcb c e.tcb.now .finishBatch)).tcb.WordsWithin n := by
  rw [enqueue_tcb_step _ _ _ _ (fun a iss h => by cases h)]
  exact w.keep (step_finishBatch_same e.tcb c e.tcb.now).grows

/-- The engine's own work with room for it keeps `Mid` and a clear batch. -/
theorem Mid.own {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine} (h : Mid P L c e)
    (clear : e.tcb.Clear) (time : Tick) (ev : Event)
    (own : ev = .poll ∨ (∃ n, ev = .dispatch n) ∨ ev = .deliver)
    (room : e.WorkRoom engineReserve) (st : EStamp e) :
    Mid P L c (enqueue e (step e.tcb c time ev)) ∧ (enqueue e (step e.tcb c time ev)).tcb.Clear := by
  have notBatch : ev ≠ .finishBatch := by rcases own with rfl | ⟨n, rfl⟩ | rfl <;> intro h <;> cases h
  have notSeg : ∀ a iss, ev ≠ .segment a iss := by
    intro a iss
    rcases own with rfl | ⟨n, rfl⟩ | rfl <;> intro h <;> cases h
  have after := step_other_clear e.tcb c time ev notBatch notSeg clear
  have cycle : ev.IssInCycle := by
    rcases own with rfl | ⟨n, rfl⟩ | rfl <;> trivial
  refine ⟨h.queue _ _ cycle (Or.inr ((Engine.within_of_live room.1).mono (by norm_num)))
    (Or.inr ⟨(Engine.wordsWithin_of_live room.1 h.carried).mono (by norm_num), st⟩)
    (work_fits e c time ev own room) after.batched, ?_⟩
  rw [enqueue_tcb_step _ _ _ _ (own_notSeg own)]
  exact after

/-! ## The parts of a step

Each part reads E10 (`EStamp`) as well, since the words' growth reads the
flight it bounds (`Mid.stepSized`); E10 is kept by each event
(`EStamp.queue`). -/

/-- The clock part keeps `Mid` and a clear batch. -/
theorem Clock.mid {P : SocketPair} {L : UInt64} {c : Choice} {n : Nat} {e e' : Engine}
    {target : Tick} {did : Bool} (clock : Clock engineReserve c n e target did e')
    (h : Mid P L c e) (clear : e.tcb.Clear) (st : EStamp e) :
    Mid P L c e' ∧ e'.tcb.Clear := by
  induction clock with
  | rest _ => exact ⟨h.advance _, clear⟩
  | stall _ _ _ => exact ⟨h, clear⟩
  | @service n s target d did s' _ _ room _ ih =>
    obtain ⟨m, c'⟩ := h.own clear target .poll (Or.inl rfl) room st
    exact ih m c' (st.queue m.fits)
  | out => exact ⟨h, clear⟩

/-- Every clock poll reads the margin again before doing its work. -/
theorem Clock.within {P : SocketPair} {L : UInt64} {c : Choice} {n : Nat} {e e' : Engine}
    {target : Tick} {did : Bool} (clock : Clock engineReserve c n e target did e')
    (h : Mid P L c e) (clear : e.tcb.Clear) (st : EStamp e) :
    e.tcb.Within 1 → e'.tcb.Within 1 := by
  induction clock with
  | rest _ => exact fun near => near
  | stall _ _ _ => exact id
  | @service n s target d did s' _ _ room _ ih =>
    obtain ⟨m, cl⟩ := h.own clear target .poll (Or.inl rfl) room st
    have near := (Engine.within_of_live room.1).move
      (step_moves (ev := .poll) c target h.wf.1 h.limits (by trivial))
    rw [← enqueue_tcb_step s c target .poll (fun a iss h => by cases h)] at near
    exact fun _ => ih m cl (st.queue m.fits) near
  | out => exact id

/-- Every clock poll reads the live test before doing its work, so the
words after the clock are within one event of the margin. -/
theorem Clock.words {P : SocketPair} {L : UInt64} {c : Choice} {n : Nat} {e e' : Engine}
    {target : Tick} {did : Bool} (clock : Clock engineReserve c n e target did e')
    (h : Mid P L c e) (clear : e.tcb.Clear) (st : EStamp e) :
    e.tcb.WordsWithin 1 → e'.tcb.WordsWithin 1 := by
  induction clock with
  | rest _ => exact fun w => w.keep (advance_grows _ _)
  | stall _ _ _ => exact id
  | @service n s target d did s' _ _ room _ ih =>
    obtain ⟨m, cl⟩ := h.own clear target .poll (Or.inl rfl) room st
    have w := (Engine.wordsWithin_of_live room.1 h.carried).grow
      (step_grows s.tcb c target .poll (h.stepSized st))
    rw [← enqueue_tcb_step s c target .poll (fun a iss h => by cases h)] at w
    exact fun _ => ih m cl (st.queue m.fits) w
  | out => exact id

/-- Clock service can reset the duplicate ACK count and never increases it. -/
theorem Clock.duplicateAcks {P : SocketPair} {L : UInt64} {c : Choice} {n : Nat}
    {e e' : Engine} {target : Tick} {did : Bool}
    (clock : Clock engineReserve c n e target did e')
    (h : Mid P L c e) (clear : e.tcb.Clear) (st : EStamp e) :
    e'.tcb.congestion.duplicateAcks ≤ e.tcb.congestion.duplicateAcks := by
  induction clock with
  | rest _ => exact Nat.le_refl _
  | stall _ _ _ => exact Nat.le_refl _
  | @service n s target d did s' _ _ room _ ih =>
    obtain ⟨m, cl⟩ := h.own clear target .poll (Or.inl rfl) room st
    have count : (step s.tcb c target .poll).1.congestion.duplicateAcks ≤
        s.tcb.congestion.duplicateAcks := by
      unfold step
      simp only [quietBlocked, Bool.false_eq_true, ↓reduceIte, stepCore, quiet,
        finalize_duplicateAcks]
      exact poll_duplicateAcks _ c
    rw [← enqueue_tcb_step s c target .poll (fun a iss h => by cases h)] at count
    exact (ih m cl (st.queue m.fits)).trans count
  | out => exact Nat.le_refl _

theorem Below.event_segment {iss : Int} {x : Below} (h : x.isSegment = false) :
    x.event iss ≠ .finishBatch ∧ ∀ a i, x.event iss ≠ .segment a i := by
  cases x <;> simp_all [Below.event, Below.isSegment]

theorem Command.event_other (iss : Int) (x : Command) :
    x.event iss ≠ .finishBatch ∧ ∀ a i, x.event iss ≠ .segment a i := by
  cases x <;> simp [Command.event]

/-- An input from IP with room for one input keeps `Mid`, from words
within two events of the margin and E10. -/
theorem TakeBelow.mid {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {x : Below} (take : TakeBelow src c a x a') 
    (h : Mid P L c a) (near : a.tcb.Within 2) (words : a.tcb.WordsWithin 2)
    (room : a.Free engineReserve.ip engineReserve.user) (st : EStamp a) : Mid P L c a' := by
  have fits := takeBelow_fits src c a a' x room take
  obtain ⟨iss, -, cycle, rfl⟩ := take
  split
  · rename_i first
    simp only [first, ↓reduceIte] at fits
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at first
    obtain ⟨m, clear⟩ := h.endBatch
    obtain ⟨notBatch, notSeg⟩ := Below.event_segment (iss := iss) first.2
    have near' := finishBatch_within c a.tcb.now near
    rw [← enqueue_tcb_step a c a.tcb.now .finishBatch (fun a iss h => by cases h)] at near'
    exact m.queue _ _ cycle (Or.inr near')
      (Or.inr ⟨Mid.endBatch_words words, st.queue m.fits⟩) fits
      (step_other_clear _ c _ _ notBatch notSeg clear).batched
  · rename_i first
    have fits' : (enqueue a (step a.tcb c a.tcb.now (x.event iss))).Fits := by
      simpa [first] using fits
    refine h.queue _ _ cycle (Or.inr near) (Or.inr ⟨words, st⟩) fits' ?_
    cases seg : x.isSegment with
    | true =>
      cases x with
      | segment arr => exact step_segment_batched _ c _ arr iss h.batched
      | _ => simp [Below.isSegment] at seg
    | false =>
      have pending : a.tcb.batchPending = false := by
        cases b : a.tcb.batchPending
        · rfl
        · simp [b, seg] at first
      obtain ⟨notBatch, notSeg⟩ := Below.event_segment (iss := iss) seg
      exact (step_other_clear _ c _ _ notBatch notSeg (h.batched.clear pending)).batched

/-- A command with room for one input keeps `Mid` and a clear batch. -/
theorem TakeAbove.mid {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {x : Command} (take : TakeAbove src c a x a') 
    (h : Mid P L c a) (clear : a.tcb.Clear) (near : a.tcb.Within 2) (words : a.tcb.WordsWithin 2)
    (room : a.Free engineReserve.ip engineReserve.user) (st : EStamp a) :
    Mid P L c a' ∧ a'.tcb.Clear := by
  obtain ⟨iss, -, cycle, rfl⟩ := take
  obtain ⟨notBatch, notSeg⟩ := Command.event_other iss x
  have after := step_other_clear a.tcb c a.tcb.now _ notBatch notSeg clear
  refine ⟨h.queue _ _ cycle (Or.inr near) (Or.inr ⟨words, st⟩) (room_fits a c _ room)
    after.batched, ?_⟩
  rw [enqueue_tcb_step _ _ _ _ notSeg]
  exact after

theorem TakeBelow.stamp {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {x : Below}
    (take : TakeBelow src c a x a') (h : Mid P L c a)
    (room : a.Free engineReserve.ip engineReserve.user) (st : EStamp a) : EStamp a' := by
  have fits := takeBelow_fits src c a a' x room take
  obtain ⟨iss, -, -, rfl⟩ := take
  split
  · rename_i first
    simp only [first, ↓reduceIte] at fits
    exact (st.queue (h.endBatch).1.fits).queue fits
  · rename_i first
    exact st.queue (by simpa [first] using fits)

theorem TakeAbove.stamp {src : IssSource} {c : Choice}
    {a a' : Engine} {x : Command}
    (take : TakeAbove src c a x a')
    (room : a.Free engineReserve.ip engineReserve.user) (st : EStamp a) :
    EStamp a' := by
  obtain ⟨iss, -, -, rfl⟩ := take
  exact st.queue (room_fits a c _ room)

/-- What the finalizer reads of the machine's state after an event: well
formed and fitting. An event's step gives it from `Mid` before the event,
with no bound on the words. -/
structure After (e : Engine) : Prop where
  wf : e.Wf
  fits : e.Fits

theorem Mid.after {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine} (h : Mid P L c e) :
    After e :=
  ⟨h.wf, h.fits⟩

/-- An input from IP with room for one input leaves the state well formed
and fitting. -/
theorem TakeBelow.after {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {x : Below} (take : TakeBelow src c a x a') 
    (h : Mid P L c a) (room : a.Free engineReserve.ip engineReserve.user) : After a' := by
  have fits := takeBelow_fits src c a a' x room take
  obtain ⟨iss, -, -, rfl⟩ := take
  refine ⟨?_, fits⟩
  split
  · have m := (h.endBatch).1
    exact enqueue_wf _ _ m.wf (step_wf _ _ _ _ m.wf.1)
  · exact enqueue_wf _ _ h.wf (step_wf _ _ _ _ h.wf.1)

/-- A command with room for one input leaves the state well formed and
fitting. -/
theorem TakeAbove.after {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {x : Command} (take : TakeAbove src c a x a') (h : Mid P L c a)
    (room : a.Free engineReserve.ip engineReserve.user) : After a' := by
  obtain ⟨iss, -, -, rfl⟩ := take
  exact ⟨enqueue_wf _ _ h.wf (step_wf _ _ _ _ h.wf.1), room_fits a c _ room⟩

/-- The inputs after the first, each with room for one input (a passing
`Engine.Spent` test before it), keep `Mid` and E10. -/
theorem Takes.midBelow {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice} {a a' : Engine}
    {xs : List Below} (takes : Takes engineReserve (TakeBelow src c) a xs a')
    (h : Mid P L c a) (st : EStamp a) :
    Mid P L c a' ∧ EStamp a' := by
  induction takes with
  | nil => exact ⟨h, st⟩
  | cons room take _ ih =>
    have near := (Engine.within_of_live room.1).mono (show 0 ≤ 2 by norm_num)
    have words := (Engine.wordsWithin_of_live room.1 h.carried).mono (show 0 ≤ 2 by norm_num)
    exact ih (take.mid h near words room.2.free st) (take.stamp h room.2.free st)

theorem Takes.midAbove {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice} {a a' : Engine}
    {ws : List Command} (takes : Takes engineReserve (TakeAbove src c) a ws a')
    (h : Mid P L c a) (clear : a.tcb.Clear) (st : EStamp a) :
    (Mid P L c a' ∧ a'.tcb.Clear) ∧ EStamp a' := by
  induction takes with
  | nil => exact ⟨⟨h, clear⟩, st⟩
  | cons room take _ ih =>
    have near := (Engine.within_of_live room.1).mono (show 0 ≤ 2 by norm_num)
    have words := (Engine.wordsWithin_of_live room.1 h.carried).mono (show 0 ≤ 2 by norm_num)
    obtain ⟨m, c'⟩ := take.mid h clear near words room.2.free st
    exact ih m c' (take.stamp room.2.free st)

theorem Sends.mid {P : SocketPair} {L : UInt64} {c : Choice} {e e' : Engine}
    (sends : Sends engineReserve c e e') (h : Mid P L c e)
    (clear : e.tcb.Clear) (st : EStamp e) : (Mid P L c e' ∧ e'.tcb.Clear) ∧ EStamp e' := by
  induction sends with
  | stop _ => exact ⟨⟨h, clear⟩, st⟩
  | @grew s s2 room _ _ _ ih =>
    obtain ⟨m, c'⟩ := h.own clear s.tcb.now (.dispatch (ownCount s.tcb c))
      (Or.inr (Or.inl ⟨_, rfl⟩)) room st
    exact ih m c' (st.queue m.fits)
  | @flat s room _ _ =>
    have m := h.own clear s.tcb.now (.dispatch (ownCount s.tcb c))
      (Or.inr (Or.inl ⟨_, rfl⟩)) room st
    exact ⟨m, st.queue m.1.fits⟩

theorem Delivers.mid {P : SocketPair} {L : UInt64} {c : Choice} {e e' : Engine}
    (delivers : Delivers engineReserve c e e') (h : Mid P L c e)
    (clear : e.tcb.Clear) (st : EStamp e) : (Mid P L c e' ∧ e'.tcb.Clear) ∧ EStamp e' := by
  induction delivers with
  | stop _ => exact ⟨⟨h, clear⟩, st⟩
  | @deliver s s2 _ room _ ih =>
    obtain ⟨m, c'⟩ := h.own clear s.tcb.now .deliver (Or.inr (Or.inr rfl)) room st
    exact ih m c' (st.queue m.fits)

/-- The settle ends any batch, and its sends and deliveries keep `Mid` and
E10. -/
theorem Settle.mid {P : SocketPair} {L : UInt64} {s s' : Shell} (settle : Settle engineReserve s s')
    (h : Mid P L s.choice s.engine)
    (st : EStamp s.engine) :
    (Mid P L s.choice s'.engine ∧ s'.engine.tcb.Clear ∧ s'.choice = s.choice ∧
      s'.trace = s.trace) ∧ EStamp s'.engine := by
  obtain ⟨e₂, e₃, sends, delivers, engine, choice, trace, -⟩ := settle
  have first : (Mid P L s.choice (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) ∧ (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine).tcb.Clear) ∧ EStamp (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) := by
    split
    · have m := h.endBatch
      exact ⟨m, st.queue m.1.fits⟩
    · rename_i b
      exact ⟨⟨h, h.batched.clear (by simpa using b)⟩, st⟩
  generalize (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) = e₁ at sends first
  have second : (Mid P L s.choice e₂ ∧ e₂.tcb.Clear) ∧ EStamp e₂ := by
    split at sends
    · rw [sends]; exact first
    · exact sends.mid first.1.1 first.1.2 first.2
  obtain ⟨⟨m, cl⟩, st'⟩ := delivers.mid second.1.1 second.1.2 second.2
  rw [engine]
  exact ⟨⟨m, cl, choice, trace⟩, st'⟩

#print axioms Settle.mid
#print axioms Takes.midBelow
#print axioms Takes.midAbove
#print axioms Mid.queue
#print axioms Clock.words

end TcpSpec
