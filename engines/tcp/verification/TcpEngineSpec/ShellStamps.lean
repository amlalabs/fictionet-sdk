import TcpEngineSpec.ShellLaws
import TcpEngineSpec.Stamps

/-!
# The timestamp history in every state the machine reaches (E10)

`Stamps.run_stamps` proves E10 for runs of the spec's `Run` whose arrivals
are decoded (`Segment.FromWire`). The engine relation `Rel` is stated over
the machine `shell`, whose arrivals are any spec segment
(`AssumesBelow _ := True`). This file proves E10 in every state of every
run of `shell` from its start (`shell_stamps`), with no premise on the
arrivals.

`Stamps.step_stamped` asks for the send-side invariant `Side S Y D` of
check 5, whose `Y` bounds the retained SYN by the size of an arrival. A
machine arrival has no fixed bound, so the invariant here carries `Side`
for some `S` and `Y` (`EStamp`): each step widens `Y` to the size of the
event it takes (`eventSize`), which `Side` allows, since `Y` only bounds
what was retained before.

RFC 7323 section 4 and RFC 6298 section 3: a record at or below SND.UNA
exists only while SND.UNA = SND.NXT, and every record above SND.UNA is the
end of a retransmission-queue entry. These are `Rel.Body.stale` and the
left-to-right half of `SentView.stamps` (`TcpEngineRefines/Rel.lean`).
-/

namespace TcpSpec

open Machines Aeneas.Std
open TcpSpec.SendReach (Side EngineSide EventFits)
open TcpSpec.Stamps (Stamped EngineStamped)

set_option autoImplicit false

/-! ## The invariant -/

/-- The size of the arrival an event carries: its payload octets and option
cells (what `Side`'s retained-SYN bound counts). Other events carry none. -/
def eventSize : Event → Nat
  | .segment a _ => a.segment.data.length + Scoreboard.optionCells a.segment
  | .request syn _ => syn.segment.data.length + Scoreboard.optionCells syn.segment
  | _ => 0

theorem eventFits_size (Y : Nat) (e : Event) : EventFits (max Y (eventSize e)) e := by
  cases e <;> simp [EventFits, eventSize]

/-- `Side` with a larger arrival bound. -/
theorem Side.widenY {S Y Y' D : Nat} {t : Tcb} (h : Side S Y D t) (le : Y ≤ Y') :
    Side S Y' D t := by
  have o : SendReach.Ok S Y D (SendReach.view t) := h
  exact ⟨o.cap, o.room, o.chain, o.idle, o.syns, o.fins, o.finNone, o.synSent, o.order,
    o.flight, o.tsNodup, o.tsLen, o.tsUpper, o.sackRange, o.sackHist, o.deferred, o.deferredLen,
    fun p r => (o.retained p r).trans le⟩

theorem EngineSide.widenY {S Y Y' Q : Nat} {e : Engine} (h : EngineSide S Y Q e) (le : Y ≤ Y') :
    EngineSide S Y' Q e :=
  ⟨Side.widenY h.1 le, fun old p => ⟨Side.widenY (h.2 old p).1 le, (h.2 old p).2⟩⟩

/-- E10 with the send-side invariant it is proved from: the TCB and any
saved TIME-WAIT TCB are `Stamped`, and the engine keeps `Side` for its IP
queue capacity and some send buffer and arrival bound. -/
def EStamp (e : Engine) : Prop :=
  EngineStamped e ∧ ∃ S Y, EngineSide S Y e.ipCapacity e

/-- One step of the spec whose result is queued and fits. -/
theorem EStamp.queue {e : Engine} {c : Choice} {time : Tick} {ev : Event} (h : EStamp e)
    (fits : (enqueue e (step e.tcb c time ev)).Fits) :
    EStamp (enqueue e (step e.tcb c time ev)) := by
  obtain ⟨ok, S, Y, side⟩ := h
  have sideY := EngineSide.widenY side (Nat.le_max_left Y (eventSize ev))
  have st := SendReach.step_side e.tcb c time ev sideY.1 (eventFits_size Y ev)
  have cap := (enqueue_capacity e (step e.tcb c time ev)).1
  refine ⟨Stamps.enqueue_stamped e _ ok (Stamps.step_stamped e.tcb c time ev side.1 ok.1), S,
    max Y (eventSize ev), ?_⟩
  rw [cap]
  exact SendReach.enqueue_side e _ sideY st.1 fits (Nat.le_of_eq cap)

/-- Moving the clock keeps `EStamp`. -/
theorem EStamp.advance {e : Engine} (h : EStamp e) (time : Tick) :
    EStamp { e with tcb := advance e.tcb time } := by
  obtain ⟨ok, S, Y, side⟩ := h
  exact ⟨⟨ok.1.of_kv rfl, ok.2⟩, S, Y, ⟨side.1.of_view rfl, side.2⟩⟩

/-! ## The parts of a step -/

section Parts

variable {P : SocketPair} {L : UInt64}

theorem Clock.stamp {c : Choice} {n : Nat} {e e' : Engine} {target : Tick} {did : Bool}
    (clock : Clock engineReserve c n e target did e') (off : c.reopenTimeWait = false)
    (h : Mid P L c e) (clear : e.tcb.Clear) (st : EStamp e) : EStamp e' := by
  induction clock with
  | rest _ => exact st.advance _
  | stall _ _ _ => exact st
  | @service n s target d did s' _ _ room _ ih =>
    obtain ⟨m, c'⟩ := h.own off clear target .poll (Or.inl rfl) room
    exact ih m c' (st.queue m.fits)
  | out => exact st

theorem TakeBelow.stamp {src : IssSource} {c : Choice} {a a' : Engine} {x : Below}
    (take : TakeBelow src c a x a') (off : c.reopenTimeWait = false) (h : Mid P L c a)
    (room : a.Free engineReserve.ip engineReserve.user) (st : EStamp a) : EStamp a' := by
  have m' := take.mid off h room
  obtain ⟨iss, -, rfl⟩ := take
  split
  · rename_i first
    simp only [first, ↓reduceIte] at m'
    exact (st.queue (h.endBatch off).1.fits).queue m'.fits
  · rename_i first
    simp only [first] at m'
    exact st.queue m'.fits

theorem TakeAbove.stamp {src : IssSource} {c : Choice} {a a' : Engine} {x : Command}
    (take : TakeAbove src c a x a') (off : c.reopenTimeWait = false) (h : Mid P L c a)
    (clear : a.tcb.Clear) (room : a.Free engineReserve.ip engineReserve.user) (st : EStamp a) :
    EStamp a' := by
  have m' := (take.mid off h clear room).1
  obtain ⟨iss, -, rfl⟩ := take
  exact st.queue m'.fits

theorem Takes.stampBelow {src : IssSource} {c : Choice} {a a' : Engine} {xs : List Below}
    (takes : Takes engineReserve (TakeBelow src c) a xs a') (off : c.reopenTimeWait = false)
    (h : Mid P L c a) (st : EStamp a) : EStamp a' := by
  induction takes with
  | nil => exact st
  | cons room take _ ih => exact ih (take.mid off h room.2.free) (take.stamp off h room.2.free st)

theorem Takes.stampAbove {src : IssSource} {c : Choice} {a a' : Engine} {ws : List Command}
    (takes : Takes engineReserve (TakeAbove src c) a ws a') (off : c.reopenTimeWait = false)
    (h : Mid P L c a) (clear : a.tcb.Clear) (st : EStamp a) : EStamp a' := by
  induction takes with
  | nil => exact st
  | cons room take _ ih =>
    obtain ⟨m, c'⟩ := take.mid off h clear room.2.free
    exact ih m c' (take.stamp off h clear room.2.free st)

theorem Sends.stamp {c : Choice} {e e' : Engine} (sends : Sends engineReserve c e e')
    (off : c.reopenTimeWait = false) (h : Mid P L c e) (clear : e.tcb.Clear) (st : EStamp e) :
    EStamp e' := by
  induction sends with
  | stop _ => exact st
  | @grew s s2 room _ _ _ ih =>
    obtain ⟨m, c'⟩ := h.own off clear s.tcb.now (.dispatch (ownCount s.tcb c))
      (Or.inr (Or.inl ⟨_, rfl⟩)) room
    exact ih m c' (st.queue m.fits)
  | @flat s room _ _ =>
    exact st.queue (h.own off clear s.tcb.now (.dispatch (ownCount s.tcb c))
      (Or.inr (Or.inl ⟨_, rfl⟩)) room).1.fits

theorem Delivers.stamp {c : Choice} {e e' : Engine} (delivers : Delivers engineReserve c e e')
    (off : c.reopenTimeWait = false) (h : Mid P L c e) (clear : e.tcb.Clear) (st : EStamp e) :
    EStamp e' := by
  induction delivers with
  | stop _ => exact st
  | @deliver s s2 _ room _ ih =>
    obtain ⟨m, c'⟩ := h.own off clear s.tcb.now .deliver (Or.inr (Or.inr rfl)) room
    exact ih m c' (st.queue m.fits)

theorem Settle.stamp {s s' : Shell} (settle : Settle engineReserve s s')
    (off : s.choice.reopenTimeWait = false) (h : Mid P L s.choice s.engine)
    (st : EStamp s.engine) : EStamp s'.engine := by
  obtain ⟨e₂, e₃, sends, delivers, engine, -, -, -⟩ := settle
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
  generalize (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) = e₁ at sends first
  have second : (Mid P L s.choice e₂ ∧ e₂.tcb.Clear) ∧ EStamp e₂ := by
    split at sends
    · rw [sends]; exact first
    · exact ⟨sends.mid off first.1.1 first.1.2, sends.stamp off first.1.1 first.1.2 first.2⟩
  rw [engine]
  exact delivers.stamp off second.1.1 second.1.2 second.2

/-- A step keeps `EStamp`, given that its inputs keep it. -/
theorem StepWith.stamp {X : Type} {room : Shell → Prop} {T : Engine → X → Engine → Prop}
    {s s₁ : Shell} {now : U64} {xs : List X} {did : Bool}
    (h : StepWith engineReserve room T s now xs did s₁) (off : s.choice.reopenTimeWait = false)
    (mid : Mid P L s.choice s.engine) (clear : s.engine.tcb.Clear)
    (roomOf : room s → s.engine.Room engineReserve)
    (takesMid : ∀ {e₁ e₂ : Engine} {x : X} {rest : List X}, Mid P L s.choice e₁ → e₁.tcb.Clear →
      e₁.Free engineReserve.ip engineReserve.user →
      (∃ m, T e₁ x m ∧ Takes engineReserve T m rest e₂) → Mid P L s.choice e₂)
    (takes : ∀ {e₁ e₂ : Engine} {x : X} {rest : List X}, Mid P L s.choice e₁ → e₁.tcb.Clear →
      e₁.Free engineReserve.ip engineReserve.user → EStamp e₁ →
      (∃ m, T e₁ x m ∧ Takes engineReserve T m rest e₂) → EStamp e₂)
    (st : EStamp s.engine) : EStamp s₁.engine := by
  obtain ⟨ticked, e₁, e₂, clock, taken, yes, no⟩ := h
  obtain ⟨m₁, c₁⟩ := clock.mid off mid clear
  have st₁ := clock.stamp off mid clear st
  have m₂ : (Mid P L s.choice e₂ ∧ (xs = [] → e₂.tcb.Clear)) ∧ EStamp e₂ := by
    cases xs with
    | nil =>
      simp only at taken
      rw [taken]
      exact ⟨⟨m₁, fun _ => c₁⟩, st₁⟩
    | cons x rest =>
      obtain ⟨r, more⟩ := taken
      have free := clock_keeps_room mid.clear off (roomOf r) clock
      exact ⟨⟨takesMid m₁ c₁ free more, fun e => by cases e⟩, takes m₁ c₁ free st₁ more⟩
  by_cases ran : ticked = true ∨ xs ≠ [] ∨ (s.owed = true ∧ e₂.WorkRoom engineReserve)
  · exact ((yes ran).2).stamp off m₂.1.1 m₂.2
  · obtain ⟨-, rfl⟩ := no ran
    exact m₂.2

end Parts

/-! ## Every state the machine reaches -/

section Runs

variable {src : IssSource} {start : Shell}

theorem init_estamp {s : Shell} (init : (shell src engineReserve start).init s) :
    EStamp s.engine := by
  obtain ⟨-, ⟨cfg, recovery, tcb⟩, -, -, -, -, -, -, prev, -, -⟩ := init
  refine ⟨⟨?_, fun old h => by rw [prev] at h; cases h⟩, cfg.sendCapacity, 0, ?_,
    fun old h => by rw [prev] at h; cases h⟩
  · rw [tcb]
    exact Stamps.initial_stamped cfg recovery
  · show Side _ _ _ s.engine.tcb
    rw [tcb]
    exact SendReach.initial_side cfg recovery rfl

/-- E10 with the send-side invariant, in every state of every run of the
machine from its start, whatever segments arrive. -/
theorem shell_estamp (init : (shell src engineReserve start).init start) {s : Shell}
    (run : (shell src engineReserve start).Run start s) : EStamp s.engine := by
  have laws := shell_laws src start
  induction run with
  | start => exact init_estamp init
  | fromBelow r h ih =>
    have inv := Spec.Laws.run_inv laws (laws.inv_init init) r
    obtain ⟨s₁, step, rfl⟩ := h
    obtain ⟨mid, clear, off⟩ := inv_mid inv
    exact step.stamp off mid clear (fun r => r.2)
      (fun m₁ _ free ⟨_, take, more⟩ => more.midBelow off (take.mid off m₁ free))
      (fun m₁ _ free st ⟨_, take, more⟩ =>
        more.stampBelow off (take.mid off m₁ free) (take.stamp off m₁ free st)) ih
  | fromAbove r h ih =>
    have inv := Spec.Laws.run_inv laws (laws.inv_init init) r
    obtain ⟨s₁, step, rfl⟩ := h
    obtain ⟨mid, clear, off⟩ := inv_mid inv
    exact step.stamp off mid clear (fun r => r.2.2)
      (fun m₁ c₁ free ⟨_, take, more⟩ =>
        (more.midAbove off (take.mid off m₁ c₁ free).1 (take.mid off m₁ c₁ free).2).1)
      (fun m₁ c₁ free st ⟨_, take, more⟩ =>
        more.stampAbove off (take.mid off m₁ c₁ free).1 (take.mid off m₁ c₁ free).2
          (take.stamp off m₁ c₁ free st)) ih
  | giveUp _ h ih =>
    obtain ⟨-, rfl⟩ := h
    exact ih
  | giveDown _ h ih =>
    obtain ⟨-, rfl⟩ := h
    exact ih

/-- The TCB of every state the machine reaches from its start is
`Stamped`, whatever segments arrive (Fable's round-11 finding 1: the shell
form of `Stamps.run_stamped`). -/
theorem shell_stamped (init : (shell src engineReserve start).init start) {s : Shell}
    (run : (shell src engineReserve start).Run start s) : Stamped s.engine.tcb :=
  (shell_estamp init run).1.1

/-- Spec issue E10 in every state the machine reaches from its start: a
timestamp record at or below SND.UNA exists only while SND.UNA = SND.NXT,
and every record above SND.UNA is the end of a retransmission-queue entry
(RFC 7323 section 4, RFC 6298 section 3). These are `Rel.Body.stale` and
the left-to-right half of `SentView.stamps`. -/
theorem shell_stamps (init : (shell src engineReserve start).init start) {s : Shell}
    (run : (shell src engineReserve start).Run start s) :
    (∀ h ∈ s.engine.tcb.tsHistory, h.2.2 ≤ s.engine.tcb.sndUna →
        s.engine.tcb.sndUna = s.engine.tcb.sndNext) ∧
      (∀ h ∈ s.engine.tcb.tsHistory, s.engine.tcb.sndUna < h.2.2 →
        ∃ x ∈ s.engine.tcb.outstanding, h.2.2 = x.start + x.length) :=
  ⟨(shell_stamped init run).stale, (shell_stamped init run).keyedEnd⟩

end Runs

#print axioms shell_stamps

end TcpSpec
