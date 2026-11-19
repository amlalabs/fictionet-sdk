import TcpEngineSpec.ShellInv

/-!
# Every part of a step keeps E10 (`EStamp`)

`EStamp` (`EStamp.lean`) is E10 with the send-side invariant it is proved
from. The machine's `Inv` carries it. This file proves that each part of a
step keeps it (the clock, the takes, the settle), so `StepWith.stamp`
gives it after a whole step, and `init_estamp` at the start. `shell_laws`
(`ShellLaws.lean`) uses both to keep `Inv`, and `shell_stamps` there states
E10 in every state of every run of `shell` from its start, with no premise
on the arrivals.

RFC 7323 section 4 and RFC 6298 section 3: a record at or below SND.UNA
exists only while SND.UNA = SND.NXT, and every record above SND.UNA is the
end of a retransmission-queue entry. These are `Rel.stale` and the
left-to-right half of `SentView.stamps` (`TcpEngineRefines/Rel.lean`).
-/

namespace TcpSpec

open Machines Aeneas.Std
open TcpSpec.SendReach (Side EngineSide EventFits)
open TcpSpec.Stamps (Stamped EngineStamped)

set_option autoImplicit false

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
    (near : a.tcb.Within 2) (room : a.Free engineReserve.ip engineReserve.user)
    (st : EStamp a) : EStamp a' := by
  have m' := take.mid off h near room
  obtain ⟨iss, -, -, rfl⟩ := take
  split
  · rename_i first
    simp only [first, ↓reduceIte] at m'
    exact (st.queue (h.endBatch off).1.fits).queue m'.fits
  · rename_i first
    simp only [first] at m'
    exact st.queue m'.fits

theorem TakeAbove.stamp {src : IssSource} {c : Choice} {a a' : Engine} {x : Command}
    (take : TakeAbove src c a x a') (off : c.reopenTimeWait = false) (h : Mid P L c a)
    (clear : a.tcb.Clear) (near : a.tcb.Within 2)
    (room : a.Free engineReserve.ip engineReserve.user) (st : EStamp a) :
    EStamp a' := by
  have m' := (take.mid off h clear near room).1
  obtain ⟨iss, -, -, rfl⟩ := take
  exact st.queue m'.fits

theorem Takes.stampBelow {src : IssSource} {c : Choice} {a a' : Engine} {xs : List Below}
    (takes : Takes engineReserve (TakeBelow src c) a xs a') (off : c.reopenTimeWait = false)
    (h : Mid P L c a) (st : EStamp a) : EStamp a' := by
  induction takes with
  | nil => exact st
  | cons room take _ ih =>
    have near := (Engine.within_of_live room.1).mono (show 0 ≤ 2 by norm_num)
    exact ih (take.mid off h near room.2.free) (take.stamp off h near room.2.free st)

theorem Takes.stampAbove {src : IssSource} {c : Choice} {a a' : Engine} {ws : List Command}
    (takes : Takes engineReserve (TakeAbove src c) a ws a') (off : c.reopenTimeWait = false)
    (h : Mid P L c a) (clear : a.tcb.Clear) (st : EStamp a) : EStamp a' := by
  induction takes with
  | nil => exact st
  | cons room take _ ih =>
    have near := (Engine.within_of_live room.1).mono (show 0 ≤ 2 by norm_num)
    obtain ⟨m, c'⟩ := take.mid off h clear near room.2.free
    exact ih m c' (take.stamp off h clear near room.2.free st)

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
    (roomOf : room s → ¬ s.engine.Spent ∧ s.engine.Room engineReserve)
    (takesMid : ∀ {e₁ e₂ : Engine} {x : X} {rest : List X}, Mid P L s.choice e₁ → e₁.tcb.Clear →
      e₁.tcb.Within 2 → e₁.Free engineReserve.ip engineReserve.user →
      (∃ m, T e₁ x m ∧ Takes engineReserve T m rest e₂) → Mid P L s.choice e₂)
    (takes : ∀ {e₁ e₂ : Engine} {x : X} {rest : List X}, Mid P L s.choice e₁ → e₁.tcb.Clear →
      e₁.tcb.Within 2 → e₁.Free engineReserve.ip engineReserve.user → EStamp e₁ →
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
      have free := clock_keeps_room mid.clear off (roomOf r).2 clock
      have near := (clock.within off mid clear
        ((Engine.within_of_live (roomOf r).1).mono (by norm_num))).mono (show 1 ≤ 2 by norm_num)
      exact ⟨⟨takesMid m₁ c₁ near free more, fun e => by cases e⟩,
        takes m₁ c₁ near free st₁ more⟩
  by_cases ran : ticked = true ∨ xs ≠ [] ∨ (s.owed = true ∧ e₂.WorkRoom engineReserve)
  · exact ((yes ran).2).stamp off m₂.1.1 m₂.2
  · obtain ⟨-, rfl⟩ := no ran
    exact m₂.2

end Parts

/-! ## The start -/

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

end Runs

end TcpSpec
