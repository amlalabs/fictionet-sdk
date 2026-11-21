import TcpEngineRefines.CommandSettings
import TcpEngineRefines.StartWitness

/-! # A run of two commands from the machine's start

`CommandEventAt` takes the relation and the machine's invariants. This file shows
they hold together: at the start `TcpConnection::new` reaches (`start_rel`, the
default configuration at the test sizes, any ISS source and pair) every
premise holds; `passive_open_event` (RFC 9293 section 3.10.1) then takes
the passive OPEN; the premises hold again; `set_nagle_event` (section
3.7.4) takes Nagle off; and the premises hold once more.

Each premise comes from the machine, not from the run: `Mid`, the clear
batch, the choice and E10 from the machine's `Inv` at the start and from
`TakeAbove.mid` and `TakeAbove.stamp` after each command; the room from
`start_room`, less one input's reserve per command (`free_after`); the
margin from the start's live positions, which neither event moves
(`step_kept_still`). The segment count and ISS range come from `Mid`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- An event that moves no position leaves RCV.NXT, SND.NXT, SND.WND and
the send buffer of the whole step where they were: `advance` moves only
the clock, the finalizer no position (`finalize_positions`). -/
theorem step_kept_still (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (time : TcpSpec.Tick)
    {ev : TcpSpec.Event} (still : ev.Still = true) : TcpSpec.Kept t (TcpSpec.step t c time ev).1 := by
  unfold TcpSpec.step
  dsimp only
  have fin := fun (r : TcpSpec.Tcb × List TcpSpec.Effect × Bool) =>
    TcpSpec.finalize_positions (TcpSpec.advance t time) c r.2.2 r.1 r.2.1
  have mid : TcpSpec.Kept (TcpSpec.advance t time)
      (if TcpSpec.quietBlocked (TcpSpec.advance t time) ev then
        (TcpSpec.advance t time, ([] : List TcpSpec.Effect), false)
      else TcpSpec.stepCore (TcpSpec.advance t time) c ev).1 := by
    split
    · exact TcpSpec.Kept.refl _
    · exact TcpSpec.stepCore_kept _ c ev still
  exact ((TcpSpec.Kept.refl t).trans mid).trans
    ⟨(fin _).1, (fin _).2.1, (fin _).2.2.2.1, (fin _).2.2.2.2⟩

/-- One step queued takes at most one input's reserve of the room. -/
theorem free_after {e : TcpSpec.Engine} (c : TcpSpec.Choice) (time : TcpSpec.Tick)
    (ev : TcpSpec.Event) (clear : e.previousTimeWait = none) {n m : Nat}
    (free : e.Free (n + TcpSpec.engineReserve.ip) (m + TcpSpec.engineReserve.user)) :
    (TcpSpec.enqueue e (TcpSpec.step e.tcb c time ev)).Free n m := by
  have bound := TcpSpec.effects_bound e.tcb c time ev
  have lengths := TcpSpec.enqueue_lengths e (TcpSpec.step e.tcb c time ev)
  have ipLe := TcpSpec.enqueue_ip_le e (TcpSpec.step e.tcb c time ev)
  have caps := TcpSpec.enqueue_capacity e (TcpSpec.step e.tcb c time ev)
  have tcb := TcpSpec.enqueue_tcb_clear e (TcpSpec.step e.tcb c time ev) clear
  unfold TcpSpec.Engine.Free at free ⊢
  rw [tcb, lengths.2, caps.1, caps.2.1, caps.2.2]
  omega

/-- The premises `CommandEventAt` takes beside the relation, at one state,
with `k` inputs' reserves of room to spare. -/
structure CommandReady (P : TcpSpec.SocketPair) (L : UInt64) (k : Nat) (a : TcpSpec.Shell) :
    Prop where
  near : a.engine.tcb.Within 1
  mid : TcpSpec.Mid P L a.choice a.engine
  clear : a.engine.tcb.Clear
  stamp : TcpSpec.EStamp a.engine
  off : a.choice.reopenTimeWait = false
  free : a.engine.Free ((k + 1) * TcpSpec.engineReserve.ip) ((k + 1) * TcpSpec.engineReserve.user)
  segments : a.engine.tcb.unackedSegments ≤ 2
  iss : a.engine.tcb.IssBelow
  words : a.engine.tcb.WordsWithin 0

/-- A command's public step theorem applies wherever `CommandReady` holds. -/
theorem CommandReady.event {W : World B S} {x : types.Command B}
    (thm : CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {P : TcpSpec.SocketPair} {L : UInt64} {k : Nat} (h : CommandReady P L k a) (rel : Rel W s a) :
    ∃ s' e', TcpConnection.command_event W.asRef W.asMut W.clone W.services s x = ok s' ∧
      TcpSpec.TakeAbove W.source a.choice a.engine (command W.view x) e' ∧
      Rel W s' { a with engine := e' } :=
  thm s a P L rel h.near h.mid h.clear h.stamp h.off
    (h.free.mono (by simp only [TcpSpec.engineReserve]; omega)
      (by simp only [TcpSpec.engineReserve]; omega))

/-- After a command whose events move no position and keep the segment
count bounded, `CommandReady` holds again with one reserve less. -/
theorem CommandReady.after {src : TcpSpec.IssSource} {P : TcpSpec.SocketPair} {L : UInt64}
    {k : Nat} {a : TcpSpec.Shell} {x : TcpSpec.Command} {e' : TcpSpec.Engine}
    (h : CommandReady P L (k + 1) a) (take : TcpSpec.TakeAbove src a.choice a.engine x e')
    (still : ∀ iss, (x.event iss).Still = true) (segments : e'.tcb.unackedSegments ≤ 2) :
    CommandReady P L k { a with engine := e' } := by
  have free8 : a.engine.Free TcpSpec.engineReserve.ip TcpSpec.engineReserve.user :=
    h.free.mono (by simp only [TcpSpec.engineReserve]; omega)
      (by simp only [TcpSpec.engineReserve]; omega)
  obtain ⟨mid', clear'⟩ := take.mid h.off h.mid h.clear (h.near.mono (by norm_num))
    (h.words.mono (by norm_num)) free8 h.stamp
  have stamp' := take.stamp h.mid free8 h.stamp
  obtain ⟨iss, -, -, rfl⟩ := take
  have kept := step_kept_still a.engine.tcb a.choice a.engine.tcb.now (still iss)
  have tcb := TcpSpec.enqueue_tcb_clear a.engine
    (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now (x.event iss)) h.mid.clear
  refine ⟨?_, mid', clear', stamp', h.off, ?_, segments, mid'.carried.2.2.2.2.1, ?_⟩
  · show (TcpSpec.enqueue _ _).tcb.Within 1
    rw [tcb]
    exact h.near.congr kept.1 kept.2.1
  · show (TcpSpec.enqueue _ _).Free _ _
    apply free_after _ _ _ h.mid.clear
    exact h.free.mono (by simp only [TcpSpec.engineReserve]; omega)
      (by simp only [TcpSpec.engineReserve]; omega)
  · show (TcpSpec.enqueue _ _).tcb.WordsWithin 0
    rw [tcb]
    have notDeliver : x.event iss ≠ .deliver := by cases x <;> simp [TcpSpec.Command.event]
    exact h.words.keep (TcpSpec.step_still_grows _ _ _ _ (still iss) notDeliver)

/-- The machine's start for the default configuration at the test sizes. -/
abbrev defaultStart (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) : TcpSpec.Shell :=
  startOf (plainWorld src pair) 64#usize 64#usize 160#usize defaultConfig

/-- At the start, every premise holds, with room for two commands. -/
theorem start_ready (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair)
    (init : (TcpSpec.shell src TcpSpec.engineReserve (defaultStart src pair)).init
      (defaultStart src pair)) :
    CommandReady (defaultStart src pair).engine.pair
      (defaultStart src pair).engine.tcb.deliveryLimit 2 (defaultStart src pair) := by
  have inv := (TcpSpec.shell_laws src (defaultStart src pair)).inv_init init
  obtain ⟨mid, clear, off⟩ := TcpSpec.inv_mid inv
  obtain ⟨live, -, room⟩ := (TcpSpec.start_room src _ init).2
  refine ⟨(TcpSpec.Engine.within_of_live live).mono (by norm_num), mid, clear,
    TcpSpec.inv_stamp inv, off, ?_, mid.carried.2.2.2.1, mid.carried.2.2.2.2.1,
    TcpSpec.Engine.wordsWithin_of_live live mid.carried⟩
  · exact room.mono (by simp [TcpSpec.engineReserve]) (by simp [TcpSpec.engineReserve])

/-- From the state `TcpConnection::new` returns for the default
configuration, the passive OPEN and then Nagle off each run by their public
step theorems, every premise of both discharged from the machine, and the
state after both meets the premises again. -/
theorem passive_open_then_nagle (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    ∃ s0 s1 s2 e1 e2,
      TcpConnection.new 8#usize 160#usize 1040#usize 65536#usize 1024#usize 64#usize 64#usize 64#usize
        sliceRef sliceMut sliceClone (plainServices src pair) defaultConfig () = ok (some s0) ∧
      TcpConnection.command_event sliceRef sliceMut sliceClone (plainServices src pair) s0 .PassiveOpen =
        ok s1 ∧
      TcpSpec.TakeAbove src (defaultStart src pair).choice (defaultStart src pair).engine
        .passiveOpen e1 ∧
      TcpConnection.command_event sliceRef sliceMut sliceClone (plainServices src pair) s1
        (.SetNagle false) = ok s2 ∧
      TcpSpec.TakeAbove src (defaultStart src pair).choice e1 (.setNagle false) e2 ∧
      Rel (plainWorld src pair) s2 { defaultStart src pair with engine := e2 } ∧
      CommandReady (defaultStart src pair).engine.pair
        (defaultStart src pair).engine.tcb.deliveryLimit 0
        { defaultStart src pair with engine := e2 } := by
  obtain ⟨s0, hnew, rel0, init⟩ := start_rel src pair
  have r0 := start_ready src pair init
  obtain ⟨s1, e1, h1, take1, rel1⟩ := r0.event (passive_open_event (plainWorld src pair)) rel0
  have r1 := r0.after take1 (fun _ => rfl) (by
    obtain ⟨iss, -, -, rfl⟩ := take1
    rw [TcpSpec.enqueue_tcb_clear _ _ r0.mid.clear]
    exact Eq.trans_le (b := 0) rfl (by norm_num))
  obtain ⟨s2, e2, h2, take2, rel2⟩ :=
    r1.event (set_nagle_event (plainWorld src pair) false) rel1
  have r2 := r1.after take2 (fun _ => rfl) (by
    obtain ⟨iss, -, -, rfl⟩ := take2
    rw [TcpSpec.enqueue_tcb_clear _ _ r1.mid.clear]
    obtain ⟨iss1, -, -, rfl⟩ := take1
    rw [TcpSpec.enqueue_tcb_clear _ _ r0.mid.clear]
    exact Eq.trans_le (b := 0) rfl (by norm_num))
  exact ⟨s0, s1, s2, e1, e2, hnew, h1, take1, h2, take2, rel2, r2⟩

#print axioms step_kept_still
#print axioms free_after
#print axioms start_ready
#print axioms passive_open_then_nagle

end TcpEngineRefines
