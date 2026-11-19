import TcpEngineSpec.StepMoves
import TcpEngineSpec.ShellInv
import TcpEngineSpec.Opened
import TcpEngineSpec.IssRange

/-!
Everything a core may read of the spec state at an event's start, as one
structure (the Fable audit of 2026-11-18, decisions D3 and D9). A core takes
`Ready c t` and no other spec-only premise.

`opened` (a readable state has not taken the peer's FIN) comes from the
inductive form `Tcb.Opened`: once the peer's FIN is taken the connection is
in CLOSE-WAIT, CLOSING, LAST-ACK or TIME-WAIT until a flush clears it (RFC
9293 section 3.10.7.4, eighth step; `takeFin` leaves every readable state).
`counts` are the word bounds the receive cores compute with.
-/

namespace TcpSpec

set_option pp.structureInstances false

/-- The counters the receive path adds to, and the local MSS it compares
them with, inside the words the engine computes them in. -/
def Tcb.Counts (t : Tcb) : Prop :=
  t.unackedBytes < 2 ^ 62 ∧ t.unackedSegments < 2 ^ 62 ∧ t.localMss < 2 ^ 62

/-- The octets received since the last ACK fit a word: they are at most
RCV.NXT (`Tcb.Unacked`), which is below `2^62` up to three events past the
machine's margin. -/
theorem Tcb.Unacked.bytes_lt {t : Tcb} {n : Nat} (u : t.Unacked) (w : t.Within n) (few : n ≤ 3) :
    t.unackedBytes < 2 ^ 62 := by
  have rcv := w.2
  rw [horizon_margin] at rcv
  have spread : (n : Int) * 2 ^ 32 ≤ 3 * 2 ^ 32 :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by norm_num)
  have := u.1
  omega

/-- Everything a core may read of the spec state at an event's start. -/
structure Ready (c : Choice) (t : Tcb) : Prop where
  wf : t.Wf
  allowed : Allowed t c
  positions : Positions t
  clock : t.now < horizon
  stale : ∀ h ∈ t.tsHistory, h.2.2 ≤ t.sndUna → t.sndUna = t.sndNext
  side : ∃ S Y D, SendReach.Side S Y D t
  opened : readable t.state = true → t.peerFin = false
  counts : t.Counts
  /-- While the connection holds sequence space, its ISS is in `[2^32,
  2^33)` and at or below SND.UNA (`Tcb.IssBelow`, kept by `step_issBelow`). -/
  iss : t.IssBelow

/-- `Ready` from the machine's invariants between the parts of a step. -/
theorem Ready.of_mid {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine}
    (m : Mid P L c e) (st : EStamp e) (p : Positions e.tcb) (clock : e.tcb.now < horizon)
    (opened : e.tcb.Opened) (counts : e.tcb.Counts) (iss : e.tcb.IssBelow) : Ready c e.tcb := by
  obtain ⟨⟨stamped, -⟩, S, Y, side⟩ := st
  exact ⟨m.wf.1, m.allowed, p, clock, stamped.stale, ⟨S, Y, e.ipCapacity, side.1⟩,
    opened.readable, counts, iss⟩

/-- SND.UNA and SND.NXT are at least `2^32` while the connection holds
sequence space. -/
theorem Ready.sndPositions {c : Choice} {t : Tcb} (r : Ready c t)
    (holds : holdsSequence t.state = true) : 2 ^ 32 ≤ t.sndUna ∧ 2 ^ 32 ≤ t.sndNext :=
  ⟨r.iss.una holds, r.iss.nxt r.wf holds⟩

/-- `Ready` from the spec invariants the machine carries: `opened` from
`Tcb.Opened` and the octet count from `Tcb.Unacked` and the margin (`Within
n`, at most three events past it). The segment count has no bound in the
spec (a reception batch of any length adds to it), so it stays a premise;
the local MSS is a setting no event changes. -/
theorem Ready.of_inv {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine} {n : Nat}
    (m : Mid P L c e) (st : EStamp e) (p : Positions e.tcb) (clock : e.tcb.now < horizon)
    (opened : e.tcb.Opened) (unacked : e.tcb.Unacked) (near : e.tcb.Within n) (few : n ≤ 3)
    (segments : e.tcb.unackedSegments < 2 ^ 62) (mss : e.tcb.localMss < 2 ^ 62)
    (iss : e.tcb.IssBelow) :
    Ready c e.tcb :=
  Ready.of_mid m st p clock opened ⟨unacked.bytes_lt near few, segments, mss⟩ iss

/-! ## The clock part of a step -/

/-- The polls of the clock, each with room for its own work, keep the
positions, and a TCB at most one cycle past the margin stays so. -/
theorem Clock.positions_go {k : Reserve} {c : Choice} {n : Nat} {s s' : Engine} {target : Tick}
    {did : Bool} (clock : Clock k c n s target did s') (noReopen : c.reopenTimeWait = false) :
    s.Wf → s.previousTimeWait = none → Positions s.tcb →
      Positions s'.tcb ∧ (s.tcb.Within 1 → s'.tcb.Within 1) := by
  induction clock with
  | rest _ =>
    intro wf _ p
    exact ⟨p.congr (advance_wf wf.1 _) rfl rfl rfl rfl rfl, fun w => w.congr rfl rfl⟩
  | stall _ _ _ =>
    intro _ _ p
    exact ⟨p, id⟩
  | @service n s target d did s' _ _ room _ ih =>
    intro wf clear p
    have tcb := enqueue_tcb_clear s (step s.tcb c target .poll) clear
    have m : Moves s.tcb (step s.tcb c target .poll).1 :=
      step_moves_of wf.1 p (fun t0 wf0 p0 => poll_moves t0 c wf0 p0)
    have ps := positions_step (n := 0) (Engine.within_of_live room.1) (by norm_num) p
      (step_wf s.tcb c target .poll wf.1) m
    rw [← tcb] at ps
    have r := ih (enqueue_wf s _ wf (step_wf s.tcb c target .poll wf.1))
      (enqueue_noReopen s c target .poll clear noReopen) ps.1
    exact ⟨r.1, fun _ => r.2 ps.2⟩
  | out =>
    intro _ _ p
    exact ⟨p, id⟩

/-- The clock part of a step keeps the positions, and from a live engine
ends at most one event past the margin: each poll starts with `WorkRoom`. -/
theorem Clock.positions {k : Reserve} {c : Choice} {n : Nat} {s s' : Engine} {target : Tick}
    {did : Bool} (clock : Clock k c n s target did s') (wf : s.Wf)
    (noReopen : c.reopenTimeWait = false) (clear : s.previousTimeWait = none)
    (p : Positions s.tcb) :
    Positions s'.tcb ∧ (¬ s.Spent → s'.tcb.Within 1) :=
  let r := Clock.positions_go clock noReopen wf clear p
  ⟨r.1, fun live => r.2 ((Engine.within_of_live live).mono (by norm_num))⟩

/-! ## The finalizer's short path -/

/-- A fold that appends every non-segment effect and keeps its state, over
a list with no segment, appends the list. -/
theorem foldl_plain {α : Type} (f : α × List Effect → Effect → α × List Effect)
    (other : ∀ acc e, (∀ p, e ≠ .segment p) → f acc e = (acc.1, acc.2 ++ [e])) :
    ∀ (l : List Effect) (a : α) (pre : List Effect), (∀ e ∈ l, ∀ p, e ≠ .segment p) →
      l.foldl f (a, pre) = (a, pre ++ l) := by
  intro l
  induction l with
  | nil => intro a pre _; simp
  | cons e rest ih =>
    intro a pre hp
    simp only [List.foldl_cons]
    rw [other (a, pre) e (hp e (List.mem_cons_self ..))]
    exact (ih a (pre ++ [e]) (fun x hx => hp x (List.mem_cons_of_mem _ hx))).trans (by simp)

/-- With no segment among the effects, `finishEffects` changes nothing:
it decorates and records only segments. -/
theorem finishEffects_plain (before t : Tcb) (es : List Effect)
    (plain : ∀ e ∈ es, ∀ p, e ≠ .segment p) : finishEffects before t es = (t, es) := by
  unfold finishEffects
  dsimp only
  split
  · rename_i piggy
    exfalso
    obtain ⟨e, mem, he⟩ := List.any_eq_true.mp piggy
    cases e with
    | segment q => exact plain _ mem q rfl
    | _ => simp at he
  · rw [foldl_plain _ ?_ es t [] plain, List.nil_append]
    intro acc e h
    cases e with
    | segment q => exact absurd rfl (h q)
    | _ => rfl

#print axioms Tcb.Unacked.bytes_lt
#print axioms Ready.of_mid
#print axioms Ready.of_inv
#print axioms Ready.sndPositions
#print axioms Clock.positions
#print axioms finishEffects_plain

end TcpSpec
