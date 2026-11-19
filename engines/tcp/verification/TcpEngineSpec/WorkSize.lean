import TcpEngineSpec.SendRun
import TcpEngineSpec.WorkSort

/-!
# The size a step can walk (check 5)

`size t` is the number of cells of every list a step of the engine walks
in the TCB: held and unread text, unsent text, the retransmission queue
(text plus two per entry), the timestamp send history, the reported-block
record, the SACK scoreboard, the deferred segments of a reception batch
(text, options and one each) and the retained peer SYN (text and option
cells).

`size_bound`: under the send-side invariant (`Side S Y D`) and the receive
storage bound (`Tcb.ReceiveFits`, a sorted-and-separated scoreboard), the
size is at most `sizeBound C S Y D`, linear in the receive buffer `C`, the
send buffer `S` and the largest retained arrival `Y`, plus `D` deferred
segments of at most `S + 4` cells each. Every list a step walks is at most
the size of the TCB it walks (or the step's own input), so this bounds
each walk of every handler in configuration terms.
-/

namespace TcpSpec.Work

set_option autoImplicit false
set_option pp.structureInstances false

open TcpSpec.SendReach
open TcpSpec.Scoreboard (optionCells Sep sep_length)

/-- Cells of the retransmission queue: text plus two per entry. -/
def outCells : List Sent → Nat
  | [] => 0
  | s :: rest => s.data.length + 2 + outCells rest

/-- Cells of a list of segments: text, options and one each. -/
def segCells : List Segment → Nat
  | [] => 0
  | p :: rest => p.data.length + p.options.length + 1 + segCells rest

/-- Cells of the retained SYN. -/
def retainedCells : Option Segment → Nat
  | none => 0
  | some p => p.data.length + optionCells p

/-- Every cell of the TCB a step walks. -/
def size (t : Tcb) : Nat :=
  t.held.length + t.ready.length + t.unsent.length + outCells t.outstanding +
    t.tsHistory.length + t.sackHistory.length + t.peerSacks.length +
    segCells t.deferredSegments + retainedCells t.retainedSyn

/-- The configuration bound on `size`. -/
def sizeBound (C S Y D : Nat) : Nat := C + 7 * S + 18 + Y + D * (S + 4)

theorem outCells_eq (l : List Sent) : outCells l = dataCells l + 2 * l.length := by
  induction l with
  | nil => rfl
  | cons s rest ih => simp only [outCells, dataCells, List.length_cons, ih]; omega

/-- A chain has at most as many entries as positions. -/
theorem chain_entries (lo hi : Int) (l : List Sent) (h : Chain lo hi l) :
    l.length ≤ seqCells l := by
  induction l generalizing lo with
  | nil => simp [seqCells]
  | cons s rest ih =>
    obtain ⟨_, pos, tail⟩ := h
    have := ih _ tail
    simp only [seqCells, List.length_cons]
    omega

theorem entries_le {S Y D : Nat} (t : Tcb) (h : Side S Y D t) :
    t.outstanding.length ≤ S + 2 := by
  cases hs : holdsSequence t.state
  · rw [h.idle hs]; simp
  · have chain := h.chain hs
    have := chain_entries _ _ _ chain
    have sum := chain_sum _ _ _ chain
    have fl := h.flight
    omega

theorem segCells_le {B D : Nat} (l : List Segment) (plain : ∀ p ∈ l, PlainSeg B p)
    (len : l.length ≤ D) : segCells l ≤ D * (B + 3) := by
  induction l generalizing D with
  | nil => simp [segCells]
  | cons p rest ih =>
    have hp := plain p List.mem_cons_self
    obtain ⟨d, o, _⟩ := hp
    cases D with
    | zero => simp at len
    | succ D' =>
      have := ih (fun q hq => plain q (List.mem_cons_of_mem p hq)) (by simp at len; omega)
      simp only [segCells, Nat.succ_mul]
      omega

theorem size_bound {S Y D C : Nat} (t : Tcb) (h : Side S Y D t) (fits : t.ReceiveFits)
    (cap : t.receiveCapacity = C) (sep : Sep t.peerSacks) :
    size t ≤ sizeBound C S Y D := by
  have room := h.room
  have ent := entries_le t h
  have ts := h.tsLen
  have sh := h.sackHist
  have ps : t.peerSacks.length ≤ S + 2 :=
    (sep_length _ _ _ sep h.sackRange).trans h.flight
  have df := segCells_le t.deferredSegments h.deferred h.deferredLen
  have rt : retainedCells t.retainedSyn ≤ Y := by
    cases e : t.retainedSyn with
    | none => simp [retainedCells]
    | some p => exact h.retained p e
  have oc := outCells_eq t.outstanding
  unfold Tcb.ReceiveFits at fits
  unfold size sizeBound
  have : D * (S + 1 + 3) = D * (S + 4) := rfl
  omega

end TcpSpec.Work
