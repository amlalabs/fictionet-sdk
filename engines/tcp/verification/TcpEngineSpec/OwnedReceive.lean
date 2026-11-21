import TcpEngineSpec.ReceiveMemory
import TcpEngineSpec.ByteStream

/-!
TCP receive output, read in place. The ready text stays in TCP's receive
buffer (`Tcb.ready`) until the application reads it where it lies and says
how much it took (`Event.consumed`, RFC 9293 section 3.9.1.3). No result
given to the application carries received octets, so nothing is copied out
of the buffer and no range is handed upward. Consuming takes an ordered
prefix of the ready text, once; the end of the stream is told only after
all of it is taken.
-/

namespace TcpSpec.Owned

set_option pp.structureInstances false

theorem consume_ready (t : Tcb) (count : Nat) :
    (consume t count).1.ready = t.ready.drop count := by
  unfold consume
  dsimp only
  split
  · rename_i none
    have empty : count = 0 ∨ t.ready = [] := by
      rcases Nat.eq_zero_or_pos count with zero | positive
      · exact Or.inl zero
      · right
        apply List.eq_nil_of_length_eq_zero
        omega
    rcases empty with zero | empty
    · simp [zero]
    · simp [empty]
  · rename_i some
    simp only
    rcases Nat.le_total count t.ready.length with le | ge
    · rw [Nat.min_eq_left le]
    · rw [Nat.min_eq_right ge, List.drop_eq_nil_of_le ge, List.drop_length]

theorem consume_count (t : Tcb) (count : Nat) :
    (consume t count).1.delivered = t.delivered + min count t.ready.length := by
  unfold consume
  dsimp only
  split
  · rename_i none
    simp only [none, Nat.add_zero]
  · rfl

/-- The received bytes are conserved exactly: what the application took is
the prefix it read in place, and the rest stays ready. -/
theorem consume_conserves (t : Tcb) (count : Nat) :
    t.ready.take count ++ (consume t count).1.ready = t.ready := by
  rw [consume_ready]
  exact List.take_append_drop count t.ready

/-- Consuming never tells the end of the stream and never hands received
octets upward: its results are urgent reports and a window update. -/
theorem consume_end (t : Tcb) (count : Nat) : .endOfStream ∉ (consume t count).2 := by
  unfold consume
  dsimp only
  split
  · simp
  · cases t.rcvUp <;> simp only
    all_goals split_ifs <;> simp [acknowledgment]

/-- EOF is never told while any earlier byte remains in TCP's ready text. -/
theorem deliver_end {t : Tcb} (ended : .endOfStream ∈ (deliver t).2) :
    t.ready = [] ∧ t.peerFin = true ∧ t.endSent = false ∧ (deliver t).1.endSent = true := by
  unfold deliver at ended ⊢
  split at ended
  · rename_i endReady
    have conditions : t.peerFin = true ∧ t.ready = [] ∧ t.endSent = false := by
      simpa using endReady
    simp only [endReady, ite_true]
    exact ⟨conditions.2.1, conditions.1, conditions.2.2, trivial⟩
  · simp at ended

/-- Delivery has real work: a pending end of the stream is told. It cannot
be discharged by an unrelated notice. -/
theorem deliver_progress {t : Tcb} (ready : Deliverable t) :
    t.endSent = false ∧ (deliver t).1.endSent = true := by
  obtain ⟨fin, empty, pending⟩ := ready
  exact ⟨pending, by simp [deliver, fin, empty, pending]⟩

#print axioms consume_conserves
#print axioms consume_end
#print axioms deliver_end
#print axioms deliver_progress

def receiveView (t : Tcb) : List UInt8 × Nat × Bool :=
  (t.ready, t.delivered, t.endSent)

theorem finishEffects_receiveView (before t : Tcb) (effects : List Effect) :
    receiveView (finishEffects before t effects).1 = receiveView t := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => receiveView acc.1 = receiveView t)
  · intro acc effect kept
    cases effect <;> exact kept
  · rfl

theorem finalize_receiveView (before after : Tcb) (choice : Choice) (refresh : Bool)
    (effects : List Effect) :
    receiveView (finalize before choice refresh after effects).1 = receiveView after := by
  unfold finalize
  dsimp only
  exact finishEffects_receiveView before _ _

/-- A step that consumes leaves the receive view `consume` gives: timer
processing and finishing the effects change none of it. -/
theorem step_consume_receiveView (t : Tcb) (choice : Choice) (count : Nat) :
    receiveView (step t choice t.now (.consumed count)).1 = receiveView (consume t count).1 := by
  simp only [step, advance, max_self, quietBlocked, Bool.false_eq_true, ite_false,
    stepCore, quiet]
  exact finalize_receiveView t _ choice _ _

/-- One step that consumes all the ready text leaves none. -/
theorem consume_all (t : Tcb) (choice : Choice) :
    (step t choice t.now (.consumed t.ready.length)).1.ready = [] := by
  have view := step_consume_receiveView t choice t.ready.length
  have ready : (step t choice t.now (.consumed t.ready.length)).1.ready =
      (consume t t.ready.length).1.ready := congrArg Prod.fst view
  rw [ready, consume_ready, List.drop_length]

#print axioms step_consume_receiveView
#print axioms consume_all

end TcpSpec.Owned
