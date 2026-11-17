import TcpEngineSpec.ReceiveMemory
import TcpEngineSpec.ByteStream

/-!
Owned TCP receive output. A delivery uses the configured machine-sized
range limit and consumes an ordered prefix immediately. No read grant is
stored. The semantic allocator here charges the complete delivered payload;
a runtime ring must copy into an owned allocation or transfer its backing.
This is not a zero-copy refinement of a borrowed receive ring.
-/

namespace TcpSpec.Owned

set_option pp.structureInstances false

def dataRanges (effects : List Effect) : List Range :=
  effects.filterMap (fun
    | .data span => some span
    | _ => none)

def readyRange (t : Tcb) : Range :=
  let bytes := t.ready.take (min t.deliveryLimit.toNat t.ready.length)
  ⟨bytes, bytes.length⟩

theorem deliver_ranges (t : Tcb) :
    dataRanges (deliver t).2 =
      if min t.deliveryLimit.toNat t.ready.length = 0 then [] else [readyRange t] := by
  unfold deliver
  dsimp only
  split
  · split <;> rfl
  · unfold dataRanges
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
]
    cases t.rcvUp <;> simp only
    all_goals split_ifs <;> simp [readyRange, acknowledgment]

theorem deliver_ready (t : Tcb) :
    (deliver t).1.ready = t.ready.drop (min t.deliveryLimit.toNat t.ready.length) := by
  unfold deliver
  dsimp only
  split
  · rename_i empty
    split <;> simp [empty]
  · rfl

theorem deliver_limit (t : Tcb) : (deliver t).1.deliveryLimit = t.deliveryLimit := by
  unfold deliver
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem deliver_count (t : Tcb) :
    (deliver t).1.delivered = t.delivered + min t.deliveryLimit.toNat t.ready.length := by
  unfold deliver
  dsimp only
  split
  · rename_i empty
    split <;> simp [empty]
  · simp only [List.length_take]
    omega

/-- Concatenated received bytes are conserved exactly across the
ownership transfer; write boundaries have no role in this statement. -/
theorem deliver_conserves (t : Tcb) :
    (dataRanges (deliver t).2).flatMap (·.bytes) ++ (deliver t).1.ready = t.ready := by
  rw [deliver_ranges, deliver_ready]
  split
  · rename_i empty
    simp [empty]
  · simp [readyRange]

theorem delivered_range_bound {t : Tcb} {span : Range}
    (output : span ∈ dataRanges (deliver t).2) :
    0 < span.bytes.length ∧ span.bytes.length ≤ t.deliveryLimit.toNat ∧
      span.bytes.length ≤ t.ready.length ∧ span.backing = span.bytes.length := by
  rw [deliver_ranges] at output
  split at output
  · cases output
  · rename_i nonempty
    simp only [List.mem_singleton] at output
    subst span
    simp only [readyRange, List.length_take]
    rw [Nat.min_eq_left (Nat.min_le_right t.deliveryLimit.toNat t.ready.length)]
    exact ⟨Nat.pos_of_ne_zero nonempty, Nat.min_le_left _ _, Nat.min_le_right _ _, trivial⟩

/-- Shared segment and allocation limits apply to the actual output
owner. The backing charge remains the full allocation handed upward. -/
theorem delivered_range_fits {limits : Limits} {t : Tcb} {span : Range}
    (output : span ∈ dataRanges (deliver t).2)
    (segment : t.deliveryLimit.toNat ≤ limits.segment)
    (allocation : t.deliveryLimit.toNat ≤ limits.backing) : span.footprint.Fits limits := by
  have bound := delivered_range_bound output
  exact ⟨bound.1, bound.2.1.trans segment, by change span.backing ≤ limits.backing; rw [bound.2.2.2]; exact bound.2.1.trans allocation⟩

/-- EOF is never produced by this service while any earlier byte remains
in TCP's ready queue, even after FIN or with a zero delivery limit. -/
theorem deliver_end {t : Tcb} (ended : .endOfStream ∈ (deliver t).2) :
    t.ready = [] ∧ t.peerFin = true ∧ t.endSent = false ∧ (deliver t).1.endSent = true := by
  unfold deliver at ended ⊢
  dsimp only at ended ⊢
  split at ended
  · rename_i empty
    simp only [empty, ite_true]
    split at ended
    · rename_i endReady
      have conditions : t.peerFin = true ∧ t.ready = [] ∧ t.endSent = false := by
        simpa using endReady
      simp only [endReady, ite_true]
      exact ⟨conditions.2.1, conditions.1, conditions.2.2, trivial⟩
    · simp at ended
  · rename_i nonempty
    cases h : t.rcvUp <;> simp only [h] at ended
    all_goals split_ifs at ended <;> simp_all [acknowledgment]

/-- Holds has real work: an immediate delivery advances the byte count or
reports the pending EOF. It cannot be discharged by an unrelated notice. -/
theorem deliver_progress {t : Tcb} (ready : Deliverable t) :
    t.delivered < (deliver t).1.delivered ∨
      (t.endSent = false ∧ (deliver t).1.endSent = true) := by
  rcases ready with ⟨nonempty, positive⟩ | ⟨fin, empty, pending⟩
  · left
    rw [deliver_count]
    have length : 0 < t.ready.length := List.length_pos_iff.mpr nonempty
    omega
  · right
    simp [deliver, fin, empty, pending]

theorem deliver_shortens {t : Tcb} (nonempty : t.ready ≠ []) (positive : 0 < t.deliveryLimit.toNat) :
    (deliver t).1.ready.length < t.ready.length := by
  rw [deliver_ready, List.length_drop]
  have length : 0 < t.ready.length := List.length_pos_iff.mpr nonempty
  omega

#print axioms deliver_conserves
#print axioms delivered_range_fits
#print axioms deliver_end
#print axioms deliver_progress
#print axioms deliver_shortens

theorem dataRanges_append (first second : List Effect) :
    dataRanges (first ++ second) = dataRanges first ++ dataRanges second := by
  simp only [dataRanges, List.filterMap_append]

private theorem dataRanges_without_bareAck (effects : List Effect) :
    dataRanges (effects.filter (fun e => !bareAck e)) = dataRanges effects := by
  induction effects with
  | nil => rfl
  | cons effect rest ih =>
    cases effect <;> simp only [List.filter_cons]
    all_goals split <;> simp_all [dataRanges, bareAck]

private theorem foldl_ranges {α : Type} (values : α → List Range) (f : α → Effect → α)
    (kept : ∀ acc effect, values (f acc effect) = values acc ++ dataRanges [effect])
    (effects : List Effect) (acc : α) :
    values (effects.foldl f acc) = values acc ++ dataRanges effects := by
  induction effects generalizing acc with
  | nil => simp [dataRanges]
  | cons effect rest ih =>
    rw [List.foldl_cons, ih, kept]
    rw [List.append_assoc, ← dataRanges_append]
    rfl

/-- Segment decoration and ACK coalescing preserve the exact owners.
They cannot replace an owned range by a reconstructed payload. -/
theorem finishEffects_ranges (before t : Tcb) (effects : List Effect) :
    dataRanges (finishEffects before t effects).2 = dataRanges effects := by
  unfold finishEffects
  dsimp only
  refine Eq.trans (foldl_ranges (fun acc : Tcb × List Effect => dataRanges acc.2) _ ?_ _ _) ?_
  · intro acc effect
    cases effect <;> simp [dataRanges]
  · simp only [dataRanges, List.filterMap_nil, List.nil_append]
    split
    · exact dataRanges_without_bareAck effects
    · rfl

theorem finalize_ranges (before after : Tcb) (choice : Choice) (refresh : Bool)
    (effects : List Effect) :
    dataRanges (finalize before choice refresh after effects).2 = dataRanges effects := by
  unfold finalize
  dsimp only
  rw [finishEffects_ranges]
  simp only [dataRanges_append]
  split_ifs <;> simp [dataRanges]

theorem step_delivery_ranges (t : Tcb) (choice : Choice) :
    dataRanges (step t choice t.now .deliver).2 = dataRanges (deliver t).2 := by
  simp only [step, advance, max_self, quietBlocked, Bool.false_eq_true, ite_false,
    stepCore, quiet]
  exact finalize_ranges t _ choice _ _

/-- Byte-owning effects are appended to the public application queue
unchanged. Enqueue routes packets to IP but never routes stream data there. -/
theorem enqueue_ranges (before : Engine) (result : Tcb × List Effect) :
    dataRanges (enqueue before result).userQueue =
      dataRanges before.userQueue ++ dataRanges result.2 := by
  unfold enqueue
  dsimp only
  repeat' split
  all_goals
    exact foldl_ranges (fun out : Engine => dataRanges out.userQueue) _
      (by intro acc effect; cases effect <;> simp [dataRanges]) _ _

#print axioms finishEffects_ranges
#print axioms step_delivery_ranges
#print axioms enqueue_ranges

def receiveView (t : Tcb) : List UInt8 × UInt64 × Nat × Bool :=
  (t.ready, t.deliveryLimit, t.delivered, t.endSent)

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

theorem step_delivery_receiveView (t : Tcb) (choice : Choice) :
    receiveView (step t choice t.now .deliver).1 = receiveView (deliver t).1 := by
  simp only [step, advance, max_self, quietBlocked, Bool.false_eq_true, ite_false,
    stepCore, quiet]
  exact finalize_receiveView t _ choice _ _

/-- A public delivery appends the owners produced from TCP's ready bytes,
with no reconstruction in timer processing or the output router. -/
theorem public_delivery_ranges {source : IssSource} {engine next : Engine}
    (step : EngineStep source engine (.event .deliver) .none next) :
    dataRanges next.userQueue = dataRanges engine.userQueue ++ dataRanges (deliver engine.tcb).2 := by
  cases step
  rw [enqueue_ranges, step_delivery_ranges]

/-- Every element is the complete actual effect list from a delivery
step, including its ACK and urgent metadata. No effect is discarded to
construct this finite service sequence. -/
inductive DeliveryDrain : Tcb → List (List Effect) → Tcb → Prop where
  | done (t : Tcb) (empty : t.ready = []) : DeliveryDrain t [] t
  | next (t : Tcb) (waiting : t.ready ≠ []) {calls : List (List Effect)} {last : Tcb}
      (rest : DeliveryDrain (step t {} t.now .deliver).1 calls last) :
      DeliveryDrain t ((step t {} t.now .deliver).2 :: calls) last

/-- With no new input interleaved, the configured positive range size
drains all buffered bytes in at most one delivery step per byte. This
counts actual TCP steps and retains every produced effect. Scheduling and
draining those effects through bounded public queues is a separate duty. -/
theorem finite_delivery (t : Tcb) (positive : 0 < t.deliveryLimit.toNat) :
    ∃ calls last, DeliveryDrain t calls last ∧
      (calls.flatMap dataRanges).flatMap (·.bytes) = t.ready ∧
      calls.length ≤ t.ready.length ∧ last.ready = [] := by
  have general : ∀ n (t : Tcb), t.ready.length = n → 0 < t.deliveryLimit.toNat →
      ∃ calls last, DeliveryDrain t calls last ∧
        (calls.flatMap dataRanges).flatMap (·.bytes) = t.ready ∧
        calls.length ≤ t.ready.length ∧ last.ready = [] := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t size positive
      by_cases empty : t.ready = []
      · exact ⟨[], t, .done t empty, by simp [empty], by simp, empty⟩
      · let next := (step t {} t.now .deliver).1
        have view := step_delivery_receiveView t {}
        have ready : next.ready = (deliver t).1.ready := congrArg Prod.fst view
        have limit : next.deliveryLimit = t.deliveryLimit :=
          (congrArg (fun v => v.2.1) view).trans (deliver_limit t)
        have smaller : next.ready.length < t.ready.length := by
          rw [ready]
          exact deliver_shortens empty positive
        obtain ⟨calls, last, drained, conserved, count, finished⟩ :=
          ih next.ready.length (by omega) next rfl (by simpa only [limit] using positive)
        refine ⟨(step t {} t.now .deliver).2 :: calls, last, .next t empty drained, ?_, ?_, finished⟩
        · simp only [List.flatMap_cons, List.flatMap_append, conserved, step_delivery_ranges]
          rw [ready]
          exact deliver_conserves t
        · simp only [List.length_cons]
          omega
  exact general t.ready.length t rfl positive

#print axioms step_delivery_receiveView
#print axioms public_delivery_ranges
#print axioms finite_delivery

end TcpSpec.Owned

