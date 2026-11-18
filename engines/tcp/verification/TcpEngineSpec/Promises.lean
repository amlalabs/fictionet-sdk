import TcpEngineSpec.Effects
import TcpEngineSpec.Shell

/-!
The machine's promise to the application (`Effect.Promised`, Shell.lean)
holds for every result any step gives: only `deliver` makes a range of
received text (`.data`), and that range is nonempty, at most the delivery
limit, and owns exactly its octets (RFC 9293 sections 3.9.1.3 and 3.10.3).
Every other result carries no octets, so it keeps the promise trivially;
the lemmas below follow each function `stepCore`, `finalize` and
`finishEffects` reach, in the shape of Effects.lean's count lemmas.
-/

namespace TcpSpec

/-- Every result in `es` keeps the promise for delivery limit `L`. -/
def Good (L : UInt64) (es : List Effect) : Prop := ∀ u ∈ es, u.Promised L

theorem Good.nil (L : UInt64) : Good L [] := by
  intro u h
  cases h

theorem Good.append {L : UInt64} {xs ys : List Effect} (hx : Good L xs) (hy : Good L ys) :
    Good L (xs ++ ys) := by
  intro u h
  rcases List.mem_append.mp h with h | h
  · exact hx u h
  · exact hy u h

theorem Good.sub {L : UInt64} {xs ys : List Effect} (h : Good L xs) (sub : ∀ u ∈ ys, u ∈ xs) :
    Good L ys :=
  fun u m => h u (sub u m)

theorem goodIte {L : UInt64} {p : Prop} [Decidable p] {x y : Tcb × List Effect}
    (hx : Good L x.2) (hy : Good L y.2) : Good L (if p then x else y).2 := by
  split
  · exact hx
  · exact hy

theorem goodIte3 {β : Type} {L : UInt64} {p : Prop} [Decidable p] {x y : Tcb × List Effect × β}
    (hx : Good L x.2.1) (hy : Good L y.2.1) : Good L (if p then x else y).2.1 := by
  split
  · exact hx
  · exact hy

theorem goodList {L : UInt64} {p : Prop} [Decidable p] {x y : List Effect}
    (hx : Good L x) (hy : Good L y) : Good L (if p then x else y) := by
  split
  · exact hx
  · exact hy

/-- A concrete list of results with no range of text. -/
macro "good_list" : tactic =>
  `(tactic| simp [Good, Effect.Promised, acknowledgment, quiet])

/-- Branches, appends and concrete lists. -/
macro "good_base" : tactic =>
  `(tactic| repeat' (first
    | (good_list; done)
    | with_reducible apply goodIte3
    | with_reducible apply goodIte
    | with_reducible apply goodList
    | with_reducible apply Good.append
    | (dsimp only [quiet])
    | split))

theorem resetReply_good (L : UInt64) (p : Segment) : Good L (resetReply p) := by
  unfold resetReply
  good_base

theorem acknowledge_good (L : UInt64) (t : Tcb) (c : Choice) (need : AckNeed) :
    Good L (acknowledge t c need).2 := by
  unfold acknowledge
  good_base

theorem challenge_good (L : UInt64) (t : Tcb) : Good L (challenge t).2 := by
  unfold challenge
  dsimp only
  good_base

theorem receiveUrgent_good (L : UInt64) (t : Tcb) (p : Segment) :
    Good L (receiveUrgent t p).2 := by
  unfold receiveUrgent
  good_base

theorem receiveFin_good (L : UInt64) (t : Tcb) (p : Segment) : Good L (receiveFin t p).2.1 := by
  unfold receiveFin
  dsimp only
  good_base

theorem receiveData_good (L : UInt64) (t : Tcb) (p : Segment) : Good L (receiveData t p).2.1 := by
  unfold receiveData
  dsimp only
  exact Good.append (receiveUrgent_good L t p) (receiveFin_good L _ p)

theorem retainedData_good (L : UInt64) (t : Tcb) (ack : Int) (u : Tcb) :
    Good L (retainedData t ack u).2.1 := by
  unfold retainedData
  split
  · split
    · good_list
    · exact receiveData_good L _ _
  · good_list

theorem sendFin_good (L : UInt64) (t : Tcb) : Good L (sendFin t).2 := by
  unfold sendFin
  good_base

theorem dispatch_good (L : UInt64) (t : Tcb) (c : Choice) (n : Nat) : Good L (dispatch t c n).2 := by
  unfold dispatch
  dsimp only
  split
  · intro u h
    rcases List.mem_cons.mp h with rfl | h
    · trivial
    · exact sendFin_good L _ u h
  · exact sendFin_good L t

theorem retransmitHead_good (L : UInt64) (t : Tcb) : Good L (retransmitHead t).2 := by
  unfold retransmitHead
  good_base

theorem startSyn_good (L : UInt64) (t : Tcb) (iss : Int) (passive : Bool) :
    Good L (startSyn t iss passive).2 := by
  unfold startSyn
  good_list

theorem receiveReset_good (L : UInt64) (t : Tcb) : Good L (receiveReset t).2 := by
  unfold receiveReset
  good_base

theorem reject_good (L : UInt64) (t : Tcb) : Good L (reject t).2 := by
  unfold reject
  cases t.retainedSyn with
  | none => good_list
  | some p =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact Good.append (resetReply_good L p) (by good_list)

theorem abort_good (L : UInt64) (t : Tcb) : Good L (abort t).2 := by
  unfold abort
  split
  · good_list
  · exact reject_good L t
  all_goals good_list

theorem receiveIcmp_good (L : UInt64) (t : Tcb) (e : IcmpError) : Good L (receiveIcmp t e).2 := by
  unfold receiveIcmp
  dsimp only
  good_base

theorem poll_good (L : UInt64) (t : Tcb) (c : Choice) : Good L (poll t c).2 := by
  have probe : Good L (zeroWindowProbe t).2 := by
    unfold zeroWindowProbe
    good_base
  have keep : Good L (sendKeepAlive t c).2 := by
    unfold sendKeepAlive
    good_base
  unfold poll
  refine goodIte (by good_list) (goodIte (by good_list) (goodIte (by good_list)
    (goodIte (by good_list) (goodIte ?_ (goodIte (by good_list)
    (goodIte probe (goodIte ?_ (goodIte keep (by good_list)))))))))
  · dsimp only
    exact retransmitHead_good L _
  · dsimp only
    exact dispatch_good L _ _ _

/-- The one result that carries octets keeps the promise for the TCB's own
delivery limit: the range is at most `deliveryLimit` octets of ready text,
nonempty, and backed by exactly its octets. -/
theorem deliver_good (t : Tcb) : Good t.deliveryLimit (deliver t).2 := by
  unfold deliver
  dsimp only
  split
  · good_base
  · rename_i nonzero
    refine Good.append (Good.append ?_ ?_) ?_
    · intro u h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      simp only [Effect.Promised, List.length_take]
      refine ⟨by omega, by omega, ?_⟩
      trivial
    · good_base
    · good_base

/-- Branches, appends and concrete lists, and the functions above. -/
macro "good_tree" : tactic =>
  `(tactic| repeat' (first
    | (good_list; done)
    | with_reducible apply goodIte3
    | with_reducible apply goodIte
    | with_reducible apply goodList
    | with_reducible apply Good.append
    | with_reducible exact startSyn_good _ _ _ _
    | with_reducible exact reject_good _ _
    | with_reducible exact abort_good _ _
    | with_reducible exact sendFin_good _ _
    | with_reducible exact dispatch_good _ _ _ _
    | with_reducible exact poll_good _ _ _
    | with_reducible exact receiveIcmp_good _ _ _
    | with_reducible exact resetReply_good _ _
    | with_reducible exact acknowledge_good _ _ _ _
    | with_reducible exact challenge_good _ _
    | with_reducible exact receiveData_good _ _ _
    | with_reducible exact retainedData_good _ _ _ _
    | with_reducible exact retransmitHead_good _ _
    | with_reducible exact receiveReset_good _ _
    | (dsimp only [quiet])
    | split))

theorem receiveAck_good (L : UInt64) (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Good L (receiveAck t c p ack).2 := by
  unfold receiveAck
  dsimp only
  good_tree

theorem completeAck_good (L : UInt64) (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Good L (completeAck t c p ack).2.1 := by
  unfold completeAck
  dsimp only
  refine Good.append (Good.append (Good.append (Good.append ?_ (receiveAck_good L _ c p ack))
    (retainedData_good L t ack _)) (receiveData_good L _ p)) (acknowledge_good L _ c _)
  good_base

theorem receiveAccepted_good (L : UInt64) (t : Tcb) (c : Choice) (p : Segment) :
    Good L (receiveAccepted t c p).2.1 := by
  unfold receiveAccepted
  split
  · good_list
  · split
    · good_list
    · exact resetReply_good L p
    · exact completeAck_good L t c p _

theorem receiveSynchronized_good (L : UInt64) (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) :
    Good L (receiveSynchronized t c p ce).2.1 := by
  unfold receiveSynchronized
  dsimp only
  repeat' (first
    | with_reducible exact receiveAccepted_good _ _ _ _
    | (good_list; done)
    | with_reducible apply goodIte3
    | with_reducible exact receiveReset_good _ _
    | with_reducible exact challenge_good _ _
    | (dsimp only [quiet]))

theorem receiveSegment_good (L : UInt64) (t : Tcb) (c : Choice) (p : Segment) (iss : Int)
    (ce : Bool) : Good L (receiveSegment t c p iss ce).2.1 := by
  unfold receiveSegment
  dsimp only
  repeat' (first
    | with_reducible exact receiveSynchronized_good _ _ _ _ _
    | (good_list; done)
    | with_reducible apply goodIte3
    | with_reducible apply Good.append
    | with_reducible exact startSyn_good _ _ _ _
    | with_reducible exact resetReply_good _ _
    | with_reducible exact retransmitHead_good _ _
    | with_reducible exact receiveData_good _ _ _
    | (dsimp only [quiet])
    | split)

/-- `holdAcks` keeps or defers segments and passes every other result
through. -/
theorem holdAcks_good {L : UInt64} (more : Bool) (r : Tcb × List Effect × Bool)
    (h : Good L r.2.1) : Good L (holdAcks more r).2.1 := by
  obtain ⟨t, es, b⟩ := r
  cases more with
  | false =>
    simp only [holdAcks, Bool.false_eq_true, ↓reduceIte]
    refine Good.append ?_ h
    intro u m
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp m
    trivial
  | true =>
    simp only [holdAcks, ↓reduceIte]
    exact h.sub (fun u m => List.mem_of_mem_filter m)

/-- Every event's core gives results that keep the promise for the TCB's
delivery limit. -/
theorem stepCore_good (t : Tcb) (c : Choice) (e : Event) :
    Good t.deliveryLimit (stepCore t c e).2.1 := by
  cases e with
  | segment a iss =>
    simp only [stepCore]
    split
    · apply holdAcks_good
      dsimp only
      exact Good.append (by good_base) (receiveSegment_good _ _ c _ iss _)
    · exact holdAcks_good _ _ (Good.nil _)
  | finishBatch => exact holdAcks_good _ _ (Good.nil _)
  | deliver => exact deliver_good t
  | accept iss =>
    simp only [stepCore]
    refine goodIte3 ?_ (by good_list)
    split
    · exact receiveSegment_good _ _ _ _ _ _
    · good_list
  | poll => exact poll_good _ t c
  | dispatch n => exact dispatch_good _ t c n
  | reset => exact abort_good _ t
  | icmp e => exact receiveIcmp_good _ t e
  | _ =>
    simp only [stepCore]
    good_tree

/-- A fold that appends one result per step, a segment or the item itself,
gives only segments, what it started with, and items of the list. -/
theorem foldl_mem (f : Tcb × List Effect → Effect → Tcb × List Effect)
    (hf : ∀ acc x, ∀ u ∈ (f acc x).2, u ∈ acc.2 ∨ (∃ p, u = .segment p) ∨ u = x)
    (l : List Effect) (acc : Tcb × List Effect) :
    ∀ u ∈ (l.foldl f acc).2, u ∈ acc.2 ∨ (∃ p, u = .segment p) ∨ u ∈ l := by
  induction l generalizing acc with
  | nil => intro u m; exact Or.inl m
  | cons x rest ih =>
    intro u m
    rcases ih (f acc x) u m with m | seg | m
    · rcases hf acc x u m with m | seg | rfl
      · exact Or.inl m
      · exact Or.inr (Or.inl seg)
      · exact Or.inr (Or.inr (List.mem_cons_self ..))
    · exact Or.inr (Or.inl seg)
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ m))

/-- `finishEffects` decorates segments and passes every other result
through. -/
theorem finishEffects_mem (before t : Tcb) (effects : List Effect) :
    ∀ u ∈ (finishEffects before t effects).2, (∃ p, u = .segment p) ∨ u ∈ effects := by
  unfold finishEffects
  dsimp only
  intro u m
  have each := foldl_mem _ (by
    intro acc x u m
    cases x
    all_goals
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with m | m
      · exact Or.inl m
      · subst m
        first | exact Or.inr (Or.inl ⟨_, rfl⟩) | exact Or.inr (Or.inr rfl)) _ _ u m
  rcases each with m | seg | m
  · cases m
  · exact Or.inl seg
  · right
    revert m
    split
    · exact List.mem_of_mem_filter
    · exact id

theorem finalize_good {L : UInt64} (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : Good L effects) :
    Good L (finalize before c refresh after effects).2 := by
  unfold finalize
  dsimp only
  intro u m
  rcases finishEffects_mem _ _ _ u m with ⟨p, rfl⟩ | m
  · trivial
  · rcases List.mem_append.mp m with m | m
    · rcases List.mem_append.mp m with m | m
      · exact h u m
      · revert m
        split <;> simp_all [Effect.Promised]
    · revert m
      split <;> simp_all [Effect.Promised]

/-- Every step's results keep the promise for the TCB's delivery limit. -/
theorem step_good (t : Tcb) (c : Choice) (time : Tick) (e : Event) :
    Good t.deliveryLimit (step t c time e).2 := by
  unfold step
  dsimp only
  apply finalize_good
  split
  · exact Good.nil _
  · exact stepCore_good (advance t time) c e

#print axioms step_good

end TcpSpec
