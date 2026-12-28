import TcpProtoSpec.SendStream.Part1

/-! # What a receiver has, one event later

The octets RCV.NXT has passed only grow at their end (`peerOctets_append`), and stay as they are after the peer's FIN. -/

set_option autoImplicit false

namespace TcpProtoSpec.Received

variable {a : Agreed} {p : List Event} {q : ReceiveState} {r : Rx}

theorem receiveState_snoc (a : Agreed) (p : List Event) (e : Event) :
    receiveState a (p ++ [e]) = receiveStep a (receiveState a p) (p, e) := by
  unfold receiveState
  rw [Progress.withPrefix_append, List.foldl_append]
  rfl

theorem recvOctets_snoc (a : Agreed) (p : List Event) (e : Event) :
    recvOctets a (p ++ [e]) = recvOctetStep a (recvOctets a p) (p, e) := by
  unfold recvOctets
  rw [Progress.withPrefix_append, List.foldl_append]
  rfl

theorem peerOctets_append (a : Agreed) (p : List Event) :
    ∀ q, peerOctets a p <+: peerOctets a (p ++ q) := by
  intro q
  induction q using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton q e ih =>
    refine ih.trans ?_
    rw [← List.append_assoc]
    unfold peerOctets
    rw [recvOctets_snoc]
    unfold recvOctetStep
    cases e <;> dsimp only <;> (try split) <;> first | exact List.prefix_append _ _ | exact List.prefix_rfl

theorem peerFinSeq_snoc_of_some (a : Agreed) (p : List Event) (e : Event) {fs : UInt32}
    (h : peerFinSeq a p = some fs) : peerFinSeq a (p ++ [e]) = some fs := by
  unfold peerFinSeq at h ⊢
  rw [receiveState_snoc]
  cases hq : receiveState a p with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    have hfd : q.finDone = true := by
      cases hd : q.finDone
      · simp [hd] at h
      · rfl
    cases e with
    | received r =>
      unfold receiveStep receiveArrival
      cases ht : r.taken <;> simpa [ht, hfd] using h
    | _ => simpa [receiveStep] using h

/-- An arrival that was not taken, or came after the FIN, moves nothing; what was held may go. -/
theorem quiet (state : receiveState a p = some q) (none_ : r.taken = false ∨ q.finDone = true) :
    receiveArrival a p (some q) r = some q ∧
    receiveState a (p ++ [.received r]) = some { q with
      queued := r.d.queued, fin := q.fin.filter fun f => q.finDone || r.d.queued.contains f } ∧
    recvOctets a (p ++ [.received r]) = { recvOctets a p with
      held := (recvOctets a p).held.filter fun h => r.d.queued.contains h.1 } := by
  have same : receiveArrival a p (some q) r = some q := by
    unfold receiveArrival
    rcases none_ with is | is <;> simp [is]
  have later : receiveState a (p ++ [.received r]) = some { q with
      queued := r.d.queued, fin := q.fin.filter fun f => q.finDone || r.d.queued.contains f } := by
    rw [receiveState_snoc, state]
    simp only [receiveStep, same, Option.map_some]
  have nothing : (r.taken && !q.finDone) = false := by rcases none_ with is | is <;> simp [is]
  refine ⟨same, later, ?_⟩
  rw [recvOctets_snoc]
  simp only [recvOctetStep, later, state, Option.getD_some, nothing, Bool.false_eq_true, ite_false, List.append_nil,
    UInt32.sub_self, UInt32.toNat_zero, List.range_zero, List.filterMap_nil]

/-- After the peer's FIN nothing more is passed. -/
theorem peerOctets_snoc_of_fin (e : Event) (done : (peerFinSeq a p).isSome = true) :
    peerOctets a (p ++ [e]) = peerOctets a p := by
  unfold peerOctets
  cases e with
  | received r =>
    cases state : receiveState a p with
    | none => simp [peerFinSeq, state] at done
    | some q =>
      have ended : q.finDone = true := by
        by_contra open_
        simp [peerFinSeq, state, open_] at done
      rw [(quiet state (.inr ended)).2.2]
  | sent t => rw [recvOctets_snoc]; dsimp only [recvOctetStep]; split <;> rfl
  | _ => rw [recvOctets_snoc]; rfl

end TcpProtoSpec.Received
