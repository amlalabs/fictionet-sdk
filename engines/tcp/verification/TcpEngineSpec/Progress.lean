import TcpEngineSpec.Capacity

/-!
Ending reception batches releases their held output without another arrival.
This service is called when the source has no more arrivals TCP can take;
the offered input that did not fit remains with the source. It does not
discard deferred segments or manufacture an error to demonstrate progress.
The source's end-of-batch assertion is a trusted scheduling contract; this
module proves the service fits, rather than proving that contract over a
composed source trace. It is not an option to emit an ACK while more
already-received arrivals are waiting in TCP (RFC 9293 section 3.10.7.4,
MUST-58 and MUST-59).
-/

namespace TcpSpec

theorem ipCount_append (xs ys : List Effect) :
    ipCount (xs ++ ys) = ipCount xs + ipCount ys := by
  simp [ipCount, List.map_append, List.sum_append]

theorem userCount_append (xs ys : List Effect) :
    userCount (xs ++ ys) = userCount xs + userCount ys := by
  simp [userCount, List.map_append, List.sum_append]

theorem userCount_filter_bareAck (effects : List Effect) :
    userCount (effects.filter (fun e => !bareAck e)) = userCount effects := by
  induction effects with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp only [List.filter_cons]
    all_goals split <;> simp_all [userCount, Effect.toIp, bareAck]

theorem finishEffects_deferred (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.deferredSegments = t.deferredSegments ∧
      (finishEffects before t effects).1.batchPending = t.batchPending := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect =>
    acc.1.deferredSegments = t.deferredSegments ∧ acc.1.batchPending = t.batchPending)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact ⟨rfl, rfl⟩

theorem finishEffects_state (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.state = t.state := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.state = t.state)
  · intro acc effect kept
    cases effect <;> exact kept
  · rfl

theorem finishEffects_userCount (before t : Tcb) (effects : List Effect) :
    userCount (finishEffects before t effects).2 = userCount effects := by
  unfold finishEffects
  dsimp only
  refine Eq.trans (foldl_count (fun acc : Tcb × List Effect => userCount acc.2)
    (fun e : Effect => if e.toIp then 0 else 1) _ ?_ _ _) ?_
  · intro acc e
    cases e <;> simp [userCount, Effect.toIp]
  · simp only [userCount, List.map_nil, List.sum_nil, Nat.zero_add]
    split
    · exact userCount_filter_bareAck effects
    · rfl

theorem finishEffects_length (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).2.length ≤ effects.length := by
  have ones (es : List Effect) : (es.map (fun _ => 1)).sum = es.length := by
    induction es with
    | nil => rfl
    | cons e rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  unfold finishEffects
  dsimp only
  refine le_trans (Eq.le (foldl_count (fun acc : Tcb × List Effect => acc.2.length)
    (fun _ : Effect => 1) _ ?_ _ _)) ?_
  · intro acc e
    cases e <;> simp
  · simp only [List.length_nil, Nat.zero_add, ones]
    split
    · exact List.length_filter_le _ _
    · exact le_refl _

theorem ipCount_le_length (effects : List Effect) : ipCount effects ≤ effects.length := by
  induction effects with
  | nil => rfl
  | cons effect rest ih =>
    simp only [ipCount, List.map_cons, List.sum_cons, List.length_cons] at *
    split <;> omega

theorem finalize_batch (before after : Tcb) (c : Choice) (refresh : Bool)
    (effects : List Effect) :
    (finalize before c refresh after effects).1.deferredSegments = after.deferredSegments ∧
      (finalize before c refresh after effects).1.batchPending = after.batchPending := by
  unfold finalize
  dsimp only
  exact finishEffects_deferred before _ _

theorem finalize_state (before after : Tcb) (c : Choice) (refresh : Bool)
    (effects : List Effect) : (finalize before c refresh after effects).1.state = after.state := by
  unfold finalize
  dsimp only
  exact finishEffects_state before _ _

theorem finishBatch_shape (t : Tcb) (c : Choice) :
    (step t c t.now .finishBatch).1.deferredSegments = [] ∧
      (step t c t.now .finishBatch).1.batchPending = false ∧
      (step t c t.now .finishBatch).2.length ≤ t.deferredSegments.length ∧
      userCount (step t c t.now .finishBatch).2 = 0 := by
  have noResend : resent t { t with batchPending := false, deferredSegments := [] } = false := by
    cases h : t.outstanding <;> simp [resent, h]
  have transition : step t c t.now .finishBatch = finalize t c false
      { t with batchPending := false, deferredSegments := [] }
      (t.deferredSegments.map (fun s => Effect.segment
        { s with header := { s.header with
          ack := wireSeq t.rcvNext,
          window := UInt16.ofNat (if s.syn then min 65535 t.rcvWindow else advertised t) } })) := by
    simp [step, advance, quietBlocked, stepCore, holdAcks]
  rw [transition]
  obtain ⟨deferred, batch⟩ := finalize_batch t
    { t with batchPending := false, deferredSegments := [] } c false _
  refine ⟨deferred, batch, ?_, ?_⟩
  all_goals
    unfold finalize
    simp only [noResend, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false,
      List.append_nil, Nat.lt_irrefl, decide_false]
  · exact (finishEffects_length t _ _).trans (by simp)
  · rw [finishEffects_userCount]
    simp [userCount, Effect.toIp, Function.comp_def]

theorem finishBatch_state (t : Tcb) (c : Choice) :
    (step t c t.now .finishBatch).1.state = t.state := by
  simp only [step, advance, max_self, quietBlocked, Bool.false_eq_true, ite_false, stepCore,
    holdAcks, List.append_nil]
  exact finalize_state t _ c _ _

theorem enqueue_tcb_sameState (s : Engine) (result : Tcb × List Effect)
    (same : result.1.state = s.tcb.state) : (enqueue s result).tcb = result.1 := by
  have noRestore : ¬(s.tcb.state = .synReceived ∧ result.1.state = .listen) := by
    rw [same]
    simp_all
  unfold enqueue
  dsimp only
  simp only [noRestore, ite_false]
  apply foldl_keeps (fun out : Engine => out.tcb = result.1)
  · intro out effect kept
    cases effect <;> exact kept
  · rfl

/-- Finishing a batch moves only output the engine already holds. No
additional slot is needed, including when both configured capacities are
zero. -/
theorem finishBatch_fits (s : Engine) (c : Choice) (fits : s.Fits) :
    (enqueue s (step s.tcb c s.tcb.now .finishBatch)).Fits := by
  have shape := finishBatch_shape s.tcb c
  have state := enqueue_tcb_sameState s _ (finishBatch_state s.tcb c)
  have lengths := enqueue_lengths s (step s.tcb c s.tcb.now .finishBatch)
  have ipLe := enqueue_ip_le s (step s.tcb c s.tcb.now .finishBatch)
  have capacities := enqueue_capacity s (step s.tcb c s.tcb.now .finishBatch)
  have count := (ipCount_le_length (step s.tcb c s.tcb.now .finishBatch).2).trans shape.2.2.1
  unfold Engine.Fits at *
  rw [state, shape.1, shape.2.1, lengths.2, capacities.1, capacities.2.1,
    shape.2.2.2]
  simp only [List.length_nil, Bool.false_eq_true, ite_false, Nat.add_zero]
  constructor <;> omega

/-- A pending batch always has a service transition that actually clears
the pending flag. It does not need another peer input. -/
theorem pendingBatch_progress (src : IssSource) (s : Engine) (fits : s.Fits)
    (pending : s.tcb.batchPending = true) :
    ∃ next, EngineStep src s (.event .finishBatch) .none next ∧
      next.tcb.batchPending = false ∧ next.tcb.deferredSegments = [] ∧ next ≠ s := by
  let next := enqueue s (step s.tcb {} s.tcb.now .finishBatch)
  have state := enqueue_tcb_sameState s _ (finishBatch_state s.tcb {})
  have shape := finishBatch_shape s.tcb {}
  have batch : next.tcb.batchPending = false := by rw [state]; exact shape.2.1
  refine ⟨next, .event s .finishBatch {} (by simp [Allowed]) (by trivial)
    (Or.inr rfl) (finishBatch_fits s {} fits), batch, ?_, ?_⟩
  · rw [state]; exact shape.1
  · intro equal
    rw [equal, pending] at batch
    cases batch

theorem run_pendingBatch_progress {src : IssSource} (r : Run src) (n : Nat)
    (pending : (r.state n).tcb.batchPending = true) :
    ∃ next, EngineStep src (r.state n) (.event .finishBatch) .none next ∧
      next.tcb.batchPending = false ∧ next.tcb.deferredSegments = [] ∧ next ≠ r.state n :=
  pendingBatch_progress src (r.state n) (run_fits r n) pending

/-- A nonempty IP queue has a drain that returns its first output and
strictly reduces the number of requests held. -/
theorem nonempty_ip_progress (src : IssSource) (s : Engine) (output : IpOutput)
    (rest : List IpOutput) (queue : s.ipQueue = output :: rest) :
    EngineStep src s .drainIp (.ip (some output)) { s with ipQueue := rest } ∧
      ({ s with ipQueue := rest } : Engine).ipQueue.length < s.ipQueue.length := by
  constructor
  · simpa [queue] using EngineStep.drainIp (src := src) s
  · simp [queue]

/-- A nonempty application queue has a drain that returns its first result
and strictly reduces the number of results held. -/
theorem nonempty_user_progress (src : IssSource) (s : Engine) (output : Effect)
    (rest : List Effect) (queue : s.userQueue = output :: rest) :
    EngineStep src s .drainUser (.user (some output)) { s with userQueue := rest } ∧
      ({ s with userQueue := rest } : Engine).userQueue.length < s.userQueue.length := by
  constructor
  · simpa [queue] using EngineStep.drainUser (src := src) s
  · simp [queue]

#print axioms finishBatch_fits
#print axioms run_pendingBatch_progress

end TcpSpec
