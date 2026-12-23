import TcpProtoSpec.SendStream

/-! The first crossed SYN still needs an ACK on establishment. A completing ACK
discharges a pending repeat of a SYN-ACK already sent. All other replies keep
their FIFO order. The settlement equations in `HandshakeDebt.RetryAck` are
shared with the reply progress proof. -/

namespace TcpProtoSpec.Replies

/-- A SYN-SENT ACK that passes both rejection tests advances past ISS and
stays within the positive, sub-half-space flight of the unacknowledged SYN. -/
private theorem advances_syn {iss next ack : UInt32} (pos : 0 < (next - iss).toNat)
    (bound : (next - iss).toNat < 2 ^ 31)
    (low : le32 ack iss = false) (high : lt32 next ack = false) :
    lt32 iss ack = true ∧ le32 ack next = true := by
  have bi := iss.toNat_lt
  have bn := next.toNat_lt
  have ba := ack.toNat_lt
  simp only [le32, SendStream.lt32_toNat, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_false_iff_not,
    decide_eq_true_eq, UInt32.toNat_sub, Nat.reducePow] at *
  by_cases same : ack = next
  · subst ack
    exact ⟨by omega, Or.inl rfl⟩
  · have ne : ack.toNat ≠ next.toNat := fun h => same (UInt32.toNat_inj.mp h)
    have lowNe : ack.toNat ≠ iss.toNat := by
      intro equal
      have := UInt32.toNat_inj.mp equal
      subst ack
      simp at low
    exact ⟨by omega, Or.inr (by omega)⟩

private theorem ackData_acknowledges_syn {net cfg a p rx}
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (recv : RecvOk net cfg a p rx) (debt : demandedReply a p rx = some .ackData) :
    (sndState a (p ++ [.received rx])).synAcked = true := by
  have facts : rx.d.action = .process ∧ phase a p = .synSent ∧ rx.seg.header.flags.ack = true := by
    cases act : rx.d.action <;> cases ph : phase a p <;> cases ack : rx.seg.header.flags.ack <;>
      simp [demandedReply, act, ph, ack] at debt ⊢ <;>
      repeat' first | split at debt | contradiction
    all_goals cases debt
  obtain ⟨process, phaseRead, ack⟩ := facts
  obtain ⟨iss, selected, una, positive, upper⟩ := SendStream.synSentFlight_of_eventOk events phaseRead
  have action := recv.action
  split at action
  · rw [process] at action
    contradiction
  · have allowed : ¬ (le32 rx.seg.header.ack iss = true ∨
          lt32 (sndState a p).nxt rx.seg.header.ack = true) := by
      intro bad
      cases reset : rx.seg.header.flags.rst <;>
        simp [ActionOk, phaseRead, ack, reset, bad, selected, process] at action
    have advances := advances_syn positive upper (Bool.eq_false_iff.mpr (fun h => allowed (Or.inl h)))
      (Bool.eq_false_iff.mpr (fun h => allowed (Or.inr h)))
    rw [ZeroWindow.sndState_append]
    simp [sndStep, process, ack, selected, una, advances.1, advances.2]

/-- The active-open acknowledgment can only remain pending after the local SYN was acknowledged. -/
private theorem pendingAckData_synAcked {net cfg a p}
    (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (pending : .ackData ∈ owedReplies a p) :
    (sndState a p).synAcked = true := by
  induction p using List.reverseRecOn with
  | nil => simp [owedReplies, withPrefix, withPrefixAux] at pending
  | append_singleton pre ev ih =>
    have before : ∀ pe ∈ withPrefix pre, EventOk net cfg a pe := fun pe member =>
      valid pe (by rw [Progress.withPrefix_append]; exact List.mem_append_left _ member)
    rw [ResetProgress.owedReplies_append] at pending
    rcases owedStep_handshake_mem (Or.inr rfl) pending with old | ⟨rx, rfl, demand⟩
    · exact SendStream.sndState_synAcked_append a pre [ev] (ih before old)
    · exact ackData_acknowledges_syn before
        (valid (pre, .received rx) (by rw [Progress.withPrefix_append]; simp)).recv_ok demand

/-- An active open's final ACK and a SYN,ACK cannot both be owed. -/
theorem owedHandshakeReplies_disjoint {net : Network} {cfg : LocalConfig} {a : Agreed}
    (tr : List Event) (valid : ∀ pe ∈ withPrefix tr, EventOk net cfg a pe) :
    (peerSyn tr = none → ∀ q ∈ owedReplies a tr, q ≠ .synAck ∧ q ≠ .ackData) ∧
    (Reply.synAck ∈ owedReplies a tr → Reply.ackData ∉ owedReplies a tr) := by
  apply owedHandshakeReplies_disjoint_of_retry tr valid
  intro pre rx events pending _
  have acked := pendingAckData_synAcked events pending
  cases recorded : peerSyn pre with
  | none => simp [passiveSynRetry, recorded]
  | some syn =>
    have done : established a pre = true := by simp [established, recorded, acked]
    simp [passiveSynRetry, relistens, phase_synchronized_of_established done,
      show (Phase.synchronized == Phase.synReceived) = false from rfl]

/-- Initial and repeated passive opens leave at most one SYN,ACK in the reply queue. -/
theorem owedSynAck_count_le_one {net cfg a} (tr : List Event)
    (valid : ∀ pe ∈ withPrefix tr, EventOk net cfg a pe) :
    (owedReplies a tr).count .synAck ≤ 1 := by
  induction tr using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton pre ev ih =>
    have before : ∀ pe ∈ withPrefix pre, EventOk net cfg a pe := fun pe mem =>
      valid pe (by rw [Progress.withPrefix_append]; exact List.mem_append_left _ mem)
    have bound := ih before
    rw [ResetProgress.owedReplies_append]
    cases ev with
    | sent tx => exact ((owedStep_sent_sublist _).count_le .synAck).trans bound
    | closed _ _ => exact Nat.zero_le _
    | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _
      | closeRequested _ => exact bound
    | received rx =>
      let kept := settleOwed a pre rx (owedReplies a pre)
      have survives : Reply.synAck ∈ kept → Reply.synAck ∈ owedReplies a pre := by
        intro member
        exact (mem_settleOwed member).resolve_right (fun h => Reply.noConfusion h.1)
      have keptBound : kept.count .synAck ≤ 1 := by
        cases enters : entersEstablished a pre rx with
        | false => simpa only [kept, settleOwed_of_not_enters _ enters] using bound
        | true => rw [List.count_eq_zero_of_not_mem (synAck_notMem_settleOwed_of_enters _ enters)]; decide
      unfold owedStep; dsimp only
      split
      · exact Nat.zero_le _
      · cases demand : demandedReply a pre rx with
        | none => exact keptBound
        | some q =>
          change (if (rx.d.action == .rstClose) = true then [q] else
            queueDemand kept q (rx.d.action == .replyAck)).count Reply.synAck ≤ 1
          split
          · simp only [List.count_singleton]; split <;> decide
          · by_cases same : q = .synAck
            · subst q
              by_cases present : Reply.synAck ∈ kept
              · have repeatRequest : rx.d.action = .replyAck := by
                  by_contra no
                  have recv := (valid (pre, .received rx) (by rw [Progress.withPrefix_append]; simp)).recv_ok
                  have first := (demandedHandshake_firstPeerSyn recv (Or.inl rfl) demand
                    (fun act => (no act).elim)).1
                  exact ((owedHandshakeReplies_disjoint pre before).1 first _ (survives present)).1 rfl
                rw [queueDemand_repeated ⟨by simp [repeatRequest], rfl, present⟩]
                exact keptBound
              · rw [queueDemand_ordinary (by simp [present])]
                simp [List.count_eq_zero_of_not_mem present]
            · rw [queueDemand_ordinary (by simp [same])]
              simpa [beq_false_of_ne same, List.count_singleton] using keptBound

/-- Before any local SYN has gone, a passive duplicate is quiet. A valid
ordinary acknowledgment in that state therefore came from another arrival. -/
theorem nonretry_of_unsent_replyAck {net cfg a p x}
    (valid : RecvOk net cfg a p x) (phaseRead : phase a p = .synReceived)
    (noWait : timeWait a p = false) (unsent : ourSyns p = []) (answer : x.d.action = .replyAck) :
    passiveSynRetry a p x = false := by
  apply Bool.eq_false_iff.mpr
  intro retry
  have flags := retry
  simp only [passiveSynRetry, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at flags
  obtain ⟨listen, _, verdict, syn, _, rst, _⟩ := flags
  have action := valid.action
  split at action
  · rw [answer] at action
    cases action
  · cases window : x.d.inWindow <;> cases read : x.d.verdict <;>
      simp [ActionOk, SyncedActionOk, phaseRead, noWait, listen, read, syn, rst, retry, unsent,
        answer, window] at action verdict

theorem retryAckForm_of_syn {a p s} (syn : s.header.flags.syn = true) (o : List Reply) :
    retryAckForm a p s o = false := by
  cases o with
  | nil => rfl
  | cons h t => cases h <;> simp [retryAckForm, bareAck, syn]

/-- A SYN,ACK on the wire discharges the sole handshake debt even when it
also answers an older ordinary acknowledgment. -/
theorem sent_synAck_clears_retry {net cfg a p} {tx : Tx} {head rest}
    (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (queue : owedReplies a p = head :: rest)
    (oldest : head = .synAck ∨ ∃ n, head = .ack n)
    (reply : ReplyOk a p tx.seg .synAck) :
    Reply.synAck ∉ owedReplies a (p ++ [.sent tx]) := by
  obtain ⟨syn, ack, rst, fin⟩ := reply
  rw [ResetProgress.owedReplies_append, queue]
  simp only [owedStep, rst, retryAckForm_of_syn syn, Bool.false_eq_true, ↓reduceIte]
  intro member
  obtain ⟨pending, kept⟩ := List.mem_filter.mp member
  rcases oldest with rfl | ⟨n, rfl⟩
  · have bound := owedSynAck_count_le_one p valid
    have positive := List.count_pos_iff.mpr pending
    rw [queue, List.count_cons_self] at bound
    omega
  · change (!(false || (true && tx.seg.isSynAck && !tx.seg.header.flags.rst &&
      !tx.seg.header.flags.fin))) = true at kept
    simp [Segment.isSynAck, syn, ack, rst, fin] at kept

/-- If the outstanding position still meets its configured threshold at
expiry, its response ends the incarnation and removes every pending reply. -/
theorem retry_cleared_at_timeout {Message : Type} {cfg a} {tr : List (Entry Message)}
    {i t y threshold} (valid : R2Ok cfg a tr)
    (expiry : tr[i]? = some (.timerExpired t)) (response : i + 1 < tr.length)
    (oldest : earliestRtoPosition a (tr.take i) = some y)
    (configured : (thresholds cfg a (tr.take i) y).2 = some threshold)
    (reached : r2ReachedAtTimeout a (tr.take i) y t threshold = true)
    (unanswered : probesAnswered a (proj (tr.take i)) = false) :
    ∃ k t' cause, inResponse tr i k = true ∧
      (cause = .timeout ∨ cause = .toListenTimeout) ∧ tr[k]? = some (.wire (.closed t' cause)) ∧
      owedReplies a (proj (tr.take (k + 1))) = [] := by
  obtain ⟨_, onTimeout, _⟩ := valid
  obtain ⟨k, t', responds, cause⟩ := onTimeout i t expiry response y oldest threshold configured reached unanswered
  have cleared {reason} (entry : tr[k]? = some (.wire (.closed t' reason))) :
      owedReplies a (proj (tr.take (k + 1))) = [] := by
    rw [List.take_add_one, entry, SendStream.proj_append]
    change owedReplies a (proj (tr.take k) ++ [.closed t' reason]) = []
    rw [ResetProgress.owedReplies_append]
    rfl
  rcases cause with closed | ⟨_, listen⟩
  · exact ⟨k, t', .timeout, responds, Or.inl rfl, closed, cleared closed⟩
  · exact ⟨k, t', .toListenTimeout, responds, Or.inr rfl, listen, cleared listen⟩

end TcpProtoSpec.Replies
