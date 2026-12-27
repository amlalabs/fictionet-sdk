import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.PeerSyns
import TcpLayer.Lemmas.Row.Recovery.Base.RetryOwedKept
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced

/-! # In SYN-RECEIVED the first SYN,ACK is owed until it goes

The peer's SYN asks for it (RFC 9293 sections 3.10.7.2 and 3.10.7.3), and until it goes nothing else answers for it:
the send rules let no other segment out but a reset that is owed before it. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopRowSynUnacked

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}

private theorem phase_received (is_ : phase a p = .synReceived) :
    (peerSyn p).isSome = true ∧ (sndState a p).synAcked = false ∧ ourFinSeq p = none := by
  unfold phase established at is_
  cases peer : (peerSyn p).isSome <;> cases acked : (sndState a p).synAcked <;> cases fin : ourFinSeq p <;>
    simp [peer, acked, fin] at is_ ⊢
  all_goals (split at is_ <;> cases is_)

/-- Only an answered reset leaves the queue. -/
private theorem kept_by_reset {s : Segment} : ∀ {o o' : List Reply}, removeAnsweredRst s o = some o' →
    Reply.synAck ∈ o → Reply.synAck ∈ o'
  | [], _, _, member => nomatch member
  | head :: rest, o', step, member => by
    have later (kept : (removeAnsweredRst s rest).map (head :: ·) = some o') : Reply.synAck ∈ o' := by
      obtain ⟨rest', inner, rfl⟩ := Option.map_eq_some_iff.mp kept
      rcases List.mem_cons.mp member with rfl | inside
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (kept_by_reset inner inside)
    cases head with
    | rst orig =>
      simp only [removeAnsweredRst] at step
      split at step
      · obtain rfl := Option.some.inj step
        exact (List.mem_cons.mp member).resolve_left nofun
      · exact later step
    | _ => exact later step

/-- A SYN,ACK owed behind another reply goes with it only in a SYN,ACK. -/
private theorem not_coalesced {head : Reply} {s : Segment} (first : head ≠ .synAck) (other : s.isSynAck = false) :
    head.coalesces s .synAck = false := by
  cases head with
  | synAck => exact absurd rfl first
  | ack => unfold Reply.coalesces; rw [other]; rfl
  | _ => rfl

private theorem kept_by_send {x : Tx} (rules : SendRules net cfg a p x) (owed : Reply.synAck ∈ owedReplies a p)
    (noAbort : pendingAbort a (p ++ [.sent x]) = false)
    (first : (ourSyns (p ++ [.sent x])).any (·.isSynAck) = false) :
    Reply.synAck ∈ owedReplies a (p ++ [.sent x]) := by
  have before := noSynAck_before_append first
  have other : x.seg.isSynAck = false := by
    refine Bool.eq_false_iff.mpr fun is_ => ?_
    have syn : x.seg.isSyn = true := by
      simp only [Segment.isSynAck, Bool.and_eq_true] at is_
      simp [Segment.isSyn, is_]
    simp [ourSyns, txs, Event.tx?, syn, is_] at first
  rw [ResetProgress.owedReplies_append]
  unfold owedStep
  dsimp only
  cases reset : x.seg.header.flags.rst with
  | true =>
    simp only [pendingAbort, List.getLast?_concat, List.dropLast_concat, reset, Bool.true_and, Bool.not_eq_false'] at noAbort
    obtain ⟨o', step⟩ := Replies.PrivateHelpers.removeAnsweredRst_some_of_any x.seg _ noAbort
    simp only [↓reduceIte, step]
    exact kept_by_reset step owed
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold SendRules at rules
    have replies := rules.2.2.1
    clear rules
    generalize owedReplies a p = queue at owed replies
    cases queue with
    | nil => cases owed
    | cons head rest =>
      have form : retryAckForm a p x.seg (head :: rest) = false := Bool.eq_false_iff.mpr fun is_ =>
        Bool.noConfusion (before.symm.trans (Replies.retryAckForm_cons.mp is_).2.2.1)
      have reply : ReplyOk a p x.seg head := by
        rcases replies with reply | ⟨rst, -⟩ | ⟨rst, -⟩ | retry
        · exact reply
        · exact Bool.noConfusion (reset.symm.trans rst)
        · exact Bool.noConfusion (reset.symm.trans rst)
        · exact Bool.noConfusion (form.symm.trans retry)
      have waits : head ≠ .synAck := by
        rintro rfl
        obtain ⟨syn, ack, -⟩ := reply
        simp [Segment.isSynAck, syn, ack] at other
      simp only [form, Bool.false_eq_true, ↓reduceIte]
      refine List.mem_filter.mpr ⟨(List.mem_cons.mp owed).resolve_left waits.symm, ?_⟩
      rw [not_coalesced waits other]
      rfl

/-- In SYN-RECEIVED, before this side sent a SYN,ACK, it owes one. -/
theorem first_synAck_owed : ∀ {p : List Event}, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) → ended p = false →
    awaitingRstClose p = false → pendingAbort a p = false → phase a p = .synReceived →
    (ourSyns p).any (·.isSynAck) = false → Reply.synAck ∈ owedReplies a p := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _ _ _ is_; cases is_
  | append_singleton p e ih =>
    intro events live settled noAbort is_ first
    have before : ∀ pe ∈ withPrefix p, EventOk net cfg a pe := fun pe member =>
      events pe (SendStream.withPrefix_append_mem member)
    have last : (p, e) ∈ withPrefix (p ++ [e]) := by rw [Progress.withPrefix_append]; simp
    have event := events _ last
    obtain ⟨peer, unacked, noFin⟩ := phase_received is_
    rw [ResetProgress.ended_append, Bool.or_eq_false_iff] at live
    obtain ⟨liveBefore, goesOn⟩ := live
    have debt (known : (peerSyn p).isSome = true) : Reply.synAck ∈ owedReplies a p := by
      refine ih before liveBefore (Bool.eq_false_iff.mpr fun yes => ?_) (Bool.eq_false_iff.mpr fun yes => ?_) ?_
        (noSynAck_before_append first)
      · obtain ⟨x, is⟩ := event.2.2.1 yes
        change e = _ at is
        subst is
        exact Bool.noConfusion (yes.symm.trans goesOn)
      · obtain ⟨t, is⟩ := event.2.2.2.1 yes
        change e = _ at is
        subst is
        cases goesOn
      · have open_ : (sndState a p).synAcked = false := Bool.eq_false_iff.mpr fun yes =>
          Bool.noConfusion ((SendStream.sndState_synAcked_append a p [e] yes).symm.trans unacked)
        have none_ : ourFinSeq p = none := by
          cases fin : ourFinSeq p with
          | none => rfl
          | some _ => rw [SendStream.ourFinSeq_append, fin] at noFin; cases noFin
        simp [phase, established, known, open_, none_]
    cases e with
    | closed => cases goesOn
    | sent x => exact kept_by_send event.sent_rules (debt (by simpa [peerSyn, rxs, Event.rx?] using peer)) noAbort first
    | received x =>
      by_cases known : (peerSyn p).isSome = true
      · refine TcpLayerTopRowRecovery.synAck_owed_snoc_received ?_ ?_ (debt known)
        · have open_ : x.d.action ≠ .rstClose := fun closes => by
            simp [awaitingRstClose, lastRxTx, closes] at settled
          cases act : x.d.action <;> simp [act] at goesOn open_ ⊢
        · unfold entersEstablished established
          rw [unacked, Bool.and_false, Bool.and_false]
      · have processed : x.d.action = .process := by
          simp only [peerSyn, rxs, List.filterMap_append, List.find?_append] at peer known
          rw [Option.not_isSome_iff_eq_none.mp known] at peer
          by_contra other
          simp [Event.rx?, beq_false_of_ne other] at peer
        have noAck := TcpLayerOldSyn.no_ack_processed events is_ last processed
        have asks : demandedReply a p x = some .synAck := by
          have none_ : (peerSyn p).isSome = false := by simpa using known
          unfold demandedReply phase established
          rw [processed, none_]
          cases (ourSyns p).isEmpty <;> simp [noAck]
        rw [ResetProgress.owedReplies_append]
        simp [owedStep, processed, asks, mem_queueDemand]
    | _ => 
      rw [ResetProgress.owedReplies_append]
      exact debt (by simpa [peerSyn, rxs, Event.rx?] using peer)

end TcpLayerTopRowSynUnacked
