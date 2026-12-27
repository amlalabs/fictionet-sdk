import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import RfcFormTcpHeldReadings
import TcpProtoSpec.SendStream
import TcpLayer.Lemmas.Close.ReceiveState
import TcpProtoSpec.HandshakeDebt

open TcpProtoSpec TcpProtoSpec.HostCalls

namespace TcpLayerTopHandshakeSynRecv

private theorem receive_not_ready {a : Agreed} {q : List Event} {r : Rx} {rest : List Event}
    (phaseRead : phase a (q ++ .received r :: rest) ≠ .synchronized) :
    established a (q ++ [.received r]) = false ∧
      ((peerSyn q).isSome && (ourFinSeq q).isSome) = false := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro establishedHere
    have done := phase_synchronized_of_established
      (SendStream.established_append a _ rest establishedHere)
    exact phaseRead (by simpa using done)
  · apply Bool.eq_false_iff.mpr
    intro closed
    obtain ⟨peer, fin⟩ := Bool.and_eq_true_iff.mp closed
    exact phaseRead (Uniq.phase_synchronized_append a peer fin (.received r :: rest))

/-- Before the connection is synchronized, receive positions can be queued, but
no arrival advances the contiguous data cursor. -/
theorem rcvdData_zero_of_unsynchronized {a : Agreed} {p : List Event}
    (phaseRead : phase a p ≠ .synchronized) : rcvdData a p = 0 := by
  unfold rcvdData
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨⟨q, e⟩, member, rfl⟩ := List.mem_map.mp hn
  obtain ⟨rest, split⟩ := TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split member
  cases e with
  | received r =>
    change p = q ++ .received r :: rest at split
    rw [split] at phaseRead
    obtain ⟨notEstablished, notFin⟩ := receive_not_ready phaseRead
    dsimp only
    rw [Uniq.receiveState_snoc]
    cases state : receiveState a q with
    | none =>
      cases taken : r.taken <;> simp [receiveStep, receiveArrival, taken, notEstablished, notFin]
    | some old =>
      cases taken : r.taken <;> cases done : old.finDone <;>
        simp [receiveStep, receiveArrival, taken, done, notEstablished, notFin]
  | _ => rfl

theorem rcvdData_zero_of_synReceived {a : Agreed} {p : List Event}
    (phaseRead : phase a p = .synReceived) : rcvdData a p = 0 :=
  rcvdData_zero_of_unsynchronized (by rw [phaseRead]; nofun)

/-- Before establishment, every queued ordinary acknowledgment records the
same receive sequence. An ACK at RCV.NXT therefore answers each such request. -/
theorem pending_ack_receive_next {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (phaseRead : phase a p = .synReceived)
    {n : UInt32} (pending : .ack n ∈ owedReplies a p) :
    ∃ q, receiveState a p = some q ∧ n = q.next := by
  suffices go : ∀ (pre rest : List Event), phase a (pre ++ rest) = .synReceived →
      (∀ pe ∈ withPrefix pre, EventOk net cfg a pe) → .ack n ∈ owedReplies a pre →
      ∃ q, receiveState a pre = some q ∧ n = q.next from
    go p [] (by simpa using phaseRead) valid pending
  intro pre
  induction pre using List.reverseRecOn with
  | nil => simp [owedReplies, withPrefix, withPrefixAux]
  | append_singleton pre ev ih =>
    intro rest final events debt
    have before := SendStream.allOk_snoc events
    have phaseBefore : phase a (pre ++ ev :: rest) = .synReceived := by simpa using final
    have earlier := ih (ev :: rest) phaseBefore before.1
    rw [ResetProgress.owedReplies_append] at debt
    rw [Uniq.receiveState_snoc]
    cases ev with
    | received rx =>
      obtain ⟨notEstablished, notFin⟩ := receive_not_ready (by rw [phaseBefore]; nofun)
      have previous : ∃ q, receiveState a pre = some q ∧ n = q.next := by
        rcases Replies.owedStep_received_mem debt with kept | demand
        · rw [settleOwed_of_not_enters _ (by simp [entersEstablished, notEstablished])] at kept
          exact earlier kept
        · have recv := before.2.recv_ok
          have peer := Replies.demandedAck_hasPeerSyn recv demand
          obtain ⟨ps, recorded⟩ := Option.ne_none_iff_exists'.mp peer
          have present := TcpLayerTopCloseArriveTwSpec.receiveState_isSome_iff_peerSyn_of_valid
            (cfgOf := fun _ : Unit => cfg) (secret := ()) before.1
          rw [recorded] at present
          cases hq : receiveState a pre with
          | none => rw [hq] at present; cases present
          | some q =>
            have sync : synced a pre = true := by
              cases active : established a pre <;> cases sentFin : (ourFinSeq pre).isSome <;>
                simp [synced, phase, recorded, active, sentFin]
            have obs := recv.rcvNxt sync
            exact ⟨q, rfl, (Replies.demandedAck_rcvNxt demand).trans (by simpa [RcvNxtOk, hq] using obs)⟩
      obtain ⟨q, hq, same⟩ := previous
      cases taken : rx.taken <;> cases done : q.finDone <;>
        simp [receiveStep, receiveArrival, hq, taken, done, notEstablished, notFin, same]
    | sent tx =>
      obtain ⟨q, hq, same⟩ := earlier ((Replies.owedStep_sent_sublist _).subset debt)
      simp [receiveStep, hq, same]
    | closed t why => cases debt
    | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _
    | closeRequested _ => exact earlier debt

/-- A genuinely pending ordinary ACK belongs to the current receive cursor
throughout SYN-RECEIVED. The denied resend may pay that ACK on its own. -/
theorem retry_ack_form_of_pending {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    {s : Segment} {rest : List Reply} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (phaseRead : phase a p = .synReceived) (queue : owedReplies a p = .synAck :: rest)
    (pending : ∃ n, .ack n ∈ owedReplies a p) (prior : (ourSyns p).any (·.isSynAck) = true)
    (bare : bareAck a p s = true) (seq : s.header.seq = (sndState a p).nxt)
    (next : RcvNxtOk a p s.header.ack) : retryAckForm a p s (.synAck :: rest) = true := by
  obtain ⟨n, member⟩ := pending
  obtain ⟨q, observed, recorded⟩ := pending_ack_receive_next events phaseRead member
  have wire : s.header.ack = q.next := by simpa [RcvNxtOk, observed] using next
  rw [queue, recorded, ← wire] at member
  exact Replies.retryAckForm_cons.mpr
    ⟨rfl, bare, prior, seq, by simp [observed, wire], by simpa using member⟩

/-- When the threshold blocks a pending SYN,ACK, the owed bare ACK leaves
only that retransmission on a live SYN-RECEIVED row. -/
theorem owed_after_blocked_retry_ack {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    {tx : Tx} (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (phaseRead : phase a p = .synReceived) (noReset : ∀ seg, Reply.rst seg ∉ owedReplies a p)
    (form : retryAckForm a p tx.seg (owedReplies a p) = true) :
    owedReplies a (p ++ [.sent tx]) = [.synAck] := by
  rw [ResetProgress.owedReplies_append, Replies.owedStep_retryAck form]
  cases queue : owedReplies a p with
  | nil => rw [queue] at form; cases form
  | cons head rest =>
    rw [queue] at form
    obtain ⟨rfl, _, _, _, received, _⟩ := Replies.retryAckForm_cons.mp form
    have syn : Reply.synAck ∈ owedReplies a p := queue ▸ List.mem_cons_self
    have unique := Replies.owedSynAck_count_le_one p valid
    rw [queue, List.count_cons_self] at unique
    have answered : ∀ q ∈ rest, q = .ack tx.seg.header.ack := by
      intro q member
      have pending : q ∈ owedReplies a p := queue ▸ List.mem_cons_of_mem _ member
      cases q with
      | ack n =>
        obtain ⟨q, observed, same⟩ := pending_ack_receive_next valid phaseRead pending
        have wire : tx.seg.header.ack = q.next := by simpa [observed] using received
        exact congrArg Reply.ack (same.trans wire.symm)
      | ackData => exact ((Replies.owedHandshakeReplies_disjoint p valid).2 syn pending).elim
      | rst seg => exact (noReset seg pending).elim
      | synAck =>
        have positive := List.count_pos_iff.mpr member
        omega
    have acks : ∀ q ∈ rest, q.isAck = true := fun q member => by
      rw [answered q member]; rfl
    have empty : rest.filter (fun q => !q.isAck) = [] :=
      List.filter_eq_nil_iff.mpr fun q member => by rw [acks q member]; exact Bool.false_ne_true
    rw [List.filter_cons_of_pos (by rfl), empty]

/-- A live send at RCV.NXT answers every covered ACK. The only reply it
can leave is the pending SYN,ACK when it sent a segment without SYN. -/
theorem reply_left_after_send {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    {tx : Tx} {r : Reply} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (rules : SendRules net cfg a p tx) (rst : tx.seg.header.flags.rst = false)
    (noReset : ∀ seg, Reply.rst seg ∉ owedReplies a p)
    (covers : ∀ n, .ack n ∈ owedReplies a p → tx.seg.header.flags.ack = true →
      le32 n tx.seg.header.ack = true)
    (phaseRead : retryAckForm a p tx.seg (owedReplies a p) = true → phase a p = .synReceived)
    (remaining : r ∈ owedReplies a (p ++ [.sent tx])) :
    r = .synAck ∧ tx.seg.header.flags.syn = false := by
  cases form : retryAckForm a p tx.seg (owedReplies a p) with
  | true =>
    rw [owed_after_blocked_retry_ack events (phaseRead form) noReset form] at remaining
    refine ⟨List.mem_singleton.mp remaining, ?_⟩
    cases queue : owedReplies a p with
    | nil => rw [queue] at form; cases form
    | cons head rest =>
      rw [queue] at form
      have bare := (Replies.retryAckForm_cons.mp form).2.1
      simp only [bareAck, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at bare
      exact bare.2.1
  | false =>
    rw [ResetProgress.owedReplies_append] at remaining
    have original := (Replies.owedStep_sent_sublist _).subset remaining
    cases queue : owedReplies a p with
    | nil => rw [queue] at original; cases original
    | cons head rest =>
      have headMem : head ∈ owedReplies a p := queue ▸ List.mem_cons_self
      have allowed := rules.2.2.1
      rw [queue] at allowed form remaining
      have reply : ReplyOk a p tx.seg head := by
        rcases allowed with answer | ⟨reset, _⟩ | ⟨reset, _⟩ | retry
        · exact answer
        · exact Bool.noConfusion (rst.symm.trans reset)
        · exact Bool.noConfusion (rst.symm.trans reset)
        · exact Bool.noConfusion (form.symm.trans retry)
      simp only [TcpProtoSpec.owedStep, rst, form, Bool.false_eq_true, ↓reduceIte] at remaining
      obtain ⟨_, kept⟩ := List.mem_filter.mp remaining
      cases r with
      | rst seg => exact (noReset seg original).elim
      | synAck =>
        refine ⟨rfl, ?_⟩
        apply Bool.eq_false_iff.mpr
        intro syn
        cases head with
        | rst seg => exact noReset seg headMem
        | ackData => exact (Replies.owedHandshakeReplies_disjoint p events).2 original headMem
        | synAck =>
          exact Replies.sent_synAck_clears_retry events queue (.inl rfl) reply
            (by rw [ResetProgress.owedReplies_append, queue]; simpa [TcpProtoSpec.owedStep, rst, form] using remaining)
        | ack n =>
          obtain ⟨ack, no | ⟨_, _, fin, _⟩, _⟩ := reply
          · exact Bool.noConfusion (no.symm.trans syn)
          · simp [Reply.coalesces, Segment.isSynAck, syn, ack, rst, fin] at kept
      | ackData =>
        cases head with
        | rst seg => exact (noReset seg headMem).elim
        | synAck => exact ((Replies.owedHandshakeReplies_disjoint p events).2 headMem original).elim
        | ack n | ackData => exact Bool.noConfusion kept
      | ack n =>
        cases head with
        | rst seg => exact (noReset seg headMem).elim
        | ack n0 | ackData => exact Bool.noConfusion kept
        | synAck =>
          obtain ⟨syn, ack, _, fin⟩ := reply
          simp [Reply.coalesces, syn, ack, rst, fin, covers n original ack] at kept

/-- Before synchronization, only SYN and possibly FIN can contribute to the
native receive cursor's distance from IRS. -/
theorem recv_cursor_near_irs {a : Agreed} {p : List Event} {next irs : Nat} {fin : Bool}
    (phaseRead : phase a p = .synReceived)
    (cursor : next - (if fin then 1 else 0) = irs + 1 + rcvdData a p) :
    next - irs ≤ 2147483648 := by
  rw [rcvdData_zero_of_synReceived phaseRead] at cursor
  cases fin <;> simp at cursor <;> omega

end TcpLayerTopHandshakeSynRecv
