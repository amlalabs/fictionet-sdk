import TcpProtoSpec

namespace TcpProtoSpec

theorem settleOwed_first {a : Agreed} {p : List Event} {x : Rx} (o : List Reply)
    (enters : entersEstablished a p x = true) (first : (ourSyns p).any (·.isSynAck) = false) :
    settleOwed a p x o = o.map (Reply.settled x.d.rcvNxt) := by
  simp [settleOwed, enters, first]

theorem settleOwed_retry {a : Agreed} {p : List Event} {x : Rx} (o : List Reply)
    (enters : entersEstablished a p x = true) (sent : (ourSyns p).any (·.isSynAck) = true) :
    settleOwed a p x o = o.filter (· != .synAck) := by
  simp [settleOwed, enters, sent]

theorem mem_settleOwed_of_enters {a : Agreed} {p : List Event} {x : Rx} {o : List Reply} {r : Reply}
    (enters : entersEstablished a p x = true) (member : r ∈ settleOwed a p x o) :
    ∃ q ∈ o, q.settled x.d.rcvNxt = r ∧ (q = .synAck → (ourSyns p).any (·.isSynAck) = false) := by
  cases prior : (ourSyns p).any (·.isSynAck) with
  | false =>
    rw [settleOwed_first o enters prior] at member
    obtain ⟨q, hq, same⟩ := List.mem_map.mp member
    exact ⟨q, hq, same, fun _ => rfl⟩
  | true =>
    rw [settleOwed_retry o enters prior] at member
    obtain ⟨hq, keep⟩ := List.mem_filter.mp member
    have ne : r ≠ .synAck := bne_iff_ne.mp keep
    exact ⟨r, hq, by cases r <;> first | rfl | exact (ne rfl).elim, fun eq => (ne eq).elim⟩

theorem synAck_notMem_settleOwed_of_enters {a : Agreed} {p : List Event} {x : Rx} (o : List Reply)
    (enters : entersEstablished a p x = true) : Reply.synAck ∉ settleOwed a p x o := by
  cases prior : (ourSyns p).any (·.isSynAck) with
  | true => simp [settleOwed_retry o enters prior]
  | false =>
    rw [settleOwed_first o enters prior]
    rintro member
    obtain ⟨q, _, same⟩ := List.mem_map.mp member
    cases q <;> cases same

theorem settleOwed_append (a : Agreed) (p : List Event) (x : Rx) (left right : List Reply) :
    settleOwed a p x (left ++ right) = settleOwed a p x left ++ settleOwed a p x right := by
  simp only [settleOwed]
  split <;> first | rfl | split <;> simp

end TcpProtoSpec

namespace TcpProtoSpec.Replies

theorem retryAckForm_cons {a p s head rest} :
    retryAckForm a p s (head :: rest) = true ↔
      head = .synAck ∧ bareAck a p s = true ∧ (ourSyns p).any (·.isSynAck) = true ∧
      s.header.seq = (sndState a p).nxt ∧
      (receiveState a p).any (fun q => s.header.ack == q.next) = true ∧
      .ack s.header.ack ∈ rest := by
  cases head <;> simp [retryAckForm, Bool.and_eq_true, and_assoc]

theorem retryAckForm_of_no_syn {a p s} (none : ourSyns p = []) (o : List Reply) :
    retryAckForm a p s o = false := by
  cases o with
  | nil => rfl
  | cons head rest =>
    apply Bool.eq_false_iff.mpr
    intro form
    obtain ⟨_, _, prior, _, _, _⟩ := retryAckForm_cons.mp form
    simp [none] at prior

theorem retryAckForm_of_no_received {a p s} (none : receiveState a p = .none) (owed : List Reply) :
    retryAckForm a p s owed = false := by
  cases owed with
  | nil => rfl
  | cons head rest =>
    apply Bool.eq_false_iff.mpr
    intro form
    obtain ⟨_, _, _, _, received, _⟩ := retryAckForm_cons.mp form
    simp [none] at received

theorem retryAckForm_fin_false {a p s head rest}
    (form : retryAckForm a p s (head :: rest) = true) : s.header.flags.fin = false := by
  obtain ⟨_, bare, _, _, _, _⟩ := retryAckForm_cons.mp form
  simp only [bareAck, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at bare
  exact bare.2.2.1

theorem retryAckForm_reply {a p s head rest} (form : retryAckForm a p s (head :: rest) = true) :
    ReplyOk a p s (.ack s.header.ack) ∧ ¬ ReplyOk a p s head := by
  obtain ⟨rfl, bare, _, _, recv, _⟩ := retryAckForm_cons.mp form
  simp only [bareAck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, and_assoc] at bare
  obtain ⟨ack, syn, fin, rst, empty, _⟩ := bare
  have next : RcvNxtOk a p s.header.ack := by
    cases q : receiveState a p with
    | none => simp [q] at recv
    | some state => simpa [RcvNxtOk, q] using (by simpa [q] using recv : s.header.ack = state.next)
  exact ⟨⟨ack, Or.inl syn, rst, by simp [le32], next, fun _ => ⟨fin, empty⟩⟩,
    fun reply => Bool.noConfusion (syn.symm.trans reply.1)⟩

/-- An arrival classified for a reply queues either the ordinary ACK or a
shared retransmission of the earlier SYN,ACK. -/
theorem owedStep_replyAck {a p x} (pending : List Reply) (answer : x.d.action = .replyAck) :
    owedStep a pending (p, .received x) =
      queueDemand pending (if passiveSynRetry a p x then .synAck else .ack x.d.rcvNxt) true := by
  cases retry : passiveSynRetry a p x with
  | false => simp [owedStep, demandedReply_ordinary answer retry, answer, settleOwed_of_not_process]
  | true => simp [owedStep, demandedReply_retry answer retry, answer, settleOwed_of_not_process]

theorem owedStep_retryAck {a p} {tx : Tx} {old} (form : retryAckForm a p tx.seg old = true) :
    owedStep a old (p, .sent tx) = old.filter (fun q => !q.isAck) := by
  cases old with
  | nil => cases form
  | cons h t =>
    obtain ⟨_, bare, _⟩ := retryAckForm_cons.mp form
    have rst : tx.seg.header.flags.rst = false := by
      simp only [bareAck, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at bare
      obtain ⟨_, _, _, rst, _⟩ := bare
      exact rst
    simp [owedStep, rst, form]

/-- Sending the owed bare ACK answers every owed acknowledgment, or preserves
the tracked reply with at most as many earlier entries. -/
theorem owedStep_retryAck_at {a p} {tx : Tx} {head rest} (before : List Reply)
    (reply : Reply) (after : List Reply) (queue : before ++ reply :: after = head :: rest)
    (form : retryAckForm a p tx.seg (head :: rest) = true) :
    (reply.isAck = true ∧ ReplyOk a p tx.seg (.ack tx.seg.header.ack)) ∨ ∃ left right,
      owedStep a (before ++ reply :: after) (p, .sent tx) = left ++ reply :: right ∧
      left.length ≤ before.length := by
  by_cases covered : reply.isAck = true
  · exact .inl ⟨covered, (retryAckForm_reply form).1⟩
  · rw [← queue] at form
    rw [owedStep_retryAck form]
    let keep := fun q : Reply => !q.isAck
    exact .inr ⟨before.filter keep, after.filter keep, by simp [keep, List.filter_append, covered],
      List.length_filter_le keep before⟩

end TcpProtoSpec.Replies
