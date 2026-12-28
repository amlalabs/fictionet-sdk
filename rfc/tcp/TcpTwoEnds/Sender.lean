import TcpTwoEnds.Receiver

/-! # What a segment that goes out has at each sequence number -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds

open TcpProtoSpec.SendStream

variable {M : Type} {net : Network} {cfg : LocalConfig} {a : Agreed} {tr before after : List (Entry M)} {x : Tx} {m : SendMore}
  {s : UInt32}

/-- The ISS, once chosen, stays. -/
theorem iss_append {p : List Event} (iss : (sndState a p).iss = some s) (more : List Event) :
    (sndState a (p ++ more)).iss = some s := by
  induction more using List.reverseRecOn with
  | nil => simpa using iss
  | append_singleton more e ih => rw [← List.append_assoc]; exact iss_stays _ _ ih

/-- One entry sends at most one segment. -/
theorem EndOk.sentNew_step {e : Entry M} (ok : EndOk net cfg a (tr ++ [e])) :
    sentNew a (tr ++ [e]) ≤ sentNew a tr + 65535 := by
  rw [sentNew_snoc]
  cases e with
  | sent x m =>
    have events := ok.events
    rw [proj_snoc] at events
    have size := data_le (allOk_snoc events).2.2.2.2.2.2.2
    have new : newOctets a (proj tr) x.seg ≤ x.seg.data.length := by
      unfold newOctets; split
      · exact (List.length_filter_le _ _).trans (List.length_range).le
      · exact Nat.zero_le _
    dsimp only; omega
  | _ => exact Nat.le_add_right _ _

/-- What is counted below `n`, and at each place that counts is less than `most` before it, is at most `most`. -/
private theorem filter_range_le {f : Nat → Bool} {most n : Nat}
    (each : ∀ i < n, f i = true → ((List.range i).filter f).length < most) : ((List.range n).filter f).length ≤ most := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    cases counts : f n
    · simpa [counts] using ih fun i less => each i (by omega)
    · simpa [counts] using each n (by omega) counts

/-- No octet is sent that the program did not write. -/
theorem EndOk.sentNew_le (ok : EndOk net cfg a tr) : sentNew a tr ≤ (sendStream tr).length := by
  induction tr using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton tr e ih =>
    have before := ih ok.prefix
    rw [sentNew_snoc, sendStream_append, List.length_append]
    refine Nat.le_add_right_of_le ?_
    cases e with
    | sent x m =>
      have sends := ok.sends _ (EndpointSatisfiable.mem_prefixes_last tr _)
      dsimp only [newOctets]
      split
      · rename_i stream
        refine Nat.add_le_of_le_sub' before (filter_range_le fun i inside fresh => ?_)
        exact Nat.lt_sub_iff_add_lt'.mpr
          (List.getElem?_eq_some_iff.mp (sends stream i inside ((Bool.not_eq_true' _).mp fresh))).1
      · exact before
    | _ => exact before

/-- The send variables stand at the ISS `s`, with SND.UNA at `U`, and the octets sent are those that the program wrote. -/
abbrev Stands (a : Agreed) (tr : List (Entry M)) (s : UInt32) (U : Nat) : Prop :=
  HasIss (fun k v => (sendStream tr)[k]? = some v) a (proj tr) s (sentNew a tr) U

/-- `seqState` for the octets that the program wrote. -/
theorem EndOk.sequence (ok : EndOk net cfg a tr) :
    ((sndState a (proj tr)).iss = none ∧ NoIss a (proj tr) ∧ sentNew a tr = 0) ∨
      ∃ s U, (sndState a (proj tr)).iss = some s ∧ Stands a tr s U := by
  refine seqState _ tr ok.shape ok.events fun ⟨before, e⟩ there => ?_
  have sends := ok.sends _ there
  obtain ⟨after, rfl⟩ := prefixes_split there
  cases e with
  | sent x m =>
    intro stream i inside fresh
    have here := sends stream i inside fresh
    rw [sendStream_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1]
    exact here
  | _ => trivial

/-- The log up to a segment that goes out, and with it. -/
theorem EndOk.sent (ok : EndOk net cfg a (before ++ .sent x m :: after)) :
    EndOk net cfg a before ∧ EndOk net cfg a (before ++ [.sent x m]) ∧ SendOk net cfg a (proj before) x := by
  have upTo : EndOk net cfg a (before ++ [.sent x m]) := EndOk.prefix (more := after) (by simpa using ok)
  have events := upTo.events
  rw [proj_snoc] at events
  exact ⟨ok.prefix, upTo, (allOk_snoc events).2.2.2.2.2.2.2⟩

theorem EndOk.stands (ok : EndOk net cfg a tr) (iss : (sndState a (proj tr)).iss = some s) : ∃ U, Stands a tr s U := by
  obtain ⟨none_, -⟩ | ⟨t, U, chosen, has⟩ := ok.sequence
  · rw [iss] at none_; cases none_
  · rw [iss] at chosen; cases chosen; exact ⟨U, has⟩

/-- With the ISS `s` at the end, `s` is the ISS at each place that has one. -/
theorem EndOk.sequence_at (ok : EndOk net cfg a before) (iss : (sndState a (proj (before ++ after))).iss = some s) :
    NoIss a (proj before) ∨ ∃ U, Stands a before s U := by
  refine ok.sequence.imp (·.2.1) fun ⟨t, U, then_, has⟩ => ?_
  rw [proj_append, iss_append then_] at iss
  exact ⟨U, Option.some.inj iss ▸ has⟩

/-- Every octet of a segment that goes out, sent again or cut anew, is the octet the program wrote at its place, and lies no
further back than a flight and a segment. -/
theorem sent_octet_at (ok : EndOk net cfg a (before ++ .sent x m :: after))
    (iss : (sndState a (proj (before ++ .sent x m :: after))).iss = some s) (stream : streamSend a (proj before) x.seg = true) {i : Nat}
    (inside : i < x.seg.data.length) :
    ∃ k, x.seg.firstDataSeq + UInt32.ofNat i = s + 1 + UInt32.ofNat k ∧
      (sendStream (before ++ [.sent x m]))[k]? = some (x.seg.data.getD i 0) ∧
      k < sentNew a (before ++ [.sent x m]) ∧ sentNew a before ≤ k + flight + 2 ^ 16 := by
  obtain ⟨okBefore, okUpTo, send⟩ := ok.sent
  obtain ⟨noReset, noKeep⟩ : x.seg.header.flags.rst = false ∧ keepAliveForm (sndState a (proj before)) x.seg = false := by
    simpa [streamSend] using stream
  obtain ⟨fits, queue⟩ : ∃ fits, sentOctets a (proj (before ++ [.sent x m])) =
      (List.range x.seg.data.length).foldl (octetStep x fits) (sentOctets a (proj before)) :=
    ⟨_, (congrArg (sentOctets a) (proj_snoc before (.sent x m))).trans <| (sentOctets_sent (a := a) (proj before) x).trans (ite_eq_right (by simp [noReset, noKeep]))⟩
  obtain ⟨held, member, place, value⟩ := octetStep_fold_mem x fits (sentOctets a (proj before)) _ i inside
  rw [← queue] at member
  obtain none_ | ⟨U, has⟩ := okUpTo.sequence_at (after := after) (by simpa using iss)
  · exact absurd (none_.octets ▸ member) List.not_mem_nil
  obtain ⟨k, keep, seq, below, -, -, -, unacked, short, here⟩ := has.octets held member
  have span := has.span
  have grows := sentNew_snoc (a := a) before (.sent x m)
  refine ⟨k, by rw [← place, seq, pos_one], ?_, below, by simp only [flight]; omega⟩
  suffices same : x.seg.data.getD i 0 = held.value by rw [same]; exact here
  obtain ⟨j, short, same, value⟩ | ⟨old, there, at_, value⟩ := value
  · have size := data_le send
    rw [value, same_of_near same (by omega) (by omega)]
  · have rule := send.2.1.1
    simp only [SendSequenceOk, noKeep, Bool.false_eq_true, ↓reduceIte] at rule
    have again := ((rule noReset).2.1 i inside).1
    obtain none_ | ⟨_, had⟩ := okBefore.sequence_at iss
    · exact absurd (none_.octets ▸ there) List.not_mem_nil
    cases found : (sentOctets a (proj before)).find? (·.seq == x.seg.firstDataSeq + UInt32.ofNat i) with
    | none => exact absurd (List.find?_eq_none.mp found old there) (by simp [at_])
    | some first =>
      rw [found] at again
      have first_at := List.find?_some found
      obtain ⟨_, -, one, two⟩ := hasIss_same had there (List.mem_of_find?_eq_some found)
        (at_.trans (beq_iff_eq.mp first_at).symm)
      rw [again, value]
      exact Option.some.inj (two.symm.trans one)

/-- An end that sent an octet or a FIN has chosen its ISS. -/
theorem EndOk.chosen (ok : EndOk net cfg a (before ++ .sent x m :: after)) (reset : x.seg.header.flags.rst = false)
    (stream : x.seg.data ≠ [] ∨ x.seg.header.flags.fin = true) :
    ∃ s, (sndState a (proj (before ++ .sent x m :: after))).iss = some s := by
  have events := ok.sent.2.1.events
  rw [proj_snoc] at events
  obtain ⟨-, none_, -⟩ | ⟨s, -, iss, -⟩ := ok.prefix.sequence
  · obtain is | ⟨syn, -⟩ | ⟨-, -, fin, data, -⟩ := noIss_send none_ (allOk_snoc events).2
    · rw [reset] at is; cases is
    · exact ⟨_, syn_seq_iss _ ok.events x (by simp [proj, txs, Entry.event?, Event.tx?]) syn⟩
    · simp [data, fin] at stream
  · exact ⟨s, by rw [proj_append]; exact iss_append iss _⟩

/-- After CLOSE the program writes no more. -/
theorem written_before_close (closed : SendAfterCloseOk (before ++ after)) (close : before.any Entry.closeCall = true) :
    sendStream (before ++ after) = sendStream before := by
  induction after using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton after e ih =>
    rw [← List.append_assoc] at closed ⊢
    have last := closed _ (EndpointSatisfiable.mem_prefixes_last _ e)
    rw [sendStream_snoc, ih fun pe there => closed pe (mem_prefixes_snoc there)]
    split
    · simp [List.any_append, close] at last
    · exact List.append_nil _

/-- A FIN stands after all that the program wrote, and the program had closed. -/
theorem sent_fin_at (ok : EndOk net cfg a (before ++ .sent x m :: after))
    (iss : (sndState a (proj (before ++ .sent x m :: after))).iss = some s) (fin : x.seg.header.flags.fin = true)
    (reset : x.seg.header.flags.rst = false) :
    finSeqOf x.seg = s + 1 + UInt32.ofNat (sentNew a (before ++ [.sent x m])) ∧ before.any Entry.closeCall = true ∧
      sentNew a (before ++ [.sent x m]) = (sendStream (before ++ .sent x m :: after)).length := by
  obtain ⟨-, okUpTo, send⟩ := ok.sent
  obtain ⟨close, all⟩ := okUpTo.fin _ (EndpointSatisfiable.mem_prefixes_last _ _) fin reset
  have sent : sentNew a (before ++ [.sent x m]) = (sendStream (before ++ .sent x m :: after)).length := by
    rw [sentNew_snoc, written_before_close ok.closed close]; exact all
  have ours : ourFinSeq (proj (before ++ [.sent x m])) = some (finSeqOf x.seg) := by
    have rule := send.2.1.1
    have noKeep : keepAliveForm (sndState a (proj before)) x.seg = false := by simp [keepAliveForm, fin]
    simp only [SendSequenceOk, noKeep, Bool.false_eq_true, ↓reduceIte] at rule
    have again := (rule reset).2.2 fin
    simp only [proj_snoc, Entry.event?, Option.toList_some, ourFinSeq_append]
    split at again
    · rename_i first; rw [first, again]
    · rename_i none_; simp [none_, fin, reset]
  obtain none_ | ⟨_, has⟩ := okUpTo.sequence_at (after := after) (by simpa using iss)
  · exact absurd (none_.fin.symm.trans ours) (by simp)
  · exact ⟨by rw [has.fin _ ours, pos_one], close, sent⟩

/-- SND.UNA moves only to the ACK of a segment that is processed. -/
theorem una_step {e : Entry M} (ok : EndOk net cfg a (tr ++ [e])) (chosen : (sndState a (proj tr)).iss = some s) :
    (sndState a (proj (tr ++ [e]))).una = (sndState a (proj tr)).una ∨ ∃ r m, e = .received r m ∧ r.d.action = .process ∧
      r.seg.header.flags.ack = true ∧ (sndState a (proj (tr ++ [e]))).una = r.seg.header.ack := by
  have shape := ok.shape e (by simp)
  rw [proj_snoc]
  cases has : e.event? with
  | none => simp
  | some event =>
    simp only [Option.toList_some, ZeroWindow.sndState_append]
    unfold sndStep
    cases event with
    | sent x => simp only [chosen]; split_ifs <;> exact .inl rfl
    | received r =>
      dsimp only
      by_cases acks : (r.d.action == .process && r.seg.header.flags.ack && (sndState a (proj tr)).iss.isSome) = true
      · rw [ite_eq_left acks]
        simp only [Bool.and_eq_true, beq_iff_eq] at acks
        cases lt32 (sndState a (proj tr)).una r.seg.header.ack && le32 r.seg.header.ack (sndState a (proj tr)).nxt
        · exact .inl rfl
        · obtain ⟨m, rfl⟩ := received_of_event shape has
          exact .inr ⟨r, m, rfl, acks.1.1, acks.1.2, rfl⟩
      · rw [ite_eq_right acks]
        split_ifs <;> exact .inl rfl
    | _ => exact .inl rfl

/-- Until the ISS is chosen, one more entry leaves our SYN unacknowledged. -/
theorem synAcked_step {e : Entry M} (none_ : (sndState a (proj tr)).iss = none) :
    (sndState a (proj (tr ++ [e]))).synAcked = (sndState a (proj tr)).synAcked := by
  rw [proj_snoc]
  cases e.event? with
  | none => simp
  | some event =>
    simp only [Option.toList_some, ZeroWindow.sndState_append]
    unfold sndStep
    cases event with
    | sent x => simp only [none_]; split_ifs <;> rfl
    | received r => simp [none_]
    | _ => rfl

/-- The octet of a keep-alive stands two numbers before SND.UNA: all that was sent is acknowledged, and it repeats the last number. -/
theorem keepAlive_place {before : List (Entry M)} {x : Tx} {t : UInt32} {i k : Nat} (ok : EndOk net cfg a before)
    (keep : keepAliveForm (sndState a (proj before)) x.seg = true) (inside : i < x.seg.data.length)
    (place : x.seg.firstDataSeq + UInt32.ofNat i = t + 1 + UInt32.ofNat k)
    (known : ∀ s, (sndState a (proj before)).iss = some s → s = t) :
    (sndState a (proj before)).iss = some t ∧ ∀ U, Stands a before t U → t + UInt32.ofNat U = t + UInt32.ofNat (k + 2) := by
  simp only [keepAliveForm, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at keep
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨acked, full⟩, -⟩, noSyn⟩, -⟩, -⟩, -⟩, seq⟩, short⟩ := keep
  obtain ⟨-, no, -⟩ | ⟨s, -, chosen, -⟩ := ok.sequence
  · rw [no.synAcked] at acked; cases acked
  rw [known s chosen] at chosen
  obtain rfl : i = 0 := by omega
  refine ⟨chosen, fun U has => ?_⟩
  simp only [Segment.firstDataSeq, noSyn, Bool.false_eq_true, ↓reduceIte] at place
  have nxt : (sndState a (proj before)).nxt = t + 1 + UInt32.ofNat k + UInt32.ofNat 1 := by rw [← place, seq]; simp
  rw [← has.una, full, nxt, pos_one, pos_add, show 1 + k + 1 = k + 2 by omega]

/-- A segment that is no reset acknowledges what RCV.NXT has passed, and the FIN. -/
theorem ack_is_next (ok : EndOk net cfg a (before ++ .sent x m :: after)) (ack : x.seg.header.flags.ack = true)
    (reset : x.seg.header.flags.rst = false) :
    ∃ peer, peerSyn (proj before) = some peer ∧ x.seg.header.ack = peer.seg.header.seq + 1 +
      UInt32.ofNat (passed a before + (peerFinSeq a (proj before)).isSome.toNat) := by
  obtain ⟨okBefore, -, send⟩ := ok.sent
  obtain ⟨-, -, -, -, -, withSyn, noSyn, -⟩ := send.2.1
  obtain ⟨syn, rule⟩ : (peerSyn (proj before)).isSome = true ∧ RcvNxtOk a (proj before) x.seg.header.ack := by
    cases flag : x.seg.header.flags.syn
    · exact ⟨synced_peerSyn (noSyn flag reset).1, (noSyn flag reset).2.2.2.2⟩
    · exact ⟨(withSyn flag ack).1, (withSyn flag ack).2.2⟩
  obtain ⟨peer, syn⟩ := Option.isSome_iff_exists.mp syn
  obtain ⟨state, now, next⟩ := next_at okBefore syn
  rw [RcvNxtOk, now] at rule
  exact ⟨peer, syn, rule.trans next⟩

end TcpProtoSpec.TwoEnds
