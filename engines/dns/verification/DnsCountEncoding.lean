import DnsDelivery

namespace DnsEngine.Interface

theorem decodeQuestions_length {b : Dns.Bytes} : ∀ (count : Nat)
    {tbl tbl' : Dns.Table} {pos endPos : Nat} {qs : List Dns.Question},
    Dns.decodeQuestions b count tbl pos = .ok (qs, endPos, tbl') → qs.length = count
  | 0, _, _, _, _, _, h => by
    simp only [Dns.decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    rfl
  | count + 1, tbl, tbl', pos, endPos, qs, h => by
    simp only [Dns.decodeQuestions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i first _
      obtain ⟨q, p, entries⟩ := first
      simp only at h
      split at h
      · cases h
      · rename_i rest hrest
        obtain ⟨tail, p', entries'⟩ := rest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _, _⟩ := h
        simpa using congrArg Nat.succ (decodeQuestions_length count hrest)

theorem decodeWith_question_length {b : Dns.Bytes} {opq : Bool} {m : Dns.Message}
    (h : Dns.decodeWith opq b = .ok m) : m.question.length ≤ 65535 := by
  simp only [Dns.decodeWith, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i questions hquestions
      obtain ⟨qs, p, entries⟩ := questions
      have hq : qs.length ≤ 65535 := by
        rw [decodeQuestions_length _ hquestions]
        exact be16_le b 4
      simp only at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact hq)

theorem encodes_header_counts {b : Dns.Bytes} {m : Dns.Message}
    (h : Dns.Encodes m b) :
    m.question.length ≤ 65535 ∧ m.answer.length ≤ 65535 ∧
      m.authority.length ≤ 65535 ∧ m.additional.length ≤ 65535 := by
  obtain ⟨⟨actual, hd, hc⟩, _, _⟩ := h
  obtain ⟨ha, hn, hr⟩ := decodeWith_record_lengths hd
  have hq := decodeWith_question_length hd
  have heq := congrArg (fun x : Dns.Message =>
    (x.question.length, x.answer.length, x.authority.length, x.additional.length)) hc
  simp only [Dns.Message.canon, List.length_map, Prod.mk.injEq] at heq
  obtain ⟨hqeq, haeq, hnseq, hareq⟩ := heq
  exact ⟨hqeq ▸ hq, haeq ▸ ha, hnseq ▸ hn, hareq ▸ hr⟩

/-- Every complete encoding has representable section counts
(RFC 1035 section 4.1.1). -/
theorem encodes_countsFit {m : Dns.Message} {bytes : Dns.Bytes} (hb : Dns.Encodes m bytes) :
    Dns.CountsFit m := by
  obtain ⟨hq, ha, hn, hr⟩ := encodes_header_counts hb
  unfold Dns.CountsFit
  omega

/-- A logical message whose section counts overflow has no complete
encoding. -/
theorem countOverflow_unencodable {m : Dns.Message} (h : ¬ Dns.CountsFit m) :
    ¬ ∃ bytes, Dns.Encodes m bytes := by
  rintro ⟨bytes, hb⟩
  exact h (encodes_countsFit hb)

#print axioms decodeQuestions_length
#print axioms decodeWith_question_length
#print axioms encodes_header_counts
#print axioms encodes_countsFit
#print axioms countOverflow_unencodable

end DnsEngine.Interface
