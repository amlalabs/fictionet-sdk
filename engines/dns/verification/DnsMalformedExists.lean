import DnsResponseExists
import DnsDecodedNames
import DnsSatisfiable

namespace DnsEngine.Interface

theorem failureMessage_opt (f : DecodeFailure) (hd : Dns.Header) :
    (failureMessage f hd).opt? =
      if f.optPresent then some (f.knownOpt.getD ⟨512, 0, 0, false, 0, []⟩) else none := by
  cases h : f.optPresent <;> simp [failureMessage, Dns.Message.opt?, h]

theorem formErr_sender (cfg : Config) (q : Dns.Message) :
    Dns.SenderRules (responseMessage cfg q ⟨false, 1, [], []⟩) := by
  have hquestions : q.header.opcode.val = 0 ∨ Dns.UnsupportedQuestionError q.header.opcode 1 := by
    by_cases h : q.header.opcode.val = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl rfl⟩
  have hs := normalizedResponse_sender_fields (cfg := cfg) (q := q)
    (p := ⟨false, 1, [], []⟩) (held := []) (by decide) (by intro _; decide)
    hquestions (Or.inl (by decide)) (by simp) (by simp) (by simp) (by simp)
  simpa only [normalizedResponse_empty] using hs

theorem responseBudget_minimum (cfg : Config) (r : Route) (q : Dns.Message) :
    512 ≤ responseBudget cfg r q := by
  cases r with
  | tcp => change 512 ≤ 65535; decide
  | udp =>
    apply Nat.le_min.mpr
    refine ⟨cfg.udpSendRange.1, ?_⟩
    unfold Dns.udpResponseLimit
    cases q.opt? with
    | none => exact Nat.le_refl _
    | some o => exact Nat.le_max_left _ _

theorem responseMessage_options_empty (cfg : Config) (q : Dns.Message) (p : AnswerPlan) :
    ∀ o, (responseMessage cfg q p).opt? = some o → o.options = [] := by
  intro o ho
  rw [responseMessage_opt] at ho
  cases he : q.opt? <;> simp only [he, Option.map_none, Option.map_some] at ho
  · cases ho
  · cases ho
    rfl

theorem emptyResponse_minimal (cfg : Config) (q : Dns.Message) (code : Nat) :
    minimalPacket (responseMessage cfg q ⟨false, code, [], []⟩) false =
      responseMessage cfg q ⟨false, code, [], []⟩ := by
  unfold minimalPacket
  rw [responseMessage_opt]
  cases ho : q.opt? <;> simp [responseMessage, responseOpt, ho, distinct]

theorem malformed_response_rule (cfg : Config) (f : DecodeFailure) (hd : Dns.Header)
    (hf : f.header = some hd) (hqr : hd.qr = false)
    (hs : Dns.SenderRules (responseMessage cfg (failureMessage f hd) ⟨false, 1, [], []⟩)) :
    ∀ b, (∃ e, Dns.decodeWith receiverProfile b = .error e) → Recovers b f →
      Dns.FormErrReply receiverProfile b (responseMessage cfg (failureMessage f hd) ⟨false, 1, [], []⟩) := by
  intro b he hr
  have hlen : 12 ≤ b.length := by
    by_cases h : 12 ≤ b.length
    · exact h
    · have hh := hr.1
      rw [hf, ite_eq_right h] at hh
      cases hh
  have hdec : Dns.decodeHeader b = hd := by
    have hh := hr.1
    rw [hf, ite_eq_left hlen] at hh
    exact (Option.some.inj hh).symm
  obtain ⟨hqr', hid, hop, hrd⟩ := DnsEngine.Satisfiable.decodeHeader_facts b (by omega)
  rw [hdec] at hqr' hid hop hrd
  have hcode := responseMessage_rcode cfg (failureMessage f hd) ⟨false, 1, [], []⟩ (by decide)
    (by intro _; decide)
  refine ⟨hlen, hqr' hqr, he, rfl, hid, hop, hrd, hcode, ?_, ?_, hs⟩
  · intro hcount
    have hpresent := hr.2.2.1 hcount
    have hopt : (failureMessage f hd).opt? = some (f.knownOpt.getD ⟨512, 0, 0, false, 0, []⟩) := by
      rw [failureMessage_opt, hpresent]
      rfl
    refine ⟨?_, ?_⟩
    · refine ⟨⟨cfg.udpReceive, 0, 0, (f.knownOpt.getD ⟨512, 0, 0, false, 0, []⟩).dnssecOk, 0, []⟩, ?_, rfl⟩
      rw [responseMessage_opt, hopt]
      rfl
    · intro qs hqs
      have hquestion : (failureMessage f hd).question = qs := by
        change f.question = qs
        rw [hr.2.1, hqs]
        rfl
      have h := responseMessage_responseQuestions cfg (failureMessage f hd) ⟨false, 1, [], []⟩
        (by simp [hopt]) hcode
      change Dns.ResponseQuestions hd.opcode _ _ _ at h ⊢
      simpa only [hquestion] using h
  · intro hzero hcomplete
    have habsent := hr.2.2.2.1 hzero hcomplete
    rw [responseMessage_opt, failureMessage_opt, habsent]
    rfl

theorem malformedOutput_writable (cfg : Config) (route : Route) (f : DecodeFailure) (hd : Dns.Header)
    (hf : f.header = some hd) (hqr : hd.qr = false) (hb : MalformedBelow f) :
    ∃ out, Writes (malformedOutput cfg route f hd) out := by
  let q := failureMessage f hd
  let p : AnswerPlan := ⟨false, 1, [], []⟩
  let m := responseMessage cfg q p
  have hs := formErr_sender cfg q
  have hn := responseMessage_questions_valid cfg q p (malformedBelow_questions_valid hb)
  have hop : q.header.opcode.val = 0 ∨ Dns.UnsupportedQuestionError q.header.opcode p.rcode := by
    by_cases h : q.header.opcode.val = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl rfl⟩
  obtain ⟨bytes, he, hsize⟩ := minimalPacket_encodes hs hn
    (responseMessage_questions_bound cfg q p hop) (responseMessage_options_empty cfg q p) false
  rw [emptyResponse_minimal] at he
  have hw : ResponseWire (.malformed f) m (responseBudget cfg route q) [] bytes :=
    ⟨he, by have := responseBudget_minimum cfg route q; omega,
      malformed_response_rule cfg f hd hf hqr hs⟩
  cases route with
  | udp l r => exact ⟨bytes, hw⟩
  | tcp key => exact ⟨Dns.tcpFrame bytes, bytes, hw, rfl⟩

#print axioms failureMessage_opt
#print axioms malformed_response_rule
#print axioms formErr_sender
#print axioms responseBudget_minimum
#print axioms responseMessage_options_empty
#print axioms emptyResponse_minimal
#print axioms malformedOutput_writable

end DnsEngine.Interface
