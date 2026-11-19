import DnsEngineSpec

namespace DnsEngine.Interface

theorem decodeWith_optCount {bytes : Dns.Bytes} {opq : Bool} {m : Dns.Message}
    (h : Dns.decodeWith opq bytes = .ok m) : Dns.optCount m.additional ≤ 1 := by
  simp only [Dns.decodeWith, bind, Except.bind, pure, Except.pure] at h
  repeat' first | split at h | cases h
  all_goals dsimp only
  all_goals first | contradiction | omega

theorem messageBelow_optCount {m : Dns.Message} {size : Nat} (h : MessageBelow m size) :
    Dns.optCount m.additional ≤ 1 := by
  obtain ⟨_, _, _, hd⟩ := h
  exact decodeWith_optCount hd

/-- RFC 1035 4.1.1, RFC 2535 6.1: the engine's responses carry the Z field
zero, so Z, AD and CD are all clear. This endpoint validates nothing (RFC
4035 3.1.6, 3.2.3), so it never sets AD. -/
theorem responseMessage_z (cfg : Config) (q : Dns.Message) (p : AnswerPlan) :
    (responseMessage cfg q p).header.z = 0 := rfl

/-- RFC 1035 4.1.1: the engine's queries carry the Z field zero, so AD and
CD are clear too (RFC 6840 5.7 and RFC 4035 4.6 allow either in a query). -/
theorem queryMessage_z (a : Attempt) : (queryMessage a).header.z = 0 := rfl

/-- A header whose Z field is zero has AD and CD clear. -/
theorem ad_cd_of_z {h : Dns.Header} (hz : h.z = 0) : h.ad = false ∧ h.cd = false := by
  simp [Dns.Header.ad, Dns.Header.cd, hz]

/-- RFC 4035 3.1.6, 3.2.3: a message with Z zero meets the AD rule whatever
the server considers authentic. -/
theorem adResponseRule_of_z (authentic : Dns.RR → Prop) {m : Dns.Message}
    (hz : m.header.z = 0) : Dns.AdResponseRule authentic m :=
  Dns.adResponseRule_of_ad_false authentic (ad_cd_of_z hz).1

theorem responseMessage_opt (cfg : Config) (q : Dns.Message) (p : AnswerPlan) :
    (responseMessage cfg q p).opt? = q.opt?.map (fun o =>
      ⟨cfg.udpReceive, ⟨p.rcode / 16 % 256, Nat.mod_lt _ (by decide)⟩, 0, o.dnssecOk, 0, []⟩) := by
  change List.findSome? (fun | .opt o => some o | .rr _ => none)
    (responseOpt cfg q.opt? p.rcode) = _
  cases q.opt? <;> simp [responseOpt]

theorem responseMessage_rcode (cfg : Config) (q : Dns.Message) (p : AnswerPlan)
    (hp : p.rcode < 4096) (hno : q.opt? = none → p.rcode < 16) :
    (responseMessage cfg q p).rcode = p.rcode := by
  unfold Dns.Message.rcode
  rw [responseMessage_opt]
  cases ho : q.opt? with
  | none => simp only [Option.map_none, responseMessage]; exact Nat.mod_eq_of_lt (hno ho)
  | some o =>
    simp only [Option.map_some, responseMessage]
    omega

theorem responseMessage_questions_sublist (cfg : Config) (q : Dns.Message) (p : AnswerPlan) :
    (responseMessage cfg q p).question.Sublist q.question := by
  unfold responseMessage
  split
  · exact List.Sublist.refl _
  · exact List.nil_sublist _

theorem responseMessage_questions_valid (cfg : Config) (q : Dns.Message) (p : AnswerPlan)
    (hn : ∀ x ∈ q.question, x.qname.Valid) :
    ∀ x ∈ (responseMessage cfg q p).question, x.qname.Valid := by
  intro x hx
  exact hn x ((responseMessage_questions_sublist cfg q p).subset hx)

theorem responseMessage_questions_bound (cfg : Config) (q : Dns.Message) (p : AnswerPlan)
    (hop : q.header.opcode.val = 0 ∨ Dns.UnsupportedQuestionError q.header.opcode p.rcode) :
    (responseMessage cfg q p).question.length ≤ 1 := by
  unfold responseMessage
  split
  · rename_i he
    rcases he with he | ⟨_, hop', herr⟩
    · change q.question.length ≤ 1
      omega
    · rcases hop with hz | hu
      · exact False.elim (hop' hz)
      · exact False.elim (herr hu)
  · exact Nat.zero_le _

theorem responseMessage_responseQuestions (cfg : Config) (q : Dns.Message) (p : AnswerPlan)
    (ho : q.opt?.isSome = true) (hc : (responseMessage cfg q p).rcode = p.rcode) :
    Dns.ResponseQuestions q.header.opcode (responseMessage cfg q p).rcode q.question
      (responseMessage cfg q p).question := by
  rw [hc]
  unfold responseMessage
  split
  · exact Or.inl rfl
  · rename_i hn
    by_cases hop : q.header.opcode.val = 0
    · by_cases hmore : 1 < q.question.length
      · exact Or.inr (Or.inl ⟨hop, hmore, List.nil_sublist _⟩)
      · have hzero : q.question.length = 0 := by omega
        have he : q.question = [] := by simpa using hzero
        exact Or.inl he.symm
    · apply Or.inr ∘ Or.inr
      refine ⟨?_, rfl⟩
      by_cases he : Dns.UnsupportedQuestionError q.header.opcode p.rcode
      · exact he
      · exact False.elim (hn (Or.inr ⟨ho, hop, he⟩))

theorem responseMessage_responseTo (cfg : Config) (q : Dns.Message) (p : AnswerPlan)
    (hp : p.rcode < 4096) (hno : q.opt? = none → p.rcode < 16)
    (hv : ∀ o, q.opt? = some o → if Dns.StandardQuestionOverflow q then p.rcode = Dns.Rcode.formErr
      else (o.version.val ≠ 0 ↔ p.rcode = Dns.Rcode.badVers))
    (hr : Dns.ResponseRRSetRules (responseMessage cfg q p))
    (hs : Dns.SenderRules (responseMessage cfg q p)) :
    Dns.ResponseTo q (responseMessage cfg q p) := by
  have hc := responseMessage_rcode cfg q p hp hno
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, hr, hs⟩
  · intro h
    rw [responseMessage_opt, h]
    rfl
  · intro o ho
    refine ⟨?_, responseMessage_responseQuestions cfg q p (by simp [ho]) hc, ?_⟩
    · refine ⟨⟨cfg.udpReceive, ⟨p.rcode / 16 % 256, Nat.mod_lt _ (by decide)⟩,
        0, o.dnssecOk, 0, []⟩, ?_, rfl⟩
      rw [responseMessage_opt, ho]
      rfl
    · rw [hc]
      exact hv o ho

def ResponseCode (q : Dns.Message) (code : Nat) : Prop :=
  code < 4096 ∧ (q.opt? = none → code < 16) ∧
  (∀ o, q.opt? = some o → if Dns.StandardQuestionOverflow q then code = Dns.Rcode.formErr
    else (o.version.val ≠ 0 ↔ code = Dns.Rcode.badVers)) ∧
  (q.header.opcode.val = 0 ∨ Dns.UnsupportedQuestionError q.header.opcode code)

theorem normalResponseCode {q : Dns.Message} {code : Nat}
    (he : immediateError q = none) (hc : code ≤ Dns.Rcode.yxDomain) : ResponseCode q code := by
  cases ho : q.opt? <;>
    simp only [immediateError, ho, Option.any_none, Option.any_some] at he
  all_goals repeat' first | split at he | cases he
  all_goals simp_all [ResponseCode, Dns.StandardQuestionOverflow, Dns.UnsupportedQuestionError,
    Dns.Rcode.formErr, Dns.Rcode.badVers, Dns.Rcode.yxDomain]
  all_goals omega

theorem errorResponseCode {q : Dns.Message} {code : Nat}
    (hcount : Dns.optCount q.additional ≤ 1) (he : immediateError q = some code) :
    ResponseCode q code := by
  cases ho : q.opt? <;>
    simp only [immediateError, ho, Option.any_none, Option.any_some] at he
  all_goals repeat' first | split at he | cases he
  all_goals simp_all [ResponseCode, Dns.StandardQuestionOverflow, Dns.UnsupportedQuestionError,
    Dns.Rcode.formErr, Dns.Rcode.notImp, Dns.Rcode.badVers]
  all_goals omega

theorem normalizedResponse_responseTo (cfg : Config) (q : Dns.Message) (p : AnswerPlan)
    (hc : ResponseCode q p.rcode) (r : Dns.Message)
    (hh : r.header = {(responseMessage cfg q p).header with tc := r.header.tc})
    (hq : r.question = (responseMessage cfg q p).question)
    (ho : r.opt? = (responseMessage cfg q p).opt?)
    (hr : Dns.ResponseRRSetRules r) (hs : Dns.SenderRules r) : Dns.ResponseTo q r := by
  have hcode := responseMessage_rcode cfg q p hc.1 hc.2.1
  have hlow := congrArg Dns.Header.rcode hh
  have hrcode : r.rcode = p.rcode := by
    unfold Dns.Message.rcode
    rw [ho, hlow]
    exact hcode
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hr, hs⟩
  · rw [hh]; rfl
  · rw [hh]; rfl
  · rw [hh]; rfl
  · rw [hh]; rfl
  · intro hnone
    rw [ho, responseMessage_opt, hnone]
    rfl
  · intro opt hopt
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨cfg.udpReceive, ⟨p.rcode / 16 % 256, Nat.mod_lt _ (by decide)⟩,
        0, opt.dnssecOk, 0, []⟩, ?_, rfl⟩
      rw [ho, responseMessage_opt, hopt]
      rfl
    · have h := responseMessage_responseQuestions cfg q p (by simp [hopt]) hcode
      simpa only [hq, hrcode, hcode] using h
    · rw [hrcode]
      exact hc.2.2.1 opt hopt

#print axioms responseMessage_opt
#print axioms decodeWith_optCount
#print axioms messageBelow_optCount
#print axioms responseMessage_rcode
#print axioms responseMessage_questions_sublist
#print axioms responseMessage_questions_valid
#print axioms responseMessage_questions_bound
#print axioms responseMessage_responseQuestions
#print axioms responseMessage_responseTo
#print axioms normalResponseCode
#print axioms errorResponseCode
#print axioms normalizedResponse_responseTo

end DnsEngine.Interface
