import DnsTruncationExists
import DnsResponseShape
import DnsAnswerData
import DnsAnswerWellformed

namespace DnsEngine.Interface

open DnsEngine.AnswerWellformed

theorem equalizeSection_ready {src : List Dns.RR} (h : ∀r ∈ src, Ready r) :
    ∀r ∈ equalizeSection src, Ready r := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := equalizeSection_source hr
  exact ready_ttl (h s hs) _ (equalizeTtl_le hs)

theorem normalizedPacket_ready {held : List Dns.RR} {m : Dns.Message}
    (ha : ∀r ∈ m.answer, Ready r) (hn : ∀r ∈ m.authority, Ready r)
    (hh : ∀r ∈ held, Ready r) : ∀r ∈ (normalizedPacket held m).records, Ready r := by
  intro r hr
  rw [Dns.Message.records, normalizedPacket_additionalRRs] at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact equalizeSection_ready ha r hr
    · exact equalizeSection_ready hn r hr
  · exact equalizeSection_ready hh r (List.mem_filter.mp hr).1

theorem normalizedPacket_no_meta {held : List Dns.RR} (m : Dns.Message)
    (hh : ∀r ∈ held, r.type.val = 1 ∨ r.type.val = 28) :
    ∀a ∈ (normalizedPacket held m).additional, Dns.isTsigOrSig0 a = false := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨s,hs,rfl⟩ := equalizeSection_source (List.mem_filter.mp hr).1
    rcases hh s hs with ht | ht <;> simp [Dns.isTsigOrSig0, equalizeTtl, ht]
  · obtain ⟨o,_,rfl⟩ := List.mem_map.mp ha
    rfl

theorem responseMessage_ready {cfg : Config} {q : Dns.Message} {p : AnswerPlan}
    (ha : ∀r ∈ p.answer, Ready r) (hn : ∀r ∈ p.authority, Ready r) :
    (∀r ∈ (responseMessage cfg q p).answer, Ready r) ∧
      (∀r ∈ (responseMessage cfg q p).authority, Ready r) := by
  exact ⟨fun r hr => ha r (DnsEngine.Semantics.mem_distinct hr),
    fun r hr => hn r (DnsEngine.Semantics.mem_distinct hr)⟩

theorem normalizedResponse_sender_fields {cfg : Config} {q : Dns.Message} {p : AnswerPlan} {held : List Dns.RR}
    (hp : p.rcode < 4096) (hno : q.opt? = none → p.rcode < 16)
    (hquestions : q.header.opcode.val = 0 ∨ Dns.UnsupportedQuestionError q.header.opcode p.rcode)
    (hallowed : p.rcode ≤ Dns.Rcode.yxDomain ∨ p.rcode = 16)
    (ha : ∀r ∈ p.answer, Ready r) (hn : ∀r ∈ p.authority, Ready r)
    (hh : ∀r ∈ held, Ready r) (haddr : ∀r ∈ held, r.type.val = 1 ∨ r.type.val = 28) :
    Dns.SenderRules (normalizedPacket held (responseMessage cfg q p)) := by
  let m := responseMessage cfg q p
  let full := normalizedPacket held m
  have hop : full.opt? = m.opt? := rr_option_opt _ _
  have hrc : full.rcode = p.rcode := by
    have hm := responseMessage_rcode cfg q p hp hno
    unfold Dns.Message.rcode at hm ⊢
    rw [hop]
    exact hm
  obtain ⟨har,hnr⟩ := responseMessage_ready ha hn
  have hready := normalizedPacket_ready har hnr hh
  have hmetas := normalizedPacket_no_meta m haddr
  refine ⟨(show (0 : Nat) < 4 by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hallowed with hc | hc
    · exact Or.inl (by rw [hrc]; exact hc)
    · right
      refine ⟨rfl, by rw [hrc]; exact hc, ?_⟩
      rw [hop, responseMessage_opt]
      cases he : q.opt? with
      | none => have hb := hno he; omega
      | some o => rfl
  · exact fun r hr => (hready r hr).2.2.2.2.1
  · exact fun r hr => (hready r hr).2.2.2.2.2
  · exact fun r hr ht => srv_shape (hready r hr).2.1 ht
  · intro a ha x heq hany
    subst a
    have hmem : x ∈ full.additionalRRs := List.mem_filterMap.mpr ⟨.rr x,ha,rfl⟩
    have hx := hready x (List.mem_append_right _ hmem)
    exact False.elim (hx.2.2.2.1 hany)
  · intro r hr
    exact (hready r (List.mem_append_left _ hr)).2.2.2.1
  · intro o ho
    rw [hop, responseMessage_opt] at ho
    cases he : q.opt? <;> simp only [he, Option.map_none, Option.map_some] at ho
    · cases ho
    · cases ho
      exact ⟨rfl, by simp⟩
  · intro pre x post heq hsig
    have hx : x ∈ full.additional := by rw [heq]; simp
    rw [hmetas x hx] at hsig
    cases hsig
  · intro _
    exact responseMessage_questions_bound cfg q p hquestions

theorem normalizedResponse_sender {cfg : Config} {q : Dns.Message} {p : AnswerPlan} {held : List Dns.RR}
    (hcode : ResponseCode q p.rcode) (hallowed : p.rcode ≤ Dns.Rcode.yxDomain ∨ p.rcode = 16)
    (ha : ∀r ∈ p.answer, Ready r) (hn : ∀r ∈ p.authority, Ready r)
    (hh : ∀r ∈ held, Ready r) (haddr : ∀r ∈ held, r.type.val = 1 ∨ r.type.val = 28) :
    Dns.SenderRules (normalizedPacket held (responseMessage cfg q p)) :=
  normalizedResponse_sender_fields hcode.1 hcode.2.1 hcode.2.2.2 hallowed ha hn hh haddr

theorem normalizedPacket_empty (h : Dns.Header) (qs : List Dns.Question) (opt : Option Dns.Opt) :
    normalizedPacket [] ⟨h,qs,[],[],opt.toList.map .opt⟩ = ⟨h,qs,[],[],opt.toList.map .opt⟩ := by
  cases opt <;> rfl

theorem normalizedResponse_empty (cfg : Config) (q : Dns.Message) (aa : Bool) (code : Nat) :
    normalizedPacket [] (responseMessage cfg q ⟨aa,code,[],[]⟩) =
      responseMessage cfg q ⟨aa,code,[],[]⟩ := by
  unfold normalizedPacket
  rw [responseMessage_opt]
  cases ho : q.opt? <;> simp [responseMessage, responseOpt, ho,
    distinct, equalizeSection, distinctRR, packetAddresses]

theorem normalizedResponse_rrsets {cfg : Config} {q : Dns.Message} {p : AnswerPlan} {held : List Dns.RR}
    (haddr : ∀r ∈ held, r.type.val = 1 ∨ r.type.val = 28)
    (hauth : ∀r ∈ p.authority, r.type.val = 2 ∨ r.type.val = 6)
    (hsep : ∀a ∈ p.answer, ∀b ∈ p.authority, ¬ Dns.SameRRSet a b) :
    Dns.ResponseRRSetRules (normalizedPacket held (responseMessage cfg q p)) := by
  apply normalizedPacket_rrsetRules held (responseMessage cfg q p) haddr
  · intro r hr
    have ht := hauth r (DnsEngine.Semantics.mem_distinct hr)
    rcases ht with ht | ht <;> change r.type.val ≠ 1 ∧ r.type.val ≠ 28 <;> omega
  · exact fun a ha b hb => hsep a (DnsEngine.Semantics.mem_distinct ha) b (DnsEngine.Semantics.mem_distinct hb)

theorem normalizedPacket_opt (held : List Dns.RR) (m : Dns.Message) :
    (normalizedPacket held m).opt? = m.opt? := rr_option_opt _ _

theorem normalizedPacket_shape (held : List Dns.RR) (m : Dns.Message) :
    (normalizedPacket held m).additional = (packetAddresses held m.answer).map .rr ++
      (normalizedPacket held m).opt?.toList.map .opt := by
  rw [normalizedPacket_opt]
  rfl

theorem normalizedResponse_options {cfg : Config} {q : Dns.Message} {p : AnswerPlan} {held : List Dns.RR} :
    ∀o, (normalizedPacket held (responseMessage cfg q p)).opt? = some o → o.options = [] := by
  intro o ho
  rw [normalizedPacket_opt, responseMessage_opt] at ho
  cases he : q.opt? <;> simp only [he, Option.map_none, Option.map_some] at ho
  · cases ho
  · cases ho
    rfl

theorem normalizedResponse_to {cfg : Config} {q : Dns.Message} {p : AnswerPlan} {held : List Dns.RR}
    (hcode : ResponseCode q p.rcode) (hallowed : p.rcode ≤ Dns.Rcode.yxDomain ∨ p.rcode = 16)
    (ha : ∀r ∈ p.answer, Ready r) (hn : ∀r ∈ p.authority, Ready r)
    (hh : ∀r ∈ held, Ready r) (haddr : ∀r ∈ held, r.type.val = 1 ∨ r.type.val = 28)
    (hauth : ∀r ∈ p.authority, r.type.val = 2 ∨ r.type.val = 6)
    (hsep : ∀a ∈ p.answer, ∀b ∈ p.authority, ¬ Dns.SameRRSet a b) :
    Dns.ResponseTo q (normalizedPacket held (responseMessage cfg q p)) := by
  apply normalizedResponse_responseTo cfg q p hcode (normalizedPacket held (responseMessage cfg q p))
    ?_ rfl (normalizedPacket_opt _ _)
    (normalizedResponse_rrsets haddr hauth hsep) (normalizedResponse_sender hcode hallowed ha hn hh haddr)
  rfl

theorem normalizedResponse_pool {cfg : Config} {q : Dns.Message} {p : AnswerPlan} {held : List Dns.RR}
    (ha : ∀r ∈ p.answer, Ready r)
    (hcover : ∀a ∈ held, ∀b ∈ p.answer, Dns.SameRRSet a b → ∃x ∈ p.answer, Dns.SameRR x a) :
    ∀a ∈ held, ∀b ∈ (responseMessage cfg q p).answer, Dns.SameRRSet a b →
      ∃x ∈ (responseMessage cfg q p).answer, Dns.SameRR x a := by
  intro a ham b hbm hset
  obtain ⟨x,hx,hsame⟩ := hcover a ham b (DnsEngine.Semantics.mem_distinct hbm) hset
  obtain ⟨y,hy,hrep⟩ := DnsEngine.Authority.distinct_covers_sameRR hx (ha x hx).2.1
  exact ⟨y,hy,sameRR_trans hrep hsame⟩

theorem response_wire_exists {cfg : Config} {q : Dns.Message} {p : AnswerPlan} {held : List Dns.RR} {budget : Nat}
    (hcode : ResponseCode q p.rcode) (hallowed : p.rcode ≤ Dns.Rcode.yxDomain ∨ p.rcode = 16)
    (hq : ∀qn ∈ q.question, qn.qname.Valid)
    (ha : ∀r ∈ p.answer, Ready r) (hn : ∀r ∈ p.authority, Ready r)
    (hh : ∀r ∈ held, Ready r) (haddr : ∀r ∈ held, r.type.val = 1 ∨ r.type.val = 28)
    (hauth : ∀r ∈ p.authority, r.type.val = 2 ∨ r.type.val = 6)
    (hsep : ∀a ∈ p.answer, ∀b ∈ p.authority, ¬ Dns.SameRRSet a b)
    (hcover : ∀a ∈ held, ∀b ∈ p.answer, Dns.SameRRSet a b → ∃x ∈ p.answer, Dns.SameRR x a)
    (hbudget : 282 ≤ budget) :
    ∃bytes, ResponseWire (.query q) (responseMessage cfg q p) budget held bytes := by
  let m := responseMessage cfg q p
  let full := normalizedPacket held m
  have hp : Packetized held m full :=
    normalizedPacket_packetized held m (normalizedResponse_pool ha hcover)
  have hresponse : Dns.ResponseTo q full := normalizedResponse_to hcode hallowed ha hn hh haddr hauth hsep
  obtain ⟨har,hnr⟩ := responseMessage_ready ha hn
  have hready := normalizedPacket_ready har hnr hh
  obtain ⟨fb,sent,rb,ht⟩ := truncation_exists (normalizedPacket_shape held m)
    (responseMessage_questions_valid cfg q p hq)
    (responseMessage_questions_bound cfg q p hcode.2.2.2)
    (fun r hr => ⟨(hready r hr).1, (hready r hr).2.1, (hready r hr).2.2.1⟩)
    normalizedResponse_options hresponse rfl hbudget
  exact ⟨rb,full,fb,sent,hp,ht⟩

#print axioms normalizedResponse_to
#print axioms normalizedResponse_pool
#print axioms response_wire_exists

#print axioms normalizedResponse_rrsets
#print axioms normalizedResponse_sender_fields
#print axioms normalizedPacket_empty
#print axioms normalizedResponse_empty
#print axioms normalizedPacket_opt
#print axioms normalizedPacket_shape
#print axioms normalizedResponse_options

#print axioms equalizeSection_ready
#print axioms normalizedPacket_ready
#print axioms normalizedPacket_no_meta
#print axioms responseMessage_ready
#print axioms normalizedResponse_sender

end DnsEngine.Interface
