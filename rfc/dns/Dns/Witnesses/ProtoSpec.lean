import Dns.Witnesses.ProtoSpec.Examples

attribute [-simp] List.reduceReplicate
set_option linter.unusedSimpArgs false

section

namespace Dns.Resolver
open TimersSpec
example : RttSampleOk [0] none 700 (some 700) := fun s hs => by
  cases hs
  exact .inr ⟨0, rfl, rfl⟩

end Dns.Resolver

end

section

namespace Dns.Satisfiable
open Dns.Encode Dns.Run Dns.Resolver
set_option linter.unusedSimpArgs false
attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query
theorem fromZone {r : Message} {qn : Question}
    (h : ∀ x ∈ r.answer, Name.Equiv x.name qn.qname → x.rclass = 1 → ∃ a ∈ configured, SameRR a x) :
    ∀ x ∈ r.answer, Name.Equiv x.name qn.qname → x.rclass = 1 →
      (∃ a ∈ configured, SameRR a x) ∨ (∃ d ∈ configured, CnameSynthesizable d x) :=
  fun x hx he hc => Or.inl (h x hx he hc)

end Dns.Satisfiable

end

section

namespace Dns.AuditWitnesses
open Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode
set_option linter.unusedSimpArgs false
attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query
/-! ### A later DNAME overflow gives the chain's RCODE

RFC 6672 2.2: a substitution longer than 255 octets gives YXDOMAIN. RFC
6604 3: the RCODE of a chain is that of its last name. When the name a
DNAME redirects reaches a second DNAME whose substitution overflows, the
earlier step keeps its DNAME and synthesized CNAME and the response is
YXDOMAIN; a YXDOMAIN with no such later DNAME still fails. -/

theorem wireLength_cons (l : Label) (ls : Name) : Name.wireLength (l :: ls) = l.length + 1 + Name.wireLength ls := rfl

end Dns.AuditWitnesses

end

section

namespace Dns.ResponderWitnesses
open Dns.Run Dns.Satisfiable Dns.Roles Dns.Encode
/-- The capped server answers the forwarder's query with a reply within 1232
octets: `ServedOk` holds. -/
theorem capped_served : ServedOk capped f2 := by
  have hd : decodeWith capped.opq f2.query = .ok qf' := decT_qf'
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  obtain ⟨ht, ha, htcp, -, -⟩ := served_f2.2.2.2 rs rd rb h
  simp only [f2, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨ht, ha, htcp, fun err he => ?_, fun q hq => ?_⟩
  · rw [hd] at he
    cases he
  · rw [hd] at hq
    cases hq
    rw [show responderLimit capped f2.on qf' = 1232 from capped_limit]
    exact ⟨rf', some (b rf'), rf', tr_qf'_1232, adResponseRule_of_ad_false _ rfl,
      responderFull_of rfl (by unfold RecursionResponseRules; decide)
        (aaOnly_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete; decide)
        (axfrAnswerOk_of_not (by decide))
        (additional_none (by decide) rfl) (fun h => absurd h (by decide))
        (zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide))
        (wildcard_of rfl (by decide) (by decide) (by decide) (by decide))
        (negSoa_of_not (by decide)
          (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) c)))
        (by decide) (rcodeOfLastName_of_not (by decide) (by decide))⟩

/-- RFC 8906 3.1.4: NOTIMP is the reply the world's server (which implements
only QUERY) owes octets with OPCODE 15 that do not decode. -/
theorem notImp_opcode15 : UndecodedReply Satisfiable.responder opcode15 rNotImp := by
  refine ⟨fun h => absurd h (by decide +kernel), fun _ => ?_⟩
  refine ⟨by decide, by decide, undecoded_opcode15, rfl, by decide, by decide, by decide,
    by decide, ?_, ?_, ?_, ?_, sr_rNotImp⟩
  · intro qs _
    exact Or.inr (Or.inr ⟨by decide, rfl⟩)
  · intro hc
    exact absurd hc (by decide +kernel)
  · intro qo hqo
    have hn : recoveredOpt Satisfiable.responder.opq opcode15 = none := by decide +kernel
    rw [hn] at hqo
    cases hqo
  · intro _ _
    rfl

/-! ## The TCP idle period -/

/-- RFC 7766 6.2.3: with a 30-second idle period, a connection whose last
whole message came 30 seconds ago is closed, and one whose last came under 30
seconds ago may stay open. -/
theorem idle_closed :
    ServerIdleTimeoutRecommended 30000 0 30000 false ∧
    ServerIdleTimeoutRecommended 30000 1000 30999 true := by
  refine ⟨fun _ => rfl, fun h => absurd h (by decide)⟩

/-- RFC 7766 6.2.3 and 6.2.4: a connection held open an hour after its last
whole message, with a 30-second idle period, fails
`ServerIdleTimeoutRecommended`. -/
theorem idle_held : ¬ ServerIdleTimeoutRecommended 30000 0 3600000 true := by
  intro h
  exact absurd (h (by decide)) (by decide)

/-- The same refusal to the standard A query for `gone.ex.` fails
`ResponderFullOk`: the zone does not hold the name and has no wildcard for
it, so the per-zone rules ask NXDOMAIN with AA set (`ZoneWildcardRules`). -/
theorem refused_standard_rejected : ¬ ResponderFullOk Satisfiable.responder qAGone rRefGone := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zone, 1, configured) (by simp [Satisfiable.responder])
  have hnx := ((hz.2.1 ⟨Dns.AuditWitnesses.goneN, 1, 1⟩ (by simp) rfl Dns.AuditWitnesses.goneN
    (.question _ rfl) ⟨by decide, fun h => absurd h.1 (not_parentDsAt_of_type (by decide))⟩).2.1
    gone_absent gone_no_dname).2.2.2.2
    (fun ⟨src, hw⟩ => no_wildcard _ _ hw)
  exact absurd hnx.1 (by decide)

/-- SERVFAIL claiming authority (AA set) to the same query is no server
failure in the sense of `ServerFailure`, and the per-zone rules then ask
NXDOMAIN: it fails `ResponderFullOk`. -/
theorem server_failure_aa_rejected : ¬ ResponderFullOk Satisfiable.responder qAGone rFailAaGone := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨_, ha, _⟩ => by simp at ha) (zone, 1, configured) (by simp [Satisfiable.responder])
  have hnx := ((hz.2.1 ⟨Dns.AuditWitnesses.goneN, 1, 1⟩ (by simp) rfl Dns.AuditWitnesses.goneN
    (.question _ rfl) ⟨by decide, fun h => absurd h.1 (not_parentDsAt_of_type (by decide))⟩).2.1
    gone_absent gone_no_dname).2.2.2.2
    (fun ⟨src, hw⟩ => no_wildcard _ _ hw)
  exact absurd hnx.1 (by decide)

/-- The three answer rules of a zone that holds none of the question names,
for an answer without CNAME RRs. -/
theorem triple_outside {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {q r : Message} {P : Prop}
    (hzs : ZoneStructure z cls conf) (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname)
    (hout : ∀ qn ∈ q.question, ¬ z.Contains qn.qname) :
    ZoneAnswerComplete z cls conf q r P ∧ ZoneWildcardRules z cls conf q r P ∧
      NegativeSoaTtl z conf q r P :=
  triple_unreached hzs fun qn hqn _ _ han hc =>
    hout qn hqn ((contains_congr (answerName_no_cname hno han)).mp hc)

/-- RFC 4035 3.1.4.1, DS present: a server for the parent and the child
answers the DS query at `sub.ex.` with the parent's DS RRset, NOERROR, AA
set: `ResponderFullOk` holds. -/
theorem ds_present_ok : ResponderFullOk (respTwo configuredPDs) qDs rDsYes := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwo; decide)
    (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl) ?_
    (cnameLoopSignalled_of_no_cname (by decide)) (rcodeOfLastName_of_not (by decide) (by decide))
  have hr := reach_sub (q := qDs) (r := rDsYes) rfl (by decide)
  intro z hz
  simp only [respTwo, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (P := ParentDsAt _ qDs _) ds_at_cut
      (fun qn hqn c n han => below_of_eqv' (hr qn hqn c n han))
    refine ⟨h1, h2, h3, ?_, referralRules_of_served (by decide)⟩
    intro qn hqn _ _ n han c hc _
    simp at hqn hc
    subst hqn hc
    exact ⟨by decide, fun _ => rfl, by decide, fun hn => absurd ⟨dsAt subExN, by simp, rfl, rfl, rfl⟩ hn⟩
  · obtain ⟨h1, h2, h3⟩ := triple_at_apex (P := ParentDsAt _ qDs _) zoneStructureC
      (parentDs_two _ _ ⟨dsQ, by simp, rfl, rfl⟩) rfl hr
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl, referralRules_of_no_cuts rfl⟩

/-- The child's NODATA instead (its own SOA, no DS) from the server that also
holds the parent's DS RRset fails `ResponderFullOk`: the parent's rules ask
for the DS RR (`DsAtCutRules`). -/
theorem ds_present_child_rejected : ¬ ResponderFullOk (respTwo configuredPDs) qDs rDsChildNo := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneP, 1, configuredPDs) (by simp [respTwo])
  obtain ⟨x, hx, -⟩ := (hz.2.2.2.1 dsQ (by simp) rfl rfl subExN (.question _ rfl) subExN (by simp)
    rfl).2.2.1 (dsAt subExN) (by simp) rfl rfl rfl
  simp at hx

/-- RFC 4035 3.1.4.1 and RFC 2308 3, DS absent: a server for the parent
(holding no DS RR for `sub.ex.`) and the child answers NODATA with the
parent's SOA at its negative TTL: `ResponderFullOk` holds. -/
theorem ds_absent_parent_soa_ok : ResponderFullOk (respTwo configuredP) qDs rDsParentNo := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwo; decide)
    (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl) ?_
    (cnameLoopSignalled_of_no_cname (by decide)) (rcodeOfLastName_of_not (by decide) (by decide))
  have hr := reach_sub (q := qDs) (r := rDsParentNo) rfl (by decide)
  intro z hz
  simp only [respTwo, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (P := ParentDsAt _ qDs _) zoneStructureP
      (fun qn hqn c n han => below_of_eqv' (hr qn hqn c n han))
    refine ⟨h1, h2, h3, ?_, referralRules_of_served (by decide)⟩
    intro qn hqn _ _ n han c hc _
    simp at hqn hc
    subst hqn hc
    refine ⟨by decide, fun _ => rfl, fun a ha _ ht _ => ?_, fun _ s hs ht _ _ => ?_⟩
    · simp [configuredP] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    · simp [configuredP] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [RRType.soa] at ht
      exact ⟨_, _, _, _, _, _, _, rfl, soaSent, by simp, by decide, by decide⟩
  · obtain ⟨h1, h2, h3⟩ := triple_at_apex (P := ParentDsAt _ qDs _) zoneStructureC
      (parentDs_two _ _ ⟨dsQ, by simp, rfl, rfl⟩) rfl hr
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl, referralRules_of_no_cuts rfl⟩

/-- The child's NODATA (its own SOA) from a server that also holds the parent
fails `ResponderFullOk`: the parent's zone governs the negative SOA at its
cut (`DsAtCutRules`). -/
theorem ds_absent_child_soa_rejected : ¬ ResponderFullOk (respTwo configuredP) qDs rDsChildNo := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneP, 1, configuredP) (by simp [respTwo])
  have hnone : ¬ ∃ a ∈ configuredP, a.rclass = 1 ∧ a.type.val = 43 ∧ Name.Equiv a.name subExN := by
    decide
  obtain ⟨_, _, _, _, _, _, _, -, sent, hsent, hsame, -⟩ :=
    (hz.2.2.2.1 dsQ (by simp) rfl rfl subExN (.question _ rfl) subExN (by simp) rfl).2.2.2 hnone soaRR
      (by simp) rfl rfl rfl
  simp at hsent
  subst hsent
  revert hsame
  decide

/-- RFC 4035 3.1.4.1, child only: a server for the child alone answers the
DS query at its origin with an authoritative NODATA and the child's SOA:
`ResponderFullOk` holds. -/
theorem ds_child_only_ok : ResponderFullOk respChild qDs rDsChildNo := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respChild; decide)
    (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl) ?_
    (cnameLoopSignalled_of_no_cname (by decide)) (rcodeOfLastName_of_not (by decide) (by decide))
  intro z hz
  simp only [respChild, List.mem_singleton] at hz
  subst hz
  refine servedZoneRules_of (triple_inside zoneStructureC rfl (by decide) configuredC_no_cname
    (by decide) rfl (by decide) (by decide) (by decide) ?_) (dsAtCutRules_of_no_cuts rfl) (referralRules_of_no_cuts rfl)
  intro source hs ht _ _ _
  simp [configuredC] at hs
  rcases hs with rfl | rfl | rfl <;> simp [RRType.soa] at ht
  exact ⟨_, _, _, _, _, _, _, rfl, soaCSent, by simp, by decide, by decide⟩

/-- The parent's NODATA (the parent's SOA) from a server for the child alone
fails `ResponderFullOk`: the child's negative answer carries the child's SOA
(`NegativeSoaTtl`). -/
theorem ds_child_only_parent_soa_rejected : ¬ ResponderFullOk respChild qDs rDsParentNo := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneC, 1, configuredC) (by simp [respChild])
  have hnot : ¬ ParentDsAt respChild.zones qDs (zoneC, 1, configuredC) := by
    rintro ⟨-, p, hp, -, c, hc, -⟩
    simp [respChild] at hp
    subst hp
    simp at hc
  have hnt : ¬ TerminalAnswer qDs rDsParentNo soaC.rclass := by
    intro ht
    obtain ⟨r, hr, -⟩ := ht dsQ (by simp) (Or.inl rfl)
    simp at hr
  obtain ⟨_, _, _, _, _, _, _, -, sent, hsent, hsame, -⟩ :=
    hz.2.2.1 soaC (by simp) rfl rfl (Or.inr ⟨by decide, hnt⟩)
      ⟨dsQ, by simp, Or.inl rfl, subExN, .question _ rfl, ⟨by decide, fun ⟨hp, _⟩ => hnot hp⟩,
        fun ⟨c, hc, _⟩ => by simp at hc⟩
  simp at hsent
  subst hsent
  revert hsame
  decide

/-- An ordinary query at the child's apex (`sub.ex. SOA`) from a server for
the parent and the child: the child answers it with its SOA, NOERROR, AA set;
`ResponderFullOk` holds. The DS rule changes nothing for other QTYPEs. -/
theorem child_apex_ok : ResponderFullOk (respTwo configuredPDs) qSoaC rSoaC := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwo; decide)
    (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl) ?_
    (cnameLoopSignalled_of_no_cname (by decide)) (rcodeOfLastName_of_not (by decide) (by decide))
  have hr := reach_sub (q := qSoaC) (r := rSoaC) rfl (by decide)
  intro z hz
  simp only [respTwo, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (P := ParentDsAt _ qSoaC _) ds_at_cut
      (fun qn hqn c n han => below_of_eqv' (hr qn hqn c n han))
    exact ⟨h1, h2, h3, dsAtCutRules_of_type (by decide), referralRules_of_served (by decide)⟩
  · refine servedZoneRules_of (triple_inside zoneStructureC rfl (by decide) configuredC_no_cname
      (by decide) rfl (by decide) (by decide) (by decide) ?_) (dsAtCutRules_of_no_cuts rfl) (referralRules_of_no_cuts rfl)
    intro source _ _ _ hneg
    rcases hneg with h | ⟨-, hnt⟩
    · exact absurd h (by decide)
    · exact absurd (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) _) hnt

/-- The parent's referral to the child (AA clear, the delegation's NS in the
authority section) from the server that also serves the child fails
`ResponderFullOk`: the child answers its own apex with AA set
(`ZoneAnswerComplete`). -/
theorem child_apex_referral_rejected : ¬ ResponderFullOk (respTwo configuredPDs) qSoaC rSoaCReferral := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneC, 1, configuredC) (by simp [respTwo])
  have haa := hz.1.2.1 (Or.inl (by decide)) ⟨soaCQ, by simp, by decide, rfl⟩
  simp at haa

/-- RFC 4035 3.1.4.1 along a CNAME of the child, DS present: the answer to
`x.sub.ex. DS` is the child's CNAME, then the parent's DS RRset at the cut:
`ResponderFullOk` holds. -/
theorem alias_ds_present_ok : ResponderFullOk (respTwoX configuredPDs) qX rXDs := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwoX; decide)
    (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl) ?_
    (cnameLoopSignalled_of_one (c := cnX) (by decide) rfl (by unfold Name.Equiv; decide))
    (rcodeOfLastName_of_not (by decide) (by decide))
  have hans : ∀ r ∈ rXDs.answer, r.type.val = RRType.cname → r = cnX := by decide
  intro z hz
  simp only [respTwoX, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (q := qX) (r := rXDs) (P := ParentDsAt _ qX _) ds_at_cut fun qn hqn c n han => by
      simp at hqn; subst hqn
      rcases reach_x hans han with h | h
      · exact below_trans' (below_of_eqv' h) (by decide)
      · exact below_of_eqv' h
    refine ⟨h1, h2, h3, ?_, referralRules_of_served (by decide)⟩
    intro qn hqn _ _ n han c hc _
    simp at hqn hc
    subst hqn hc
    exact ⟨by decide, fun _ => rfl, by decide, fun hn => absurd ⟨dsAt subExN, by simp, rfl, rfl, rfl⟩ hn⟩
  · obtain ⟨h1, h2, h3⟩ := child_alias (q := qX) (r := rXDs) (P := ParentDsAt _ qX _) rfl
      (parentDs_twoX _ ⟨xQ, by simp, rfl, rfl⟩) (by simp) hans (by decide) rfl (by decide)
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl, referralRules_of_no_cuts rfl⟩

/-- Along the same CNAME, DS absent: the CNAME, then NODATA with the
parent's SOA: `ResponderFullOk` holds. -/
theorem alias_ds_absent_parent_soa_ok : ResponderFullOk (respTwoX configuredP) qX rXNo := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwoX; decide)
    (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl) ?_
    (cnameLoopSignalled_of_one (c := cnX) (by decide) rfl (by unfold Name.Equiv; decide))
    (rcodeOfLastName_of_not (by decide) (by decide))
  have hans : ∀ r ∈ rXNo.answer, r.type.val = RRType.cname → r = cnX := by decide
  intro z hz
  simp only [respTwoX, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (q := qX) (r := rXNo) (P := ParentDsAt _ qX _) zoneStructureP fun qn hqn c n han => by
      simp at hqn; subst hqn
      rcases reach_x hans han with h | h
      · exact below_trans' (below_of_eqv' h) (by decide)
      · exact below_of_eqv' h
    refine ⟨h1, h2, h3, ?_, referralRules_of_served (by decide)⟩
    intro qn hqn _ _ n han c hc _
    simp at hqn hc
    subst hqn hc
    refine ⟨by decide, fun _ => rfl, fun a ha _ ht _ => ?_, fun _ s hs ht _ _ => ?_⟩
    · simp [configuredP] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    · simp [configuredP] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [RRType.soa] at ht
      exact ⟨_, _, _, _, _, _, _, rfl, soaSent, by simp, by decide, by decide⟩
  · obtain ⟨h1, h2, h3⟩ := child_alias (q := qX) (r := rXNo) (P := ParentDsAt _ qX _) rfl
      (parentDs_twoX _ ⟨xQ, by simp, rfl, rfl⟩) (by simp) hans (by decide) rfl (by decide)
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl, referralRules_of_no_cuts rfl⟩

/-- The parent's DS RRset without the child's CNAME fails `ResponderFullOk`:
the child keeps its rules at `x.sub.ex.`, whose CNAME must be copied
(`ZoneAnswerComplete`, RFC 1034 4.3.2 step 3a). -/
theorem alias_no_cname_rejected : ¬ ResponderFullOk (respTwoX configuredPDs) qX rXNoCname := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneC, 1, configuredCX) (by simp [respTwoX])
  obtain ⟨x, hx, hs⟩ := hz.1.2.2.2.1 (Or.inl (by decide)) xQ (by simp) (Or.inl rfl) (by decide) (by decide)
    xSubN (.question _ rfl) ⟨by decide, fun ⟨_, he⟩ => absurd he (by decide)⟩ cnX (by simp) rfl rfl rfl
    (fun hb => absurd hb.1 (by decide))
  simp at hx
  subst hx
  revert hs
  decide


section BesideCname
open Dns.AuditWitnesses
/-- The RRSIG query at the alias `an.ex.` answered NOERROR with the RRSIG
alone meets `ZoneAnswerComplete` and `ZoneWildcardRules`. -/
theorem beside_node_ok :
    ZoneAnswerComplete zone 1 zdataSig qSigAn rSigAn ∧
    ZoneWildcardRules zone 1 zdataSig qSigAn rSigAn := by
  have hno : ∀ x ∈ rSigAn.answer, x.type.val ≠ RRType.cname := by decide
  have hb : ∀ n, Name.Equiv n anN → BesideCnameAnswers 1 zdataSig 46 n :=
    fun _ heq => ⟨by decide, anSig, by simp, rfl, heq.symm, rfl⟩
  constructor
  · refine ⟨zsSig, by decide, fun _ _ _ _ _ _ _ _ => by decide, ?_, ?_, ?_⟩
    · intro _ qn hqn _ _ _ n han _ _ _ _ _ _ hnb
      simp at hqn; subst hqn
      exact absurd (hb n (answerName_no_cname hno han)) hnb
    · intro _ qn hqn _ n han _ _ a ha _ hanm hsel
      simp at hqn; subst hqn
      have h1 : Name.Equiv a.name anN := hanm.trans (answerName_no_cname hno han)
      simp [zdataSig] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd h1 (by decide)
        | exact absurd hsel (by decide)
        | exact ⟨anSig, by simp, sameRR_refl _⟩
    · intro _ _ _ _ _ _ _ _ x hx _ _
      simp at hx; subst hx; decide
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_no_cname hno han
    have hex : zone.NameExists 1 zdataSig n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne,
      fun _ => ⟨fun _ => by decide, fun x hx _ _ => ?_⟩⟩
    simp at hx; subst hx; exact Or.inl ⟨anSig, by simp, sameRR_refl _⟩

/-- Copying the alias's CNAME beside its RRSIG (and following it to NODATA at
`www.ex.`), or following the CNAME without the RRSIG, fails
`ZoneAnswerComplete`. -/
theorem beside_node_cname_rejected :
    ¬ ZoneAnswerComplete zone 1 zdataSig qSigAn rSigAnCname ∧
    ¬ ZoneAnswerComplete zone 1 zdataSig qSigAn rSigAnFollowed := by
  have hb : BesideCnameAnswers 1 zdataSig 46 anN := ⟨by decide, anSig, by simp, rfl, rfl, rfl⟩
  constructor
  · intro h
    exact h.2.2.2.2.2 (Or.inl rfl) sigAnQ (by simp) (Or.inl rfl) anN (.question _ rfl) (by decide) hb
      anCnameWww (by simp) rfl rfl rfl
  · intro h
    obtain ⟨x, hx, hs⟩ := h.2.2.2.2.1 rfl sigAnQ (by simp) (Or.inl rfl) anN (.question _ rfl)
      (by decide) (Or.inr (Or.inr (Or.inr hb))) anSig (by simp) rfl rfl (Or.inl rfl)
    simp at hx
    subst hx
    revert hs
    decide

/-- The RRSIG query at `foo.w.ex.`, which `*.w.ex.` covers, answered NOERROR
with the wildcard's RRSIG alone (owner `foo.w.ex.`) meets
`ZoneWildcardRules`. -/
theorem beside_wildcard_ok : ZoneWildcardRules zone 1 wcSigData qSigWc rSigWc := by
  have hno : ∀ x ∈ rSigWc.answer, x.type.val ≠ RRType.cname := by decide
  have hnd : ∀ d ∈ wcSigData, d.type.val ≠ 39 := by decide
  have hb : ∀ src, Name.Equiv src wcCnameOwnerN → BesideCnameAnswers 1 wcSigData 46 src :=
    fun _ h => ⟨by decide, wcSig, by simp, rfl, h.symm, rfl⟩
  intro qn hqn _ n han _
  simp at hqn; subst hqn
  have heq := answerName_no_cname hno han
  have hne : ¬ zone.NameExists 1 wcSigData n :=
    fun h => absurd ((nameExists_congr heq).mp h) (by decide)
  have hsrc := wc_src_of (conf := wcSigData) heq (by decide) (by decide) (by decide)
  refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd),
    fun _ _ => ⟨fun _ => by decide, ?_, fun _ _ _ _ x hx _ _ => by simp at hx; subst hx; decide,
      fun _ _ h => absurd h (by decide), fun hno' => absurd ⟨_, hsrc⟩ hno'⟩,
    fun hex => absurd hex hne⟩
  intro src hs _ a ha _ hanm _ hnb
  have hse := wc_src_equiv wcSig_star heq hs
  have h1 : Name.Equiv a.name wcCnameOwnerN := hanm.trans hse
  simp [wcSigData] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd h1 (by decide)
    | exact absurd (hb src hse) (hnb rfl)
    | exact ⟨{ wcSig with name := wcQueryN }, by simp, ⟨⟨heq.symm, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩⟩

/-- Copying the wildcard's CNAME beside its RRSIG fails `ZoneWildcardRules`. -/
theorem beside_wildcard_cname_rejected :
    ¬ ZoneWildcardRules zone 1 wcSigData qSigWc rSigWcCname := by
  intro h
  have hnd : ¬ zone.DnameMatch 1 wcSigData wcQueryN := by
    rintro ⟨d, hd, -, ht, -⟩
    simp [wcSigData] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  exact ((h sigWcQ (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1 (by decide) hnd).2.2.1
    _ (wc_src_of rfl (by decide) (by decide) (by decide)) rfl
    ⟨by decide, wcSig, by simp, rfl, by decide, rfl⟩ wcSynthCname (by simp) rfl rfl rfl

end BesideCname

/-! ## An address below a cut goes with no answer (RFC 2181 6.1) -/

/-- The mail exchange of `ex.` is `sub.ex.`, and the zone has an address for it at its cut. -/
@[simp] def mxSub : RR := ⟨exN, 15, 1, 3600, .mx 10 subExN⟩
@[simp] def subA : RR := ⟨subExN, 1, 1, 3600, .a 0xC000023C⟩

/-- The query `ex. MX`. -/
@[simp] def qMx : Message := ⟨hdr 63 false 0 false false 0, [⟨exN, 15, 1⟩], [], [], []⟩

/-- The answer to it, with the additional records `extra`. -/
@[simp] def rMx (extra : List AdditionalRecord) : Message :=
  ⟨hdr 63 true 0 true false 0, [⟨exN, 15, 1⟩], [mxSub], [], extra⟩

/-- A server for the zone `ex.` with those two records. -/
@[simp] def respMx : Responder :=
  { opq := true
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [server.addr]
    zones := [(zoneP, 1, configuredP ++ [mxSub, subA])]
    held := configuredP ++ [mxSub, subA]
    recursionAvailable := false }

/-- What that server may use of its data. -/
abbrev usableMx : RR → Prop := UsableData respMx.zones respMx.held

/-- The address at the cut is the child's, and no name server of the cut has it. -/
theorem subA_ignored : ¬ usableMx subA := by
  rintro ⟨-, usable⟩
  obtain ⟨z, hz, -, above | ⟨c, hc, -, kind⟩ | ⟨-, ns, hns, n, data, -, same, -⟩⟩ :=
    usable ⟨_, List.mem_singleton_self _, by simp⟩ <;> obtain rfl := List.mem_singleton.mp hz
  · exact above subExN (by simp) (by decide)
  · revert kind; decide
  · simp [configuredP] at hns
    rcases hns with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases data <;> exact absurd same (by decide)

/-- The answer without the address meets the rules on the additional section. -/
theorem mx_alone_ok : AdditionalAddresses usableMx (rMx []) ∧ AdditionalLocal usableMx (rMx []) := by
  refine ⟨?_, fun _ h => by cases h⟩
  rintro r hr n six ht a available he - hty
  obtain rfl := List.mem_singleton.mp hr
  cases ht
  have held := available.1
  simp [configuredP] at held
  rcases held with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd available subA_ignored | exact absurd he (by decide) | exact absurd hty (by decide)

/-- The answer with the address does not. -/
theorem mx_with_child_address_rejected : ¬ AdditionalLocal usableMx (rMx [.rr subA]) := by
  intro h
  obtain ⟨a, available, same⟩ := h subA (List.mem_singleton_self _) (by decide)
  have held := available.1
  simp [configuredP] at held
  rcases held with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact subA_ignored available | exact absurd same.1.1 (by decide) | exact absurd same.1.2.2.1 (by decide)

/-- The answer of the MX record alone meets every rule: `ResponderFullOk` holds. -/
theorem mx_alone_full_ok : ResponderFullOk respMx qMx (rMx []) := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete; decide)
    (axfrAnswerOk_of_not (by decide)) mx_alone_ok ?_ (cnameLoopSignalled_of_no_cname (by decide)) (rcodeOfLastName_of_not (by decide) (by decide))
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  refine servedZoneRules_of (triple_inside (zoneStructure_append zoneStructureP (by decide)) rfl
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) ?_)
    (dsAtCutRules_of_type (by decide)) ?_
  rotate_left
  · intro _ qn hqn _ n led c hc below
    obtain rfl := List.mem_singleton.mp hqn
    obtain rfl := List.mem_singleton.mp hc
    exact absurd (below_trans' (below_of_eqv' (answerName_no_cname (by decide) led).symm) below) (by decide)
  rintro _ _ _ _ (nx | ⟨-, open_⟩)
  · exact absurd nx (by decide)
  · exact absurd (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) _) open_

/-- The answer with the child's address fails `ResponderFullOk`. -/
theorem mx_with_child_address_full_rejected : ¬ ResponderFullOk respMx qMx (rMx [.rr subA]) :=
  fun h => mx_with_child_address_rejected h.2.2.2.2.1.2

end Dns.ResponderWitnesses

end
