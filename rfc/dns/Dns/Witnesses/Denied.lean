import Dns.Witnesses.Fixtures

/-! # Replies that hold back what the zone has

Each reply here leaves out an answer that the server has, and one of the rules of a zone refuses it:

* YXDOMAIN for a name that exists, or that a wildcard covers. YXDOMAIN says that a DNAME made a name too long (RFC 6672 2.2), and the RCODE is
  that of the last name of the chain (RFC 6604 3);
* YXDOMAIN without the CNAME that led there;
* a referral without the NS records of the cut (RFC 1034 4.3.2 step 3b). -/

namespace Dns.DeniedWitnesses
open Dns.Run Dns.Satisfiable Dns.Roles Dns.AuditWitnesses

/-- YXDOMAIN and nothing else to the query `q`. -/
def tooLong (q : Message) : Message := ⟨hdr q.header.id true 0 true false 6, q.question, [], [], []⟩

/-- `www.ex.` has an address. -/
theorem existing_rejected : ¬ ZoneAnswerComplete zone 1 auditZoneData q1 (tooLong q1) := fun h =>
  (h.2.2.1 wwwQ (by simp) rfl wwwN (.question _ rfl) (by decide) (by decide) (Or.inr (Or.inr (by decide)))).2 rfl

/-- `b.ex.` has no records, but a name below it has. -/
theorem empty_nonterminal_rejected : ¬ ZoneWildcardRules zone 1 auditZoneData qEnt (tooLong qEnt) := fun h =>
  (((h entQ (by simp) rfl entMidN (.question _ rfl) (by decide)).2.2 (by decide)).1 (Or.inr (Or.inr (by decide)))).2 rfl

/-- `an.ex.` is an alias of a name that does not exist. -/
theorem alias_rejected : ¬ ZoneAnswerComplete zone 1 zdataGone qAn (tooLong qAn) := fun h =>
  have ⟨_, none_, _⟩ := h.2.2.2.1 (Or.inr (Or.inr rfl)) anQ (by simp) (Or.inl rfl) (by decide) (by decide)
    anN (.question _ rfl) (by decide) anCnameGone (by simp) rfl rfl rfl (fun beside => absurd beside.1 (by decide))
  nomatch none_

/-- The query asks for the CNAME that the wildcard `*.w.ex.` gives `foo.w.ex.`. -/
theorem wildcard_rejected : ¬ ZoneWildcardRules zone 1 auditZoneData ⟨hdr 220 false 0 false false 0, [wcQCname], [], [], []⟩
    (tooLong ⟨hdr 220 false 0 false false 0, [wcQCname], [], [], []⟩) := fun h =>
  (((h wcQCname (List.mem_singleton_self _) rfl wcQueryN (.question _ rfl) (by decide)).2.1 (by decide) wcCname_no_dname).1
    ⟨_, wcCname_covers, Or.inl rfl⟩).2 rfl

/-- The query asks for the address of `foo.w.ex.`, and the wildcard's CNAME leads to it. -/
theorem wildcard_alias_rejected : ¬ ZoneWildcardRules zone 1 auditZoneData qWc (tooLong qWc) := fun h =>
  have ⟨_, none_, _⟩ := ((h wcQ (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1 (by decide) wcCname_no_dname).2.2.2.1
    wcCnameOwnerN wcCname_covers (Or.inr rfl) (by decide) (by decide) wcCnameRR (by simp) rfl rfl rfl
  nomatch none_

/-- `www.sub.ex.` is below the cut `sub.ex.`: the parent zone refers to it (`referral_rR`), and does not say NOERROR and no more. -/
theorem no_referral_rejected :
    ¬ ReferralRules [(zoneP, 1, configuredP)] qR { rR with authority := [], additional := [] } (zoneP, 1, configuredP) := fun h => by
  have ⟨_, none_, _⟩ := h (Or.inl rfl) wwwSubQ (by simp) rfl wwwSubN (.question _ rfl) subExN (by simp) (by decide) (by decide) (by decide)
    nsSubRR (by simp [configuredP]) rfl rfl rfl
  cases none_

end Dns.DeniedWitnesses
