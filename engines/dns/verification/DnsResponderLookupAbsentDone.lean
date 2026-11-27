import DnsResponderLookupMisc

/-! # The absent-name rules of a complete answer

`Dns.ZoneWildcardRules`' second conjunct (`DnsResponderLookupExact.AbsentPart`)
asks, at every name reached from the question in a served zone that does not
hold it and has no DNAME above it, for the wildcard's answer or an
authoritative NXDOMAIN (RFC 1034 4.3.2 step 3c, 4.3.3, RFC 4592 3.3.1, RFC
2308 2.1). `DnsResponderLookupAbsent.visit_rows` proves it on the reply at
every name the walk visits; this file reads it on the full reply of a
complete answer (`DoneGiven`).

* `absentRules_of_rows`: `AbsentRows` on the reply is `AbsentRules` on a
  message with the reply's RCODE, AA flag, answer section and QTYPE.
* `ReachedVisited`: every name reached from the question along the answer is
  one DNS compares equal to a name the walk visits (stated here; proved with
  the walk's reached names).
* `zones_absent`: the absent-name part of `ZoneWildcardRules` for every
  served zone and every reached name it contains. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt DnsResponderLookupDone
open DnsResponderLookupNegative DnsResponderLookupAbsent DnsResponderLookupContent
open DnsResponderEchoed (echoReply)
open DnsResponderLookup (staged0)

namespace DnsResponderLookupAbsentDone

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-- `AbsentRows` read on a message whose RCODE, AA flag and answer section
are the reply's, for a question of the reply's QTYPE. -/
theorem absentRules_of_rows {P : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {qtype rcode : U16} {aa : Bool}
    {an : List Dns.RR} {v : Dns.Name} {qn : Dns.Question} {full : Dns.Message}
    (h : AbsentRows P qtype rcode aa an v) (hq : qtype.val = qn.qtype.val) (hr : full.rcode = rcode.val)
    (ha : full.header.aa = aa) (han : full.answer = an) :
    AbsentRules P.1 P.2.1 P.2.2 qn full v := by
  intro hnx hdm
  obtain ⟨h1, h2, h3, h4⟩ := h hnx hdm
  rw [hq] at h1 h2 h3
  have hnx3 : full.rcode = Dns.Rcode.nxDomain → rcode = responder.write.NXDOMAIN := fun e =>
    UScalar.eq_of_val_eq (by rw [DnsResponderLookupMisc.NXDOMAIN_val, ← hr]; exact e)
  have hno0 : full.rcode = Dns.Rcode.noError → rcode = responder.write.NOERROR := fun e =>
    UScalar.eq_of_val_eq (by rw [DnsResponderLookupMisc.NOERROR_val, ← hr]; exact e)
  refine ⟨fun hw e => h1 hw (hnx3 e), fun src hws e a ha' hac han' hsel => ?_,
    fun src hws e hq5 hq255 c hc hcc hcn hct => ?_, fun hno => ?_⟩
  · rw [han]; exact h2 src hws (hno0 e) a ha' hac han' hsel
  · rw [han]; exact h3 src hws (hnx3 e) hq5 hq255 c hc hcc hcn hct
  · obtain ⟨e1, e2⟩ := h4 hno
    refine ⟨?_, by rw [ha]; exact e2⟩
    rw [hr, e1, DnsResponderLookupMisc.NXDOMAIN_val]; rfl

/-- Every name reached from the question `qn` along the answer section `an`
in class `cls` is one DNS compares equal to a name the walk from `s`, `rp`
visits (`Visits`). -/
def ReachedVisited (MI : responder.Memory M Z R B O S X) (ask : responder.Ask)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) (first : Bool)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) (an : List Dns.RR) (qn : Dns.Question)
    (cls : Fin (2 ^ 16)) : Prop :=
  ∀ n, Dns.AnswerName qn an cls n → ∃ v, Visits MI ask s rp at_ len first s' rp' v ∧ Dns.Name.Equiv v n

/-- The absent-name part of `Dns.ZoneWildcardRules` (RFC 1034 4.3.2 step 3c,
4.3.3, RFC 4592 3.3.1, RFC 2308 2.1, RFC 6604 3) for a complete answer: at
every name reached from the question that a served zone of the question's
class contains, given that the reached names are the visited ones
(`ReachedVisited`). -/
theorem zones_absent (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L)
    (hreach : ReachedVisited MI ask (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked)
      0#usize (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len true self1 rp1 L.an q
      q.qclass) :
    ∀ addresses, ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
      ∀ qn ∈ m.question, qn.qclass = z.2.1 →
        ∀ n, Dns.AnswerName qn (fullOf config.udp_payload Q rp1 q L).answer z.2.1 n → z.1.Contains n →
          DnsResponderLookupExact.AbsentPart z.1 z.2.1 z.2.2 (fullOf config.udp_payload Q rp1 q L) qn n := by
  intro addresses z hz qn hqn hcl n han hcn
  have hrc6 := DnsResponderLookupMisc.done_rcode MI hlaw hc
  obtain ⟨I0, hrc0, hn0, -⟩ := DnsResponderLookupMisc.done_start MI hc
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  rw [hq1, List.mem_singleton] at hqn
  subst hqn
  have hz' : z ∈ (dataOf MI s).zones := hz
  obtain ⟨p, hp, rfl⟩ := DnsResponderLookupExact.mem_zones MI s hz'
  have han' : Dns.AnswerName qn L.an qn.qclass n := by rw [hcl]; exact han
  obtain ⟨v, hv, hvn⟩ := hreach n han'
  have hcls' : ((zoneRows MI (staged0 s t))[p]'hp).class =
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qclass := by
    apply UScalar.eq_of_val_eq
    have e := congrArg Fin.val hcl
    simp only [zoneOf, DnsResponderStore.fin16_val] at e
    simp only [echoReply]
    rw [hclass, e]; rfl
  have hrows := visit_rows MI hlaw ask hv [] (AG.of_ainv I0) hn0.nameIn hrc0 (fun h => by cases h) L hb p hp hcls'
    (contains_congr (DnsResponderStore.eqv_symm hvn) hcn)
  -- the full reply's RCODE and AA flag are the reply's
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  obtain ⟨h12w, -⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hfr := full_rcode config.udp_payload Q rp1 qn L hid16 hrc6
  obtain ⟨-, -, -, -, -, -, haa, -⟩ :=
    hdr_facts query.val h12 Q.id.val Q.flags.val rp1.rcode.val rp1.aa hid hfl _ rfl
  have hfa : (fullOf config.udp_payload Q rp1 qn L).header.aa = rp1.aa := haa
  have hqt : (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qtype.val = qn.qtype.val := by
    simp only [echoReply]; exact hkind
  exact absentRules_congr hvn (absentRules_of_rows hrows hqt hfr hfa rfl)

/-! ## `Dns.NegativeSoaTtl` from the walk's names -/

/-- What the reply `rp'` (RRs `L'`) ends with at the visited name `v`, for
every held zone row `p` of the query's class `qclass` that contains `v`
(but its origin when `pd` exempts the zone): with NXDOMAIN or NOERROR, a
CNAME owned by `v` is in the answer (the walk went on from `v`), or with
NOERROR an RR at `v` the QTYPE selects is (a positive answer), or the zone's
SOA at its origin went to the authority section with TTL
`min SOA.TTL (ttlClamp MINIMUM)` (`negative`, RFC 2308 3). -/
def NegEnd (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (qclass qtype : U16)
    (rp' : responder.write.Reply) (L' : Secs) (pd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR → Prop)
    (v : Dns.Name) : Prop :=
  ∀ p (hp : p < (zoneRows MI s).length), ((zoneRows MI s)[p]'hp).class = qclass →
    (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains v →
    ¬ (pd (zoneOf MI s p ((zoneRows MI s)[p]'hp)) ∧
      Dns.Name.Equiv v (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin) →
    (rp'.rcode = responder.write.NXDOMAIN ∨ rp'.rcode = responder.write.NOERROR) →
    (∃ x ∈ L'.an, x.type.val = Dns.RRType.cname ∧ x.rclass = DnsResponderRun.fin16 qclass ∧
      Dns.Name.Equiv x.name v) ∨
    (rp'.rcode = responder.write.NOERROR ∧ ∃ r ∈ L'.an, r.rclass = DnsResponderRun.fin16 qclass ∧
      Dns.Name.Equiv r.name v ∧ Dns.QuestionSelectsType qtype.val r.type.val) ∨
    (∃ y ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2, y.type.val = Dns.RRType.soa ∧
      Dns.Name.Equiv y.name (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin ∧
      ∃ (mn rn : Dns.Name) (ser rf rt ex mi : Fin (2 ^ 32)), y.rdata = .soa mn rn ser rf rt ex mi ∧
        ∃ sent ∈ L'.ns, sent = { y with ttlRaw := sent.ttlRaw } ∧
          sent.ttlRaw.val = min y.ttl (Dns.ttlClamp mi.val))

/-- `Dns.NegativeSoaTtl` (RFC 2308 3, RFC 2181 8, RFC 1034 4.3.2 step 3a)
for every served zone of a complete answer, given that the reached names
are the visited ones (`ReachedVisited`) and what the reply ends with at each
visited name (`NegEnd`, with the zone's `Dns.Run.ParentDsAt` as the
exemption). -/
theorem zones_negative (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L)
    (hreach : ReachedVisited MI ask (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked)
      0#usize (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len true self1 rp1 L.an q
      q.qclass)
    (hend : ∀ v, Visits MI ask (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked)
      0#usize (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len true self1 rp1 v →
      NegEnd MI (staged0 s t) asked.class asked.kind rp1 L (Dns.Run.ParentDsAt (dataOf MI s).zones m) v) :
    ∀ addresses, ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
      Dns.NegativeSoaTtl z.1 z.2.2 m (fullOf config.udp_payload Q rp1 q L)
        (Dns.Run.ParentDsAt ((respOf config addresses).withData (dataOf MI s)).zones m z) := by
  intro addresses z hz source hsrc hst hsn hrc hpre
  obtain ⟨qn, hqn, hqc, n, han, ⟨hcn, hpd⟩, hnoc⟩ := hpre
  have hrc6 := DnsResponderLookupMisc.done_rcode MI hlaw hc
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  rw [hq1, List.mem_singleton] at hqn
  subst hqn
  have hz' : z ∈ (dataOf MI s).zones := hz
  obtain ⟨p, hp, rfl⟩ := DnsResponderLookupExact.mem_zones MI s hz'
  have hsc : source.rclass = (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1 :=
    (zone_rr_facts MI hg p hp source hsrc).1
  have hcl : qn.qclass = source.rclass := by
    rcases hqc with h | h
    · exact h
    · exact (hcls (Or.inr (by rw [h]; decide))).elim
  have hcl2 : qn.qclass = (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1 := hcl.trans hsc
  have han' : Dns.AnswerName qn L.an qn.qclass n := by rw [hcl]; exact han
  obtain ⟨v, hv, hvn⟩ := hreach n han'
  have hcls' : ((zoneRows MI (staged0 s t))[p]'hp).class = asked.class := by
    apply UScalar.eq_of_val_eq
    have e := congrArg Fin.val hcl2
    simp only [zoneOf, DnsResponderStore.fin16_val] at e
    rw [hclass, e]; rfl
  have hfq : DnsResponderRun.fin16 asked.class = source.rclass := by
    apply Fin.ext; rw [DnsResponderStore.fin16_val, hclass, hcl]
  -- the full reply's RCODE is the reply's
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hfr := full_rcode config.udp_payload Q rp1 qn L hid16 hrc6
  have hrc' : rp1.rcode = responder.write.NXDOMAIN ∨ rp1.rcode = responder.write.NOERROR := by
    rcases hrc with e | ⟨e, -⟩
    · left; apply UScalar.eq_of_val_eq; rw [DnsResponderLookupMisc.NXDOMAIN_val, ← hfr]; exact e
    · right; apply UScalar.eq_of_val_eq; rw [DnsResponderLookupMisc.NOERROR_val, ← hfr]; exact e
  rcases hend v hv p hp hcls' (contains_congr (DnsResponderStore.eqv_symm hvn) hcn)
    (fun ⟨h1, h2⟩ => hpd ⟨h1, DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm hvn) h2⟩) hrc' with
    ⟨x, hx, hx5, hxc, hxn⟩ | ⟨hno, r, hr, hrcl, hrn, hsel⟩ | ⟨y, hy, hyt, hyn, mn, rn, ser, rf, rt, ex, mi, hyr, sent,
      hsm, hsy, httl⟩
  · exact absurd ⟨x, hx, hx5, hxc.trans hfq, DnsResponderStore.eqv_trans hxn hvn⟩ hnoc
  · exfalso
    rcases hrc with e | ⟨-, hnt⟩
    · rw [hfr, hno, DnsResponderLookupMisc.NOERROR_val] at e; cases e
    · refine hnt fun qn' hqn' _ => ?_
      rw [hq1, List.mem_singleton] at hqn'
      subst hqn'
      refine ⟨r, hr, hrcl.trans hfq, ?_, ?_⟩
      · exact Dns.AnswerName.equiv n r.name han
          (DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm hvn) (DnsResponderStore.eqv_symm hrn))
      · rw [← hkind]; exact hsel
  · obtain ⟨mn', rn', ser', rf', rt', ex', mi', hsr, hsame, httl'⟩ :=
      soa_sent MI hg p hp hy hyt hyn hyr hsy httl source hsrc hst hsn
    exact ⟨mn', rn', ser', rf', rt', ex', mi', hsr, sent, hsm, hsame, httl'⟩

end DnsResponderLookupAbsentDone

#print axioms DnsResponderLookupAbsentDone.absentRules_of_rows
#print axioms DnsResponderLookupAbsentDone.zones_absent
#print axioms DnsResponderLookupAbsentDone.zones_negative
