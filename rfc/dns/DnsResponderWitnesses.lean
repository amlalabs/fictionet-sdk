import DnsAuditWitnesses

/-!
# Witnesses for the responder rules on replies, sizes, zone transfers and idle connections

Each rule below has a positive witness (a concrete run or message the rule
allows, exercising the rule's own branch) and a negative witness (a concrete
run or message aimed at the rule's requirement, which the rule refuses):

* every query gets a reply (`ServedOk`, RFC 8906 1);
* a UDP reply fits the responder's own maximum payload (`responderLimit`,
  RFC 6891 6.2.3 and 6.2.4, RFC 1035 4.1.1);
* octets that do not decode with an OPCODE the responder does not implement
  get NOTIMP (`UndecodedReply`, `NotImpOctetsReply`, RFC 8906 3.1.4);
* an AXFR is answered with an error or the zone's SOA first
  (`AxfrAnswerOk`, RFC 1034 4.3.5);
* a TCP connection idle for the server's idle period is closed
  (`ServerIdleTimeoutRecommended`, RFC 7766 6.2.3 and 6.2.4, RFC 1035 4.2.2);
* a refused zone transfer and a server failure are exempt from the per-zone
  answer rules (`TransferRefusal`, RFC 1034 4.3.5; `ServerFailure`, RFC 1035
  4.1.1), and the same refusal or a server failure claiming authority to a
  standard query for a name the zone does not hold is not;
* a zone holds DS RRs only at its cuts (`ZoneStructure`, RFC 4034 5);
* a DS query at a served cut is answered from the parent: its DS RRset, or
  NODATA with its SOA; a server for the child alone answers NODATA with the
  child's SOA; the child keeps its apex for other QTYPEs (`ServedZoneRules`,
  `DsAtServedCut`, `DsAtCutRules`, RFC 4035 3.1.4.1).
-/

namespace Dns.ResponderWitnesses

open Dns.Run Dns.Satisfiable Dns.Roles Dns.Encode

set_option maxRecDepth 100000

/-! ## A reply to every query -/

/-- The world's server answers the `www.ex. A` query: `ServedOk` holds with
its reply. -/
theorem replied_standard : ServedOk Satisfiable.responder s1 := served_s1

/-- RFC 8906 1: withholding the reply to an ordinary standard query (`www.ex.
A`, one question, EDNS version 0, nothing the other rules single out) fails
`ServedOk`. -/
theorem silent_standard : ¬ ServedOk Satisfiable.responder { s1 with reply := none } := by
  intro h
  have := h.1 (fun _ hc => by cases hc) (Or.inr ⟨by decide +kernel, by decide +kernel⟩)
  cases this

/-- An AXFR query for the world's zone. -/
@[simp] def qAxfr : Message := ⟨hdr 20 false 0 false false 0, [⟨exN, 252, 1⟩], [], [], []⟩

/-- RFC 8906 1 and RFC 1034 4.3.5: dropping an AXFR query that came over UDP
fails `ServedOk`; it is answered, with an error. -/
theorem silent_axfr_udp :
    ¬ ServedOk Satisfiable.responder ⟨.udp, client 40020, server, b qAxfr, none, false⟩ := by
  intro h
  have := h.1 (fun _ hc => by cases hc) (Or.inr ⟨by decide +kernel, by decide +kernel⟩)
  cases this

/-! ## The responder's own maximum UDP payload -/

/-- The world's server with a largest UDP payload of 1232 octets. -/
def capped : Responder := { Satisfiable.responder with udpPayload := 1232 }

/-- The forwarder's query offers 4096 octets; the capped server's channel
for it is 1232 octets. -/
theorem capped_limit : responderLimit capped .udp qf' = 1232 := by decide

theorem tr_qf'_1232 : Truncation 1232 qf' rf' (some (b rf')) rf' (b rf') :=
  truncation_whole rt_qf'_rf' (by decide) enc_rf' (by decide +kernel)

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
        (additional_of (by decide)) (fun h => absurd h (by decide))
        (zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide))
        (wildcard_of rfl (by decide) (by decide) (by decide) (by decide))
        (negSoa_of_not (by decide)
          (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) c)))⟩

/-- RFC 6891 6.2.3 and 6.2.4, RFC 1035 4.1.1: a 1300-octet UDP reply from the
capped server fails `ServedOk`, though the query offered 4096 octets. -/
theorem capped_oversized :
    ¬ ServedOk capped { f2 with reply := some (server, fwdOut, List.replicate 1300 0) } := by
  intro h
  have hd : decodeWith capped.opq
      ({ f2 with reply := some (server, fwdOut, List.replicate 1300 0) } : Served).query =
        .ok qf' := decT_qf'
  obtain ⟨-, -, -, -, hdec⟩ := h.2.2.2 server fwdOut (List.replicate 1300 0) rfl
  obtain ⟨full, fb, r, htr, -, -⟩ := hdec qf' hd
  rw [show ({ f2 with reply := some (server, fwdOut, List.replicate 1300 0) } : Served).on = .udp
    from rfl, capped_limit] at htr
  obtain ⟨-, -, -, -, -, hfits, -⟩ := htr
  exact absurd hfits (by decide)

/-! ## NOTIMP for an OPCODE the responder does not implement -/

/-- A header with OPCODE 15 and QDCOUNT 1, then three octets that are no
question: they do not decode. -/
def opcode15 : Bytes := [0xab, 0xcd, 0x78, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff]

/-- NOTIMP with the header fields copied, no question and no OPT. -/
@[simp] def rNotImp : Message := ⟨hdr 0xabcd true 15 false false 4, [], [], [], []⟩

/-- A FORMERR with the same header fields. -/
@[simp] def rFormErr15 : Message := ⟨hdr 0xabcd true 15 false false 1, [], [], [], []⟩

theorem undecoded_opcode15 : ∃ err, decodeWith true opcode15 = .error err := by
  have hb : (decodeWith true opcode15).toBool = false := by decide +kernel
  cases h : decodeWith true opcode15 with
  | error e => exact ⟨e, rfl⟩
  | ok m =>
    rw [h] at hb
    cases hb

theorem sr_rNotImp : SenderRules rNotImp := by sender_rules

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

/-- RFC 8906 3.1.4: FORMERR to those octets fails `UndecodedReply`, which asks
for NOTIMP. -/
theorem formErr_opcode15 : ¬ UndecodedReply Satisfiable.responder opcode15 rFormErr15 := by
  intro h
  have hn := h.2 (by decide +kernel)
  have hrc := hn.2.2.2.2.2.2.2.1
  exact absurd hrc (by decide)

/-! ## AXFR: an error, or the zone's SOA first -/

/-- REFUSED to the AXFR query. -/
@[simp] def rAxfrRefused : Message := ⟨hdr 20 true 0 false false 5, [⟨exN, 252, 1⟩], [], [], []⟩

/-- NOERROR with no zone data to the AXFR query. -/
@[simp] def rAxfrEmpty : Message := ⟨hdr 20 true 0 true false 0, [⟨exN, 252, 1⟩], [], [], []⟩

/-- RFC 1034 4.3.5, "The AXFR may cause an error, such as refused": REFUSED
meets `AxfrAnswerOk`. -/
theorem axfr_refused : AxfrAnswerOk qAxfr rAxfrRefused :=
  fun _ => Or.inl (by decide)

/-- RFC 1034 4.3.5: NOERROR with an empty answer is neither an error nor a
transfer that starts with the zone's SOA, and fails `AxfrAnswerOk`. -/
theorem axfr_empty : ¬ AxfrAnswerOk qAxfr rAxfrEmpty := by
  intro h
  rcases h ⟨⟨exN, 252, 1⟩, by simp, rfl⟩ with hrc | ⟨rr, hrr, -⟩
  · exact hrc (by decide)
  · cases hrr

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

/-! ## Zone transfers refused, and server failures -/

/-- The world's zone holds no `gone.ex.`, no DNAME and no wildcard. -/
theorem gone_absent : ¬ zone.NameExists 1 configured Dns.AuditWitnesses.goneN := by decide

theorem gone_no_dname : ¬ zone.DnameMatch 1 configured Dns.AuditWitnesses.goneN := by
  rintro ⟨d, hd, -, ht, -⟩
  simp [configured] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

/-- An AXFR query, and an A query, for `gone.ex.`. -/
@[simp] def qXfrGone : Message := ⟨hdr 21 false 0 false false 0, [⟨Dns.AuditWitnesses.goneN, 252, 1⟩], [], [], []⟩
@[simp] def qAGone : Message := ⟨hdr 22 false 0 false false 0, [⟨Dns.AuditWitnesses.goneN, 1, 1⟩], [], [], []⟩

/-- REFUSED with AA clear to the AXFR query, and to the A query. -/
@[simp] def rXfrGone : Message := ⟨hdr 21 true 0 false false 5, [⟨Dns.AuditWitnesses.goneN, 252, 1⟩], [], [], []⟩
@[simp] def rRefGone : Message := ⟨hdr 22 true 0 false false 5, [⟨Dns.AuditWitnesses.goneN, 1, 1⟩], [], [], []⟩

/-- SERVFAIL to the A query: with AA clear, and claiming authority. -/
@[simp] def rFailGone : Message := ⟨hdr 22 true 0 false false 2, [⟨Dns.AuditWitnesses.goneN, 1, 1⟩], [], [], []⟩
@[simp] def rFailAaGone : Message := ⟨hdr 22 true 0 true false 2, [⟨Dns.AuditWitnesses.goneN, 1, 1⟩], [], [], []⟩

/-- What `ResponderFullOk` asks of an error reply with no record, AA clear, to
a standard query, but the per-zone rules. -/
theorem full_of_bare {q r : Message} (hcd : CdCopied q r) (hra : r.header.ra = false)
    (haa : r.header.aa = false) (han : r.answer = []) (hns : r.authority = [])
    (hrc : r.rcode ≠ Rcode.noError) (hop : q.header.opcode.val = 0)
    (hzone : q.header.opcode.val = Opcode.query → ¬ StandardQuestionOverflow q →
      (∀ o, q.opt? = some o → o.version.val = 0) → ¬ TransferRefusal q r → ¬ ServerFailure r →
      ∀ z ∈ Satisfiable.responder.zones, ServedZoneRules Satisfiable.responder.zones q r z) :
    ResponderFullOk Satisfiable.responder q r := by
  refine ⟨hcd, ⟨false, hra, fun _ _ h => by simp [Satisfiable.responder] at h⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, hzone⟩
  · intro h; rw [haa] at h; cases h
  · refine ⟨(fun a ha => by rw [han] at ha; cases ha), (fun _ _ _ a ha => by rw [han] at ha; cases ha)⟩
  · exact fun _ => Or.inl hrc
  · intro x hx; rw [han, hns] at hx; cases hx
  · intro h; exfalso; simp [Satisfiable.responder, hop, Opcode.query] at h

/-- RFC 1034 4.3.5, "The AXFR may cause an error, such as refused": REFUSED
with AA clear to an AXFR query for `gone.ex.` meets `ResponderFullOk`, though
the zone does not hold that name: the per-zone answer rules do not apply to a
refused transfer. -/
theorem transfer_refused_ok : ResponderFullOk Satisfiable.responder qXfrGone rXfrGone :=
  full_of_bare rfl rfl rfl rfl rfl (by decide) rfl
    (fun _ _ _ hT _ => absurd ⟨⟨_, List.mem_singleton_self _, Or.inl rfl⟩, by decide, rfl⟩ hT)

/-- The same refusal to the standard A query for `gone.ex.` fails
`ResponderFullOk`: the zone does not hold the name and has no wildcard for
it, so the per-zone rules ask NXDOMAIN with AA set (`ZoneWildcardRules`). -/
theorem refused_standard_rejected : ¬ ResponderFullOk Satisfiable.responder qAGone rRefGone := by
  intro h
  have hz := h.2.2.2.2.2.2 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zone, 1, configured) (by simp [Satisfiable.responder])
  have hnx := (((hz.2.1 (not_dsAtServedCut_of_type (by decide))).2.1
    ⟨Dns.AuditWitnesses.goneN, 1, 1⟩ (by simp) rfl Dns.AuditWitnesses.goneN
    (.question _ rfl) (by decide)).2.1 gone_absent gone_no_dname).2.2.2
    (fun ⟨src, hw⟩ => no_wildcard _ _ hw)
  exact absurd hnx.1 (by decide)

/-- RFC 1035 4.1.1, RCODE 2: SERVFAIL with AA clear and no record to the A
query for `gone.ex.` meets `ResponderFullOk`. -/
theorem server_failure_ok : ResponderFullOk Satisfiable.responder qAGone rFailGone :=
  full_of_bare rfl rfl rfl rfl rfl (by decide) rfl
    (fun _ _ _ _ hF => absurd ⟨by decide, rfl, rfl, rfl⟩ hF)

/-- SERVFAIL claiming authority (AA set) to the same query is no server
failure in the sense of `ServerFailure`, and the per-zone rules then ask
NXDOMAIN: it fails `ResponderFullOk`. -/
theorem server_failure_aa_rejected : ¬ ResponderFullOk Satisfiable.responder qAGone rFailAaGone := by
  intro h
  have hz := h.2.2.2.2.2.2 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨_, ha, _⟩ => by simp at ha) (zone, 1, configured) (by simp [Satisfiable.responder])
  have hnx := (((hz.2.1 (not_dsAtServedCut_of_type (by decide))).2.1
    ⟨Dns.AuditWitnesses.goneN, 1, 1⟩ (by simp) rfl Dns.AuditWitnesses.goneN
    (.question _ rfl) (by decide)).2.1 gone_absent gone_no_dname).2.2.2
    (fun ⟨src, hw⟩ => no_wildcard _ _ hw)
  exact absurd hnx.1 (by decide)

/-! ## DS on the parent side of a delegation -/

/-- A DS RR (TYPE 43; key tag 12345, algorithm 8, digest type 2) owned by `n`. -/
@[simp] def dsAt (n : Name) : RR := ⟨n, 43, 1, 3600, .fields [0x30, 0x39, 8, 2] [] []⟩

/-- RFC 4034 5: the zone `ex.` with the delegation `sub.ex.` holds the DS RR
for it at the cut, and meets `ZoneStructure`. -/
theorem ds_at_cut : ZoneStructure zoneP 1 (configuredP ++ [dsAt subExN]) := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    ?_, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RRType.soa] at ht
    exact sameRR_refl _
  · intro c hc
    simp at hc
    subst hc
    exact ⟨by decide, by decide, by decide, nsSubRR, by simp, by decide, rfl, rfl⟩
  · intro r hr _ ht hb hne
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RRType.ns] at ht
    · exact absurd (by decide) hne
    · exact ⟨subExN, by simp, by decide⟩
  · intro a ha ht
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact ⟨subExN, by simp, by decide⟩

/-- RFC 4034 5: a DS RR at the zone's own origin (the child side of the
delegation above it) fails `ZoneStructure`. -/
theorem ds_at_apex : ¬ ZoneStructure zoneP 1 (configuredP ++ [dsAt exN]) := by
  intro h
  obtain ⟨c, hc, he⟩ := h.2.2.2.2.2.2.2 (dsAt exN) (by simp) rfl rfl
  simp at hc
  subst hc
  exact absurd he (by decide)

/-- RFC 4034 5: a DS RR below the cut `sub.ex.`, at `www.sub.ex.`, where no
delegation of the zone is, fails `ZoneStructure`. -/
theorem ds_below_cut : ¬ ZoneStructure zoneP 1 (configuredP ++ [dsAt wwwSubN]) := by
  intro h
  obtain ⟨c, hc, he⟩ := h.2.2.2.2.2.2.2 (dsAt wwwSubN) (by simp) rfl rfl
  simp at hc
  subst hc
  exact absurd he (by decide)

/-! ## A DS query at a served cut (RFC 4035 3.1.4.1)

The server holds the parent `ex.` (with the cut `sub.ex.`) and the child
`sub.ex.`, or the child alone. -/

/-- The child zone `sub.ex.`: its SOA, its apex NS (the delegation's NS RRSet
of the parent, RFC 2181 6.1) and the address of its name server. -/
@[simp] def soaC : RR := ⟨subExN, 6, 1, 3600, .soa nsSubN hostmasterN 1 3600 600 86400 300⟩
@[simp] def soaCSent : RR := { soaC with ttlRaw := 300 }
@[simp] def zoneC : Zone := ⟨subExN, []⟩
@[simp] def configuredC : List RR := [soaC, nsSubRR, glueA]

/-- The parent's data with the DS RR of the delegation at the cut. -/
@[simp] def configuredPDs : List RR := configuredP ++ [dsAt subExN]

/-- A server for the parent (data `parent`) and the child. -/
def respTwo (parent : List RR) : Responder :=
  { opq := true
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [server.addr]
    zones := [(zoneP, 1, parent), (zoneC, 1, configuredC)]
    held := parent ++ configuredC
    recursionAvailable := false }

/-- A server for the child only. -/
def respChild : Responder :=
  { opq := true
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [server.addr]
    zones := [(zoneC, 1, configuredC)]
    held := configuredC
    recursionAvailable := false }

@[simp] def dsQ : Question := ⟨subExN, 43, 1⟩
@[simp] def qDs : Message := ⟨hdr 60 false 0 false false 0, [dsQ], [], [], []⟩
/-- The DS RRset from the parent. -/
@[simp] def rDsYes : Message := ⟨hdr 60 true 0 true false 0, [dsQ], [dsAt subExN], [], []⟩
/-- NODATA with the parent's SOA. -/
@[simp] def rDsParentNo : Message := ⟨hdr 60 true 0 true false 0, [dsQ], [], [soaSent], []⟩
/-- NODATA with the child's SOA. -/
@[simp] def rDsChildNo : Message := ⟨hdr 60 true 0 true false 0, [dsQ], [], [soaCSent], []⟩

@[simp] def soaCQ : Question := ⟨subExN, 6, 1⟩
@[simp] def qSoaC : Message := ⟨hdr 61 false 0 false false 0, [soaCQ], [], [], []⟩
/-- The child's SOA, authoritative. -/
@[simp] def rSoaC : Message := ⟨hdr 61 true 0 true false 0, [soaCQ], [soaC], [], []⟩
/-- The parent's referral to the child. -/
@[simp] def rSoaCReferral : Message := ⟨hdr 61 true 0 false false 0, [soaCQ], [], [nsSubRR], [.rr glueA]⟩

theorem contains_congr {z : Zone} {m n : Name} (h : Name.Equiv m n) : z.Contains m ↔ z.Contains n := by
  unfold Zone.Contains Name.AtOrBelow
  rw [show Name.canon m = Name.canon n from h]

/-- The three answer rules of a zone that holds none of the question names,
for an answer without CNAME RRs. -/
theorem triple_outside {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {q r : Message}
    (hzs : ZoneStructure z cls conf) (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname)
    (hout : ∀ qn ∈ q.question, ¬ z.Contains qn.qname) :
    ZoneAnswerComplete z cls conf q r ∧ ZoneWildcardRules z cls conf q r ∧ NegativeSoaTtl z conf q r := by
  have hreach : ∀ qn ∈ q.question, ∀ c n, AnswerName qn r.answer c n → ¬ z.Contains n :=
    fun qn hqn c n han hc => hout qn hqn ((contains_congr (answerName_no_cname hno han)).mp hc)
  refine ⟨⟨hzs, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨qn, hqn, hc, _⟩; exact absurd hc (hout qn hqn)
  · intro qn hqn _ n han hc; exact absurd hc (hreach qn hqn _ n han)
  · intro _ qn hqn _ _ _ n han hc; exact absurd hc (hreach qn hqn _ n han)
  · intro _ qn hqn _ n han hc; exact absurd hc (hreach qn hqn _ n han)
  · intro qn hqn _ n han hc; exact absurd hc (hreach qn hqn _ n han)
  · rintro source - - - - ⟨qn, hqn, -, n, han, hc, -⟩; exact absurd hc (hreach qn hqn _ n han)

/-- The three answer rules of a zone holding the one question's name, for an
authoritative NOERROR answer without CNAME RRs from a zone without CNAMEs:
every selected RR at the name is in the answer, every answer RR at the name is
the zone's, and the negative SOA rule. -/
theorem triple_inside {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {q r : Message} {qn : Question}
    (hzs : ZoneStructure z cls conf) (hq : q.question = [qn])
    (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname) (hnc : ∀ c ∈ conf, c.type.val ≠ RRType.cname)
    (hex : z.NameExists cls conf qn.qname) (haa : r.header.aa = true) (hrc : r.rcode = Rcode.noError)
    (hsel : ∀ a ∈ conf, a.rclass = cls → Name.Equiv a.name qn.qname →
      QuestionSelectsType qn.qtype.val a.type.val → ∃ x ∈ r.answer, SameRR x a)
    (hfrom : ∀ x ∈ r.answer, Name.Equiv x.name qn.qname → x.rclass = cls → ∃ a ∈ conf, SameRR a x)
    (hneg : NegativeSoaTtl z conf q r) :
    ZoneAnswerComplete z cls conf q r ∧ ZoneWildcardRules z cls conf q r ∧ NegativeSoaTtl z conf q r := by
  refine ⟨⟨hzs, fun _ _ => haa, ?_, ?_, ?_⟩, ?_, hneg⟩
  · intro _ _ _ _ _ _ _ _; rw [hrc]; decide
  · intro _ _ _ _ _ _ _ _ _ c hc _ _ hct; exact absurd hct (hnc c hc)
  · intro _ qn' hqn' _ n han _ _ a ha hac hanm hs
    rw [hq, List.mem_singleton] at hqn'
    subst hqn'
    exact hsel a ha hac (hanm.trans (answerName_no_cname hno han)) hs
  · intro qn' hqn' _ n han _
    rw [hq, List.mem_singleton] at hqn'
    subst hqn'
    have heq := answerName_no_cname hno han
    have hexn : z.NameExists cls conf n := (nameExists_congr heq).mpr hex
    exact ⟨fun hne => absurd hexn hne, fun hne _ => absurd hexn hne,
      fun _ => ⟨fun _ => by rw [hrc]; decide, fun x hx hxn hxc => Or.inl (hfrom x hx (hxn.trans heq) hxc)⟩⟩

/-- `ResponderFullOk` of a reply with no recursion offered, QUERY implemented,
from its parts. -/
theorem full_of (p : Responder) {q full : Message} (hra : p.recursionAvailable = false)
    (hsup : p.supportedOpcode = fun op => op.val == Opcode.query) (hop : q.header.opcode.val = 0)
    (hcd : CdCopied q full) (hrr : RecursionResponseRules false false q full)
    (haa : AaOnlyForServedZones (p.zones.map fun z => (z.1, z.2.1)) full)
    (hcomp : AnswerRRSetsComplete p.held q full) (haxfr : AxfrAnswerOk q full)
    (hadd : AdditionalAddresses p.held full) (hz : ∀ z ∈ p.zones, ServedZoneRules p.zones q full z) :
    ResponderFullOk p q full :=
  ⟨hcd, ⟨false, by rw [hra]; exact hrr⟩, haa, ⟨hcomp, haxfr⟩, hadd,
    fun h => by rw [hsup] at h; simp [hop, Opcode.query] at h, fun _ _ _ _ _ => hz⟩

theorem aa_of {served : List (Zone × Fin (2 ^ 16))} {r : Message}
    (hq : ∀ q ∈ r.question, ∃ z ∈ served,
      (z.1.Contains q.qname ∨ ∃ c ∈ z.1.cuts, Name.Equiv q.qname c ∧ (q.qtype.val = 43 ∨ q.qtype.val = 47)) ∧
      q.qclass = z.2)
    (ha : ∀ a ∈ r.answer, ∃ z ∈ served, z.1.Contains a.name ∧ a.rclass = z.2) :
    AaOnlyForServedZones served r :=
  fun _ => ⟨hq, fun a h _ => by obtain ⟨z, hz, hc, hcl⟩ := ha a h; exact ⟨z, hz, Or.inl hc, hcl⟩⟩

theorem addrs_of {held : List RR} {r : Message} (h : ∀ x ∈ r.answer ++ r.authority, additionalTarget x = none) :
    AdditionalAddresses held r := by
  intro x hx n six ht
  rw [h x hx] at ht
  cases ht

theorem zoneStructureC : ZoneStructure zoneC 1 configuredC := by
  refine ⟨by decide, ⟨nsSubRR, by simp, rfl, rfl, rfl⟩, ⟨soaC, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [configuredC] at hr
    rcases hr with rfl | rfl | rfl <;> simp [RRType.soa] at ht
    exact sameRR_refl _
  · intro r hr _ ht hb hne
    simp [configuredC] at hr
    rcases hr with rfl | rfl | rfl <;> simp [RRType.ns] at ht
    exact absurd (by decide) hne
  · intro a ha ht
    simp [configuredC] at ha
    rcases ha with rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [configuredC] at ha
    rcases ha with rfl | rfl | rfl <;> simp at ht

theorem configuredC_no_cname : ∀ c ∈ configuredC, c.type.val ≠ RRType.cname := by decide

/-- The DS query at `sub.ex.` is one at a served cut for the child, when the
parent is served. -/
theorem ds_at_served_cut (parent : List RR) :
    DsAtServedCut (respTwo parent).zones qDs (zoneC, 1, configuredC) :=
  ⟨dsQ, by simp, rfl, rfl, rfl, (zoneP, 1, parent), by simp [respTwo], rfl, subExN, by simp, rfl⟩

/-- The parent's rules hold for any answer to the query at the cut without
CNAME RRs: the cut's name is not in the parent zone. -/
theorem parent_triple {parent : List RR} {q r : Message} (hzs : ZoneStructure zoneP 1 parent)
    (hq : q.question.map (·.qname) = [subExN]) (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname) :
    ZoneAnswerComplete zoneP 1 parent q r ∧ ZoneWildcardRules zoneP 1 parent q r ∧
      NegativeSoaTtl zoneP parent q r := by
  refine triple_outside hzs hno fun qn hqn => ?_
  have : qn.qname ∈ q.question.map (·.qname) := List.mem_map_of_mem hqn
  rw [hq, List.mem_singleton] at this
  rw [this]
  decide

/-- RFC 4035 3.1.4.1, DS present: a server for the parent and the child
answers the DS query at `sub.ex.` with the parent's DS RRset, NOERROR, AA
set: `ResponderFullOk` holds. -/
theorem ds_present_ok : ResponderFullOk (respTwo configuredPDs) qDs rDsYes := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwo; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
  intro z hz
  simp only [respTwo, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · refine servedZoneRules_of (parent_triple ds_at_cut rfl (by decide)) ?_
    intro qn hqn _ _ c hc _
    simp at hqn hc
    subst hqn hc
    refine ⟨by decide, rfl, by decide, fun hn => absurd ⟨dsAt subExN, by simp, rfl, rfl, rfl⟩ hn⟩
  · exact ⟨zoneStructureC, fun h => absurd (ds_at_served_cut _) h, dsAtCutRules_of_no_cuts rfl⟩

/-- The child's NODATA instead (its own SOA, no DS) from the server that also
holds the parent's DS RRset fails `ResponderFullOk`: the parent's rules ask
for the DS RR (`DsAtCutRules`). -/
theorem ds_present_child_rejected : ¬ ResponderFullOk (respTwo configuredPDs) qDs rDsChildNo := by
  intro h
  have hz := h.2.2.2.2.2.2 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneP, 1, configuredPDs) (by simp [respTwo])
  obtain ⟨x, hx, -⟩ := (hz.2.2 dsQ (by simp) rfl rfl subExN (by simp) rfl).2.2.1 (dsAt subExN) (by simp)
    rfl rfl rfl
  simp at hx

/-- RFC 4035 3.1.4.1 and RFC 2308 3, DS absent: a server for the parent
(holding no DS RR for `sub.ex.`) and the child answers NODATA with the
parent's SOA at its negative TTL: `ResponderFullOk` holds. -/
theorem ds_absent_parent_soa_ok : ResponderFullOk (respTwo configuredP) qDs rDsParentNo := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwo; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
  intro z hz
  simp only [respTwo, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · refine servedZoneRules_of (parent_triple zoneStructureP rfl (by decide)) ?_
    intro qn hqn _ _ c hc _
    simp at hqn hc
    subst hqn hc
    refine ⟨by decide, rfl, fun a ha _ ht _ => ?_, fun _ s hs ht _ _ => ?_⟩
    · simp [configuredP] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    · simp [configuredP] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [RRType.soa] at ht
      exact ⟨_, _, _, _, _, _, _, rfl, soaSent, by simp, by decide, by decide⟩
  · exact ⟨zoneStructureC, fun h => absurd (ds_at_served_cut _) h, dsAtCutRules_of_no_cuts rfl⟩

/-- The child's NODATA (its own SOA) from a server that also holds the parent
fails `ResponderFullOk`: the parent's zone governs the negative SOA at its
cut (`DsAtCutRules`). -/
theorem ds_absent_child_soa_rejected : ¬ ResponderFullOk (respTwo configuredP) qDs rDsChildNo := by
  intro h
  have hz := h.2.2.2.2.2.2 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneP, 1, configuredP) (by simp [respTwo])
  have hnone : ¬ ∃ a ∈ configuredP, a.rclass = 1 ∧ a.type.val = 43 ∧ Name.Equiv a.name subExN := by
    decide
  obtain ⟨_, _, _, _, _, _, _, -, sent, hsent, hsame, -⟩ :=
    (hz.2.2 dsQ (by simp) rfl rfl subExN (by simp) rfl).2.2.2 hnone soaRR (by simp) rfl rfl rfl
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
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
  intro z hz
  simp only [respChild, List.mem_singleton] at hz
  subst hz
  refine servedZoneRules_of (triple_inside zoneStructureC rfl (by decide) configuredC_no_cname
    (by decide) rfl (by decide) (by decide) (by decide) ?_) (dsAtCutRules_of_no_cuts rfl)
  intro source hs ht _ _ _
  simp [configuredC] at hs
  rcases hs with rfl | rfl | rfl <;> simp [RRType.soa] at ht
  exact ⟨_, _, _, _, _, _, _, rfl, soaCSent, by simp, by decide, by decide⟩

/-- The parent's NODATA (the parent's SOA) from a server for the child alone
fails `ResponderFullOk`: the child's negative answer carries the child's SOA
(`NegativeSoaTtl`). -/
theorem ds_child_only_parent_soa_rejected : ¬ ResponderFullOk respChild qDs rDsParentNo := by
  intro h
  have hz := h.2.2.2.2.2.2 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneC, 1, configuredC) (by simp [respChild])
  have hnot : ¬ DsAtServedCut respChild.zones qDs (zoneC, 1, configuredC) := by
    rintro ⟨qn, -, -, -, -, p, hp, -, c, hc, -⟩
    simp [respChild] at hp
    subst hp
    simp at hc
  have hnt : ¬ TerminalAnswer qDs rDsParentNo soaC.rclass := by
    intro ht
    obtain ⟨r, hr, -⟩ := ht dsQ (by simp) (Or.inl rfl)
    simp at hr
  obtain ⟨_, _, _, _, _, _, _, -, sent, hsent, hsame, -⟩ :=
    (hz.2.1 hnot).2.2 soaC (by simp) rfl rfl (Or.inr ⟨by decide, hnt⟩)
      ⟨dsQ, by simp, Or.inl rfl, subExN, .question _ rfl, by decide, fun ⟨c, hc, _⟩ => by simp at hc⟩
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
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
  intro z hz
  simp only [respTwo, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact servedZoneRules_of (parent_triple ds_at_cut rfl (by decide)) (dsAtCutRules_of_type (by decide))
  · refine servedZoneRules_of (triple_inside zoneStructureC rfl (by decide) configuredC_no_cname
      (by decide) rfl (by decide) (by decide) (by decide) ?_) (dsAtCutRules_of_no_cuts rfl)
    intro source _ _ _ hneg
    rcases hneg with h | ⟨-, hnt⟩
    · exact absurd h (by decide)
    · exact absurd (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) _) hnt

/-- The parent's referral to the child (AA clear, the delegation's NS in the
authority section) from the server that also serves the child fails
`ResponderFullOk`: the child answers its own apex with AA set
(`ZoneAnswerComplete`). -/
theorem child_apex_referral_rejected : ¬ ResponderFullOk (respTwo configuredPDs) qSoaC rSoaCReferral := by
  intro h
  have hz := h.2.2.2.2.2.2 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneC, 1, configuredC) (by simp [respTwo])
  have hnot : ¬ DsAtServedCut (respTwo configuredPDs).zones qSoaC (zoneC, 1, configuredC) :=
    not_dsAtServedCut_of_type (by decide)
  have haa := (hz.2.1 hnot).1.2.1 (Or.inl (by decide)) ⟨soaCQ, by simp, by decide, rfl⟩
  simp at haa

end Dns.ResponderWitnesses
