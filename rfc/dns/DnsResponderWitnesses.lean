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
  child's SOA; the child keeps its apex for other QTYPEs, and its other names
  along a CNAME to the apex (`ServedZoneRules`, `ParentDsAt`, `DsAtCutRules`,
  RFC 4035 3.1.4.1);
* a SIG, KEY, NXT, RRSIG or NSEC query at a name or wildcard that owns that
  RRset beside a CNAME is answered from it, without the CNAME
  (`BesideCnameAnswers`, `ZoneAnswerComplete`, `ZoneWildcardRules`, RFC 1034
  4.3.2 step 3a, RFC 4592 3.3.3).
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
          (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) c)))
        (by decide)⟩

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
  refine ⟨hcd, ⟨false, hra, fun _ _ h => by simp [Satisfiable.responder] at h⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, hzone,
    cnameLoopSignalled_of_no_cname fun x hx => by rw [han] at hx; cases hx⟩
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
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zone, 1, configured) (by simp [Satisfiable.responder])
  have hnx := ((hz.2.1 ⟨Dns.AuditWitnesses.goneN, 1, 1⟩ (by simp) rfl Dns.AuditWitnesses.goneN
    (.question _ rfl) ⟨by decide, fun h => absurd h.1 (not_parentDsAt_of_type (by decide))⟩).2.1
    gone_absent gone_no_dname).2.2.2.2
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
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨_, ha, _⟩ => by simp at ha) (zone, 1, configured) (by simp [Satisfiable.responder])
  have hnx := ((hz.2.1 ⟨Dns.AuditWitnesses.goneN, 1, 1⟩ (by simp) rfl Dns.AuditWitnesses.goneN
    (.question _ rfl) ⟨by decide, fun h => absurd h.1 (not_parentDsAt_of_type (by decide))⟩).2.1
    gone_absent gone_no_dname).2.2.2.2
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

theorem below_of_eqv' {a b : Name} (h : Name.Equiv a b) : Name.AtOrBelow a b := by
  unfold Name.Equiv at h; unfold Name.AtOrBelow; rw [h]; exact List.suffix_refl _

theorem below_trans' {a b c : Name} (h1 : Name.AtOrBelow a b) (h2 : Name.AtOrBelow b c) :
    Name.AtOrBelow a c := by
  unfold Name.AtOrBelow at *; exact List.IsSuffix.trans h2 h1

theorem contains_congr {z : Zone} {m n : Name} (h : Name.Equiv m n) : z.Contains m ↔ z.Contains n := by
  unfold Zone.Contains Name.AtOrBelow
  rw [show Name.canon m = Name.canon n from h]

/-- The three answer rules of a zone that holds no name the answer reaches. -/
theorem triple_unreached {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {q r : Message} {P : Prop}
    (hzs : ZoneStructure z cls conf)
    (hreach : ∀ qn ∈ q.question, ∀ c n, AnswerName qn r.answer c n → ¬ z.Contains n) :
    ZoneAnswerComplete z cls conf q r P ∧ ZoneWildcardRules z cls conf q r P ∧
      NegativeSoaTtl z conf q r P := by
  refine ⟨⟨hzs, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨qn, hqn, hc, _⟩; exact absurd hc (hreach qn hqn cls _ (.question _ rfl))
  · intro qn hqn _ n han hc; exact absurd hc.1 (hreach qn hqn _ n han)
  · intro _ qn hqn _ _ _ n han hc; exact absurd hc.1 (hreach qn hqn _ n han)
  · intro _ qn hqn _ n han hc; exact absurd hc.1 (hreach qn hqn _ n han)
  · intro _ qn hqn _ n han hc; exact absurd hc.1 (hreach qn hqn _ n han)
  · intro qn hqn _ n han hc; exact absurd hc.1 (hreach qn hqn _ n han)
  · rintro source - - - - ⟨qn, hqn, -, n, han, hc, -⟩; exact absurd hc.1 (hreach qn hqn _ n han)

/-- The three answer rules of a zone that holds none of the question names,
for an answer without CNAME RRs. -/
theorem triple_outside {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {q r : Message} {P : Prop}
    (hzs : ZoneStructure z cls conf) (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname)
    (hout : ∀ qn ∈ q.question, ¬ z.Contains qn.qname) :
    ZoneAnswerComplete z cls conf q r P ∧ ZoneWildcardRules z cls conf q r P ∧
      NegativeSoaTtl z conf q r P :=
  triple_unreached hzs fun qn hqn _ _ han hc =>
    hout qn hqn ((contains_congr (answerName_no_cname hno han)).mp hc)

/-- The three answer rules of a zone whose origin is every name the answer
reaches, when the rules skip the origin (`parentDs`), for an authoritative
reply. -/
theorem triple_at_apex {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {q r : Message} {P : Prop}
    (hzs : ZoneStructure z cls conf) (hP : P) (haa : r.header.aa = true)
    (hreach : ∀ qn ∈ q.question, ∀ c n, AnswerName qn r.answer c n → Name.Equiv n z.origin) :
    ZoneAnswerComplete z cls conf q r P ∧ ZoneWildcardRules z cls conf q r P ∧
      NegativeSoaTtl z conf q r P := by
  refine ⟨⟨hzs, fun _ _ => haa, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro qn hqn _ n han hs; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2
  · intro _ qn hqn _ _ _ n han hs; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2
  · intro _ qn hqn _ n han hs; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2
  · intro _ qn hqn _ n han hs; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2
  · intro qn hqn _ n han hs; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2
  · rintro source - - - - ⟨qn, hqn, -, n, han, hs, -⟩; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2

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
  refine ⟨⟨hzs, fun _ _ => haa, ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ x hx _ _ => hno x hx⟩, ?_, hneg⟩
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
    (hadd : AdditionalAddresses p.held full) (hz : ∀ z ∈ p.zones, ServedZoneRules p.zones q full z)
    (hloop : CnameLoopSignalledRecommended q full) :
    ResponderFullOk p q full :=
  ⟨hcd, ⟨false, by rw [hra]; exact hrr⟩, haa, ⟨hcomp, haxfr⟩, hadd,
    fun h => by rw [hsup] at h; simp [hop, Opcode.query] at h, fun _ _ _ _ _ => hz, hloop⟩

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

/-- With a DS question, the child `sub.ex.` is a zone whose origin the
parent `ex.` (in the same responder) delegates. -/
theorem parentDs_two (parent child : List RR) {q : Message}
    (hq : ∃ qn ∈ q.question, qn.qtype.val = 43 ∧ qn.qclass = 1) :
    ParentDsAt [(zoneP, 1, parent), (zoneC, 1, child)] q (zoneC, 1, child) :=
  ⟨hq, (zoneP, 1, parent), by simp, rfl, subExN, by simp, rfl⟩

/-- The parent's rules hold for any answer whose reached names are at or
below the cut `sub.ex.`. -/
theorem parent_unreached {parent : List RR} {q r : Message} {P : Prop} (hzs : ZoneStructure zoneP 1 parent)
    (hreach : ∀ qn ∈ q.question, ∀ c n, AnswerName qn r.answer c n → Name.AtOrBelow n subExN) :
    ZoneAnswerComplete zoneP 1 parent q r P ∧ ZoneWildcardRules zoneP 1 parent q r P ∧
      NegativeSoaTtl zoneP parent q r P :=
  triple_unreached hzs fun qn hqn c n han hc => hc.2 subExN (by simp) (hreach qn hqn c n han)

/-- With no CNAME in the answer, the one name reached from a question for
`sub.ex.` is `sub.ex.`. -/
theorem reach_sub {q r : Message} (hq : q.question.map (·.qname) = [subExN])
    (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname) :
    ∀ qn ∈ q.question, ∀ c n, AnswerName qn r.answer c n → Name.Equiv n subExN := by
  intro qn hqn c n han
  have : qn.qname ∈ q.question.map (·.qname) := List.mem_map_of_mem hqn
  rw [hq, List.mem_singleton] at this
  rw [← this]
  exact answerName_no_cname hno han

/-- RFC 4035 3.1.4.1, DS present: a server for the parent and the child
answers the DS query at `sub.ex.` with the parent's DS RRset, NOERROR, AA
set: `ResponderFullOk` holds. -/
theorem ds_present_ok : ResponderFullOk (respTwo configuredPDs) qDs rDsYes := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwo; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_no_cname (by decide))
  have hr := reach_sub (q := qDs) (r := rDsYes) rfl (by decide)
  intro z hz
  simp only [respTwo, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (P := ParentDsAt _ qDs _) ds_at_cut
      (fun qn hqn c n han => below_of_eqv' (hr qn hqn c n han))
    refine ⟨h1, h2, h3, ?_⟩
    intro qn hqn _ _ n han c hc _
    simp at hqn hc
    subst hqn hc
    exact ⟨by decide, fun _ => rfl, by decide, fun hn => absurd ⟨dsAt subExN, by simp, rfl, rfl, rfl⟩ hn⟩
  · obtain ⟨h1, h2, h3⟩ := triple_at_apex (P := ParentDsAt _ qDs _) zoneStructureC
      (parentDs_two _ _ ⟨dsQ, by simp, rfl, rfl⟩) rfl hr
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl⟩

/-- The child's NODATA instead (its own SOA, no DS) from the server that also
holds the parent's DS RRset fails `ResponderFullOk`: the parent's rules ask
for the DS RR (`DsAtCutRules`). -/
theorem ds_present_child_rejected : ¬ ResponderFullOk (respTwo configuredPDs) qDs rDsChildNo := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneP, 1, configuredPDs) (by simp [respTwo])
  obtain ⟨x, hx, -⟩ := (hz.2.2.2 dsQ (by simp) rfl rfl subExN (.question _ rfl) subExN (by simp)
    rfl).2.2.1 (dsAt subExN) (by simp) rfl rfl rfl
  simp at hx

/-- RFC 4035 3.1.4.1 and RFC 2308 3, DS absent: a server for the parent
(holding no DS RR for `sub.ex.`) and the child answers NODATA with the
parent's SOA at its negative TTL: `ResponderFullOk` holds. -/
theorem ds_absent_parent_soa_ok : ResponderFullOk (respTwo configuredP) qDs rDsParentNo := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwo; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_no_cname (by decide))
  have hr := reach_sub (q := qDs) (r := rDsParentNo) rfl (by decide)
  intro z hz
  simp only [respTwo, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (P := ParentDsAt _ qDs _) zoneStructureP
      (fun qn hqn c n han => below_of_eqv' (hr qn hqn c n han))
    refine ⟨h1, h2, h3, ?_⟩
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
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl⟩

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
    (hz.2.2.2 dsQ (by simp) rfl rfl subExN (.question _ rfl) subExN (by simp) rfl).2.2.2 hnone soaRR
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
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_no_cname (by decide))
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
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_no_cname (by decide))
  have hr := reach_sub (q := qSoaC) (r := rSoaC) rfl (by decide)
  intro z hz
  simp only [respTwo, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (P := ParentDsAt _ qSoaC _) ds_at_cut
      (fun qn hqn c n han => below_of_eqv' (hr qn hqn c n han))
    exact ⟨h1, h2, h3, dsAtCutRules_of_type (by decide)⟩
  · refine servedZoneRules_of (triple_inside zoneStructureC rfl (by decide) configuredC_no_cname
      (by decide) rfl (by decide) (by decide) (by decide) ?_) (dsAtCutRules_of_no_cuts rfl)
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

/-! ### A DS query reaching the cut along a CNAME of the child

The child `sub.ex.` also holds `x.sub.ex. CNAME sub.ex.`; the query is
`x.sub.ex. DS`. The child's rules keep `x.sub.ex.` (its CNAME is copied) and
skip only its origin, where the parent answers. -/

@[simp] def xSubN : Name := nm ["x", "sub", "ex"]
@[simp] def cnX : RR := ⟨xSubN, 5, 1, 3600, .cname subExN⟩
@[simp] def configuredCX : List RR := configuredC ++ [cnX]

/-- A server for the parent (data `parent`) and the child with the CNAME. -/
def respTwoX (parent : List RR) : Responder :=
  { opq := true
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [server.addr]
    zones := [(zoneP, 1, parent), (zoneC, 1, configuredCX)]
    held := parent ++ configuredCX
    recursionAvailable := false }

@[simp] def xQ : Question := ⟨xSubN, 43, 1⟩
@[simp] def qX : Message := ⟨hdr 62 false 0 false false 0, [xQ], [], [], []⟩
/-- The CNAME, then the parent's DS RRset. -/
@[simp] def rXDs : Message := ⟨hdr 62 true 0 true false 0, [xQ], [cnX, dsAt subExN], [], []⟩
/-- The CNAME, then NODATA with the parent's SOA. -/
@[simp] def rXNo : Message := ⟨hdr 62 true 0 true false 0, [xQ], [cnX], [soaSent], []⟩
/-- The parent's DS RRset without the child's CNAME. -/
@[simp] def rXNoCname : Message := ⟨hdr 62 true 0 true false 0, [xQ], [dsAt subExN], [], []⟩

theorem zoneStructureCX : ZoneStructure zoneC 1 configuredCX := by
  refine ⟨by decide, ⟨nsSubRR, by simp, rfl, rfl, rfl⟩, ⟨soaC, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [configuredCX] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [RRType.soa] at ht
    exact sameRR_refl _
  · intro r hr _ ht hb hne
    simp [configuredCX] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [RRType.ns] at ht
    exact absurd (by decide) hne
  · intro a ha ht
    simp [configuredCX] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [configuredCX] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht

/-- The names reached from `x.sub.ex.` along an answer whose only CNAME is
`cnX`: `x.sub.ex.` and `sub.ex.`. -/
theorem reach_x {ans : List RR} (hans : ∀ r ∈ ans, r.type.val = RRType.cname → r = cnX) {c : Fin (2 ^ 16)}
    {n : Name} (h : AnswerName xQ ans c n) : Name.Equiv n xSubN ∨ Name.Equiv n subExN := by
  induction h with
  | question _ he => exact Or.inl he
  | cname r m hr =>
    obtain rfl := hans r hr ‹r.type.val = RRType.cname›
    have hd : RData.cname subExN = RData.cname m := ‹cnX.rdata = RData.cname m›
    injection hd with hm
    subst hm
    exact Or.inr rfl
  | equiv m n _ he ih =>
    rcases ih with h | h
    · exact Or.inl (Eq.trans (Eq.symm he) h)
    · exact Or.inr (Eq.trans (Eq.symm he) h)

theorem parentDs_twoX (parent : List RR) {q : Message}
    (hq : ∃ qn ∈ q.question, qn.qtype.val = 43 ∧ qn.qclass = 1) :
    ParentDsAt (respTwoX parent).zones q (zoneC, 1, configuredCX) :=
  ⟨hq, (zoneP, 1, parent), by simp [respTwoX], rfl, subExN, by simp, rfl⟩

/-- The child's rules for a reply to `x.sub.ex. DS` that copies `cnX`, holds no
other CNAME and no other RR owned by `x.sub.ex.`, NOERROR and AA set, when the
rules skip the child's origin. -/
theorem child_alias {q r : Message} {P : Prop} (hq : q.question = [xQ]) (hP : P) (hcn : cnX ∈ r.answer)
    (hans : ∀ x ∈ r.answer, x.type.val = RRType.cname → x = cnX)
    (hfrom : ∀ x ∈ r.answer, Name.Equiv x.name xSubN → x = cnX)
    (haa : r.header.aa = true) (hrc : r.rcode = Rcode.noError) :
    ZoneAnswerComplete zoneC 1 configuredCX q r P ∧ ZoneWildcardRules zoneC 1 configuredCX q r P ∧
      NegativeSoaTtl zoneC configuredCX q r P := by
  have hmem : ∀ qn ∈ q.question, qn = xQ := fun qn h => by rw [hq, List.mem_singleton] at h; exact h
  -- a reached name kept by the rules is `x.sub.ex.`
  have hx : ∀ qn ∈ q.question, ∀ c n, AnswerName qn r.answer c n → ¬ (P ∧ Name.Equiv n zoneC.origin) →
      Name.Equiv n xSubN := by
    intro qn hqn c n han hs
    rw [hmem qn hqn] at han
    rcases reach_x hans han with h | h
    · exact h
    · exact absurd ⟨hP, h⟩ hs
  have hcnc : ∀ c ∈ configuredCX, c.type.val = RRType.cname → c = cnX := by decide
  refine ⟨⟨zoneStructureCX, fun _ _ => haa, ?_, ?_, ?_, fun _ qn hqn _ _ _ _ hb => by
      rw [hmem qn hqn] at hb; exact absurd hb.1 (by decide)⟩, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _; rw [hrc]; decide
  · intro _ qn hqn _ _ _ n han _ c hc _ he hct _
    obtain rfl := hcnc c hc hct
    exact ⟨cnX, hcn, sameRR_refl _⟩
  · intro _ qn hqn _ n han hs hcond
    have heq := hx qn hqn _ n han hs.2
    rw [hmem qn hqn] at hcond
    rcases hcond with h | h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd ⟨cnX, by simp, rfl, Eq.symm heq, rfl⟩ h
    · exact absurd h.1 (by decide)
  · intro qn hqn _ n han hs
    have heq := hx qn hqn _ n han hs.2
    have hexn : zoneC.NameExists 1 configuredCX n := (nameExists_congr heq).mpr (by decide)
    exact ⟨fun hne => absurd hexn hne, fun hne _ => absurd hexn hne,
      fun _ => ⟨fun _ => by rw [hrc]; decide, fun y hy hyn _ => by
        rw [hfrom y hy (Eq.trans hyn heq)]
        exact Or.inl ⟨cnX, by simp, sameRR_refl _⟩⟩⟩
  · rintro source hsrc - - - ⟨qn, hqn, -, n, han, hs, hnc⟩
    have heq := hx qn hqn _ n han hs.2
    have hsc : source.rclass = 1 := by
      simp [configuredCX] at hsrc
      rcases hsrc with rfl | rfl | rfl | rfl <;> rfl
    exact absurd ⟨cnX, hcn, rfl, by rw [hsc]; rfl, Eq.symm heq⟩ hnc

/-- RFC 4035 3.1.4.1 along a CNAME of the child, DS present: the answer to
`x.sub.ex. DS` is the child's CNAME, then the parent's DS RRset at the cut:
`ResponderFullOk` holds. -/
theorem alias_ds_present_ok : ResponderFullOk (respTwoX configuredPDs) qX rXDs := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwoX; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_one (c := cnX) (by decide) rfl (by unfold Name.Equiv; decide))
  have hans : ∀ r ∈ rXDs.answer, r.type.val = RRType.cname → r = cnX := by decide
  intro z hz
  simp only [respTwoX, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (q := qX) (r := rXDs) (P := ParentDsAt _ qX _) ds_at_cut fun qn hqn c n han => by
      simp at hqn; subst hqn
      rcases reach_x hans han with h | h
      · exact below_trans' (below_of_eqv' h) (by decide)
      · exact below_of_eqv' h
    refine ⟨h1, h2, h3, ?_⟩
    intro qn hqn _ _ n han c hc _
    simp at hqn hc
    subst hqn hc
    exact ⟨by decide, fun _ => rfl, by decide, fun hn => absurd ⟨dsAt subExN, by simp, rfl, rfl, rfl⟩ hn⟩
  · obtain ⟨h1, h2, h3⟩ := child_alias (q := qX) (r := rXDs) (P := ParentDsAt _ qX _) rfl
      (parentDs_twoX _ ⟨xQ, by simp, rfl, rfl⟩) (by simp) hans (by decide) rfl (by decide)
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl⟩

/-- Along the same CNAME, DS absent: the CNAME, then NODATA with the
parent's SOA: `ResponderFullOk` holds. -/
theorem alias_ds_absent_parent_soa_ok : ResponderFullOk (respTwoX configuredP) qX rXNo := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwoX; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_one (c := cnX) (by decide) rfl (by unfold Name.Equiv; decide))
  have hans : ∀ r ∈ rXNo.answer, r.type.val = RRType.cname → r = cnX := by decide
  intro z hz
  simp only [respTwoX, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (q := qX) (r := rXNo) (P := ParentDsAt _ qX _) zoneStructureP fun qn hqn c n han => by
      simp at hqn; subst hqn
      rcases reach_x hans han with h | h
      · exact below_trans' (below_of_eqv' h) (by decide)
      · exact below_of_eqv' h
    refine ⟨h1, h2, h3, ?_⟩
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
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl⟩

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


/-! ## A TYPE beside a CNAME answers the query

The rule (`BesideCnameAnswers`) follows RFC 1034 4.3.2 step 3a: "Otherwise,
copy all RRs which match QTYPE into the answer section and go to step 6",
at a wildcard too (RFC 4592 3.3.3), for the TYPEs RFC 2181 10.1 and RFC
4035 2.5 let beside a CNAME. `an.ex.` owns `CNAME www.ex.` and an
RRSIG; `*.w.ex.` owns `CNAME t.ex.` and an RRSIG. An RRSIG query at `an.ex.`,
or at `foo.w.ex.`, which the wildcard covers, is answered from the RRSIG
alone: the data there is not only a CNAME, so the CNAME is neither copied
nor followed. Copying and following the CNAME fails the rules, and so does
following it without the RRSIG (NODATA at `www.ex.`). -/

section BesideCname

open Dns.AuditWitnesses

@[simp] def anSig : RR := ⟨anN, 46, 1, 300, .unknown [0, 5, 8, 2]⟩
@[simp] def zdataSig : List RR := [soaRR, ns1RR, nsA, wwwA, anCnameWww, anSig]
@[simp] def sigAnQ : Question := ⟨anN, 46, 1⟩
@[simp] def qSigAn : Message := ⟨hdr 230 false 0 false false 0, [sigAnQ], [], [], []⟩
@[simp] def rSigAn : Message := ⟨hdr 230 true 0 true false 0, [sigAnQ], [anSig], [], []⟩
@[simp] def rSigAnCname : Message :=
  ⟨hdr 230 true 0 true false 0, [sigAnQ], [anCnameWww, anSig], [soaSent], []⟩
@[simp] def rSigAnFollowed : Message :=
  ⟨hdr 230 true 0 true false 0, [sigAnQ], [anCnameWww], [soaSent], []⟩

theorem zsSig : ZoneStructure zone 1 zdataSig := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [zdataSig] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RRType.soa] at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [zdataSig] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RRType.ns] at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [zdataSig] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [zdataSig] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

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

@[simp] def wcSig : RR := ⟨wcCnameOwnerN, 46, 1, 300, .unknown [0, 5, 8, 3]⟩
@[simp] def wcSigData : List RR := [soaRR, ns1RR, nsA, wcCnameRR, targetA, wcSig]
@[simp] def sigWcQ : Question := ⟨wcQueryN, 46, 1⟩
@[simp] def qSigWc : Message := ⟨hdr 231 false 0 false false 0, [sigWcQ], [], [], []⟩
@[simp] def rSigWc : Message :=
  ⟨hdr 231 true 0 true false 0, [sigWcQ], [{ wcSig with name := wcQueryN }], [], []⟩
@[simp] def rSigWcCname : Message :=
  ⟨hdr 231 true 0 true false 0, [sigWcQ], [wcSynthCname, { wcSig with name := wcQueryN }], [], []⟩

theorem wcSig_star : ∀ w ∈ wcSigData,
    Label.canon wildcardLabel ∈ Name.canon w.name → w.name = wcCnameOwnerN := by
  intro w hw hmem
  simp [wcSigData] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (revert hmem; decide)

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

end Dns.ResponderWitnesses
