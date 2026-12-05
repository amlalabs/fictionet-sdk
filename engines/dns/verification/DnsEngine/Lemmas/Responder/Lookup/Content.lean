import DnsEngine.Lemmas.Responder.Lookup.RRSets

/-! # `DoneContent` from its groups, and the responder's runs

`DoneContent` asks every complete answer of the zone lookup to meet
`ContentOk`. This file puts it together from the groups of rules the lanes
prove (`DoneGroups`), each stated for the same complete answer
(`DoneGiven`: the premises of `DoneContent`). The sender rules (RFC 2181 8,
RFC 1035 3.2.3, RFC 6891 6.1.1) and "no SOA in the additional section" (RFC
2181 7.1) are proved here from `AllFrom`; every other group is a field.

* `doneContent_of_groups`: `DoneGroups MI → DoneContent MI`.
* `responder_meets_rfc_of_groups`: `DoneGroups MI → MeetsRfc MI`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt DnsResponderLookupDone
open DnsResponderEchoed (echoReply)
open DnsResponderLookup (staged0)

namespace DnsResponderLookupContent

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-- A complete answer of the zone lookup: the premises of `DoneContent`. -/
structure DoneGiven (MI : responder.Memory M Z R B O S X) (config : responder.Config)
    (s : responder.Server M Z R B O S X) (query : Slice U8) (ask : responder.Ask) (m : Dns.Message)
    (q : Dns.Question) (Q : responder.read.Query) (asked : responder.read.Asked) (t : S) (len1 : Usize)
    (s1 : Slice U8) (self1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply) (L : Secs) :
    Prop where
  good : DnsResponderStore.StoreGood MI config s
  decode : Dns.decodeLenient (wireOf query.val) = .ok m
  qr_false : m.header.qr = false
  opcode_zero : m.header.opcode.val = 0
  question_eq : m.question = [q]
  opt_version_zero : ∀ o, m.opt? = some o → o.version.val = 0
  not_xfr : ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252)
  class_ok : ¬ (q.qclass.val = 0 ∨ 254 ≤ q.qclass.val)
  read_ok : responder.read.read query = ok Q
  id_eq : Q.id.val = Dns.be16 (wireOf query.val) 0
  flags_eq : Q.flags.val = Dns.be16 (wireOf query.val) 2
  kind_eq : asked.kind.val = q.qtype.val
  class_eq : asked.class.val = q.qclass.val
  opt_none : m.opt? = none → Q.opt_present = false ∧ Q.opt = none
  opt_some : ∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧
    op.payload.val = o.udpPayloadSize.val ∧
    op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk
  stage_ref : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1
  qname_len : len1.val = q.qname.flat.length
  stage_len_eq : ∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 → s1.length = st0.length
  qname_at : Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 q.qname.flat
  follow_ok : responder.resolve.Server.follow MI (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked)
    ask = ok (.Ok .Done, self1, rp1)
  built : Built MI self1 rp1 L
  all_from : AllFrom (dataOf MI s).held L

/-- The groups of `ContentOk` other than the sender rules and RFC 2181 7.1,
each for every complete answer (`DoneGiven`), and the RCODE bound. Each
field is the group one lane proves:
* `rcode`: the RCODEs the lookup gives (NOERROR, NXDOMAIN, REFUSED, YXDOMAIN).
* `fits`: `Dns.Wire.MessageFits` of the full reply.
* `ttls`, `noDup`, `answerSep`, `authoritySep`: the first four conjuncts of
  `Dns.ResponseRRSetRules` (RFC 2181 5.2, 5, 5.5).
* `aa`, `rrsets`, `addrs`, `zones`, `extraNotGlue`, `extraSep`, `auth`,
  `glue`: the `ContentOk` fields of those names. -/
structure DoneGroups (MI : responder.Memory M Z R B O S X) : Prop where
  rcode : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L → rp1.rcode.val ≤ 6
  fits : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      Dns.Wire.MessageFits (fullOf config.udp_payload Q rp1 q L)
  ttls : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).records, ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).records,
        Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw
  noDup : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      (fullOf config.udp_payload Q rp1 q L).records.Pairwise (fun a b => ¬ Dns.SameRR a b)
  answerSep : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).answer,
        ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).authority ++
          (fullOf config.udp_payload Q rp1 q L).additionalRRs, ¬ Dns.SameRRSet a b
  authoritySep : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).authority,
        ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).additionalRRs, ¬ Dns.SameRRSet a b
  aa : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L → ∀ addresses,
      Dns.AaOnlyForServedZones
        (((respOf config addresses).withData (dataOf MI s)).zones.map fun z => (z.1, z.2.1))
        (fullOf config.udp_payload Q rp1 q L)
  rrsets : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L → ∀ addresses,
      Dns.AnswerRRSetsComplete ((respOf config addresses).withData (dataOf MI s)).held m
        (fullOf config.udp_payload Q rp1 q L)
  addrs : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L → ∀ addresses,
      Dns.AdditionalAddresses ((respOf config addresses).withData (dataOf MI s)).held
        (fullOf config.udp_payload Q rp1 q L)
  zones : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L → ∀ addresses,
      ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
        Dns.Run.ServedZoneRules ((respOf config addresses).withData (dataOf MI s)).zones m
          (fullOf config.udp_payload Q rp1 q L) z
  extraNotGlue : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ r ∈ L.ex, ¬ Dns.InDomainGlue m (fullOf config.udp_payload Q rp1 q L) r
  extraSep : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ r ∈ L.ex, ∀ x ∈ L.an ++ L.ns ++ L.gl, ¬ Dns.SameRRSet x r
  auth : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ r ∈ L.ns, Dns.AuthorityRequired m (fullOf config.udp_payload Q rp1 q L) r
  glue : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ r ∈ L.gl, Dns.InDomainGlue m (fullOf config.udp_payload Q rp1 q L) r
  loop : ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      Dns.CnameLoopSignalledRecommended m (fullOf config.udp_payload Q rp1 q L)



/-- `Dns.ResponseRRSetRules` from its five rules (RFC 2181 5.2, 5.3, 7.1). -/
theorem rrsetRules_of {m : Dns.Message}
    (ttls : ∀ a ∈ m.records, ∀ b ∈ m.records, Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw)
    (noDup : m.records.Pairwise (fun a b => ¬ Dns.SameRR a b))
    (answerSep : ∀ a ∈ m.answer, ∀ b ∈ m.authority ++ m.additionalRRs, ¬ Dns.SameRRSet a b)
    (authoritySep : ∀ a ∈ m.authority, ∀ b ∈ m.additionalRRs, ¬ Dns.SameRRSet a b)
    (noSoa : ∀ r ∈ m.additionalRRs, r.type.val ≠ Dns.RRType.soa) : Dns.ResponseRRSetRules m := by
  refine ⟨ttls, noDup, answerSep, ?_⟩
  exact ⟨authoritySep, noSoa⟩

/-- `DoneContent` from its groups: the sender rules from `AllFrom` and the
RCODE bound (`DnsResponderLookupSend.senderRules_built`), no SOA in the
additional section from `AllFrom` (`noSoaAdditional_built`), the rest from
`DoneGroups`. -/
theorem doneContent_of_groups (MI : responder.Memory M Z R B O S X) (G : DoneGroups MI) :
    DoneContent MI := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hg hd hqr hop hq1 hver0 hxfr hcls hread hid hfl
    hkind hclass hn hs ht hlen1 hl1 hat1 hfol hb hf
  have hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L := {
    good := hg, decode := hd, qr_false := hqr, opcode_zero := hop, question_eq := hq1,
    opt_version_zero := hver0, not_xfr := hxfr, class_ok := hcls, read_ok := hread,
    id_eq := hid, flags_eq := hfl, kind_eq := hkind, class_eq := hclass,
    opt_none := hn, opt_some := hs, stage_ref := ht, qname_len := hlen1,
    stage_len_eq := hl1, qname_at := hat1, follow_ok := hfol, built := hb, all_from := hf
  }
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  obtain ⟨h12w, -⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  have hrc := G.rcode hc
  refine ⟨hrc, fun addresses => {
    fits := G.fits hc,
    send := ?_,
    rules := rrsetRules_of (G.ttls hc) (G.noDup hc) (G.answerSep hc) (G.authoritySep hc) ?_,
    aa := G.aa hc addresses,
    rrsets := G.rrsets hc addresses,
    addrs := G.addrs hc addresses,
    zones := G.zones hc addresses,
    extraNotGlue := G.extraNotGlue hc,
    extraSep := G.extraSep hc,
    auth := G.auth hc,
    glue := G.glue hc,
    loop := G.loop hc }⟩
  · exact DnsResponderLookupSend.senderRules_built MI hg query h12 Q hid hfl config.udp_payload rp1 hrc q L hf
  · exact DnsResponderLookupSend.noSoaAdditional_built config.udp_payload Q rp1 q L hf

/-- The DNS responder's whole runs meet the RFCs (`MeetsRfc`) given the
groups of `ContentOk` (`DoneGroups`). -/
theorem responder_meets_rfc_of_groups (MI : responder.Memory M Z R B O S X) (G : DoneGroups MI) :
    MeetsRfc MI :=
  responder_meets_rfc_of_content MI (doneContent_of_groups MI G)

end DnsResponderLookupContent

#print axioms DnsResponderLookupContent.doneContent_of_groups
#print axioms DnsResponderLookupContent.responder_meets_rfc_of_groups
