import DnsEngine.Lemmas.Responder.Lookup.RRSets
import DnsEngine.Lemmas.Responder.MessageFields

/-! # `DoneContent` from its groups, and the responder's runs

`DoneContent` asks every complete answer of the zone lookup to meet
`ContentOk`. This file puts it together from the groups of rules
(`DoneGroups`), each stated for the same complete answer
(`DoneGiven`: the premises of `DoneContent`). The sender rules (RFC 2181 8,
RFC 1035 3.2.3, RFC 6891 6.1.1) and "no SOA in the additional section" (RFC
2181 7.1) are proved here from `AllFrom`; every other group is a field.

* `doneContent_of_groups`: `DoneGroups MI → DoneContent MI`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt DnsResponderLookupDone
open DnsResponderEchoed (echoReply)
open DnsResponderLookup (staged0)

namespace DnsResponderLookupContent

variable {M Z R B O S X : Type}

/-- The groups of `ContentOk` other than the sender rules and RFC 2181 7.1,
each for every complete answer (`DoneGiven`), and the RCODE bound. The
fields:
* `rcode`: the RCODEs the lookup gives (NOERROR, NXDOMAIN, REFUSED, YXDOMAIN).
* `fits`: `Dns.Wire.MessageFits` of the full reply.
* `ttls`, `noDup`, `answerSep`, `authoritySep`: the first four conjuncts of
  `Dns.ResponseRRSetRules` (RFC 2181 5.2, 5, 5.5).
* `aa`, `rrsets`, `addrs`, `zones`, `extraNotGlue`, `extraSep`, `auth`,
  `glue`, `loop`, `tells`: the `ContentOk` fields of those names. -/
structure DoneGroups (MI : responder.Memory M Z R B O S X) : Prop where
  rcode : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L → rp1.rcode.val ≤ 6
  fits : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      Dns.Wire.MessageFits (fullOf config.udp_payload Q rp1 q L)
  ttls : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).records, ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).records,
        Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw
  noDup : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      (fullOf config.udp_payload Q rp1 q L).records.Pairwise (fun a b => ¬ Dns.SameRR a b)
  answerSep : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).answer,
        ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).authority ++
          (fullOf config.udp_payload Q rp1 q L).additionalRRs, ¬ Dns.SameRRSet a b
  authoritySep : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).authority,
        ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).additionalRRs, ¬ Dns.SameRRSet a b
  aa : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L → ∀ addresses,
      Dns.AaOnlyForServedZones
        (((respOf config addresses).withData (dataOf MI s)).zones.map fun z => (z.1, z.2.1))
        (fullOf config.udp_payload Q rp1 q L)
  rrsets : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L → ∀ addresses,
      Dns.AnswerRRSetsComplete ((respOf config addresses).withData (dataOf MI s)).held m
        (fullOf config.udp_payload Q rp1 q L)
  addrs : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      Dns.AdditionalAddresses (Dns.UsableData (dataOf MI s).zones (dataOf MI s).held) (fullOf config.udp_payload Q rp1 q L) ∧
        Dns.AdditionalLocal (Dns.UsableData (dataOf MI s).zones (dataOf MI s).held) (fullOf config.udp_payload Q rp1 q L)
  zones : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L → ∀ addresses,
      ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
        Dns.Run.ServedZoneRules ((respOf config addresses).withData (dataOf MI s)).zones m
          (fullOf config.udp_payload Q rp1 q L) z (DnsEffect.Responder.Resolve.isOne any)
  extraNotGlue : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ r ∈ L.ex, ¬ Dns.InDomainGlue m (fullOf config.udp_payload Q rp1 q L) r
  extraSep : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ r ∈ L.ex, ∀ x ∈ L.an ++ L.ns ++ L.gl, ¬ Dns.SameRRSet x r
  auth : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ r ∈ L.ns, Dns.AuthorityRequired m (fullOf config.udp_payload Q rp1 q L) r
  glue : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ r ∈ L.gl, Dns.InDomainGlue m (fullOf config.udp_payload Q rp1 q L) r
  rcodeFits : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      Dns.CnameLoopSignalledRecommended m (fullOf config.udp_payload Q rp1 q L) ∧
        Dns.Run.RcodeOfLastName (dataOf MI s).zones (dataOf MI s).blocked m (fullOf config.udp_payload Q rp1 q L)
  tells : ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L → ∀ addresses,
      OnlyTells ((respOf config addresses).withData (dataOf MI s)) m (fullOf config.udp_payload Q rp1 q L)

/-- `DoneContent` from its groups: the sender rules from `AllFrom` and the
RCODE bound (`DnsResponderLookupSend.senderRules_built`), no SOA in the
additional section from `AllFrom` (`noSoaAdditional_built`), the rest from
`DoneGroups`. -/
theorem doneContent_of_groups (MI : responder.Memory M Z R B O S X) (G : DoneGroups MI) :
    DoneContent MI := by
  intro config s any query ask m q Q asked t len1 s1 self1 rp1 L hc
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hc.decode
  obtain ⟨h12w, -⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  have hrc := G.rcode hc
  refine ⟨hrc, fun addresses => {
    fits := G.fits hc,
    send := ?_,
    rules := DnsResponderSpec.responseRRSetRules_iff.mpr
      { ttls := G.ttls hc, no_dup := G.noDup hc, answer_sep := G.answerSep hc,
        authority_sep := G.authoritySep hc, no_soa := ?_ },
    aa := G.aa hc addresses,
    rrsets := G.rrsets hc addresses,
    addrs := G.addrs hc,
    zones := G.zones hc addresses,
    extraNotGlue := G.extraNotGlue hc,
    extraSep := G.extraSep hc,
    auth := G.auth hc,
    glue := G.glue hc,
    loop := (G.rcodeFits hc).1,
    lastName := (G.rcodeFits hc).2,
    tells := G.tells hc addresses }⟩
  · exact DnsResponderLookupSend.senderRules_built MI hc.good query h12 Q hc.id_eq hc.flags_eq config.udp_payload rp1 hrc q L hc.all_from
  · exact DnsResponderLookupSend.noSoaAdditional_built config.udp_payload Q rp1 q L hc.all_from

end DnsResponderLookupContent

