import DnsEngine.Lemmas.Responder.Lookup.Returns.Follow
import DnsEngine.Step.Responder.Lookup.Aa
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Step.Responder.Lookup.AbsentDone
import DnsEngine.Step.Responder.Lookup.AnswerNoDup
import DnsEngine.Step.Responder.Lookup.AuthWalk
import DnsEngine.Step.Responder.Lookup.Tells
import DnsEngine.Record.Responder.Owned

/-! # The DNS responder meets the RFCs

`DoneGroups` (DnsResponderLookupContent) from its proved fields, and with
it `MeetsRfc` for the responder.

* `done_zones`: `DoneGroups.zones` from `exact_group`, `ds_group`,
  `wildcard_group` and `negative_group`.
* `done_noDup`: `DoneGroups.noDup` (RFC 2181 5) from `done_noDup_of`, the
  within-section facts and `done_answerSep`.
* `responder_meets_rfc`: `MeetsRfc` for the responder, with `DoneGroups.auth`
  from `DnsResponderLookupAuthWalk.done_auth` and `glue` from it.
* `contracts`: what each call does, which `responder_meets_rfc` rests on.
* `owned_responder_meets_rfc`: the same for tables from an allocator. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
  DnsResponderLookupDone DnsResponderLookupContent
open DnsResponderEchoed (echoReply)
open DnsResponderLookup (staged0)

namespace DnsResponderLookupMeets


variable {M Z R B O S X : Type}

/-- `DoneGroups.zones`: every served zone's rules (`Dns.Run.ServedZoneRules`)
for every complete answer. -/
theorem done_zones (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L → ∀ addresses,
        ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
          Dns.Run.ServedZoneRules ((respOf config addresses).withData (dataOf MI s)).zones m
            (fullOf config.udp_payload Q rp1 q L) z (DnsResponderEchoed.isUdp on) := by
  intro config s on query ask m q Q asked t len1 s1 self1 rp1 L hc addresses z hz
  have hW := DnsResponderLookupAbsentDone.wildcard_group MI hlaw hc addresses z hz
  have hN := DnsResponderLookupAbsentDone.negative_group MI hlaw hc addresses z hz
  have hrc6 := DnsResponderLookupMisc.done_rcode MI hlaw hc
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  obtain ⟨h12w, -⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hfr := full_rcode config.udp_payload Q rp1 q L hid16 hrc6
  have haa := (hdr_facts query.val h12 Q.id.val Q.flags.val rp1.rcode.val rp1.aa hid hfl _ rfl).aa_eq
  have hfa : (fullOf config.udp_payload Q rp1 q L).header.aa = rp1.aa := haa
  have hfn : (fullOf config.udp_payload Q rp1 q L).authority = L.ns :=
    DnsResponderLookupMisc.full_authority config.udp_payload Q rp1 q L
  have hqcl : q.qclass.val ≠ Dns.RRClass.any := by
    intro h; apply hcls; right; rw [h]; decide
  have hz' : z ∈ (dataOf MI (staged0 s t)).zones := hz
  have E := DnsResponderLookupChain.exact_group MI hlaw m q hq1 hqcl ask hF I0 hrc0 hn0 hkind hclass hb
    (fullOf config.udp_payload Q rp1 q L) rfl hfr hfa z hz'
  have D := DnsResponderLookupChain.ds_group MI hlaw m q hq1 ask hF I0 hrc0 hn0 hkind hclass hb
    (fullOf config.udp_payload Q rp1 q L) rfl hfn hfr hfa z hz'
  have hany : DnsResponderLookupAbsent.isFirst (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).any =
      (DnsResponderEchoed.isUdp on) := by cases on <;> rfl
  rw [hany] at E
  refine ⟨E.1, DnsResponderLookupChain.zoneWildcardRules_of_parts' _ _ _ _ _ _ (DnsResponderEchoed.isUdp on)
    (fun qn hqn hcl n han hzc => (E.2 qn hqn hcl n han hzc).1)
    (fun qn hqn hcl n han hzc => hW qn hqn hcl n han hzc.1)
    (fun qn hqn hcl n han hzc => (E.2 qn hqn hcl n han hzc).2), hN, D⟩

/-- `DoneGroups.noDup` (RFC 2181 5) given no two copies within the answer
section: the authority, glue and other address sections from
`DnsResponderLookupNoDup.done_tail`, the answer apart from the authority
section from `done_answerSep`. -/
theorem done_noDup (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (han : AnswerNoDup MI) :
    ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L →
        (fullOf config.udp_payload Q rp1 q L).records.Pairwise (fun a b => ¬ Dns.SameRR a b) := by
  intro config s on query ask m q Q asked t len1 s1 self1 rp1 L hc
  obtain ⟨hns, hgl, hex⟩ := DnsResponderLookupNoDup.done_tail MI hlaw hc
  exact DnsResponderLookupSets.done_noDup_of MI hlaw hc (han hc) hns hgl hex fun a ha b hb =>
    DnsResponderLookupMisc.done_answerSep MI hlaw hc a ha b
      (List.mem_append_left _ (by rw [DnsResponderLookupMisc.full_authority]; exact hb))

/-- `DoneGroups.glue` (RFC 9471 3.1) given `DoneGroups.auth`: outside a
referral there is no glue; in a referral each glue address is the target of
a cut's NS RR at or below the cut's owner (`RefAddr .Glue`), and that NS RR
is required. -/
theorem done_glue_of_auth (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {on : responder.Transport}
    {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L)
    (hauth : ∀ r ∈ L.ns, Dns.AuthorityRequired m (fullOf config.udp_payload Q rp1 q L) r) :
    ∀ r ∈ L.gl, Dns.InDomainGlue m (fullOf config.udp_payload Q rp1 q L) r := by
  intro y hy
  rcases (DnsResponderLookupMisc.done_shape MI hlaw hc).1 with ⟨-, hg, -⟩ | ⟨hg, -, -⟩ | ⟨on, hR⟩
  · rw [hg] at hy; cases hy
  · rw [hg] at hy; cases hy
  · obtain ⟨ns, t, hrn⟩ := (hR.glue y hy).ns
    exact DnsResponderSpec.inDomainGlue_iff.mpr
      { addr := (hR.glue y hy).addr,
        ns := ⟨ns,
          { mem := hrn.mem, required := hauth ns hrn.mem, ns_type := hrn.nsType, rclass := hrn.sameClass,
            target := ⟨t, hrn.target, hrn.owned, hrn.glue rfl⟩ }⟩ }

/-- `DoneGroups.loop` (RFC 1034 3.6.2, `Dns.CnameLoopSignalledRecommended`):
a complete answer whose answer section holds a CNAME loop from a question
of QTYPE neither CNAME nor ANY is not NOERROR
(`DnsResponderLookupChain.loop_group`). -/
theorem done_loopSignalled (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L →
        Dns.CnameLoopSignalledRecommended m (fullOf config.udp_payload Q rp1 q L) := by
  intro config s on query ask m q Q asked t len1 s1 self1 rp1 L hc
  have hrc6 := DnsResponderLookupMisc.done_rcode MI hlaw hc
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hfr := full_rcode config.udp_payload Q rp1 q L hid16 hrc6
  intro qn hqn h5 h255 hloop
  rw [hq1, List.mem_singleton] at hqn
  subst hqn
  have hne := DnsResponderLookupChain.loop_group MI hlaw m qn hq1 ask hF I0 hrc0 hn0 hkind hclass hb h5 h255 hloop
  intro he
  apply hne
  apply UScalar.eq_of_val_eq
  rw [DnsResponderLookupChain.noerror_val, ← hfr, he]
  rfl

/-- `DoneGroups` from its proved fields. -/
theorem doneGroups (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    DoneGroups MI where
  rcode := DnsResponderLookupMisc.done_rcode MI hlaw
  fits := DnsResponderLookupMisc.done_fits MI hlaw
  ttls := DnsResponderLookupMisc.done_ttls MI hlaw
  noDup := done_noDup MI hlaw (DnsResponderLookupAnswerNoDup.done_answerNoDup MI hlaw)
  answerSep := DnsResponderLookupMisc.done_answerSep MI hlaw
  authoritySep := DnsResponderLookupMisc.done_authoritySep MI hlaw
  aa := DnsResponderLookupAa.done_aa MI hlaw
  rrsets := DnsResponderLookupSets.done_rrsets MI hlaw
  addrs := DnsResponderLookupSets.done_addrs MI hlaw
  zones := done_zones MI hlaw
  extraNotGlue := DnsResponderLookupMisc.done_extraNotGlue MI hlaw
  extraSep := DnsResponderLookupMisc.done_extraSep MI hlaw
  auth := DnsResponderLookupAuthWalk.done_auth MI hlaw
  glue := fun hc => done_glue_of_auth MI hlaw hc (DnsResponderLookupAuthWalk.done_auth MI hlaw hc)
  loop := done_loopSignalled MI hlaw
  tells := DnsResponderLookupTells.done_tells MI hlaw

/-- Every complete answer of the zone lookup says what it must. -/
theorem doneContent (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) : DoneContent MI :=
  doneContent_of_groups MI (doneGroups MI hlaw)

/-- The contracts of the responder's calls. -/
def contracts (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) : AnswerContracts MI :=
  DnsResponderLookupDone.contracts_of_content MI hlaw (DnsResponderLookupReturns.follows hlaw) (doneContent MI hlaw)

/-- The DNS responder meets the RFCs (`MeetsRfc`). -/
theorem responder_meets_rfc (MI : responder.Memory M Z R B O S X) : MeetsRfc MI := fun hlaw =>
  meets_rfc_of_answer (contracts MI hlaw) hlaw

/-- So does the responder with tables from an allocator, as `build` makes it:
these tables are lawful arenas. -/
theorem owned_responder_meets_rfc (A : Type) :
    let MI := responder.owned.Owned.Insts.Fictionet_engine_dnsResponderMemoryBlockZoneRowABlockRecordRowABlockBlockedRowABlockU8ABlockU8ABlockRecordA A
    DnsResponderArena.MemoryLawful MI ∧ MeetsRfc MI :=
  ⟨DnsResponderArena.owned_lawful A, responder_meets_rfc _⟩

end DnsResponderLookupMeets

