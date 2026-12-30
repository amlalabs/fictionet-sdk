import Dns.Witnesses.Fixtures

section

namespace Dns.BackoffWitnesses
open Dns.Run Dns.Resolver Dns.Satisfiable
theorem resend_at : resend.udpSendsAt server = [0, 1] := by decide +kernel

/-- And no lookup with that log meets `LookupOk`. -/
theorem resend_not_lookupOk : ¬ LookupOk requestor resend :=
  fun h => resend_rejected (lookupOk_backoff h)

end Dns.BackoffWitnesses

end

section

namespace Dns.DoNothing
open Dns.Run Dns.Resolver Dns.Satisfiable
/-- The world's server, silent for the query with EDNS version 1. -/
theorem silent_badVers : ¬ ServedOk responder { s4 with reply := none } :=
  served_needs_badVers
    ⟨(fun _ h => by cases h), fun _ => ⟨List.mem_singleton_self _, by decide⟩⟩
    decT_q4 rfl (o := ⟨1232, 0, 1, false, 0, []⟩) rfl (by decide) rfl

end Dns.DoNothing

end

section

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


/-! ## A reply to every query -/

/-- The world's server answers the `www.ex. A` query: `ServedOk` holds with
its reply. -/
theorem replied_standard : ServedOk Satisfiable.responder s1 := served_s1

/-- RFC 8906 1: withholding the reply to an ordinary standard query (`www.ex.
A`, one question, EDNS version 0, nothing the other rules single out) fails
`ServedOk`. -/
theorem silent_standard : ¬ ServedOk Satisfiable.responder { s1 with reply := none } := by
  intro h
  have hdir : DirectedToResponder Satisfiable.responder { s1 with reply := none } :=
    ⟨(fun _ hc => by cases hc), fun _ => ⟨List.mem_singleton_self _, by decide⟩⟩
  have := h.1 hdir (Or.inr ⟨by decide +kernel, by decide +kernel⟩)
  cases this

/-- RFC 8906 1: staying silent to a UDP query addressed to an address the
responder does not hold satisfies `ServedOk`. -/
theorem silent_udp_foreign_dst :
    ServedOk Satisfiable.responder { s1 with dst := server2, reply := none } :=
  ⟨fun h => absurd (h.2 rfl).1 (by decide),
    fun h => absurd (h.2 rfl).1 (by decide),
    fun h => absurd (h.2 rfl).1 (by decide),
    fun _ _ _ h => by cases h⟩

/-- RFC 1122 3.2.1.3 and 3.2.2: staying silent to a UDP query from a group
source address satisfies `ServedOk`. -/
theorem silent_udp_group_src :
    ServedOk Satisfiable.responder { s1 with src := ⟨[224, 0, 0, 1], 40000⟩, reply := none } :=
  ⟨fun h => absurd (h.2 rfl).2 (by decide),
    fun h => absurd (h.2 rfl).2 (by decide),
    fun h => absurd (h.2 rfl).2 (by decide),
    fun _ _ _ h => by cases h⟩

/-- RFC 8906 3.1.4: FORMERR to those octets fails `UndecodedReply`, which asks
for NOTIMP. -/
theorem formErr_opcode15 : ¬ UndecodedReply Satisfiable.responder opcode15 rFormErr15 := by
  intro h
  have hn := h.2 (by decide +kernel)
  have hrc := hn.2.2.2.2.2.2.2.1
  exact absurd hrc (by decide)

/-- RFC 1034 4.3.5, "The AXFR may cause an error, such as refused": REFUSED
meets `AxfrAnswerOk`. -/
theorem axfr_refused : AxfrAnswerOk qAxfr rAxfrRefused :=
  fun _ => Or.inl (by decide)

/-- RFC 1034 4.3.5, "The AXFR may cause an error, such as refused": REFUSED
with AA clear to an AXFR query for `gone.ex.` meets `ResponderFullOk`, though
the zone does not hold that name: the per-zone answer rules do not apply to a
refused transfer. -/
theorem transfer_refused_ok : ResponderFullOk Satisfiable.responder qXfrGone rXfrGone :=
  full_of_bare rfl rfl rfl rfl rfl rfl (by decide) rfl
    (fun _ _ _ hT _ => absurd ⟨⟨_, List.mem_singleton_self _, Or.inl rfl⟩, by decide, rfl⟩ hT) (rcodeOfLastName_of_not (by decide) (by decide))

/-- RFC 1035 4.1.1, RCODE 2: SERVFAIL with AA clear and no record to the A
query for `gone.ex.` meets `ResponderFullOk`. -/
theorem server_failure_ok : ResponderFullOk Satisfiable.responder qAGone rFailGone :=
  full_of_bare rfl rfl rfl rfl rfl rfl (by decide) rfl
    (fun _ _ _ _ hF => absurd ⟨by decide, rfl, rfl, rfl⟩ hF) (rcodeOfLastName_of_not (by decide) (by decide))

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
end BesideCname

end Dns.ResponderWitnesses

end
