import Dns.Spec.Satisfiable

section

/-!
# The roles the first world leaves out, each played by an endpoint that works

`DnsSatisfiable` meets every rule at once with an authoritative server, a
stub resolver and a middlebox that passes DNS untouched. Three roles have no
player there, so their rules hold in it only because nothing does what they
govern. Here each is played, in the same `ex.` names:

1. A responder that does not implement EDNS (RFC 6891 7), at `192.0.2.3`.
   It answers a query with an OPT record with FORMERR and no OPT, a query
   with two OPT records the same way, and a query without OPT with the
   NXDOMAIN of the zone. Its run meets `NonEdnsResponderRunOk`; withholding
   the first reply breaks it (`plain_silent`).
2. A referral (RFC 1034 4.3.2 step 3b): the zone `ex.` delegates `sub.ex.`
   to `ns.sub.ex.`, with glue. A query for `www.sub.ex. A` gets the NS RRSet
   in the authority section and the glue address in the additional section,
   with AA clear. Every rule the first world states for its answers holds
   for it, and `ReferralTruncation` with it; dropping the NS RRSet breaks
   `ReferralTruncation` (`referral_needs_ns`).
3. An intelligent forwarder (RFC 6891 6.2.6) at `192.0.2.4`: it takes a
   client's query with EDNS payload 1232, asks the server its own query
   (new ID, its own OPT with payload 4096) as a separate transaction, and
   answers the client with its own OPT. `OptNotForwarded` and
   `ForwarderTransactions` hold for both hops; copying the client's OPT
   onward breaks the first (`copied_opt`), and one transaction for two
   different messages breaks the second (`one_transaction`).
-/

namespace Dns.Roles

open Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

/-! ## 1. A responder that does not implement EDNS -/

@[simp] def server3 : Endpoint := ⟨[192, 0, 2, 3], 53⟩

/-- Decodes with the profile RFC 3597 4 requires, vouches for nothing,
replies from its one address, and serves `ex.` (`configured`). -/
def plainResponder : Responder :=
  { opq := false
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [server3.addr]
    zones := [(zone, 1, configured)]
    held := configured
    recursionAvailable := false }

/-- `www.ex. A` with EDNS payload 1232. -/
@[simp] def qe : Message := ⟨hdr 30 false 0 false false 0, [wwwQ], [], [], [edns 1232]⟩
/-- FORMERR, the question echoed, no OPT record (RFC 6891 7). -/
@[simp] def re : Message := ⟨hdr 30 true 0 false false 1, [wwwQ], [], [], []⟩
/-- The reply to the two-OPT query `q3` of the first world: FORMERR, no OPT. -/
@[simp] def re3 : Message := ⟨hdr 3 true 0 false false 1, [wwwQ], [], [], []⟩

def t1 : Served := ⟨.udp, client 40200, server3, b qe, some (server3, client 40200, b re), false⟩
def t2 : Served := ⟨.udp, other, server3, b q3, some (server3, other, b re3), false⟩
def t3 : Served := ⟨.udp, client 40201, server3, b q2, some (server3, client 40201, b r2), false⟩

/-- The non-EDNS responder's run: three queries over UDP. -/
def plainRun : ResponderRun := ⟨[t1, t2, t3], []⟩

/-! ## 2. A referral -/

@[simp] def subExN : Name := nm ["sub", "ex"]
@[simp] def nsSubN : Name := nm ["ns", "sub", "ex"]
@[simp] def wwwSubN : Name := nm ["www", "sub", "ex"]

/-- The zone `ex.` with the cut `sub.ex.` (RFC 1034 4.2.1, RFC 2181 6). -/
@[simp] def zoneP : Zone := ⟨exN, [subExN]⟩

/-- The delegation's NS RRSet and its in-domain glue. -/
@[simp] def nsSubRR : RR := ⟨subExN, 2, 1, 3600, .ns nsSubN⟩
@[simp] def glueA : RR := ⟨nsSubN, 1, 1, 3600, .a 0xC0000235⟩

/-- The parent zone's data: SOA, apex NS and its address, the delegation
and its glue. -/
@[simp] def configuredP : List RR := [soaRR, ns1RR, nsA, nsSubRR, glueA]

@[simp] def server4 : Endpoint := ⟨[192, 0, 2, 5], 53⟩

@[simp] def wwwSubQ : Question := ⟨wwwSubN, 1, 1⟩
/-- `www.sub.ex. A`, below the cut. -/
@[simp] def qR : Message := ⟨hdr 50 false 0 false false 0, [wwwSubQ], [], [], []⟩
/-- The referral (RFC 1034 4.3.2 step 3b: "Copy the NS RRs for the subzone
into the authority section of the reply. Put whatever addresses are
available into the additional section"): NOERROR, AA clear, no answer. -/
@[simp] def rR : Message := ⟨hdr 50 true 0 false false 0, [wwwSubQ], [], [nsSubRR], [.rr glueA]⟩

/-- The server that holds the parent zone: profile and trust as the first
world's server, serving `zoneP` (`configuredP`). -/
def referralResponder : Responder :=
  { opq := true
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [server4.addr]
    zones := [(zoneP, 1, configuredP)]
    held := configuredP
    recursionAvailable := false }

def sR : Served := ⟨.udp, client 40400, server4, b qR, some (server4, client 40400, b rR), false⟩

/-! ## 3. An intelligent forwarder -/

@[simp] def fwd : Endpoint := ⟨[192, 0, 2, 4], 53⟩
@[simp] def fwdOut : Endpoint := ⟨[192, 0, 2, 4], 40300⟩

/-- The client's query to the forwarder, EDNS payload 1232. -/
@[simp] def qf : Message := ⟨hdr 40 false 0 false false 0, [wwwQ], [], [], [edns 1232]⟩
/-- The forwarder's own query to the server: a new ID and its own OPT,
payload 4096 (RFC 6891 6.2.6: a separate transaction). -/
@[simp] def qf' : Message := ⟨hdr 41 false 0 false false 0, [wwwQ], [], [], [edns 4096]⟩
/-- The server's answer to it. -/
@[simp] def rf' : Message := ⟨hdr 41 true 0 true false 0, [wwwQ], [wwwA], [], [edns 1232]⟩
/-- The forwarder's answer to the client: the server's data, AA clear (the
forwarder is not authoritative), its own OPT. -/
@[simp] def rf : Message := ⟨hdr 40 true 0 false false 0, [wwwQ], [wwwA], [], [edns 4096]⟩

/-- The forwarder as a responder to its client: decodes with the required
profile, vouches for nothing, replies from its one address, serves no zones,
and holds the forwarded `wwwA` record. -/
def fwdResponder : Responder :=
  { opq := false
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [fwd.addr]
    zones := []
    held := [wwwA]
    recursionAvailable := false }

/-- The client's transaction with the forwarder. -/
def f1 : Served := ⟨.udp, client 40300, fwd, b qf, some (fwd, client 40300, b rf), false⟩
/-- The forwarder's transaction with the server, which the first world's
server answers. -/
def f2 : Served := ⟨.udp, fwdOut, server, b qf', some (server, fwdOut, b rf'), false⟩

end Dns.Roles

end
