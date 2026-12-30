import Dns.Spec.ProtoSpec

section

/-!
# The data that a DNS server may use

A zone may hold data at or below one of its cuts. RFC 2181 section 6.1 says
which of it a server uses (`ZoneCutDataIgnored`), and RFC 1034 section 4.3.2
step 6 that the additional section holds nothing else (`AdditionalLocal`).
-/

namespace Dns

/- RFC text (verbatim):
RFC 2181 6.1:
  Other than the DNSSEC cases mentioned immediately below, servers
  should ignore data other than NS records, and necessary A records to
  locate the servers listed in the NS records, that may happen to be
  configured in a zone at a zone cut.

RFC 2181 5.4.1:
  "Glue" above includes any record in a zone file that is not properly
  part of that zone, including nameserver records of delegated sub-
  zones (NS records), address records that accompany those NS records
  (A, AAAA, etc), and any other stray data that might appear.
-/
/- RFC text (verbatim):
RFC 4035 2.6:
  DNSSEC introduced two new RR types that are unusual in that they can
  appear at the parental side of a zone cut.  At the parental side of a
  zone cut (that is, at a delegation point), NSEC RRs are REQUIRED at
  the owner name.  A DS RR could also be present if the zone being
  delegated is signed and seeks to have a chain of authentication to
  the parent zone.  This is an exception to the original DNS
  specification ([RFC1034]), which states that only NS RRsets could
  appear at the parental side of a zone cut.

  This specification updates the original DNS specification to allow
  NSEC and DS RR types at the parent side of a zone cut.  These RRsets
  are authoritative for the parent when they appear at the parent side
  of a zone cut.

RFC 4035 2.2:
  For each authoritative RRset in a signed zone, there MUST be at least
  one RRSIG record that meets the following requirements:

RFC 4035 2.2:
  The NS RRset that appears at the zone apex name MUST be signed, but
  the NS RRsets that appear at delegation points (that is, the NS
  RRsets in the parent zone that delegate the name to the child zone's
  name servers) MUST NOT be signed.  Glue address RRsets associated
  with delegations MUST NOT be signed.
-/
/-- RFC 2181 6.1 and 6.2: the data configured in zone `z` at or below one of
its cuts that a server may use. 6.1: "Other than the DNSSEC cases mentioned
immediately below, servers should ignore data other than NS records, and
necessary A records to locate the servers listed in the NS records, that may
happen to be configured in a zone at a zone cut." The DNSSEC cases of 6.2
are the KEY (25) and SIG (24) records at the cut, and NXT (30), which may
differ between parent and child. The address records that locate a server
are A and AAAA (RFC 2181 5.4.1 names "address records that accompany those NS records
(A, AAAA, etc)" as glue, and RFC 3596 adds AAAA) for the target of an NS
record at the cut. -/
def CutDataUsable (z : Zone) (configured : List RR) (r : RR) : Prop :=
  (∃ c ∈ z.cuts, Name.Equiv r.name c ∧
    (r.type.val = RRType.ns ∨ r.type.val = 24 ∨ r.type.val = 25 ∨ r.type.val = 30 ∨
      -- RFC 4035 2.6: NSEC (47) and DS (43) at the parent side of a cut
      -- "are authoritative for the parent" (RFC 4035 2.6), and RFC 4035 2.2 signs every
      -- authoritative RRset, so their RRSIGs (46) too; not the delegation
      -- NS RRset, which "MUST NOT be signed" (RFC 4035 2.2).
      r.type.val = 47 ∨ r.type.val = 43 ∨
      (r.type.val = 46 ∧ (r.covered = some [0, 47] ∨ r.covered = some [0, 43])))) ∨
  ((r.type.val = RRType.a ∨ r.type.val = RRType.aaaa) ∧
    ∃ ns ∈ configured, ∃ n, ns.rdata = .ns n ∧ (∃ c ∈ z.cuts, Name.Equiv ns.name c) ∧
      Name.Equiv r.name n ∧ ns.rclass = r.rclass)

/- RFC text (verbatim):
RFC 2181 6:
  The DNS tree is divided into "zones", which are collections of
  domains that are treated as a unit for certain management purposes.
  Zones are delimited by "zone cuts".  Each zone cut separates a
  "child" zone (below the cut) from a "parent" zone (above the cut).
  The domain name that appears at the top of a zone (just below the cut
  that separates the zone from its parent) is called the zone's
  "origin".  The name of the zone is the same as the name of the domain
  at the zone's origin.  Each zone comprises that subset of the DNS
  tree that is at or below the zone's origin, and that is above the
  cuts that separate the zone from its children (if any).  The
  existence of a zone cut is indicated in the parent zone by the
  existence of NS records specifying the origin of the child zone.  A
  child zone does not contain any explicit reference to its parent.

RFC 2181 6.1:
  The authoritative servers for a zone are enumerated in the NS records
  for the origin of the zone, which, along with a Start of Authority
  (SOA) record are the mandatory records in every zone.  Such a server
  is authoritative for all resource records in a zone that are not in
  another zone.  The NS records that indicate a zone cut are the
  property of the child zone created, as are any other records for the
  origin of that child zone, or any sub-domains of it.  A server for a
  zone should not return authoritative answers for queries related to
  names in another zone, which includes the NS, and perhaps A, records
  at a zone cut, unless it also happens to be a server for the other
  zone.

  Other than the DNSSEC cases mentioned immediately below, servers
  should ignore data other than NS records, and necessary A records to
  locate the servers listed in the NS records, that may happen to be
  configured in a zone at a zone cut.

RFC 2181 6.2:
  The DNS security mechanisms [RFC2065] complicate this somewhat, as
  some of the new resource record types added are very unusual when
  compared with other DNS RRs.  In particular the NXT ("next") RR type
  contains information about which names exist in a zone, and hence
  which do not, and thus must necessarily relate to the zone in which
  it exists.  The same domain name may have different NXT records in
  the parent zone and the child zone, and both are valid, and are not
  an RRSet.  See also section 5.3.2.

  Since NXT records are intended to be automatically generated, rather
  than configured by DNS operators, servers may, but are not required
  to, retain all differing NXT records they receive regardless of the
  rules in section 5.4.

  For a secure parent zone to securely indicate that a subzone is
  insecure, DNSSEC requires that a KEY RR indicating that the subzone
  is insecure, and the parent zone's authenticating SIG RR(s) be
  present in the parent zone, as they by definition cannot be in the
  subzone.  Where a subzone is secure, the KEY and SIG records will be
  present, and authoritative, in that zone, but should also always be
  present in the parent zone (if secure).

  Note that in none of these cases should a server for the parent zone,
  not also being a server for the subzone, set the AA bit in any
  response for a label at a zone cut.
-/
/-- RFC 2181 6.1: the data `configured` in zone `z` that the server may use:
everything not at or below a cut, and at or below a cut only
`CutDataUsable`. -/
def ZoneDataUsable (z : Zone) (configured : List RR) (r : RR) : Prop :=
  (∀ c ∈ z.cuts, ¬ Name.AtOrBelow r.name c) ∨ CutDataUsable z configured r

/-- RFC 2181 6.1 (a requirement, RFC 2181 3): of the data `configured` in
zone `z`, the server may use as a source exactly `eligible`
(`ZoneDataUsable`). -/
def ZoneCutDataIgnored (z : Zone) (configured eligible : List RR) : Prop :=
  (∀ r ∈ eligible, r ∈ configured) ∧
  ∀ r ∈ configured, (r ∈ eligible ↔ ZoneDataUsable z configured r)

/-- RFC 2181 6.1 for a server of `zones` (each with its class and configured
data) that holds the data `held`: the data it may use. That is each record a
zone configures and may use (`ZoneDataUsable`), and each record held that no
zone configures. -/
def UsableData (zones : List (Zone × Fin (2 ^ 16) × List RR)) (held : List RR) (r : RR) : Prop :=
  r ∈ held ∧ ((∃ z ∈ zones, r ∈ z.2.2) → ∃ z ∈ zones, r ∈ z.2.2 ∧ ZoneDataUsable z.1 z.2.2 r)

/- RFC text (verbatim):
RFC 1034 4.3.2:
     6. Using local data only, attempt to add other RRs which may be
        useful to the additional section of the query.  Exit.
-/
/-- RFC 1034 4.3.2 step 6: "Using local data only, attempt to add other RRs
which may be useful to the additional section of the query." Every record in
the additional section of the response `full` is one of the data `available`
to the server (`UsableData`: RFC 2181 6.1 has it ignore the rest), but for the
OPT, TSIG and SIG(0) records, which hold no DNS data. -/
def AdditionalLocal (available : RR → Prop) (full : Message) : Prop :=
  ∀ r ∈ full.additionalRRs, isTsigOrSig0 (.rr r) = false → ∃ a, available a ∧ SameRR r a

end Dns

end
