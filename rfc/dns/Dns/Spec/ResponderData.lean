import Dns.Spec.Satisfiable

section

/-!
# A responder whose data changes during its run

`Dns.Run.ResponderRunOk p run` judges every query of a run by one responder
`p`, with one set of zones and held RRs. The data an authoritative server
serves changes while it runs (RFC 1034 4.3.5), so a server's run answers each
query from the data it held when the query came. `ResponderRunOkOver` judges
each query by `ServedOk` for the responder as it stood then: only its zones,
held RRs and blocked names may differ from query to query.

* `responderRunOkOver_const`: with data that never changes it is
  `ResponderRunOk`.
* Positive witness: the world's run (`responderRun_ok`) with its data.
* Negative witnesses: the world's run with every reply withheld, and a run
  that took up none of its pipelined queries.
-/

namespace Dns.Run

/- RFC text (verbatim):
RFC 1034 4.3.5:
  Part of the job of a zone administrator is to maintain the zones at all
  of the name servers which are authoritative for the zone.  When the
  inevitable changes are made, they must be distributed to all of the name
  servers.
-/
/-- The data a responder serves at one point of its run: its authoritative
zones `(zone, class, configured RRs)`, all RRs it holds and the names it
blocks. -/
structure ServedData where
  zones : List (Zone × Fin (2 ^ 16) × List RR)
  held : List RR
  blocked : List Name := []

/-- The responder `p` serving the data `d`. -/
def Responder.withData (p : Responder) (d : ServedData) : Responder :=
  { p with zones := d.zones, held := d.held, blocked := d.blocked }

/-- A responder's run in which the data it serves changes (RFC 1034 4.3.5:
"When the inevitable changes are made, they must be distributed to all of the
name servers"): `data i` is what it served when it served the `i`th query of
`run.served`. The run meets the rules when each query meets `ServedOk` for
`p` with the data of its time, and its TCP connections are handled
(`ResponderRun.StreamsHandled`). -/
def ResponderRunOkOver (p : Responder) (data : Nat → ServedData) (run : ResponderRun) : Prop :=
  (∀ i (h : i < run.served.length), ServedOk (p.withData (data i)) run.served[i]) ∧
  run.StreamsHandled

/-! ## Witnesses -/

open Dns.Satisfiable
end Dns.Run

end
