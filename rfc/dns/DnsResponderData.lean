import DnsDoNothing

/-!
# A responder whose data changes during its run

`Dns.Run.ResponderRunOk p run` judges every query of a run by one responder
`p`, with one set of zones and held RRs. The data an authoritative server
serves changes while it runs (RFC 1034 4.3.5), so a server's run answers each
query from the data it held when the query came. `ResponderRunOkOver` judges
each query by `ServedOk` for the responder as it stood then: only its zones
and held RRs may differ from query to query.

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
zones `(zone, class, configured RRs)` and all RRs it holds. -/
structure ServedData where
  zones : List (Zone × Fin (2 ^ 16) × List RR)
  held : List RR

/-- The responder `p` serving the data `d`. -/
def Responder.withData (p : Responder) (d : ServedData) : Responder :=
  { p with zones := d.zones, held := d.held }

/-- A responder's run in which the data it serves changes (RFC 1034 4.3.5:
"When the inevitable changes are made, they must be distributed to all of the
name servers"): `data i` is what it served when it served the `i`th query of
`run.served`. The run meets the rules when each query meets `ServedOk` for
`p` with the data of its time, and its TCP connections are handled
(`ResponderRun.StreamsHandled`). -/
def ResponderRunOkOver (p : Responder) (data : Nat → ServedData) (run : ResponderRun) : Prop :=
  (∀ i (h : i < run.served.length), ServedOk (p.withData (data i)) run.served[i]) ∧
  run.StreamsHandled

/-- With data that never changes, `ResponderRunOkOver` is `ResponderRunOk`. -/
theorem responderRunOkOver_const (p : Responder) (run : ResponderRun) :
    ResponderRunOkOver p (fun _ => ⟨p.zones, p.held⟩) run ↔ ResponderRunOk p run := by
  have hp : p.withData ⟨p.zones, p.held⟩ = p := by
    cases p; rfl
  unfold ResponderRunOkOver ResponderRunOk
  simp only [hp]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => ?_, h2⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact h1 i hi
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi => h1 _ (List.getElem_mem hi), h2⟩

/-! ## Witnesses -/

open Dns.Satisfiable

/-- The world's run, with the world's data at every query, meets
`ResponderRunOkOver`. -/
theorem world_over : ResponderRunOkOver responder (fun _ => ⟨responder.zones, responder.held⟩)
    responderRun :=
  (responderRunOkOver_const _ _).mpr responderRun_ok

/-- The world's run with every reply withheld fails `ResponderRunOkOver`
(RFC 8906 1 and RFC 6891 7, through `ServedOk`). -/
theorem silent_over :
    ¬ ResponderRunOkOver responder (fun _ => ⟨responder.zones, responder.held⟩)
      ⟨responderRun.served.map fun s => { s with reply := none }, responderRun.streams⟩ :=
  fun h => Dns.DoNothing.silent_run ((responderRunOkOver_const _ _).mp h)

/-- A run that took up none of the two pipelined queries on its TCP
connection fails `ResponderRunOkOver`, whatever data it served (RFC 7766
6.2.1.1). -/
theorem untaken_over (p : Responder) (data : Nat → ServedData) :
    ¬ ResponderRunOkOver p data ⟨[], [(1, Dns.Satisfiable.stream)]⟩ := by
  intro h
  refine Dns.DoNothing.untaken_pipeline p ⟨fun s hs => ?_, h.2⟩
  simp at hs

end Dns.Run
