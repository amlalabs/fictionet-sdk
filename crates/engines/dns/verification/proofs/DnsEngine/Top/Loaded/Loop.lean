import DnsEngine.Top.Loaded.Given

/-! # A query that leads into a loop

"CNAME chains should be followed and CNAME loops signalled as an error" (RFC 1034, section 3.6.2). Whether a query leads into a loop is said
here from the records that the server holds, and not from a reply: a loop can be longer than the room that a reply has, and then the reply does not
show it. -/

open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- The server `p` holds an alias of `n`, and it leads to `target`: a CNAME of `n`, or of the wildcard that covers it, or the one that a DNAME
above `n` gives it (`InAnswer`). "If the data at the node is a CNAME, and QTYPE doesn't match CNAME, copy the CNAME RR into the answer section
of the response, change QNAME to the canonical name in the CNAME RR, and go back to step 1" (RFC 1034, section 4.3.2). The server does not go on
when `n` has records of the TYPE that the query asks for next to the CNAME, such as its RRSIG. -/
structure LeadsOn (p : Dns.Run.Responder) (q : Dns.Message) (qn : Dns.Question) (n target : Dns.Name) : Prop where
  held : ∃ z, SpeaksFor p.zones q qn z n ∧
    (∃ x, InAnswer qn z n x ∧ x.type.val = Dns.RRType.cname ∧ x.rdata = .cname target) ∧
    ∀ x, InAnswer qn z n x → Dns.Name.Equiv x.name n → x.type ≠ qn.qtype
  /-- A query for CNAME, or for ANY, is answered with the alias itself. -/
  notCname : qn.qtype.val ≠ Dns.RRType.cname
  notAny : qn.qtype.val ≠ Dns.RRType.any

/-- The aliases that start at the name in the query come back to a name where they have been. -/
def LeadsIntoLoop (p : Dns.Run.Responder) (q : Dns.Message) : Prop :=
  ∃ qn ∈ q.question, ∃ n again, Relation.ReflTransGen (LeadsOn p q qn) qn.qname n ∧ Relation.TransGen (LeadsOn p q qn) n again ∧
    Dns.Name.Equiv again n

/-- A loop needs an alias at the name in the query. -/
theorem LeadsIntoLoop.first {p : Dns.Run.Responder} {q : Dns.Message} (loop : LeadsIntoLoop p q) :
    ∃ qn ∈ q.question, ∃ target, LeadsOn p q qn qn.qname target := by
  obtain ⟨qn, isQuestion, n, again, toLoop, around, -⟩ := loop
  obtain ⟨target, first, -⟩ := Relation.TransGen.head'_iff.mp (around.trans_right toLoop)
  exact ⟨qn, isQuestion, target, first⟩

/-- Zones with no CNAME and no DNAME have no loop. -/
theorem no_loop {p : Dns.Run.Responder} {q : Dns.Message}
    (none_ : ∀ z ∈ p.zones, ∀ r ∈ z.2.2, r.type.val ≠ Dns.RRType.cname ∧ r.type.val ≠ 39) : ¬ LeadsIntoLoop p q := fun loop => by
  obtain ⟨_, -, _, ⟨z, speaks, ⟨x, said, type, -⟩, -⟩, -, -⟩ := loop.first
  have types {r : Dns.RR} (mem : r ∈ z.2.2) := none_ z speaks.isZone r mem
  cases said with
  | own mem => exact (types mem).1 type
  | wildcard mem _ _ _ copy => exact (types mem).1 (by rw [copy] at type; exact type)
  | dname mem isDname => exact (types mem).2 isDname
  | synthesized mem made => exact (types mem).2 made.1

end DnsLoaded
