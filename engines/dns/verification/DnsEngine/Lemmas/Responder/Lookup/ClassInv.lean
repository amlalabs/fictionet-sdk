import DnsEngine.Lemmas.Responder.Lookup.Negative.Walk

/-! # AA only for the zones served (RFC 2181 6.1, RFC 1034 3.7.1)

`Dns.AaOnlyForServedZones`: with AA set, the question's name is in a zone
served here of the question's class (or at a cut of one, for a DS query,
RFC 4035 2.6), and so is every answer RR AA speaks for.

* `cwalk`: every RR of the answer section is of the question's class: each
  is a row of a zone of that class (`best_zone` picks only those), a copy of
  one with another owner (RFC 4592 3.3.1), or a CNAME made from a DNAME of
  one with its class (RFC 6672 3.1).
* `aa_first`: AA is set only by the first name's branch in a zone; there the
  zone contains the name, or for a DS query at a cut (RFC 4035 3.1.4.1) the
  zone above the cut has it as a cut and the answer holds DS RRs only. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupAa

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-- Every RR of `A` is of the question's class. -/
def OfClass (qn : Dns.Question) (A : List Dns.RR) : Prop := ∀ x ∈ A, x.rclass = qn.qclass

theorem ofClass_append {qn : Dns.Question} {A B : List Dns.RR} (hA : OfClass qn A) (hB : OfClass qn B) :
    OfClass qn (A ++ B) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hA x hx
  · exact hB x hx

theorem ofClass_single {qn : Dns.Question} {x : Dns.RR} (h : x.rclass = qn.qclass) : OfClass qn [x] := by
  intro y hy
  rw [List.mem_singleton] at hy
  subst hy
  exact h

section CWalk

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
  {qn : Dns.Question}

/-- What holds before each `one_name` call of the walk, for the answer
section's classes. -/
structure CInv (config : responder.Config) (held : List Dns.RR) (qn : Dns.Question) (A : List Dns.RR)
    (m : Dns.Name) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) :
    Prop where
  ainv : DnsResponderLookupNegative.AInv MI config held .Answer A s rp
  named : DnsResponderLookupNegative.NameIs MI s rp at_ len m
  rcode : rp.rcode = responder.write.NOERROR
  qtype : rp.qtype.val = qn.qtype.val
  qclass : rp.qclass.val = qn.qclass.val
  cl : OfClass qn A

/-- What the walk gives once the answer completes. -/
def COut (qn : Dns.Question) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  ∃ L, Built MI s' rp' L ∧ OfClass qn L.an

theorem cOut_of {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {A : List Dns.RR}
    {ph : responder.resolve.Part} (hI : DnsResponderLookupNegative.AInv MI config held ph A s' rp')
    (hA : OfClass qn A) : COut MI qn s' rp' := by
  have _hs1 := hI; obtain ⟨L, hR1⟩ := _hs1.rows; have hB := hR1.built; have hLA := hR1.an
  exact ⟨L, hB, by rw [hLA]; exact hA⟩

variable {MI} in
theorem CInv.head {A : List Dns.RR} {m : Dns.Name} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {at_ len : Usize} (hR : CInv MI config held qn A m s rp at_ len) (first : Bool) :
    DnsResponderLookupNegative.AInv MI config held .Answer A s { rp with aa := first || rp.aa } :=
  hR.ainv.head rp.rcode (first || rp.aa) rp.blocked


end CWalk

end DnsResponderLookupAa
