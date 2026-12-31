import DnsEngine.Lemmas.Responder.Lookup.Full.Asks

/-! # The way from one name to the next

A lookup that goes on from the name `n` has put the alias of `n` in the answer, and that alias leads to the next name (`leads_to_next`). -/

open fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupChain

set_option autoImplicit false

namespace DnsResponderFull

variable {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {n m target : Dns.Name}

/-- The zone that speaks for `n` has an alias of it that is followed, and it leads to `target`. -/
def LeadsTo (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (n target : Dns.Name) : Prop :=
  ∃ z x, SpeaksFor zones q qn z n ∧ Followed qn z n x ∧ x.rdata = .cname target

theorem Followed.congr {z : HeldZone} {x : Dns.RR} (is : Followed qn z n x) (same : Dns.Name.Equiv n m) : Followed qn z m x :=
  { is with
    said := InAnswer.congr is.said same
    alone := fun y said owner => is.alone y (InAnswer.congr said same.symm) (owner.trans same.symm) }

theorem LeadsTo.congr (leads : LeadsTo zones q qn n target) (same : Dns.Name.Equiv n m) : LeadsTo zones q qn m target :=
  let ⟨z, x, speaks, is, rdata⟩ := leads
  ⟨z, x, SpeaksFor.congr speaks same, is.congr same, rdata⟩

/-- A CNAME goes in the answer for `n` because it is the alias of `n`, unless the query asks for it. -/
theorem Asked.followed {any : responder.write.AnyAnswer} {z : HeldZone} {x : Dns.RR} (rules : ZoneRules z.1 z.2.1 z.2.2) (asked : Asked any qn z n x)
    (type : x.type.val = Dns.RRType.cname) (notCname : qn.qtype.val ≠ Dns.RRType.cname) (notAny : qn.qtype.val ≠ Dns.RRType.any) :
    Followed qn z n x := by
  cases asked with
  | «alias» is => exact is
  | row _ _ _ selects => exact (not_selects_cname notCname notAny type selects).elim
  | dname _ isDname => exact absurd (type.symm.trans isDname) (by decide)
  | synthesized mem made owner ttlRaw =>
    refine ⟨.synthesized mem made owner ttlRaw, type, notCname, notAny, fun y said atName is => ?_⟩
    obtain ⟨absent, redirected⟩ := made_absent rules mem made owner
    cases said with
    | own mem => exact absent (exists_of_owner rules mem atName)
    | wildcard _ covers => exact covered_no_dname rules covers redirected
    | dname _ _ _ other => exact other atName.symm
    | synthesized _ made => exact notCname (is ▸ made.2.1)

/-- The lookup comes to the name `n`. -/
def Reaches (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (n : Dns.Name) : Prop :=
  ∃ here, Relation.ReflTransGen (LeadsTo zones q qn) qn.qname here ∧ Dns.Name.Equiv here n

/-- What goes in the answers for all the names that the lookup comes to. The other sections are left open. -/
def askedFor (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (any : responder.write.AnyAnswer) : Demand where
  before := []
  answer x := ∃ n z, Reaches zones q qn n ∧ SpeaksFor zones q qn z n ∧ Asked any qn z n x
  authority _ := True
  additional _ _ := True
  tried := False

theorem Reaches.asks {any : responder.write.AnyAnswer} (reaches : Reaches zones q qn n) (use : Dns.RR → Prop) :
    Asks (askedFor zones q qn any) zones use q qn any n where
  answer z speaks _ asked := ⟨n, z, reaches, speaks, asked⟩
  soa _ _ _ _ _ _ _ := trivial
  referral _ _ _ _ _ _ _ := trivial
  addresses _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  tried := False.elim

/-- The names that a lookup has followed are not the same, and it has a CNAME in the answer for each of them. -/
theorem followed_few {visited : List Dns.Name} {answer : List Dns.RR} (path : FollowedChain qn visited answer n) :
    visited.length ≤ answer.length := by
  obtain ⟨chain, path⟩ := path
  rw [← path.visits.length_eq]
  exact (List.Nodup.subperm (path.owners_apart.imp fun {a b} other (is : a = b) => other (is ▸ eqv_refl _)) path.in_answer).length_le

/-- The CNAME that led a lookup on from the name `n`. -/
theorem last_edge {visited : List Dns.Name} {answer : List Dns.RR} (path : FollowedChain qn (visited ++ [n]) answer m) :
    ∃ x ∈ answer, x.type.val = Dns.RRType.cname ∧ Dns.Name.Equiv x.name n ∧ ∃ target, x.rdata = .cname target ∧ Dns.Name.Equiv target m := by
  obtain ⟨chain, path⟩ := path
  obtain rfl | ⟨before, last, target, rfl, rdata, leads⟩ := path.ends_at
  · simpa using path.visits.length_eq
  have visits := List.rel_reverse path.visits
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.forall₂_cons] at visits
  have mem : last ∈ before ++ [last] := by simp
  exact ⟨last, path.in_answer last mem, Dns.Run.cnameChainFrom_cname (by simpa using path.extends_chain [] trivial) last mem, visits.1, target,
    rdata, leads⟩

/-- The CNAME that leads a lookup on is the alias of the name where it was. -/
theorem leads_to_next {any : responder.write.AnyAnswer} {visited : List Dns.Name} {answer : List Dns.RR}
    (rules : ∀ z ∈ zones, ZoneRules z.1 z.2.1 z.2.2) (path : FollowedChain qn (visited ++ [n]) answer m)
    (asked : ∀ x ∈ answer, (askedFor zones q qn any).answer x)
    (notCname : qn.qtype.val ≠ Dns.RRType.cname) (notAny : qn.qtype.val ≠ Dns.RRType.any) :
    ∃ target, LeadsTo zones q qn n target ∧ Dns.Name.Equiv target m := by
  obtain ⟨x, mem, type, owner, target, rdata, leads⟩ := last_edge path
  obtain ⟨_, z, -, speaks, asked⟩ := asked x mem
  have is := asked.followed (rules z speaks.isZone) type notCname notAny
  exact ⟨target, LeadsTo.congr ⟨z, x, speaks, is, rdata⟩ ((followed_owner is).symm.trans owner), leads⟩

/-- The way of a lookup that has followed the names `visited` and has come to `n`. -/
def Way (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (visited : List Dns.Name) (n : Dns.Name) : Prop :=
  ∃ here, Relation.ReflTransGen (LeadsTo zones q qn) qn.qname here ∧ Dns.Name.Equiv here n ∧
    ∀ v ∈ visited, ∃ seen, Dns.Name.Equiv seen v ∧ Relation.ReflTransGen (LeadsTo zones q qn) qn.qname seen ∧
      Relation.TransGen (LeadsTo zones q qn) seen here

theorem Way.start : Way zones q qn [] qn.qname := ⟨_, .refl, eqv_refl _, nofun⟩

theorem Way.reaches {visited : List Dns.Name} (way : Way zones q qn visited n) : Reaches zones q qn n :=
  let ⟨here, leads, same, _⟩ := way
  ⟨here, leads, same⟩

theorem Way.next {visited : List Dns.Name} (way : Way zones q qn visited n) (leads : LeadsTo zones q qn n target)
    (same : Dns.Name.Equiv target m) : Way zones q qn (visited ++ [n]) m := by
  obtain ⟨here, toHere, isHere, seen⟩ := way
  have onward := leads.congr isHere.symm
  refine ⟨target, toHere.tail onward, same, fun v mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨v', same, toSeen, fromSeen⟩ := seen v mem
    exact ⟨v', same, toSeen, fromSeen.tail onward⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨here, isHere, toHere, .single onward⟩

/-- The way comes back to a name where it has been. -/
def Loops (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) : Prop :=
  ∃ n again, Relation.ReflTransGen (LeadsTo zones q qn) qn.qname n ∧ Relation.TransGen (LeadsTo zones q qn) n again ∧ Dns.Name.Equiv again n

theorem Way.loops {visited : List Dns.Name} (way : Way zones q qn visited n) {v : Dns.Name} (mem : v ∈ visited) (same : Dns.Name.Equiv v n) :
    Loops zones q qn := by
  obtain ⟨here, -, isHere, seen⟩ := way
  obtain ⟨v', isSeen, toSeen, around⟩ := seen v mem
  exact ⟨v', here, toSeen, around, isHere.trans (same.symm.trans isSeen.symm)⟩

end DnsResponderFull
