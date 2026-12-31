import DnsEngine.Lemmas.Responder.Lookup.Chain.OneAlias
import DnsEngine.Lemmas.Responder.Lookup.Full.Due

/-! # What one name asks for

A lookup goes from name to name. `Asks` says that the records that go in the reply for the name `n` are demanded, in terms of the zones and not of
the server's rows. A name gets its records from its own zone, from the wildcard that covers it, or from the DNAME above it. The first two are alike,
and `Source` is what they have in common. -/

open Aeneas fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupNegative DnsResponderLookupChain

set_option autoImplicit false

namespace DnsResponderFull

/-- `x` is an alias of `n`, and it is followed: the query does not ask for the CNAME itself, and `n` has no RR of the QTYPE. -/
structure Followed (qn : Dns.Question) (z : HeldZone) (n : Dns.Name) (x : Dns.RR) : Prop where
  said : InAnswer qn z n x
  isCname : x.type.val = Dns.RRType.cname
  notCname : qn.qtype.val ≠ Dns.RRType.cname
  notAny : qn.qtype.val ≠ Dns.RRType.any
  alone : ∀ y, InAnswer qn z n y → Dns.Name.Equiv y.name n → y.type ≠ qn.qtype

/-- When one RRset answers ANY and its TYPE is chosen, `x` is of that TYPE, if the name has any. -/
def Chosen (any : responder.write.AnyAnswer) (qn : Dns.Question) (z : HeldZone) (n : Dns.Name) (x : Dns.RR) : Prop :=
  ∀ kind, qn.qtype.val = Dns.RRType.any → any = .One (some kind) →
    (∃ y, InAnswer qn z n y ∧ Dns.Name.Equiv y.name n ∧ y.type.val = kind.val) → x.type.val = kind.val

/-- The RR `x` goes in the answer for the name `n`. -/
inductive Asked (any : responder.write.AnyAnswer) (qn : Dns.Question) (z : HeldZone) (n : Dns.Name) (x : Dns.RR) : Prop
  | «alias» (is : Followed qn z n x)
  | row (said : InAnswer qn z n x) (owner : Dns.Name.Equiv x.name n) (ends : ∀ y, ¬ Followed qn z n y)
      (selects : Dns.QuestionSelectsType qn.qtype.val x.type.val) (chosen : Chosen any qn z n x)
  | dname (mem : x ∈ z.2.2) (type : x.type.val = 39) (below : Dns.Name.AtOrBelow n x.name) (other : ¬ Dns.Name.Equiv n x.name)
  | synthesized {dname : Dns.RR} (mem : dname ∈ z.2.2) (made : Dns.CnameSynthesizable dname x) (owner : Dns.Name.Equiv x.name n)
      (ttlRaw : x.ttlRaw = dname.ttlRaw)

theorem Asked.said {any : responder.write.AnyAnswer} {qn : Dns.Question} {z : HeldZone} {n : Dns.Name} {x : Dns.RR}
    (asked : Asked any qn z n x) : InAnswer qn z n x := by
  cases asked with
  | «alias» is => exact is.said
  | row said => exact said
  | dname mem type below other => exact .dname mem type below other
  | synthesized mem made owner ttlRaw => exact .synthesized mem made owner ttlRaw

/-- The zone `z` has no RR for the name `n`, and no DNAME above it. -/
structure Silent (qn : Dns.Question) (z : HeldZone) (n : Dns.Name) : Prop where
  nothing : ∀ x, InAnswer qn z n x → ¬ Dns.Name.Equiv x.name n
  noDname : ¬ z.1.DnameMatch z.2.1 z.2.2 n

/-- The query is for ANY, and the name `n` has a record of the TYPE `kind`. -/
structure HasType (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (n : Dns.Name) (kind : Std.U16) : Prop where
  asksAny : qn.qtype.val = Dns.RRType.any
  spoken : ∃ z, SpeaksFor zones q qn z n
  row : ∀ z, SpeaksFor zones q qn z n → ∃ x, InAnswer qn z n x ∧ Dns.Name.Equiv x.name n ∧ x.type.val = kind.val

/-- When the lookup tries a TYPE for ANY, the name `n` has a record of that TYPE. -/
def HasTried (any : responder.write.AnyAnswer) (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (n : Dns.Name) : Prop :=
  ∀ kind, any = .One (some kind) → HasType zones q qn n kind

/-- What the reply gets for the name `n` is demanded. -/
structure Asks (demand : Demand) (zones : List HeldZone) (use : Dns.RR → Prop) (q : Dns.Message) (qn : Dns.Question)
    (any : responder.write.AnyAnswer) (n : Dns.Name) : Prop where
  answer : ∀ z, SpeaksFor zones q qn z n → ∀ x, Asked any qn z n x → demand.answer x
  /-- The SOA is there when there is nothing else to say. -/
  soa : ∀ z, SpeaksFor zones q qn z n → Silent qn z n → ∀ y ∈ z.2.2, y.type.val = Dns.RRType.soa →
    Dns.Name.Equiv y.name z.1.origin → demand.authority y
  referral : ∀ z cut, LeftAt zones qn z cut n → ∀ y ∈ z.2.2, y.type.val = Dns.RRType.ns → Dns.Name.Equiv y.name cut → demand.authority y
  addresses : demand.Addresses use
  tried : demand.tried → HasTried any zones q qn n

/-- The zone has the name `n`, or a wildcard that covers it. -/
def Has (z : HeldZone) (n : Dns.Name) : Prop := z.1.NameExists z.2.1 z.2.2 n ∨ ∃ star, Dns.WildcardSource z.1 z.2.1 z.2.2 n star

/-- The records that answer for `n` are those of the name `source` in the zone `z`, as `put` writes them. -/
structure Source (qn : Dns.Question) (z : HeldZone) (n source : Dns.Name) (put : Dns.RR → Dns.RR) : Prop where
  type : ∀ y, (put y).type = y.type
  owner : ∀ y, Dns.Name.Equiv y.name source → Dns.Name.Equiv (put y).name n
  told : ∀ y ∈ z.2.2, Dns.Name.Equiv y.name source → Wanted qn y → InAnswer qn z n (put y)
  back : ∀ x, InAnswer qn z n x → Dns.Name.Equiv x.name n →
    ∃ y ∈ z.2.2, Dns.Name.Equiv y.name source ∧ x.type = y.type ∧ Wanted qn y ∧ Dns.SameRR (put y) x
  noDname : ¬ z.1.DnameMatch z.2.1 z.2.2 n

variable {qn : Dns.Question} {z : HeldZone} {n : Dns.Name} {x : Dns.RR}

theorem followed_owner (is : Followed qn z n x) : Dns.Name.Equiv x.name n := cname_owner is.said is.isCname

theorem exists_of_owner (rules : ZoneRules z.1 z.2.1 z.2.2) (mem : x ∈ z.2.2) (owner : Dns.Name.Equiv x.name n) : z.1.NameExists z.2.1 z.2.2 n :=
  ⟨x, mem, (rules.in_zone x mem).1, (rules.in_zone x mem).2, DnsResponderStore.below_of_eqv owner⟩

/-- A search that comes to the node `source` ends there: the query asks for a CNAME itself, or the node has none, or it has RRs of the QTYPE beside
it (RFC 1034, section 4.3.2, step 3a). -/
def Terminal (qn : Dns.Question) (z : HeldZone) (source : Dns.Name) : Prop :=
  qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
    (¬ ∃ c ∈ z.2.2, c.rclass = z.2.1 ∧ Dns.Name.Equiv c.name source ∧ c.type.val = Dns.RRType.cname) ∨
    Dns.BesideCnameAnswers z.2.1 z.2.2 qn.qtype.val source

/-- A name that the zone has is its own source. -/
theorem Source.own (rules : ZoneRules z.1 z.2.1 z.2.2) (exists_ : z.1.NameExists z.2.1 z.2.2 n) : Source qn z n n id where
  type _ := rfl
  owner _ owner := owner
  told _ mem owner wanted := .own mem owner wanted
  back x said owner := by
    cases said with
    | own mem _ wanted => exact ⟨x, mem, owner, rfl, wanted, DnsResponderStore.sameRR_refl x⟩
    | wildcard _ covers => exact absurd exists_ covers.2.1
    | dname _ _ _ other => exact absurd owner.symm other
    | synthesized mem made => exact absurd exists_ (made_absent rules mem made owner).1
  noDname := fun ⟨_, mem, _, type, _, below, other⟩ => redirected_absent rules.dname_rules mem type below other exists_

/-- The wildcard that covers a name is its source. -/
theorem Source.star (rules : ZoneRules z.1 z.2.1 z.2.2) {star : Dns.Name} (covers : Dns.WildcardSource z.1 z.2.1 z.2.2 n star) :
    Source qn z n star fun y => { y with «name» := n } where
  type _ := rfl
  owner _ _ := eqv_refl _
  told _ mem owner wanted := .wildcard mem covers owner (eqv_refl _) rfl wanted
  back x said owner := by
    cases said with
    | own mem => exact absurd (exists_of_owner rules mem owner) covers.2.1
    | wildcard mem covers' atStar _ copy wanted =>
      obtain rfl := wildcardSource_unique covers covers'
      exact ⟨_, mem, atStar, by rw [copy], by rw [copy] at wanted; exact wanted,
        by rw [copy]; exact sameRR_rename (DnsResponderStore.sameRR_refl _) owner.symm⟩
    | dname _ _ _ other => exact absurd owner.symm other
    | synthesized mem made => exact absurd (made_absent rules mem made owner).2 (covered_no_dname rules covers)
  noDname := covered_no_dname rules covers

/-- The CNAME of a name is followed, unless the query asks for it or for RRs that are beside it. -/
theorem Source.followed (rules : ZoneRules z.1 z.2.1 z.2.2) {source : Dns.Name} {put : Dns.RR → Dns.RR} (src : Source qn z n source put) {c : Dns.RR}
    (held : c ∈ z.2.2) (owner : Dns.Name.Equiv c.name source) (type : c.type.val = Dns.RRType.cname) (notCname : qn.qtype.val ≠ Dns.RRType.cname)
    (notAny : qn.qtype.val ≠ Dns.RRType.any) (notBeside : ¬ Dns.BesideCnameAnswers z.2.1 z.2.2 qn.qtype.val source) : Followed qn z n (put c) := by
  refine ⟨src.told c held owner (.inr type), by rw [src.type]; exact type, notCname, notAny, fun y said named is => ?_⟩
  obtain ⟨r, held', atSource, same, -⟩ := src.back y said named
  have isType : r.type.val = qn.qtype.val := by rw [← same, is]
  have beside := rules.cname_exclusive c held type r held' (atSource.trans owner.symm)
    ((rules.in_zone r held').1.trans (rules.in_zone c held).1.symm)
  refine notBeside ⟨?_, r, held', (rules.in_zone r held').1, atSource, isType⟩
  rw [isType] at beside
  unfold Dns.BesideCnameType
  tauto

/-- When the CNAME of a name is not followed, the query asks for it, or the name has none, or it has RRs of the QTYPE beside it. -/
theorem Source.terminal (rules : ZoneRules z.1 z.2.1 z.2.2) {source : Dns.Name} {put : Dns.RR → Dns.RR} (src : Source qn z n source put)
    (ends : ∀ y, ¬ Followed qn z n y) : Terminal qn z source := by
  by_contra other
  simp only [Terminal, not_or, not_not] at other
  obtain ⟨notCname, notAny, ⟨c, held, -, owner, type⟩, notBeside⟩ := other
  exact ends _ (src.followed rules held owner type notCname notAny notBeside)

/-- And the other way round. -/
theorem Source.not_followed (rules : ZoneRules z.1 z.2.1 z.2.2) {source : Dns.Name} {put : Dns.RR → Dns.RR} (src : Source qn z n source put)
    (terminal : Terminal qn z source) (y : Dns.RR) : ¬ Followed qn z n y := fun is => by
  rcases terminal with isCname | isAny | none_ | ⟨-, a, held, -, owner, isType⟩
  · exact is.notCname isCname
  · exact is.notAny isAny
  · obtain ⟨c, held, atSource, type, -⟩ := src.back y is.said (followed_owner is)
    exact none_ ⟨c, held, (rules.in_zone c held).1, atSource, type ▸ is.isCname⟩
  · exact is.alone _ (src.told a held owner (.inl (.inl isType.symm))) (src.owner a owner) (Fin.ext (by rw [src.type]; exact isType))

/-- A name that the zone does not have, below no wildcard and no DNAME, gets nothing. -/
theorem silent_of_none (rules : ZoneRules z.1 z.2.1 z.2.2) (absent : ¬ z.1.NameExists z.2.1 z.2.2 n)
    (noStar : ¬ ∃ star, Dns.WildcardSource z.1 z.2.1 z.2.2 n star) (noDname : ¬ z.1.DnameMatch z.2.1 z.2.2 n) : Silent qn z n where
  nothing x said owner := by
    cases said with
    | own mem => exact absent (exists_of_owner rules mem owner)
    | wildcard _ covers => exact noStar ⟨_, covers⟩
    | dname _ _ _ other => exact other owner.symm
    | synthesized mem made => exact noDname (made_absent rules mem made owner).2
  noDname

end DnsResponderFull
