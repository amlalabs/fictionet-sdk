import DnsEngine.Lemmas.Responder.Lookup.Chain.OneSpeaker
import DnsEngine.Lemmas.Responder.Lookup.Full.Kept
import DnsEngine.Lemmas.Responder.Lookup.Full.Way

/-! # The last name that a query comes to

The way from one name to the next does not branch (`one_next`), so it has one last name at most (`one_final`). Two things can end it with an error.
A DNAME can make the name too long (`TooLong`), and the zone can have nothing for the name (`Gone`). -/

open DnsResponderRun DnsResponderStore DnsResponderLookupChain DnsResponderLookupNegative

set_option autoImplicit false

namespace DnsResponderFull

variable {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {n m m' : Dns.Name} {z : HeldZone} {x : Dns.RR}

/-! ## The way -/

theorem Reaches.start : Reaches zones q qn qn.qname := ⟨_, .refl, eqv_refl _⟩

theorem Reaches.congr (reaches : Reaches zones q qn n) (same : Dns.Name.Equiv n m) : Reaches zones q qn m :=
  let ⟨here, way, isHere⟩ := reaches
  ⟨here, way, isHere.trans same⟩

theorem Reaches.next (reaches : Reaches zones q qn n) (leads : LeadsTo zones q qn n m) : Reaches zones q qn m :=
  let ⟨_, way, same⟩ := reaches
  ⟨m, way.tail (leads.congr same.symm), eqv_refl _⟩

theorem one_next (kept : WellKept zones) (isQuestion : qn ∈ q.question) (leads : LeadsTo zones q qn n m) (leads' : LeadsTo zones q qn n m') :
    Dns.Name.Equiv m m' := by
  obtain ⟨z, x, speaks, is, rdata⟩ := leads
  obtain ⟨_, x', speaks', is', rdata'⟩ := leads'
  obtain rfl := one_speaker kept isQuestion speaks speaks'
  exact one_target (kept.rules z speaks.isZone) ⟨is.said, is.isCname, rdata⟩ ⟨is'.said, is'.isCname, rdata'⟩

/-- The way ends at the name `n`. -/
def Final (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (n : Dns.Name) : Prop := ∀ m, ¬ LeadsTo zones q qn n m

theorem final_of (kept : WellKept zones) (isQuestion : qn ∈ q.question) (speaks : SpeaksFor zones q qn z n) (ends : ∀ y, ¬ Followed qn z n y) :
    Final zones q qn n := fun _ ⟨_, y, speaks', is, _⟩ => ends y (one_speaker kept isQuestion speaks speaks' ▸ is)

/-- One step of the way, between names in the case that names are compared in. -/
def Steps (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (a b : Dns.Name) : Prop :=
  ∃ n m, LeadsTo zones q qn n m ∧ n.canon = a ∧ m.canon = b

theorem Reaches.steps (reaches : Reaches zones q qn n) : Relation.ReflTransGen (Steps zones q qn) qn.qname.canon n.canon := by
  obtain ⟨here, way, same⟩ := reaches
  exact same ▸ way.lift Dns.Name.canon fun n m leads => ⟨n, m, leads, rfl, rfl⟩

theorem one_final (kept : WellKept zones) (isQuestion : qn ∈ q.question) (reaches : Reaches zones q qn n) (reaches' : Reaches zones q qn m)
    (final : Final zones q qn n) (final' : Final zones q qn m) : Dns.Name.Equiv n m := by
  have one_way : Relator.RightUnique (Steps zones q qn) := by
    rintro _ _ _ ⟨_, _, leads, rfl, rfl⟩ ⟨_, _, leads', same, rfl⟩
    exact one_next kept isQuestion leads (leads'.congr same)
  have stays {v w : Dns.Name} (final : Final zones q qn v) (way : Relation.ReflTransGen (Steps zones q qn) v.canon w.canon) : Dns.Name.Equiv v w :=
    way.cases_head.resolve_right fun ⟨_, ⟨_, m, leads, same, _⟩, _⟩ => final m (leads.congr same)
  exact (Relation.ReflTransGen.total_of_right_unique one_way reaches.steps reaches'.steps).elim (stays final) fun way => (stays final' way).symm

/-! ## The errors -/

/-- A DNAME of the zone is above `n`, and the name that it would give is too long (RFC 6672, section 2.2). -/
def TooLong (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (n : Dns.Name) : Prop :=
  ∃ z, SpeaksFor zones q qn z n ∧ ∃ d ∈ z.2.2, d.type.val = 39 ∧ Dns.Name.AtOrBelow n d.name ∧ ¬ Dns.Name.Equiv n d.name ∧
    ∃ target, d.rdata = .fields [] [target] [] ∧ n.dnameSubstitute d.name target = .yxdomain

/-- The zone has nothing for `n`: no RR at or below it, no wildcard that covers it, and no DNAME above it. -/
def Gone (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (n : Dns.Name) : Prop :=
  ∃ z, SpeaksFor zones q qn z n ∧ ¬ z.1.NameExists z.2.1 z.2.2 n ∧ (¬ ∃ star, Dns.WildcardSource z.1 z.2.1 z.2.2 n star) ∧
    ¬ z.1.DnameMatch z.2.1 z.2.2 n

theorem TooLong.congr (long : TooLong zones q qn n) (same : Dns.Name.Equiv n m) : TooLong zones q qn m := by
  obtain ⟨z, speaks, d, mem, type, below, other, target, rdata, long⟩ := long
  exact ⟨z, SpeaksFor.congr speaks same, d, mem, type, DnsResponderStore.below_congr same (eqv_refl _) below, fun is => other (same.trans is), target,
    rdata, (subst_yx_congr same below other).1.mp long⟩

theorem Gone.congr (gone : Gone zones q qn n) (same : Dns.Name.Equiv n m) : Gone zones q qn m := by
  obtain ⟨z, speaks, absent, noStar, noDname⟩ := gone
  refine ⟨z, SpeaksFor.congr speaks same, fun is => absent (nameExists_congr same.symm is), fun ⟨_, covers⟩ => noStar ?_, ?_⟩
  · obtain ⟨star, covers, -⟩ := wildcardSource_congr same.symm covers
    exact ⟨star, covers⟩
  · rintro ⟨d, mem, rclass, type, inZone, below, other⟩
    exact noDname ⟨d, mem, rclass, type, inZone, DnsResponderStore.below_congr same.symm (eqv_refl _) below, fun is => other (same.symm.trans is)⟩

/-- A name that a DNAME makes too long has no alias. -/
theorem TooLong.no_alias (kept : WellKept zones) (isQuestion : qn ∈ q.question) (long : TooLong zones q qn n) (speaks : SpeaksFor zones q qn z n)
    (said : InAnswer qn z n x) : x.type.val ≠ Dns.RRType.cname := fun type => by
  obtain ⟨_, speaks', d, mem, isDname, below, other, target, rdata, long⟩ := long
  obtain rfl := one_speaker kept isQuestion speaks speaks'
  have rules := kept.rules z speaks.isZone
  have absent := redirected_absent rules.dname_rules mem isDname below other
  cases said with
  | own mem owner => exact absent (exists_of_owner rules mem owner)
  | wildcard _ covers => exact covered_no_dname rules covers ⟨d, mem, (rules.in_zone d mem).1, isDname, (rules.in_zone d mem).2, below, other⟩
  | dname _ isDname => exact absurd (type.symm.trans isDname) (by decide)
  | synthesized mem' made owner =>
    obtain ⟨below', other'⟩ := redirected_below made
    obtain rfl := dname_unique rules.dname_rules mem' mem made.1 isDname (DnsResponderStore.below_congr owner (eqv_refl _) below') below
    obtain ⟨-, -, -, there, _, rdata', -, _, moved, -⟩ := made
    cases rdata.symm.trans rdata'
    rw [(subst_yx_congr (t := target) owner below' other').1.mpr long] at moved
    cases moved

/-- A name that the zone has nothing for has no alias. -/
theorem Gone.no_alias (kept : WellKept zones) (isQuestion : qn ∈ q.question) (gone : Gone zones q qn n) (speaks : SpeaksFor zones q qn z n)
    (said : InAnswer qn z n x) : x.type.val ≠ Dns.RRType.cname := fun type => by
  obtain ⟨_, speaks', absent, noStar, noDname⟩ := gone
  obtain rfl := one_speaker kept isQuestion speaks speaks'
  exact (silent_of_none (kept.rules z speaks.isZone) absent noStar noDname).nothing x said (cname_owner said type)

theorem TooLong.final (kept : WellKept zones) (isQuestion : qn ∈ q.question) (long : TooLong zones q qn n) : Final zones q qn n :=
  fun _ ⟨_, _, speaks, is, _⟩ => long.no_alias kept isQuestion speaks is.said is.isCname

theorem Gone.final (kept : WellKept zones) (isQuestion : qn ∈ q.question) (gone : Gone zones q qn n) : Final zones q qn n :=
  fun _ ⟨_, _, speaks, is, _⟩ => gone.no_alias kept isQuestion speaks is.said is.isCname

/-- A DNAME of the zone is above a name that it makes too long. -/
theorem TooLong.match (kept : WellKept zones) (isQuestion : qn ∈ q.question) (long : TooLong zones q qn n) (speaks : SpeaksFor zones q qn z n) :
    z.1.DnameMatch z.2.1 z.2.2 n := by
  obtain ⟨_, speaks', d, mem, type, below, other, -⟩ := long
  obtain rfl := one_speaker kept isQuestion speaks speaks'
  have ⟨rclass, inZone⟩ := (kept.rules z speaks.isZone).in_zone d mem
  exact ⟨d, mem, rclass, type, inZone, below, other⟩

/-- The way does not end with both errors. -/
theorem one_error (kept : WellKept zones) (isQuestion : qn ∈ q.question) (reaches : Reaches zones q qn n) (reaches' : Reaches zones q qn m)
    (long : TooLong zones q qn n) : ¬ Gone zones q qn m := fun gone => by
  obtain ⟨_, speaks, -, -, noDname⟩ :=
    gone.congr (one_final kept isQuestion reaches' reaches (gone.final kept isQuestion) (long.final kept isQuestion))
  exact noDname (long.match kept isQuestion speaks)

end DnsResponderFull
