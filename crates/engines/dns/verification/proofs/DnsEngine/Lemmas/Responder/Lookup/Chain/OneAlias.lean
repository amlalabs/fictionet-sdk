import DnsEngine.Lemmas.Responder.Lookup.Chain.Next
import DnsEngine.Inv.Responder.Allowed

/-! # A name has one alias at most

An alias of a name is a CNAME that the name has, or that a wildcard or a DNAME gives it (`InAnswer`). The rules for the data of a zone leave a name
only one of the three, and one target (`one_target`). -/

open DnsResponderRun DnsResponderStore DnsResponderLookupNegative

set_option autoImplicit false

namespace DnsResponderLookupChain

/-- The zones keep the rules for their data (`ZoneRules`): a CNAME stands alone at its name (RFC 1034, section 3.6.2), and nothing is below a DNAME
(RFC 6672, section 2.4). No name is in two zones of one class. -/
structure WellKept (zones : List HeldZone) : Prop where
  rules : ∀ z ∈ zones, ZoneRules z.1 z.2.1 z.2.2
  apart : ∀ z ∈ zones, ∀ z' ∈ zones, z.2.1 = z'.2.1 → ∀ n, z.1.Contains n → z'.1.Contains n → z = z'

/-- `x` is an alias that the zone `z` has for `n`. -/
structure Alias (qn : Dns.Question) (z : HeldZone) (n target : Dns.Name) (x : Dns.RR) : Prop where
  said : InAnswer qn z n x
  type : x.type.val = Dns.RRType.cname
  rdata : x.rdata = .cname target

variable {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {z : HeldZone} {n m target target' : Dns.Name} {x y d : Dns.RR}

/-- A CNAME that answers for `n` is owned by it. -/
theorem cname_owner (said : InAnswer qn z n x) (type : x.type.val = Dns.RRType.cname) : Dns.Name.Equiv x.name n := by
  cases said with
  | own _ owner | wildcard _ _ _ owner | synthesized _ _ owner => exact owner
  | dname _ isDname => exact absurd (type.symm.trans isDname) (by decide)

theorem Alias.owner (is : Alias qn z n target x) : Dns.Name.Equiv x.name n := cname_owner is.said is.type

theorem InAnswer.congr (is : InAnswer qn z n x) (same : Dns.Name.Equiv n m) : InAnswer qn z m x := by
  cases is with
  | own mem owner wanted => exact .own mem (owner.trans same) wanted
  | wildcard mem covers atStar owner copy wanted =>
    obtain ⟨_, covers, star⟩ := wildcardSource_congr same covers
    exact .wildcard mem covers (atStar.trans star) (owner.trans same) copy wanted
  | dname mem type below other => exact .dname mem type (DnsResponderStore.below_congr same (eqv_refl _) below) fun is => other (same.trans is)
  | synthesized mem made owner ttl => exact .synthesized mem made (owner.trans same) ttl

theorem Alias.congr (is : Alias qn z n target x) (same : Dns.Name.Equiv n m) : Alias qn z m target x :=
  ⟨InAnswer.congr is.said same, is.type, is.rdata⟩

theorem SpeaksFor.congr (speaks : SpeaksFor zones q qn z n) (same : Dns.Name.Equiv n m) : SpeaksFor zones q qn z m where
  isZone := speaks.isZone
  rclass := speaks.rclass
  here := speaks.here.imp (fun ⟨inZone, notChild⟩ => ⟨contains_congr same inZone, fun ⟨isChild, atOrigin⟩ => notChild ⟨isChild, same.trans atOrigin⟩⟩)
    fun ⟨ds, cut, isCut, atCut⟩ => ⟨ds, cut, isCut, same.symm.trans atCut⟩

/-! ## The name that a DNAME redirects -/

/-- A DNAME redirects the names below its owner. -/
theorem redirected_below (made : Dns.CnameSynthesizable d x) : Dns.Name.AtOrBelow x.name d.name ∧ ¬ Dns.Name.Equiv x.name d.name := by
  obtain ⟨-, -, -, _, _, -, -, _, moved, -⟩ := made
  unfold Dns.Name.dnameSubstitute Dns.Name.dnameReplacement at moved
  split at moved
  · cases moved
  · rename_i replaced
    dsimp only at replaced
    split at replaced
    · rename_i fits
      refine ⟨?_, fun same => absurd (equiv_length same) (by omega)⟩
      unfold Dns.Name.AtOrBelow
      rw [← fits.2, Dns.Name.canon, Dns.Name.canon, List.map_drop]
      exact List.drop_suffix _ _
    · cases replaced

/-- One DNAME gives a name one target. -/
theorem one_replacement (made : Dns.CnameSynthesizable d x) (made' : Dns.CnameSynthesizable d y) (same : Dns.Name.Equiv x.name y.name)
    (rdata : x.rdata = .cname target) (rdata' : y.rdata = .cname target') : Dns.Name.Equiv target target' := by
  obtain ⟨below, other⟩ := redirected_below made
  obtain ⟨below', other'⟩ := redirected_below made'
  obtain ⟨-, -, -, _, _, data, is, _, moved, leads⟩ := made
  obtain ⟨-, -, -, _, _, data', is', _, moved', leads'⟩ := made'
  cases data.symm.trans data'
  cases rdata.symm.trans is
  cases rdata'.symm.trans is'
  rw [dnameSubstitute_below below other] at moved
  rw [dnameSubstitute_below below' other'] at moved'
  split at moved <;> cases moved
  split at moved' <;> cases moved'
  exact leads.trans ((subst_equiv same).trans leads'.symm)

/-- No RR of the zone is at or below a name that a DNAME redirects. -/
theorem redirected_absent (rules : DnameRules z.2.2) (mem : d ∈ z.2.2) (type : d.type.val = 39) (below : Dns.Name.AtOrBelow n d.name)
    (other : ¬ Dns.Name.Equiv n d.name) : ¬ z.1.NameExists z.2.1 z.2.2 n := fun ⟨r, held, _, _, under⟩ =>
  have same := (rules d mem type).1 r held (DnsResponderStore.below_trans under below)
  other (DnsResponderLookupChain.below_antisymm below (DnsResponderStore.below_congr same (eqv_refl _) under))

/-- A wildcard covers no name that a DNAME redirects: the DNAME would be above the wildcard. -/
theorem covered_no_dname (rules : ZoneRules z.1 z.2.1 z.2.2) {star : Dns.Name} (covers : Dns.WildcardSource z.1 z.2.1 z.2.2 n star) :
    ¬ z.1.DnameMatch z.2.1 z.2.2 n := fun ⟨d, mem, rclass, type, inZone, below, other⟩ => by
  obtain ⟨_, _, k, _, _, _, closest, rfl, exists_⟩ := covers
  have short := lt_of_below below other
  have at_ := drop_of_below below
  have low : k ≤ n.length - d.name.length := not_lt.mp fun less =>
    closest _ (by omega) less ⟨d, mem, rclass, inZone, by unfold Dns.Name.AtOrBelow; rw [at_]⟩
  have under : Dns.Name.AtOrBelow (n.drop k) d.name := by
    unfold Dns.Name.AtOrBelow
    rw [← at_, Dns.Name.canon, Dns.Name.canon, List.map_drop, List.map_drop]
    exact List.drop_suffix_drop_left _ low
  exact redirected_absent rules.dname_rules mem type (under.trans (List.suffix_cons _ _))
    (fun same => by have := equiv_length same; have := DnsResponderNames.atOrBelow_length under; simp at *; omega) exists_

/-- The zone does not have a name that its DNAME redirects. -/
theorem made_absent (rules : ZoneRules z.1 z.2.1 z.2.2) (mem : d ∈ z.2.2) (made : Dns.CnameSynthesizable d x) (owner : Dns.Name.Equiv x.name n) :
    ¬ z.1.NameExists z.2.1 z.2.2 n ∧ z.1.DnameMatch z.2.1 z.2.2 n := by
  obtain ⟨below, other⟩ := redirected_below made
  have below := DnsResponderStore.below_congr owner (eqv_refl _) below
  have other := fun same => other (owner.trans same)
  exact ⟨redirected_absent rules.dname_rules mem made.1 below other, d, mem, (rules.in_zone d mem).1, made.1, (rules.in_zone d mem).2, below, other⟩

/-! ## One target -/

theorem canon_target (same : x.rdata.canon = y.rdata.canon) (rdata : x.rdata = .cname target) (rdata' : y.rdata = .cname target') :
    Dns.Name.Equiv target target' := by
  rw [rdata, rdata'] at same
  simpa [Dns.RData.canon, Dns.Name.Equiv] using same

/-- Two aliases of a name lead to the same name. -/
theorem one_target (rules : ZoneRules z.1 z.2.1 z.2.2) (one : Alias qn z n target x) (two : Alias qn z n target' y) :
    Dns.Name.Equiv target target' := by
  have exists_ {r : Dns.RR} (mem : r ∈ z.2.2) (owner : Dns.Name.Equiv r.name n) : z.1.NameExists z.2.1 z.2.2 n :=
    ⟨r, mem, (rules.in_zone r mem).1, (rules.in_zone r mem).2, DnsResponderStore.below_of_eqv owner⟩
  have exclusive {a b : Dns.RR} (mem : a ∈ z.2.2) (mem' : b ∈ z.2.2) (type : a.type.val = 5) (type' : b.type.val = 5)
      (same : Dns.Name.Equiv a.name b.name) : a.rdata.canon = b.rdata.canon :=
    canon_exclusive rules.cname_exclusive mem' mem type' type same ((rules.in_zone a mem).1.trans (rules.in_zone b mem').1.symm)
  have type := one.type
  have type' := two.type
  have rdata := one.rdata
  have rdata' := two.rdata
  cases one.said with
  | dname _ isDname => exact absurd (type.symm.trans isDname) (by decide)
  | own mem owner =>
    cases two.said with
    | dname _ isDname => exact absurd (type'.symm.trans isDname) (by decide)
    | own mem' owner' => exact canon_target (exclusive mem mem' type type' (owner.trans owner'.symm)) rdata rdata'
    | wildcard _ covers => exact absurd (exists_ mem owner) covers.2.1
    | synthesized mem' made owner' => exact absurd (exists_ mem owner) (made_absent rules mem' made owner').1
  | wildcard mem covers atStar _ copy =>
    cases two.said with
    | dname _ isDname => exact absurd (type'.symm.trans isDname) (by decide)
    | own mem' owner' => exact absurd (exists_ mem' owner') covers.2.1
    | wildcard mem' covers' atStar' _ copy' =>
      obtain rfl := wildcardSource_unique covers covers'
      rw [copy] at type rdata
      rw [copy'] at type' rdata'
      exact canon_target (exclusive mem mem' type type' (atStar.trans atStar'.symm)) rdata rdata'
    | synthesized mem' made owner' => exact absurd (made_absent rules mem' made owner').2 (covered_no_dname rules covers)
  | synthesized mem made owner =>
    cases two.said with
    | dname _ isDname => exact absurd (type'.symm.trans isDname) (by decide)
    | own mem' owner' => exact absurd (exists_ mem' owner') (made_absent rules mem made owner).1
    | wildcard _ covers => exact absurd (made_absent rules mem made owner).2 (covered_no_dname rules covers)
    | synthesized mem' made' owner' =>
      have below := DnsResponderStore.below_congr owner (eqv_refl _) (redirected_below made).1
      have below' := DnsResponderStore.below_congr owner' (eqv_refl _) (redirected_below made').1
      obtain rfl := dname_unique rules.dname_rules mem' mem made'.1 made.1 below' below
      exact one_replacement made made' (owner.trans owner'.symm) rdata rdata'

/-- A name with an alias is in the zone, and not at a cut: a cut has NS records, and no CNAME can be beside them or above them. -/
theorem SpeaksFor.contains (rules : ZoneRules z.1 z.2.1 z.2.2) (speaks : SpeaksFor zones q qn z n) (said : InAnswer qn z n x)
    (isCname : x.type.val = Dns.RRType.cname) :
    z.1.Contains n ∧ ¬ (Dns.Run.ParentDsAt zones q z ∧ Dns.Name.Equiv n z.1.origin) := by
  refine speaks.here.resolve_right fun ⟨_, cut, isCut, atCut⟩ => ?_
  obtain ⟨_, _, _, ns, mem, owner, rclass, type⟩ := rules.zone_structure.2.2.2.1 cut isCut
  have at_ : Dns.Name.Equiv ns.name n := owner.trans atCut.symm
  cases said with
  | own held named =>
    have := rules.cname_exclusive x held isCname ns mem (at_.trans named.symm) (rclass.trans (rules.in_zone x held).1.symm)
    simp [type, Dns.RRType.ns, Dns.RRType.cname] at this
  | wildcard _ covers => exact covers.1.2 cut isCut (DnsResponderStore.below_of_eqv atCut)
  | dname _ isDname => exact absurd (isCname.symm.trans isDname) (by decide)
  | synthesized held made named =>
    obtain ⟨below, other⟩ := redirected_below made
    exact redirected_absent rules.dname_rules held made.1 (DnsResponderStore.below_congr named (eqv_refl _) below)
      (fun same => other (named.trans same)) ⟨ns, mem, rclass, (rules.in_zone ns mem).2, DnsResponderStore.below_of_eqv at_⟩

end DnsResponderLookupChain
