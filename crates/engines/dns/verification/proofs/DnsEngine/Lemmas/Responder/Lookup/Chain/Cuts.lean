import DnsEngine.Lemmas.Responder.Lookup.Chain.Store

/-! # The rules at the cuts of a zone

At and below a cut a zone does not answer for itself. It answers a DS query for the owner of the cut (RFC 4035 3.1.4.1, `DsAt`), and refers
every other query on to the servers of the zone below (RFC 1034 4.3.2 step 3b, `LeftAt`). `CutRules` is what `Dns.Run.DsAtCutRules` and
`Dns.Run.ReferralRules` ask of a reply at one name. `Uncut` says that they ask for nothing there, as
at every name that the server answers from a zone (`not_left`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupExact

namespace DnsResponderLookupChain
variable {M Z R B O S X : Type}

/-- RFC 4035 3.1.4.1: for a DS question `qn`, the name `v` is ≡ a cut of a
served zone of the question's class. -/
def AtCut (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (v : Dns.Name) : Prop :=
  qn.qtype.val = 43 ∧ ∃ zd ∈ Zs, zd.2.1 = qn.qclass ∧ ∃ c ∈ zd.1.cuts, Dns.Name.Equiv v c

/-- What `Dns.Run.DsAtCutRules` asks of the reply `full` at the name `v`: for
a DS question and every served zone `zd` of its class with a cut `c` ≡ `v`,
NOERROR, AA when `c` is the question's name, every DS RR of `zd` at `c` in
the answer, and without one `zd`'s SOA in the authority section with the
negative TTL. -/
def DsAt (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (full : Dns.Message)
    (v : Dns.Name) : Prop :=
  qn.qtype.val = 43 → ∀ zd ∈ Zs, zd.2.1 = qn.qclass → ∀ c ∈ zd.1.cuts, Dns.Name.Equiv v c →
    full.rcode = Dns.Rcode.noError ∧ (Dns.Name.Equiv qn.qname c → full.header.aa = true) ∧
    (∀ a ∈ zd.2.2, a.rclass = zd.2.1 → a.type.val = 43 → Dns.Name.Equiv a.name c →
      ∃ x ∈ full.answer, Dns.SameRR x a) ∧
    ((¬ ∃ a ∈ zd.2.2, a.rclass = zd.2.1 ∧ a.type.val = 43 ∧ Dns.Name.Equiv a.name c) →
      ∀ s ∈ zd.2.2, s.type.val = Dns.RRType.soa → s.rclass = zd.2.1 → Dns.Name.Equiv s.name zd.1.origin →
        ∃ mn rn ser rf rt ex mi, s.rdata = .soa mn rn ser rf rt ex mi ∧
          ∃ sent ∈ full.authority, Dns.SameRR s sent ∧ sent.ttlRaw.val = min s.ttl (Dns.ttlClamp mi.val))

theorem atCut_congr {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {qn : Dns.Question} {v w : Dns.Name}
    (h : AtCut Zs qn w) (he : Dns.Name.Equiv v w) : AtCut Zs qn v := by
  obtain ⟨h43, zd, hzd, hzc, c, hc, hwc⟩ := h
  exact ⟨h43, zd, hzd, ⟨hzc, c, hc, eqv_trans' he hwc⟩⟩

/-- The zone `zd` refers the query on at its cut `c` for the name `v` (`Dns.Run.ReferralRules`): `v` is at or below `c`, it is not a DS query
for `c`, and no other zone that the server holds takes over between them. -/
structure LeftAt (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR)
    (c v : Dns.Name) : Prop where
  isZone : zd ∈ Zs
  rclass : zd.2.1 = qn.qclass
  isCut : c ∈ zd.1.cuts
  below : Dns.Name.AtOrBelow v c
  notDs : ¬ (qn.qtype.val = 43 ∧ Dns.Name.Equiv v c)
  noZone : ¬ ∃ p ∈ Zs, p.2.1 = zd.2.1 ∧ Dns.Name.AtOrBelow v p.1.origin ∧ Dns.Name.AtOrBelow p.1.origin c

variable {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {qn : Dns.Question}

theorem LeftAt.congr {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {c v w : Dns.Name} (left : LeftAt Zs qn zd c w)
    (same : Dns.Name.Equiv v w) : LeftAt Zs qn zd c v where
  isZone := left.isZone
  rclass := left.rclass
  isCut := left.isCut
  below := below_trans (below_of_eqv same) left.below
  notDs := fun ⟨ds, atCut⟩ => left.notDs ⟨ds, eqv_trans' (eqv_symm same) atCut⟩
  noZone := fun ⟨p, held, rclass, inP, inner⟩ => left.noZone ⟨p, held, rclass, below_trans (below_of_eqv (eqv_symm same)) inP, inner⟩

/-- What the rules at the cuts ask of the reply `full` at the name `v`. -/
structure CutRules (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (full : Dns.Message) (v : Dns.Name) : Prop where
  ds : DsAt Zs qn full v
  /-- "Copy the NS RRs for the subzone into the authority section of the reply" (RFC 1034 4.3.2 step 3b). -/
  referral : ∀ zd c, LeftAt Zs qn zd c v → ∀ r ∈ zd.2.2, r.rclass = zd.2.1 → r.type.val = Dns.RRType.ns → Dns.Name.Equiv r.name c →
    ∃ x ∈ full.authority, Dns.SameRR x r

/-- No zone has a cut that says anything about the name `v`. -/
structure Uncut (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (v : Dns.Name) : Prop where
  notDs : ¬ AtCut Zs qn v
  notLeft : ∀ zd c, ¬ LeftAt Zs qn zd c v

theorem Uncut.congr {v w : Dns.Name} (uncut : Uncut Zs qn w) (same : Dns.Name.Equiv w v) : Uncut Zs qn v :=
  ⟨fun atCut => uncut.notDs (atCut_congr atCut same), fun zd c left => uncut.notLeft zd c (left.congr same)⟩

theorem Uncut.rules {full : Dns.Message} {v : Dns.Name} (uncut : Uncut Zs qn v) : CutRules Zs qn full v where
  ds := fun ds zd held rclass c isCut atCut => absurd ⟨ds, zd, held, rclass, c, isCut, atCut⟩ uncut.notDs
  referral := fun zd c left => absurd left (uncut.notLeft zd c)

theorem uncut_snoc {V : List Dns.Name} {m : Dns.Name} (h : ∀ v ∈ V, Uncut Zs qn v) (hm : Uncut Zs qn m) : ∀ v ∈ V ++ [m], Uncut Zs qn v := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact h v hv
  · rw [List.mem_singleton] at hv; subst hv; exact hm

section Store

variable {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}

/-- No two cuts of a zone are above one name. -/
theorem cut_above_unique (hg : StoreGood MI config s) {p : Nat} (hp : p < (zoneRows MI s).length) {c c' v : Dns.Name}
    (isCut : c ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.cuts) (isCut' : c' ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.cuts)
    (below : Dns.Name.AtOrBelow v c) (below' : Dns.Name.AtOrBelow v c') : c = c' :=
  (suffix_total below below').elim (fun h => (pairwise_eq_of_below (cuts_disjoint MI hg p hp) isCut' isCut h).symm)
    (pairwise_eq_of_below (cuts_disjoint MI hg p hp) isCut isCut')

/-- A zone that refers a name on, seen from any zone `p` whose origin is above the name: it is `p`, or `p` has a cut above it. -/
theorem LeftAt.zone (hg : StoreGood MI config s) {p : Nat} (hp : p < (zoneRows MI s).length) {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR}
    {c v : Dns.Name} (left : LeftAt (dataOf MI s).zones qn zd c v) (rclass : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1 = qn.qclass)
    (below : Dns.Name.AtOrBelow v (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin) :
    zd = zoneOf MI s p ((zoneRows MI s)[p]'hp) ∨
      ∃ cut ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.cuts, Dns.Name.AtOrBelow zd.1.origin cut := by
  obtain ⟨i, hi, rfl⟩ := mem_zones MI s left.isZone
  by_cases same : i = p
  · subst same; exact .inl rfl
  have classes : ((zoneRows MI s)[i]'hi).class = ((zoneRows MI s)[p]'hp).class := fin16_inj (left.rclass.trans rclass.symm)
  rcases suffix_total below (below_trans left.below ((zone_rules MI hg i hi).cuts_ok c left.isCut).below) with inner | outer
  · exact .inr (hg.nested p i hp hi (Ne.symm same) classes.symm inner)
  · obtain ⟨cut, isCut, above⟩ := hg.nested i p hi hp same classes outer
    obtain rfl := cut_above_unique hg hi left.isCut isCut left.below (below_trans below above)
    exact absurd ⟨_, zoneOf_mem MI s p hp, rclass.trans left.rclass.symm, below, above⟩ left.noZone

/-- A zone that has the name `v`, or is asked for the DS records of its cut `v`, does not refer it on, and neither does another one. -/
theorem not_left (hg : StoreGood MI config s) {p : Nat} (hp : p < (zoneRows MI s).length) {v : Dns.Name}
    (rclass : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1 = qn.qclass)
    (below : Dns.Name.AtOrBelow v (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin)
    (onlyDs : ∀ cut ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.cuts, Dns.Name.AtOrBelow v cut → qn.qtype.val = 43 ∧ Dns.Name.Equiv v cut)
    (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (c : Dns.Name) : ¬ LeftAt (dataOf MI s).zones qn zd c v := by
  intro left
  rcases left.zone hg hp rclass below with rfl | ⟨cut, isCut, inner⟩
  · exact left.notDs (onlyDs c left.isCut left.below)
  · obtain ⟨i, hi, rfl⟩ := mem_zones MI s left.isZone
    have ofCut := (zone_rules MI hg i hi).cuts_ok c left.isCut
    have atCut := (onlyDs cut isCut (below_trans left.below (below_trans ofCut.below inner))).2
    exact ofCut.ne_origin (below_antisymm ofCut.below (below_trans inner (below_trans (below_of_eqv (eqv_symm atCut)) left.below)))

/-- The zone that refers a name on is the closest one above it. -/
theorem LeftAt.closest (hg : StoreGood MI config s) {p : Nat} (hp : p < (zoneRows MI s).length) {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR}
    {c v : Dns.Name} (left : LeftAt (dataOf MI s).zones qn zd c v) (rclass : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1 = qn.qclass)
    (below : Dns.Name.AtOrBelow v (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin)
    (closest : ∀ z ∈ (dataOf MI s).zones, z.2.1 = qn.qclass → Dns.Name.AtOrBelow v z.1.origin →
      z.1.origin.length ≤ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin.length) : zd = zoneOf MI s p ((zoneRows MI s)[p]'hp) := by
  refine (left.zone hg hp rclass below).resolve_right fun ⟨cut, isCut, inner⟩ => ?_
  obtain ⟨i, hi, rfl⟩ := mem_zones MI s left.isZone
  have ofCut := (zone_rules MI hg p hp).cuts_ok cut isCut
  have shorter := lt_of_below ofCut.below ofCut.ne_origin
  have longer := DnsResponderNames.atOrBelow_length inner
  have := closest _ left.isZone left.rclass (below_trans left.below ((zone_rules MI hg i hi).cuts_ok c left.isCut).below)
  omega

end Store

end DnsResponderLookupChain
