import DnsResponderLookupRRSets
import DnsResponderLookupExact

/-! # The reply's RRSets whole (RFC 2181 5.1)

`Dns.AnswerRRSetsComplete` asks every RRSet with an RR in the answer
section to be there whole, against the RRs the server holds. This file
proves what each step of the lookup adds to the answer section keeps that.

* `other_zone_at`: a held RR of another zone of the class, at a name a zone
  contains, is NS or DS at that zone's origin (RFC 2181 6: "a name's data is
  the property of its zone").
* `RC`: every RRSet of the answer section is there whole, and for a SIG or
  ANY query every SIG at the owner of a SIG there (RFC 2181 5.3.1).
* `rc_node`, `rc_cname`, `rc_dname_row`: `node`'s RRs, `node`'s CNAME and
  `dname`'s DNAME keep `RC`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupSets

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-! ## Names and RRSets -/

theorem below_congr {a b o : Dns.Name} (h : Dns.Name.Equiv a b) (hb : Dns.Name.AtOrBelow a o) :
    Dns.Name.AtOrBelow b o := by
  unfold Dns.Name.AtOrBelow at *; unfold Dns.Name.Equiv at h; rw [← h]; exact hb

theorem sameRRSet_trans {a b c : Dns.RR} (h1 : Dns.SameRRSet a b) (h2 : Dns.SameRRSet b c) :
    Dns.SameRRSet a c := by
  obtain ⟨n1, c1, t1, v1, d1⟩ := h1
  obtain ⟨n2, c2, t2, v2, d2⟩ := h2
  exact ⟨eqv_trans n1 n2, c1.trans c2, t1.trans t2, v1.trans v2,
    fun ht => (d1 ht).trans (d2 (t1 ▸ ht))⟩

theorem sameRR_trans {a b c : Dns.RR} (h1 : Dns.SameRR a b) (h2 : Dns.SameRR b c) : Dns.SameRR a c :=
  ⟨sameRRSet_trans h1.1 h2.1, h1.2.trans h2.2⟩

theorem sameRR_symm {a b : Dns.RR} (h : Dns.SameRR a b) : Dns.SameRR b a :=
  ⟨sameRRSet_symm h.1, h.2.symm⟩

theorem sameRR_refl (a : Dns.RR) : Dns.SameRR a a := ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩

/-! ## The zones of a name -/

theorem orgOf_eq (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (k : Nat)
    (hk : k < (zoneRows MI s).length) :
    orgOf MI s k = (zoneOf MI s k ((zoneRows MI s)[k]'hk)).1.origin := by
  simp [orgOf, List.getElem?_eq_getElem hk]

theorem clOf_eq (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (k : Nat)
    (hk : k < (zoneRows MI s).length) : clOf MI s k = fin16 ((zoneRows MI s)[k]'hk).class := by
  simp [clOf, List.getElem?_eq_getElem hk]

/-- A held RR's row: of a zone in use, of the RR's CLASS. -/
theorem held_row (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) {b : Dns.RR}
    (hb : b ∈ (dataOf MI s).held) :
    ∃ j, ∃ hj : j < (recordRows MI s).length,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some b ∧
      ((recordRows MI s)[j]'hj).zone.val < (zoneRows MI s).length ∧
      b ∈ zoneRRs MI s ((recordRows MI s)[j]'hj).zone.val := by
  simp only [dataOf, List.mem_filterMap] at hb
  obtain ⟨r, hr, hrb⟩ := hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨y, hy⟩ := hg.rows _ hr
  have hyb : y = b := Option.some.inj (hy.rr.symm.trans hrb)
  subst hyb
  have hz := hy.zone
  have hzl : ((recordRows MI s)[j]'hj).zone.val < (zoneRows MI s).length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hz
    simp at hz
  exact ⟨j, hj, hrb, hzl, (mem_zoneRRs MI s _ y).mpr ⟨j, hj, rfl, hrb⟩⟩

/-- A held RR of zone `j`, at a name zone `z` of its CLASS contains, is NS
or DS at `z`'s origin: an inner zone would sit below a cut of `z`
(`StoreGood.nested`), and an outer zone holds nothing at or below `z`'s
origin but NS and DS RRs at it (`StoreGood.owned`). -/
theorem other_zone_at (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (z j : Nat)
    (hz : z < (zoneRows MI s).length) (hj : j < (zoneRows MI s).length) (hne : j ≠ z) {m : Dns.Name}
    (hc : (zoneOf MI s z ((zoneRows MI s)[z]'hz)).1.Contains m) {b : Dns.RR} (hb : b ∈ zoneRRs MI s j)
    (hcl : b.rclass = fin16 ((zoneRows MI s)[z]'hz).class) (hbm : Dns.Name.Equiv b.name m) :
    Dns.Name.Equiv b.name (zoneOf MI s z ((zoneRows MI s)[z]'hz)).1.origin ∧
      (b.type.val = Dns.RRType.ns ∨ b.type.val = 43) := by
  obtain ⟨-, -, -, -, hall⟩ := hg.zones _ (zoneOf_mem MI s j hj)
  obtain ⟨hbc, hbo⟩ := hall b hb
  have hcls : ((zoneRows MI s)[j]'hj).class = ((zoneRows MI s)[z]'hz).class := by
    apply UScalar.eq_of_val_eq
    have h1 : (fin16 ((zoneRows MI s)[j]'hj).class).val = (fin16 ((zoneRows MI s)[z]'hz).class).val := by
      rw [← hcl]; exact (congrArg Fin.val hbc).symm
    simpa only [fin16_val] using h1
  have hmj : Dns.Name.AtOrBelow m (zoneOf MI s j ((zoneRows MI s)[j]'hj)).1.origin := below_congr hbm hbo
  rcases DnsResponderLookupExact.suffix_total hc.1 hmj with h | h
  · obtain ⟨c, hcm, hjc⟩ := hg.nested z j hz hj (Ne.symm hne) hcls.symm h
    exact absurd (below_trans hmj hjc) (hc.2 c hcm)
  · have hown := hg.owned j z hj hz hne (by rw [clOf_eq MI s j hj, clOf_eq MI s z hz, hcls])
      (by rw [orgOf_eq MI s j hj, orgOf_eq MI s z hz]; exact h) b hb
      (by rw [orgOf_eq MI s z hz]; exact below_congr (eqv_symm hbm) hc.1)
    rw [orgOf_eq MI s z hz] at hown
    exact hown

/-! ## Whole RRSets in the answer section -/

/-- RFC 2181 5.1 and 5.3.1 for the answer section `A` against the held RRs:
every RRSet with an RR in `A` has a copy of each of its held RRs in `A`; and
when `sig` (a SIG or ANY query), every held SIG at the owner of a SIG in `A`
has a copy in `A`. -/
def RC (held : List Dns.RR) (sig : Prop) (A : List Dns.RR) : Prop :=
  (∀ a ∈ A, ∀ b ∈ held, Dns.SameRRSet a b → ∃ x ∈ A, Dns.SameRR x b) ∧
  (sig → ∀ a ∈ A, a.type.val = 24 → ∀ b ∈ held, Dns.SameOwnerType a b → ∃ x ∈ A, Dns.SameRR x b)

theorem rc_nil (held : List Dns.RR) (sig : Prop) : RC held sig [] :=
  ⟨fun a ha => (by cases ha), fun _ a ha => (by cases ha)⟩

/-- `RC` of `A ++ B` from `RC` of `A` and the two rules for the RRs of `B`. -/
theorem rc_append {held : List Dns.RR} {sig : Prop} {A B : List Dns.RR} (h : RC held sig A)
    (h1 : ∀ a ∈ B, ∀ b ∈ held, Dns.SameRRSet a b → ∃ x ∈ A ++ B, Dns.SameRR x b)
    (h2 : sig → ∀ a ∈ B, a.type.val = 24 → ∀ b ∈ held, Dns.SameOwnerType a b →
      ∃ x ∈ A ++ B, Dns.SameRR x b) : RC held sig (A ++ B) := by
  refine ⟨fun a ha b hb hs => ?_, fun hsig a ha ht b hb hs => ?_⟩
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x, hx, hxb⟩ := h.1 a ha b hb hs
      exact ⟨x, List.mem_append_left _ hx, hxb⟩
    · exact h1 a ha b hb hs
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x, hx, hxb⟩ := h.2 hsig a ha ht b hb hs
      exact ⟨x, List.mem_append_left _ hx, hxb⟩
    · exact h2 hsig a ha ht b hb hs

/-- RRs with no held RR at their owner in their CLASS keep `RC`. -/
theorem rc_append_none {held : List Dns.RR} {sig : Prop} {A B : List Dns.RR} (h : RC held sig A)
    (hn : ∀ a ∈ B, ∀ b ∈ held, b.rclass = a.rclass → ¬ Dns.Name.Equiv a.name b.name) :
    RC held sig (A ++ B) :=
  rc_append h (fun a ha b hb hs => absurd hs.1 (hn a ha b hb hs.2.1.symm))
    (fun _ a ha _ b hb hs => absurd hs.1 (hn a ha b hb hs.2.1.symm))

theorem selects_same {qtype : Nat} {k k' : Nat} (h : Dns.QuestionSelectsType qtype k) (e : k = k') :
    Dns.QuestionSelectsType qtype k' := e ▸ h

/-- A held RR of a row of zone `z`, of a TYPE `qtype` selects, owned by `m`,
has a copy in `A` when `SelIn` holds. -/
theorem selIn_row (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    {z : Usize} {qtype : U16} {m : Dns.Name} {A : List Dns.RR}
    (hS : DnsResponderLookupExact.SelIn (recordRows MI s) (octetsOf MI s) z qtype m A) {c : Dns.RR}
    (hc : c ∈ zoneRRs MI s z.val) (hsel : Dns.QuestionSelectsType qtype.val c.type.val)
    (hcm : Dns.Name.Equiv c.name m) : ∃ x ∈ A, Dns.SameRR x c := by
  obtain ⟨j, hj, hjz, hjc⟩ := (mem_zoneRRs MI s z.val c).mp hc
  obtain ⟨hty, -, -⟩ := rrOf_fields hjc
  refine hS _ (List.getElem_mem hj) c hjc (UScalar.eq_of_val_eq hjz)
    (selects_same hsel (by rw [hty, fin16_val])) hcm

/-- `node`'s RRs: the RRs `Bs` of zone `z` at `m` the QTYPE selects, with
`SelIn` for the answer `A ++ Bs`, keep `RC`. A held RR of the RRSet in
another zone has a copy in `z` (`StoreGood.rrsets`); a held SIG at `m` is in
`z` (`other_zone_at`, a SIG is neither NS nor DS). -/
theorem rc_node (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) {z : Usize}
    (hz : z.val < (zoneRows MI s).length) {qtype : U16} {m : Dns.Name} {sig : Prop}
    (hc : sig → (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hz)).1.Contains m) {A Bs : List Dns.RR}
    (hA : RC (dataOf MI s).held sig A)
    (hB : ∀ x ∈ Bs, DnsResponderLookupExact.SelRR (recordRows MI s) (octetsOf MI s) z qtype m x)
    (hS : DnsResponderLookupExact.SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A ++ Bs)) :
    RC (dataOf MI s).held sig (A ++ Bs) := by
  -- an RR of `Bs` is an RR of zone `z` at `m`
  have hBz : ∀ a ∈ Bs, a ∈ zoneRRs MI s z.val ∧ Dns.QuestionSelectsType qtype.val a.type.val ∧
      Dns.Name.Equiv a.name m := by
    intro a ha
    obtain ⟨r, hr, hra, hrz, hsel, ham⟩ := hB a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨hty, -, -⟩ := rrOf_fields hra
    exact ⟨(mem_zoneRRs MI s z.val a).mpr ⟨j, hj, by rw [hrz], hra⟩,
      selects_same hsel (by rw [hty, fin16_val]), ham⟩
  refine rc_append hA (fun a ha b hb hs => ?_) (fun hs1 a ha ht b hb hs => ?_)
  · obtain ⟨haz, hsel, ham⟩ := hBz a ha
    obtain ⟨j, hj, -, hjl, hbj⟩ := held_row MI hg hb
    by_cases hjz : ((recordRows MI s)[j]'hj).zone.val = z.val
    · rw [hjz] at hbj
      exact selIn_row MI s hS hbj (selects_same hsel (congrArg Fin.val hs.2.2.1))
        (eqv_trans (eqv_symm hs.1) ham)
    · obtain ⟨-, c, hcz, hcb⟩ := hg.rrsets z.val _ hz hjl (Ne.symm hjz) a haz b hbj hs
      have hac : Dns.SameRRSet a c := sameRRSet_trans hs (sameRRSet_symm hcb.1)
      obtain ⟨x, hx, hxc⟩ := selIn_row MI s hS hcz (selects_same hsel (congrArg Fin.val hac.2.2.1))
        (eqv_trans (eqv_symm hac.1) ham)
      exact ⟨x, hx, sameRR_trans hxc hcb⟩
  · obtain ⟨haz, hsel, ham⟩ := hBz a ha
    obtain ⟨j, hj, -, hjl, hbj⟩ := held_row MI hg hb
    have hbt : b.type.val = 24 := by rw [← hs.2.2]; exact ht
    by_cases hjz : ((recordRows MI s)[j]'hj).zone.val = z.val
    · rw [hjz] at hbj
      exact selIn_row MI s hS hbj (selects_same hsel (congrArg Fin.val hs.2.2))
        (eqv_trans (eqv_symm hs.1) ham)
    · obtain ⟨-, -, -, -, hall⟩ := hg.zones _ (zoneOf_mem MI s z.val hz)
      obtain ⟨hac, -⟩ := hall a haz
      obtain ⟨-, hnd⟩ := other_zone_at MI hg z.val _ hz hjl hjz (hc hs1) hbj (hs.2.1.symm.trans hac)
        (eqv_trans (eqv_symm hs.1) ham)
      rw [hbt] at hnd
      simp [Dns.RRType.ns] at hnd

/-- `node`'s CNAME: the CNAME RR `y` of zone `z` keeps `RC` (RFC 1034 3.6.2,
`Dns.CnameExclusive`: every CNAME at its owner is the same RR). -/
theorem rc_cname (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (z : Nat)
    (hz : z < (zoneRows MI s).length) {sig : Prop} {A : List Dns.RR} {y : Dns.RR}
    (hA : RC (dataOf MI s).held sig A) (hy : y ∈ zoneRRs MI s z) (hyc : y.type.val = Dns.RRType.cname) :
    RC (dataOf MI s).held sig (A ++ [y]) := by
  refine rc_append hA (fun a ha b hb hs => ?_) (fun _ a ha ht => ?_)
  · rw [List.mem_singleton] at ha; subst ha
    obtain ⟨j, hj, -, hjl, hbj⟩ := held_row MI hg hb
    by_cases hjz : ((recordRows MI s)[j]'hj).zone.val = z
    · rw [hjz] at hbj
      obtain ⟨-, hcx, -⟩ := hg.zones _ (zoneOf_mem MI s z hz)
      rcases hcx a hy hyc b hbj (eqv_symm hs.1) hs.2.1.symm with h | h | h | h | h | ⟨-, hcan⟩ <;>
        try (exfalso; rw [← hs.2.2.1, hyc] at h; simp [Dns.RRType.cname] at h)
      exact ⟨a, List.mem_append_right _ (List.mem_singleton_self a), hs, hcan.symm⟩
    · obtain ⟨hns, -⟩ := hg.rrsets z _ hz hjl (Ne.symm hjz) a hy b hbj hs
      rw [hyc] at hns; simp [Dns.RRType.cname, Dns.RRType.ns] at hns
  · rw [List.mem_singleton] at ha; subst ha
    rw [hyc] at ht; simp [Dns.RRType.cname] at ht

/-- `dname`'s DNAME RR `y` of zone `z`, added or with a copy in `A` already,
keeps `RC` (`DnameRules`: one DNAME per owner in a zone). -/
theorem rc_dname_row (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (z : Nat)
    (hz : z < (zoneRows MI s).length) {sig : Prop} {A A1 : List Dns.RR} {y : Dns.RR}
    (hA : RC (dataOf MI s).held sig A) (hy : y ∈ zoneRRs MI s z) (hyd : y.type.val = 39)
    (hA1 : (A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) :
    RC (dataOf MI s).held sig A1 ∧ ∃ x ∈ A1, Dns.SameRR x y := by
  -- every held RR of `y`'s RRSet is `y`
  have hone : ∀ b ∈ (dataOf MI s).held, Dns.SameRRSet y b → b = y := by
    intro b hb hs
    obtain ⟨j, hj, -, hjl, hbj⟩ := held_row MI hg hb
    by_cases hjz : ((recordRows MI s)[j]'hj).zone.val = z
    · rw [hjz] at hbj
      obtain ⟨-, -, hdn, -⟩ := hg.zones _ (zoneOf_mem MI s z hz)
      exact (hdn y hy hyd).2 b hbj (by rw [← hs.2.2.1]; exact hyd) (eqv_symm hs.1)
    · obtain ⟨hns, -⟩ := hg.rrsets z _ hz hjl (Ne.symm hjz) y hy b hbj hs
      rw [hyd] at hns; simp [Dns.RRType.ns] at hns
  rcases hA1 with ⟨rfl, hx⟩ | rfl
  · exact ⟨hA, hx⟩
  · refine ⟨rc_append hA (fun a ha b hb hs => ?_) (fun _ a ha ht => ?_),
      y, List.mem_append_right _ (List.mem_singleton_self y), sameRR_refl y⟩
    · rw [List.mem_singleton] at ha; subst ha
      rw [hone b hb hs]
      exact ⟨a, List.mem_append_right _ (List.mem_singleton_self a), sameRR_refl a⟩
    · rw [List.mem_singleton] at ha; subst ha
      rw [hyd] at ht; simp at ht

/-- A name zone `z` contains and holds nothing at or below: no held RR of
the zone's CLASS is owned by it (another zone's RR there would be NS or DS
at `z`'s origin, where `z` holds its apex NS). -/
theorem none_at (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (z : Nat)
    (hz : z < (zoneRows MI s).length) {m : Dns.Name}
    (hc : (zoneOf MI s z ((zoneRows MI s)[z]'hz)).1.Contains m)
    (hnone : ∀ y ∈ zoneRRs MI s z, ¬ Dns.Name.AtOrBelow y.name m) :
    ∀ b ∈ (dataOf MI s).held, b.rclass = fin16 ((zoneRows MI s)[z]'hz).class →
      ¬ Dns.Name.Equiv b.name m := by
  intro b hb hcl hbm
  obtain ⟨j, hj, -, hjl, hbj⟩ := held_row MI hg hb
  by_cases hjz : ((recordRows MI s)[j]'hj).zone.val = z
  · rw [hjz] at hbj
    exact hnone b hbj (below_of_eqv hbm)
  · obtain ⟨hbo, -⟩ := other_zone_at MI hg z _ hz hjl hjz hc hbj hcl hbm
    obtain ⟨r, hr, hro, -, -⟩ := ((zoneRules_iff _ _ _).mp (hg.zones _ (zoneOf_mem MI s z hz))).1
    exact hnone r hr (below_of_eqv (eqv_trans hro (eqv_trans (eqv_symm hbo) hbm)))

/-- RRs owned by such a name, in the zone's CLASS, keep `RC`: the wildcard
copies (RFC 4592 3.3.1) and the synthesized CNAME (RFC 6672 3.2). -/
theorem rc_none (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (z : Nat)
    (hz : z < (zoneRows MI s).length) {m : Dns.Name}
    (hc : (zoneOf MI s z ((zoneRows MI s)[z]'hz)).1.Contains m)
    (hnone : ∀ y ∈ zoneRRs MI s z, ¬ Dns.Name.AtOrBelow y.name m) {sig : Prop} {A B : List Dns.RR}
    (hA : RC (dataOf MI s).held sig A)
    (hB : ∀ a ∈ B, Dns.Name.Equiv a.name m ∧ a.rclass = fin16 ((zoneRows MI s)[z]'hz).class) :
    RC (dataOf MI s).held sig (A ++ B) :=
  rc_append_none hA fun a ha b hb hcl hab =>
    none_at MI hg z hz hc hnone b hb (hcl.trans (hB a ha).2) (eqv_trans (eqv_symm hab) (hB a ha).1)

end DnsResponderLookupSets

#print axioms DnsResponderLookupSets.other_zone_at
#print axioms DnsResponderLookupSets.rc_node
#print axioms DnsResponderLookupSets.rc_cname
#print axioms DnsResponderLookupSets.rc_dname_row
#print axioms DnsResponderLookupSets.none_at
#print axioms DnsResponderLookupSets.rc_none
