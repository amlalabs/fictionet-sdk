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


/-! ## The additional section's guards saying yes -/

theorem A_val : responder.store.A.val = 1 := by unfold responder.store.A; rfl
theorem AAAA_val : responder.store.AAAA.val = 28 := by unfold responder.store.AAAA; rfl

theorem forall₂_slice {α β : Type} {Rel : α → β → Prop} {l : List α} {L : List β} {a b : Nat}
    (h : List.Forall₂ Rel (l.slice a b) L) (j : Nat) (hj1 : a ≤ j) (hj2 : j < b) (hjl : j < l.length) :
    ∃ hk : j - a < L.length, Rel (l[j]'hjl) (L[j - a]'hk) := by
  have hlen : (l.slice a b).length = L.length := h.length_eq
  have hs : j - a < (l.slice a b).length := by rw [List.slice_length]; omega
  have hs' : j - a < L.length := by rw [← hlen]; exact hs
  refine ⟨hs', ?_⟩
  have := DnsResponderLookupRRSets.forall₂_getElem h (j - a) hs hs'
  have e : (l.slice a b)[j - a]'hs = l[j]'hjl := by
    simp only [List.slice, List.getElem_take, List.getElem_drop, Nat.add_sub_cancel' hj1]
  rw [e] at this
  exact this

/-- `rrset_in_reply`'s loop saying yes from answer row `n`: an answer RR has
the zone row's owner, class and type. -/
theorem rrset_in_reply_loop_true (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) :
    ∀ k (n : Usize), rp.answers.val - n.val ≤ k →
      responder.resolve.Server.rrset_in_reply_loop MI s.zones_len s.records_len s.blocked_len s.octets_len
        s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage
        s.arenas.sections s.scratch rp row st n = ok true →
      ∃ x ∈ L.an, DnsResponderLookupRRSets.SameOwnerClassType x y := by
  obtain ⟨st', rows, hst', hrows, hstg, hA, -, -, -, hcnt, fA, -, -, -⟩ := hb
  rw [hst, ok.injEq] at hst'; subst hst'
  intro k
  induction k with
  | zero =>
    intro n hn h
    rw [responder.resolve.Server.rrset_in_reply_loop] at h
    split at h
    · rename_i hlt
      have : n.val < rp.answers.val := by simpa using hlt
      omega
    · simp at h
  | succ k ih =>
    intro n hn h
    rw [responder.resolve.Server.rrset_in_reply_loop] at h
    split at h
    · rename_i hlt
      have hnv : n.val < rp.answers.val := by simpa using hlt
      have hnr : n.val < rows.length := by omega
      have hrs := row_spec MI s rows hrows n hnr
      obtain ⟨r, hr, h⟩ := bind_eq_ok h
      have hr' : responder.write.Server.row MI s n = ok r := hr
      rw [hrs, ok.injEq] at hr'
      subst hr'
      have hsl : (rows.val.slice 0 rp.answers.val).length = rp.answers.val := by
        simp [List.slice, Slice.length] at hcnt ⊢; omega
      have hna : n.val < L.an.length := by rw [hA]; exact hnv
      have hflat : RowFlat (st.val.take rp.staged.val) (rows.val[n.val]'(by simpa [Slice.length] using hnr))
          (L.an[n.val]'hna) := by
        have := DnsResponderLookupRRSets.forall₂_getElem fA n.val (by rw [hsl]; exact hnv) hna
        simpa [List.slice] using this
      split at h
      · rename_i hkc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hkc
        obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
        obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        have ho1' : responder.store.Server.octets MI s = ok o1 := ho1
        rw [hoc, ok.injEq] at ho1'; subst ho1'
        obtain ⟨b, hb', h⟩ := bind_eq_ok h
        obtain ⟨-, hty, hcl, -, -, hat, -, -, -, hv, -⟩ := hflat
        obtain ⟨rest, hrest⟩ := drop_of_at hat
        obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_same_name_rfc st oc _ _ _ y.name _ _ hv hrow.owner.1
          hrest (DnsResponderStore.drop_of_nameAt oc hov hrow.owner)
        rw [hc, ok.injEq] at hb'; subst hb'
        split at h
        · rename_i hbt
          obtain ⟨hyt, hyc, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
          refine ⟨_, List.getElem_mem hna, hcv.mp hbt, ?_, ?_⟩
          · apply Fin.ext; rw [hcl, hkc.2, hyc, DnsResponderStore.fin16_val]
          · apply Fin.ext; rw [hty, hkc.1, hyt, DnsResponderStore.fin16_val]
        · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
          exact ih n1 (by have := add_one_val hn1; omega) h
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        exact ih n1 (by have := add_one_val hn1; omega) h
    · simp at h

/-- `rrset_in_reply` true for zone row `row` (RR `y`): an answer RR has `y`'s
owner, class and type. -/
theorem rrset_in_reply_true (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.rrset_in_reply MI s rp row = ok true) :
    ∃ x ∈ L.an, DnsResponderLookupRRSets.SameOwnerClassType x y := by
  unfold responder.resolve.Server.rrset_in_reply at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  exact rrset_in_reply_loop_true MI hlaw hg hb row hrow st hst _ 0#usize le_rfl h

/-- `record_in_reply` true for zone row `row` (RR `y`): a glue or other
address RR of the reply is the same RR as `y`. -/
theorem record_in_reply_true (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.record_in_reply MI s rp row = ok true) :
    ∃ x ∈ L.gl ++ L.ex, Dns.SameRR x y := by
  obtain ⟨st, rows, hst, hrows, hstg, hA, hN, hG, hE, hcnt, fA, fN, fG, fE⟩ := hb
  unfold responder.resolve.Server.record_in_reply at h
  obtain ⟨opt, hopt, h⟩ := bind_eq_ok h
  have hoptv : opt.val = optN rp := by
    unfold optN
    cases hro : rp.opt <;> simp [hro] at hopt <;> subst hopt <;> rfl
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨start, hstart, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  have hiv := add_val hi
  have hsv := add_val hstart
  have hi1v := add_val hi1
  have henv := add_val hen
  suffices H : ∀ k (n : Usize), en.val - n.val ≤ k → start.val ≤ n.val →
      responder.resolve.Server.record_in_reply_loop MI s row en n = ok true →
      ∃ x ∈ L.gl ++ L.ex, Dns.SameRR x y from H _ start le_rfl le_rfl h
  intro k
  induction k with
  | zero =>
    intro n hn hsn h
    rw [responder.resolve.Server.record_in_reply_loop] at h
    split at h
    · rename_i hlt
      have : n.val < en.val := by simpa using hlt
      omega
    · simp at h
  | succ k ih =>
    intro n hn hsn h
    rw [responder.resolve.Server.record_in_reply_loop] at h
    split at h
    · rename_i hlt
      have hnv : n.val < en.val := by simpa using hlt
      have hnr : n.val < rows.length := by omega
      have hrs := row_spec MI s rows hrows n hnr
      obtain ⟨r, hr, h⟩ := bind_eq_ok h
      have hr' : responder.write.Server.row MI s n = ok r := hr
      rw [hrs, ok.injEq] at hr'
      subst hr'
      obtain ⟨b, hb', h⟩ := bind_eq_ok h
      split at h
      · rename_i hbt
        subst hbt
        have hnl : n.val < rows.val.length := by simpa [Slice.length] using hnr
        by_cases hng : n.val < rp.answers.val + rp.authorities.val + optN rp + rp.glue.val
        · obtain ⟨hk, hf⟩ := forall₂_slice fG n.val (by omega) hng hnl
          exact ⟨_, List.mem_append_left _ (List.getElem_mem hk),
            DnsResponderLookupExact.same_as_row_true MI hlaw hg hst hf hrow hb'⟩
        · obtain ⟨hk, hf⟩ := forall₂_slice fE n.val (by omega) (by omega) hnl
          exact ⟨_, List.mem_append_right _ (List.getElem_mem hk),
            DnsResponderLookupExact.same_as_row_true MI hlaw hg hst hf hrow hb'⟩
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih n1 (by omega) (by omega) h
    · simp at h

/-! ## Additional section processing finds every address -/

/-- Every A RR (and with `six` every AAAA RR) of rows `rows` before `bound`,
of CLASS `cls`, owned by `n`, has a copy in the answer or additional
section of `L`. -/
def AddrsIn (rows : List responder.RecordRow) (o : Dns.Bytes) (n : Dns.Name) (six : Bool) (cls : U16)
    (L : Secs) (bound : Nat) : Prop :=
  ∀ j (hj : j < rows.length), j < bound → ∀ a, rrOf o (rows[j]'hj) = some a → a.rclass.val = cls.val →
    Dns.Name.Equiv a.name n → (a.type.val = 1 ∨ (six = true ∧ a.type.val = 28)) →
    ∃ x ∈ L.an ++ L.gl ++ L.ex, Dns.SameRR x a

theorem addrsIn_mono {rows : List responder.RecordRow} {o : Dns.Bytes} {n : Dns.Name} {six : Bool} {cls : U16}
    {L L' : Secs} {b b' : Nat} (h : AddrsIn rows o n six cls L b) (hb : b' ≤ b)
    (hL : ∀ x, x ∈ L.an ++ L.gl ++ L.ex → x ∈ L'.an ++ L'.gl ++ L'.ex) : AddrsIn rows o n six cls L' b' :=
  fun j hj hjb a ha hc he ht => by
    obtain ⟨x, hx, hxa⟩ := h j hj (by omega) a ha hc he ht
    exact ⟨x, hL x hx, hxa⟩

theorem addrsIn_succ {rows : List responder.RecordRow} {o : Dns.Bytes} {n : Dns.Name} {six : Bool} {cls : U16}
    {L : Secs} {i : Nat} (h : AddrsIn rows o n six cls L i)
    (hi : ∀ (hj : i < rows.length) a, rrOf o (rows[i]'hj) = some a → a.rclass.val = cls.val →
      Dns.Name.Equiv a.name n → (a.type.val = 1 ∨ (six = true ∧ a.type.val = 28)) →
      ∃ x ∈ L.an ++ L.gl ++ L.ex, Dns.SameRR x a) : AddrsIn rows o n six cls L (i + 1) := by
  intro j hj hjb a ha hc he ht
  by_cases hji : j = i
  · subst hji; exact hi hj a ha hc he ht
  · exact h j hj (by omega) a ha hc he ht

theorem covered_addr {r : Dns.RR} (h : r.type.val = 1 ∨ r.type.val = 28) : r.covered = none := by
  unfold Dns.RR.covered
  split
  · exfalso; omega
  · rfl

/-- `addresses_of`'s loop, adding into the glue or other addresses, with the
answer section `A` whole (`RC`): afterwards every A (and with `six` AAAA) RR
of the class held for the name `n` at `t` has a copy in the answer or
additional section (RFC 1035 3.3.11, RFC 3596 3). A row it does not add has
its RRSet in the answer section (`rrset_in_reply`, then whole) or a copy in
the additional section (`record_in_reply`). -/
theorem addresses_of_loop_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} (t : Usize) (six : Bool)
    (cls : U16) (part : responder.resolve.Part) (hpart : part = .Glue ∨ part = .Extra) (n : Dns.Name)
    (hnv : n.Valid) (rows : List responder.RecordRow) (o : Dns.Bytes) (hRC : RC held sig A) :
    ∀ k ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ k → DnsResponderLookupNegative.AInv MI config held ph A s rp →
      rank ph ≤ rank part → recordRows MI s = rows → octetsOf MI s = o →
      DnsResponderLookupExact.StagedName MI s rp t n →
      (∀ L, Built MI s rp L → AddrsIn rows o n six cls L i.val) →
      responder.resolve.Server.addresses_of_loop MI s rp t six cls part i = ok (r, s', rp') →
      r = .Ok () → ∀ L, Built MI s' rp' L → AddrsIn rows o n six cls L s.records_len.val := by
  have hp1 : 1 ≤ rank part := by rcases hpart with rfl | rfl <;> simp [rank]
  have hmemA : ∀ (L : Secs) y x, x ∈ L.an ++ L.gl ++ L.ex → x ∈ (L.add part y).an ++ (L.add part y).gl ++
      (L.add part y).ex := by
    intro L y x hx; rcases hpart with rfl | rfl <;> simp [Secs.add] at hx ⊢ <;> tauto
  have hmemY : ∀ (L : Secs) y, y ∈ (L.add part y).an ++ (L.add part y).gl ++ (L.add part y).ex := by
    intro L y; rcases hpart with rfl | rfl <;> simp [Secs.add]
  intro k
  induction k with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph hrows ho hS hAd h
    rw [responder.resolve.Server.addresses_of_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact fun _ L hb => addrsIn_mono (hAd L hb) (by omega) (fun x hx => hx)
  | succ k ih =>
    intro ph s rp i r s' rp' hn hI hph hrows ho hS hAd h
    rw [responder.resolve.Server.addresses_of_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      have hg := hI.good
      obtain ⟨hil, y, hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) i hi
      obtain ⟨row, hrow', h⟩ := bind_eq_ok h
      rw [hrec, ok.injEq] at hrow'; subst hrow'
      obtain ⟨hyt, hyc, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
      have hyrow : ∀ (hj : i.val < rows.length) a, rrOf o (rows[i.val]'hj) = some a → a = y := by
        intro hj a ha
        subst hrows; subst ho
        exact Option.some.inj (ha.symm.trans hrow.rr)
      -- the rows the loop passes over keep `AddrsIn` when their row cannot be wanted
      have skip : ∀ (hno : ∀ a, a = y → a.rclass.val = cls.val → Dns.Name.Equiv a.name n →
          (a.type.val = 1 ∨ (six = true ∧ a.type.val = 28)) → False) (i1 : Usize), i1.val = i.val + 1 →
          ∀ L, Built MI s rp L → AddrsIn rows o n six cls L i1.val := by
        intro hno i1 hi1 L hb
        rw [hi1]
        exact addrsIn_succ (hAd L hb) fun hj a ha hc he ht => (hno a (hyrow hj a ha) hc he ht).elim
      split at h
      · rename_i hcond
        obtain ⟨oc, hoc', h⟩ := bind_eq_ok h
        obtain ⟨st, hst', h⟩ := bind_eq_ok h
        obtain ⟨b, hb0, h⟩ := bind_eq_ok h
        obtain ⟨oc0, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
        have hoc'' : responder.store.Server.octets MI s = ok oc := hoc'
        rw [hoc, ok.injEq] at hoc''; subst hoc''
        obtain ⟨rest2, hrest2⟩ := drop_of_at (hS st hst')
        obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc0 st _ _ y.name n _ _ hrow.owner.1 hnv
          (DnsResponderStore.drop_of_nameAt oc0 hov hrow.owner) hrest2
        rw [hc, ok.injEq] at hb0; subst hb0
        split at h
        · rename_i hbt
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          split at h
          · rename_i hnb
            obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨L0, hb0, -, ho0, -⟩ := hI.rows
            obtain ⟨hm1, e1, e2, e3, hadd⟩ := DnsResponderLookupNegative.add_ainv MI hlaw hI part hph hp1 i .Own []
              hi (fun a l h => by cases h) (addrRow_of_test MI hlaw hg part i hi hrec hcond) h1
            obtain ⟨-, -, -, hadd'⟩ := add_built MI hlaw hg rp L0 part i .Own [] hi hb0 (open_mono ho0 hph)
              (fun a l h => by cases h) h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have hi1v := add_one_val hi1
              obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
              obtain ⟨hil', y', hy', hbL, -, -⟩ := hadd' _ (branch_cont hcf)
              have hyy : y' = y := Option.some.inj (hy'.symm.trans hrow.rr)
              subst hyy
              have hbL' : Built MI s1 rp1 (L0.add part y') := hbL
              obtain ⟨hr1, ho1, hl1, -⟩ := DnsResponderLookupExact.keeps_rows MI hm1.keeps
              have hAd1 : ∀ L, Built MI s1 rp1 L → AddrsIn rows o n six cls L i1.val := by
                intro L hb
                rw [← DnsResponderLookupNegative.built_unique hbL' hb, hi1v]
                refine addrsIn_succ (addrsIn_mono (hAd L0 hb0) le_rfl (hmemA L0 y')) ?_
                intro hj a ha _ _ _
                rw [hyrow hj a ha]
                exact ⟨y', hmemY L0 y', sameRR_refl y'⟩
              have := ih part s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl
                (hr1.trans hrows) (ho1.trans ho) (DnsResponderLookupExact.StagedName.moves MI hlaw hS hm1) hAd1 h
              rw [hl1] at this
              exact this
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              obtain ⟨e, rfl⟩ := from_residual_err hr2
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact fun h => by cases h
          · rename_i hnb
            have hor : b1 = true ∨ b2 = true := by revert hnb; cases b1 <;> cases b2 <;> simp
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have hi1v := add_one_val hi1
            refine ih ph s rp i1 r s' rp' (by omega) hI hph hrows ho hS ?_ h
            intro L hb
            rw [hi1v]
            refine addrsIn_succ (hAd L hb) ?_
            intro hj a ha hcl he ht
            rw [hyrow hj a ha] at hcl he ht
            rw [hyrow hj a ha]
            rcases hor with rfl | rfl
            · obtain ⟨x, hx, hxs⟩ := rrset_in_reply_true MI hlaw hg hb _ hrow hb1
              have hxt : x.type.val = 1 ∨ x.type.val = 28 := by
                rw [hxs.2.2]; rcases ht with h1 | ⟨-, h1⟩ <;> omega
              have hyt' : y.type.val = 1 ∨ y.type.val = 28 := by rcases ht with h1 | ⟨-, h1⟩ <;> omega
              have hss : Dns.SameRRSet x y :=
                ⟨hxs.1, hxs.2.1, hxs.2.2, by rw [covered_addr hxt, covered_addr hyt'],
                  fun h30 => absurd h30 (by omega)⟩
              obtain ⟨L1, hb1', -, -, hLA⟩ := hI.rows
              have hLL := DnsResponderLookupNegative.built_unique hb1' hb
              subst hLL
              have hyh : y ∈ held := by
                rw [← hI.data]; exact held_of_row MI s i.val hil hrow.rr
              obtain ⟨x', hx', hx'y⟩ := hRC.1 x (by rw [← hLA]; exact hx) y hyh hss
              exact ⟨x', List.mem_append_left _ (List.mem_append_left _ (by rw [hLA]; exact hx')), hx'y⟩
            · obtain ⟨x, hx, hxy⟩ := record_in_reply_true MI hlaw hg hb _ hrow hb2
              refine ⟨x, ?_, hxy⟩
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (List.mem_append_right _ hx)
              · exact List.mem_append_right _ hx
        · rename_i hbf
          obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          refine ih ph s rp i1 r s' rp' (by have := add_one_val hi1; omega) hI hph hrows ho hS
            (skip (fun a ha _ he _ => by subst ha; exact hbf (hcv.mpr he)) i1 (add_one_val hi1)) h
      · rename_i hcond
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        refine ih ph s rp i1 r s' rp' (by have := add_one_val hi1; omega) hI hph hrows ho hS
          (skip (fun a ha hcl _ ht => ?_) i1 (add_one_val hi1)) h
        rw [ha] at hcl ht
        have hcls : y.rclass.val = (fin16 ((recordRows MI s)[i.val]'hil).class).val := by rw [hyc]
        have hc' : ((recordRows MI s)[i.val]'hil).class = cls :=
          UScalar.eq_of_val_eq (by rw [← DnsResponderStore.fin16_val, ← hcls]; exact hcl)
        have hty : y.type.val = ((recordRows MI s)[i.val]'hil).kind.val := by
          rw [hyt, DnsResponderStore.fin16_val]
        apply hcond
        rcases ht with h1 | ⟨h6, h1⟩
        · have hk : ((recordRows MI s)[i.val]'hil).kind = responder.store.A :=
            UScalar.eq_of_val_eq (by rw [← hty, h1, A_val])
          simp [hk, hc']
        · have hk : ((recordRows MI s)[i.val]'hil).kind = responder.store.AAAA :=
            UScalar.eq_of_val_eq (by rw [← hty, h1, AAAA_val])
          simp [hk, hc', h6]
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rename_i hlt
      have : s.records_len.val ≤ i.val := by simpa using hlt
      exact fun _ L hb => addrsIn_mono (hAd L hb) this (fun x hx => hx)


/-! ## The target of an RR's additional section processing -/

theorem MX_val : responder.store.MX.val = 15 := by unfold responder.store.MX; rfl
theorem SRV_val : responder.store.SRV.val = 33 := by unfold responder.store.SRV; rfl

/-- The TYPE whose RDATA format is `f` (NS, MD, MF, MB or MX). -/
theorem fmt_kind_one (T C n : Nat) (f : Dns.RDataFormat)
    (hf : f = .ns ∧ n = 2 ∨ f = .md ∧ n = 3 ∨ f = .mf ∧ n = 4 ∨ f = .mb ∧ n = 7 ∨ f = .mx ∧ n = 15)
    (h : Dns.rdataFormat T C = f) : T = n := by
  unfold Dns.rdataFormat at h
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [ite_eq_iff, reduceCtorEq, false_and, and_false, or_false, false_or, and_true, true_and] at h <;>
    simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx] at h <;> omega

theorem fmt_kind (T C : Nat) :
    (Dns.rdataFormat T C = .ns → T = 2) ∧ (Dns.rdataFormat T C = .md → T = 3) ∧
    (Dns.rdataFormat T C = .mf → T = 4) ∧ (Dns.rdataFormat T C = .mb → T = 7) ∧
    (Dns.rdataFormat T C = .mx → T = 15) :=
  ⟨fmt_kind_one T C 2 .ns (by simp), fmt_kind_one T C 3 .md (by simp), fmt_kind_one T C 4 .mf (by simp),
    fmt_kind_one T C 7 .mb (by simp), fmt_kind_one T C 15 .mx (by simp)⟩

theorem rdataFormat_srv (C : Nat) : Dns.rdataFormat 33 C = (if C = Dns.RRClass.inet then .srv else .unknown) := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt,
      Dns.RRType.aaaa]

theorem usize_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val := by
  obtain ⟨c, hc, -⟩ := Library.ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨c, hc, add_val hc⟩

theorem kind_ne {k : U16} {n : Nat} (hk : k.val = n) (c : U16) (m : Nat) (hc : c.val = m) (h : n ≠ m) :
    k ≠ c :=
  fun e => h (by rw [← hk, ← hc, e])

theorem kind_eq {k : U16} {n : Nat} (hk : k.val = n) (c : U16) (hc : c.val = n) : k = c :=
  UScalar.eq_of_val_eq (by rw [hk, hc])

/-- `target` on a reply row: for an RR with an additional section target
(`Dns.additionalTarget`), it finds that name in the stage, with the same
choice of AAAA. -/
theorem target_spec (st : Slice U8) {k : Nat} {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR}
    (hr : RowFlat (st.val.take k) r x) (hmax : st.length ≤ Usize.max) {nm : Dns.Name} {six : Bool}
    (ht : Dns.additionalTarget x = some (nm, six)) :
    ∃ t : Usize, responder.resolve.target r.kind st r.data.start = ok (some (t, six)) ∧ nm.Valid ∧
      Dns.Wire.At (wireOf (st.val.take k)) t.val nm.flat := by
  obtain ⟨-, htype, -, -, -, -, hdend, hdat, hdle, -, hfits⟩ := hr
  have hlk : (st.val.take k).length ≤ Usize.max := by
    have : (st.val.take k).length ≤ st.val.length := by simp
    have : st.length = st.val.length := rfl
    omega
  have hNS := DnsResponderStore.NS_val
  unfold Dns.additionalTarget at ht
  split at ht
  · rename_i n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).1 hfm
    have hK : r.kind = responder.store.NS := kind_eq (by rw [← htype, hT]) responder.store.NS hNS
    unfold responder.resolve.target
    exact ⟨r.data.start, by simp [hK], hfits, hdat⟩
  · rename_i p n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).2.2.2.2 hfm
    have hK : r.kind = responder.store.MX := kind_eq (by rw [← htype, hT]) responder.store.MX MX_val
    have h1 := kind_ne (by rw [← htype, hT]) responder.store.NS 2 hNS (by omega)
    have h3 := kind_ne (by rw [← htype, hT]) 3#u16 3 (by simp) (by omega)
    have h4 := kind_ne (by rw [← htype, hT]) 4#u16 4 (by simp) (by omega)
    have h7 := kind_ne (by rw [← htype, hT]) 7#u16 7 (by simp) (by omega)
    simp only [Dns.flatRData] at hdat hdend
    have hbl : (Dns.beBytes 2 p.val).length = 2 := by simp [Dns.Wire.length_beBytes]
    obtain ⟨-, hat2⟩ := Dns.Wire.at_append.mp hdat
    rw [hbl] at hat2
    have hfp := DnsResponderLookupExact.flat_pos n
    have h2 : (2#usize).val = 2 := by simp
    obtain ⟨t, ht2, htv⟩ := usize_add_ok r.data.start 2#usize (by
      have : r.data.end.val ≤ (st.val.take k).length := hdle
      simp only [List.length_append, hbl] at hdend
      rw [h2]; omega)
    unfold responder.resolve.target
    refine ⟨t, ?_, hfits, by rw [htv, h2]; exact hat2⟩
    simp [h1, h3, h4, h7, eq_true hK, ht2]
  · rename_i n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).2.2.2.1 hfm
    have hK : r.kind = 7#u16 := kind_eq (by rw [← htype, hT]) 7#u16 (by simp)
    have h1 := kind_ne (by rw [← htype, hT]) responder.store.NS 2 hNS (by omega)
    unfold responder.resolve.target
    exact ⟨r.data.start, by simp [h1, eq_true hK], hfits, hdat⟩
  · rename_i n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).2.1 hfm
    have hK : r.kind = 3#u16 := kind_eq (by rw [← htype, hT]) 3#u16 (by simp)
    have h1 := kind_ne (by rw [← htype, hT]) responder.store.NS 2 hNS (by omega)
    unfold responder.resolve.target
    exact ⟨r.data.start, by simp [h1, eq_true hK], hfits, hdat⟩
  · rename_i n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).2.2.1 hfm
    have hK : r.kind = 4#u16 := kind_eq (by rw [← htype, hT]) 4#u16 (by simp)
    have h1 := kind_ne (by rw [← htype, hT]) responder.store.NS 2 hNS (by omega)
    unfold responder.resolve.target
    exact ⟨r.data.start, by simp [h1, eq_true hK], hfits, hdat⟩
  · rename_i f n hrd
    split at ht
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
      obtain ⟨h33, hne⟩ := hc
      rw [hrd] at hfits hdat hdend
      generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
      rw [h33, rdataFormat_srv] at hfm
      split at hfm
      · subst hfm
        obtain ⟨hv, ⟨hf6, -⟩, -⟩ := hfits
        have hv1 : n.Valid := hv n (by simp)
        simp only [Dns.flatRData, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hdat hdend
        obtain ⟨-, hat2⟩ := Dns.Wire.at_append.mp hdat
        rw [hf6] at hat2
        have hfp := DnsResponderLookupExact.flat_pos n
        have h6 : (6#usize).val = 6 := by simp
        obtain ⟨t, ht2, htv⟩ := usize_add_ok r.data.start 6#usize (by
          have : r.data.end.val ≤ (st.val.take k).length := hdle
          simp only [List.length_append, hf6] at hdend
          rw [h6]; omega)
        have hat2' : Dns.Wire.At (wireOf (st.val.take k)) t.val n.flat := by rw [htv, h6]; exact hat2
        -- the first octet of a name other than the root is its first label's length
        obtain ⟨l, ls, rfl⟩ : ∃ l ls, n = l :: ls := by
          cases n with
          | nil => exact absurd rfl hne
          | cons l ls => exact ⟨l, ls, rfl⟩
        have hl : 1 ≤ l.length ∧ l.length ≤ 63 := hv1.1 l (by simp)
        have hat3 : Dns.Wire.At (wireOf st.val) t.val (Dns.Name.flat (l :: ls)) :=
          at_prefix (List.take_prefix _ _) hat2'
        have h0 : 0 < (Dns.Name.flat (l :: ls)).length := DnsResponderLookupExact.flat_pos _
        obtain ⟨c, hc1, hcv⟩ := DnsResponderStore.octet_spec st t
        have hoc := Dns.Wire.at_octet hat3 h0
        simp only [Nat.add_zero] at hoc
        have hcz : ¬ c.val = 0 := by
          intro hc0
          rw [hc0, hoc] at hcv
          have hfirst : (Dns.Name.flat (l :: ls))[0]'h0 = l.length.toUInt8 := by
            simp [Dns.Name.flat]
          rw [hfirst, Dns.Wire.toUInt8_toNat (by omega)] at hcv
          omega
        have hK : r.kind = responder.store.SRV := kind_eq (by rw [← htype, h33]) responder.store.SRV SRV_val
        have h1 := kind_ne (by rw [← htype, h33]) responder.store.NS 2 hNS (by omega)
        have h3 := kind_ne (by rw [← htype, h33]) 3#u16 3 (by simp) (by omega)
        have h4 := kind_ne (by rw [← htype, h33]) 4#u16 4 (by simp) (by omega)
        have h7 := kind_ne (by rw [← htype, h33]) 7#u16 7 (by simp) (by omega)
        have h15 := kind_ne (by rw [← htype, h33]) responder.store.MX 15 MX_val (by omega)
        unfold responder.resolve.target
        refine ⟨t, ?_, hv1, hat2'⟩
        simp [h1, h3, h4, h7, h15, eq_true hK, ht2, hc1, hcz]
      · subst hfm
        obtain ⟨-, hl, -⟩ := hfits
        simp [Dns.Wire.ExtLayout] at hl
    · simp at ht
  · simp at ht


/-! ## The passes of additional section processing -/

/-- `addresses_of`'s loop keeps whatever adding a glue or other address
keeps. -/
theorem addresses_of_loop_keep (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} (t : Usize) (six : Bool) (cls : U16)
    (part : responder.resolve.Part) (hpart : part = .Glue ∨ part = .Extra) (P : Secs → Prop)
    (hP : ∀ L y, P L → P (L.add part y)) :
    ∀ k ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ k → DnsResponderLookupNegative.AInv MI config held ph A s rp →
      rank ph ≤ rank part → (∀ L, Built MI s rp L → P L) →
      responder.resolve.Server.addresses_of_loop MI s rp t six cls part i = ok (r, s', rp') →
      r = .Ok () → ∀ L, Built MI s' rp' L → P L := by
  have hp1 : 1 ≤ rank part := by rcases hpart with rfl | rfl <;> simp [rank]
  intro k
  induction k with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph hS h
    rw [responder.resolve.Server.addresses_of_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact fun _ => hS
  | succ k ih =>
    intro ph s rp i r s' rp' hn hI hph hS h
    rw [responder.resolve.Server.addresses_of_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, hrow, h⟩ := bind_eq_ok h
      split at h
      · rename_i hcond
        obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨b1, -, h⟩ := bind_eq_ok h
          obtain ⟨b2, -, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨L0, hb0, -, ho0, -⟩ := hI.rows
            obtain ⟨hm1, -, -, -, hadd⟩ := DnsResponderLookupNegative.add_ainv MI hlaw hI part hph hp1 i .Own []
              hi (fun a l h => by cases h) (addrRow_of_test MI hlaw hI.good part i hi hrow hcond) h1
            obtain ⟨-, -, -, hadd'⟩ := add_built MI hlaw hI.good rp L0 part i .Own [] hi hb0 (open_mono ho0 hph)
              (fun a l h => by cases h) h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
              obtain ⟨-, y, -, hbL, -, -⟩ := hadd' _ (branch_cont hcf)
              have hbL' : Built MI s1 rp1 (L0.add part y) := hbL
              have hS1 : ∀ L, Built MI s1 rp1 L → P L := fun L hb => by
                rw [← DnsResponderLookupNegative.built_unique hbL' hb]; exact hP L0 y (hS L0 hb0)
              exact ih part s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl hS1 h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              obtain ⟨e, rfl⟩ := from_residual_err hr2
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact fun h => by cases h
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            exact ih ph s rp i1 r s' rp' (by omega) hI hph hS h
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih ph s rp i1 r s' rp' (by omega) hI hph hS h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih ph s rp i1 r s' rp' (by omega) hI hph hS h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact fun _ => hS

theorem addrPart_cases (glue : Bool) : addrPart glue = .Glue ∨ addrPart glue = .Extra := by
  unfold addrPart; split <;> simp

theorem addrPart_of {glue : Bool} {part : responder.resolve.Part}
    (h : (if glue then ok responder.resolve.Part.Glue else ok responder.resolve.Part.Extra :
      Result responder.resolve.Part) = ok part) : part = addrPart glue := by
  unfold addrPart; split at h <;> rename_i hg <;> simp only [ok.injEq] at h <;> subst h <;> simp [hg]

theorem addresses_of_keep (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) (t : Usize) (six : Bool) (cls : U16)
    (glue : Bool) (hph : rank ph ≤ rank (addrPart glue)) (P : Secs → Prop)
    (hP : ∀ L y, P L → P (L.add (addrPart glue) y)) (hS : ∀ L, Built MI s rp L → P L) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    r = .Ok () → ∀ L, Built MI s' rp' L → P L := by
  unfold responder.resolve.Server.addresses_of at h
  obtain ⟨part, hpart, h⟩ := bind_eq_ok h
  have hp := addrPart_of hpart
  subst hp
  exact addresses_of_loop_keep MI hlaw t six cls _ (addrPart_cases glue) P hP _ ph s rp 0#usize r s' rp' le_rfl
    hI hph hS h

theorem addresses_of_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) (hRC : RC held sig A) (t : Usize) (six : Bool)
    (cls : U16) (glue : Bool) (hph : rank ph ≤ rank (addrPart glue)) (n : Dns.Name) (hnv : n.Valid)
    (hS : DnsResponderLookupExact.StagedName MI s rp t n) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    r = .Ok () → ∀ L, Built MI s' rp' L →
      AddrsIn (recordRows MI s) (octetsOf MI s) n six cls L s.records_len.val := by
  unfold responder.resolve.Server.addresses_of at h
  obtain ⟨part, hpart, h⟩ := bind_eq_ok h
  have hp := addrPart_of hpart
  subst hp
  exact addresses_of_loop_addrs MI hlaw t six cls _ (addrPart_cases glue) n hnv _ _ hRC _ ph s rp 0#usize r s' rp'
    le_rfl hI hph rfl rfl hS (fun L _ j _ hj0 => absurd hj0 (by simp)) h

/-- Every A RR (and with `six` every AAAA RR) held for `nm` in the CLASS of
`x` has a copy in the answer or additional section of `L`
(`Dns.AdditionalAddresses` for one target). -/
def AddrAt (held : List Dns.RR) (L : Secs) (x : Dns.RR) (nm : Dns.Name) (six : Bool) : Prop :=
  ∀ a ∈ held, Dns.Name.Equiv a.name nm → a.rclass = x.rclass →
    (a.type.val = 1 ∨ (six = true ∧ a.type.val = 28)) → ∃ y ∈ L.an ++ L.gl ++ L.ex, Dns.SameRR y a

theorem addrAt_mono {held : List Dns.RR} {L L' : Secs} {x : Dns.RR} {nm : Dns.Name} {six : Bool}
    (h : AddrAt held L x nm six) (hL : ∀ y, y ∈ L.an ++ L.gl ++ L.ex → y ∈ L'.an ++ L'.gl ++ L'.ex) :
    AddrAt held L' x nm six := fun a ha hn hc ht => by
  obtain ⟨y, hy, hya⟩ := h a ha hn hc ht; exact ⟨y, hL y hy, hya⟩

theorem addrAt_of (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X}
    {held : List Dns.RR} (hd : (dataOf MI s).held = held) {nm : Dns.Name} {six : Bool} {cls : U16} {L : Secs}
    (h : AddrsIn (recordRows MI s) (octetsOf MI s) nm six cls L s.records_len.val)
    (hlen : (recordRows MI s).length = s.records_len.val) {x : Dns.RR} (hcx : x.rclass.val = cls.val) :
    AddrAt held L x nm six := fun a ha hn hc ht => by
  rw [← hd] at ha
  simp only [dataOf, List.mem_filterMap] at ha
  obtain ⟨r, hr, hra⟩ := ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  exact h j hj (by omega) a hra (by rw [hc]; exact hcx) hn ht

/-- Which targets a pass takes: an NS RR's target at or below its owner for
the glue pass, every other one for the next, all for `Pick.All`. -/
def PickOk (pick : responder.resolve.Pick) (x : Dns.RR) (nm : Dns.Name) : Prop :=
  match pick with
  | .Glue => x.type.val = 2 ∧ Dns.Name.AtOrBelow nm x.name
  | .NotGlue => ¬ (x.type.val = 2 ∧ Dns.Name.AtOrBelow nm x.name)
  | .All => True

/-- The RRs `X[j]` for `fr ≤ j < bound` whose target the pass takes have
their addresses in `L`. -/
def TargetsIn (held : List Dns.RR) (pick : responder.resolve.Pick) (X : List Dns.RR) (L : Secs)
    (fr bound : Nat) : Prop :=
  ∀ j (hj : j < X.length), fr ≤ j → j < bound → ∀ nm six, Dns.additionalTarget (X[j]'hj) = some (nm, six) →
    PickOk pick (X[j]'hj) nm → AddrAt held L (X[j]'hj) nm six

/-- What a pass keeps of the reply: the answer and authority sections, and
the addresses found so far. -/
def PassKeeps (held : List Dns.RR) (pick : responder.resolve.Pick) (A NS : List Dns.RR) (fr n : Nat) (L : Secs) :
    Prop :=
  L.an = A ∧ L.ns = NS ∧ TargetsIn held pick (A ++ NS) L fr n

theorem passKeeps_add {held : List Dns.RR} {pick : responder.resolve.Pick} {A NS : List Dns.RR} {fr n : Nat}
    {part : responder.resolve.Part} (hpart : part = .Glue ∨ part = .Extra) (L : Secs) (y : Dns.RR)
    (h : PassKeeps held pick A NS fr n L) : PassKeeps held pick A NS fr n (L.add part y) := by
  obtain ⟨ha, hn, ht⟩ := h
  have hmem : ∀ x, x ∈ L.an ++ L.gl ++ L.ex → x ∈ (L.add part y).an ++ (L.add part y).gl ++ (L.add part y).ex := by
    intro x hx; rcases hpart with rfl | rfl <;> simp [Secs.add] at hx ⊢ <;> tauto
  refine ⟨?_, ?_, fun j hj h1 h2 nm six hat hp => addrAt_mono (ht j hj h1 h2 nm six hat hp) hmem⟩
  · rcases hpart with rfl | rfl <;> exact ha
  · rcases hpart with rfl | rfl <;> exact hn

theorem pickPart_cases (pick : responder.resolve.Pick) : pickPart pick = .Glue ∨ pickPart pick = .Extra := by
  cases pick <;> simp [pickPart]

/-- Row `n` of a reply with answer `A` and authority `NS`, before the
additional section, is the RR `(A ++ NS)[n]`. -/
theorem row_of_secs {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} {st : Slice U8} {rows : Slice fictionet_proto_dns.dns_message.Record}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
    (hb : Built MI s rp L) (n : Nat) (hn : n < L.an.length + L.ns.length) :
    ∃ (hnr : n < rows.val.length) (hx : n < (L.an ++ L.ns).length),
      RowFlat (st.val.take rp.staged.val) (rows.val[n]'hnr) ((L.an ++ L.ns)[n]'hx) := by
  obtain ⟨st', rows', hst', hrows', hstg, hA, hN, hG, hE, hcnt, fA, fN, fG, fE⟩ := hb
  rw [hst, ok.injEq] at hst'; subst hst'
  rw [hrows, ok.injEq] at hrows'; subst hrows'
  have hnr : n < rows.val.length := by
    have : rows.length = rows.val.length := rfl
    omega
  refine ⟨hnr, by simp; omega, ?_⟩
  by_cases hna : n < L.an.length
  · obtain ⟨hk, hf⟩ := forall₂_slice fA n (by omega) (by omega) hnr
    have e : (L.an ++ L.ns)[n]'(by simp; omega) = L.an[n - 0]'hk := by
      rw [List.getElem_append_left hna]; simp
    rw [e]; exact hf
  · obtain ⟨hk, hf⟩ := forall₂_slice fN n (by omega) (by omega) hnr
    have e : (L.an ++ L.ns)[n]'(by simp; omega) = L.ns[n - rp.answers.val]'hk := by
      rw [List.getElem_append_right (by omega)]; simp [hA]
    rw [e]; exact hf

/-- `addresses`' loop over rows `fr` to `upto` of the answer and authority
sections: every RR there whose target the pass takes has its addresses in
the reply after it (RFC 1035 3.3, RFC 3596 3). -/
theorem addresses_loop_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A NS : List Dns.RR} {sig : Prop} (hRC : RC held sig A)
    (fr upto : Usize) (pick : responder.resolve.Pick) (hup : upto.val ≤ A.length + NS.length)
    (Q : Secs → Prop) (hQ : ∀ L y (part : responder.resolve.Part), (part = .Glue ∨ part = .Extra) → Q L →
      Q (L.add part y)) :
    ∀ m ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n : Usize) r s' rp',
      upto.val - n.val ≤ m → DnsResponderLookupNegative.AInv MI config held ph A s rp →
      rank ph ≤ rank (pickPart pick) → fr.val ≤ n.val →
      (∀ L, Built MI s rp L → PassKeeps held pick A NS fr.val n.val L ∧ Q L) →
      responder.resolve.Server.addresses_loop MI s rp upto pick n = ok (r, s', rp') →
      r = .Ok () → ∀ L, Built MI s' rp' L → PassKeeps held pick A NS fr.val upto.val L ∧ Q L := by
  intro m
  induction m with
  | zero =>
    intro ph s rp n r s' rp' hn hI hph hfn hP h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    simp only [lt_false (by omega : upto.val ≤ n.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    intro _ L hb
    obtain ⟨⟨ha, hns, ht⟩, hq⟩ := hP L hb
    exact ⟨⟨ha, hns, fun j hj h1 h2 => ht j hj h1 (by omega)⟩, hq⟩
  | succ m ih =>
    intro ph s rp n r s' rp' hn hI hph hfn hP h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    split at h
    · rename_i hlt
      have hnu : n.val < upto.val := by simpa using hlt
      have hg := hI.good
      obtain ⟨L0, hb0, -, -, hLA⟩ := hI.rows
      obtain ⟨⟨-, hLN, -⟩, -⟩ := hP L0 hb0
      obtain ⟨st, rows, hst, hrows, -⟩ := id hb0
      have hnA : n.val < L0.an.length + L0.ns.length := by rw [hLA, hLN]; omega
      obtain ⟨hnr, hx0, hflat0⟩ := row_of_secs hst hrows hb0 n.val hnA
      have hX : L0.an ++ L0.ns = A ++ NS := by rw [hLA, hLN]
      obtain ⟨hx, hflat⟩ : ∃ hx : n.val < (A ++ NS).length,
          RowFlat (st.val.take rp.staged.val) (rows.val[n.val]'hnr) ((A ++ NS)[n.val]'hx) := by
        rw [← hX]; exact ⟨hx0, hflat0⟩
      obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
      have hrs := row_spec MI s rows hrows n (by simpa [Slice.length] using hnr)
      have hr0' : responder.write.Server.row MI s n = ok r0 := hr0
      rw [hrs, ok.injEq] at hr0'
      subst hr0'
      obtain ⟨st1, hst1, h⟩ := bind_eq_ok h
      rw [hst, ok.injEq] at hst1; subst hst1
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      have hmax := DnsResponderLookupFrame.slice_len_le st
      -- the RR of row `n`
      generalize hxe : (A ++ NS)[n.val]'hx = x at hflat
      have extend : ∀ L, PassKeeps held pick A NS fr.val n.val L →
          (∀ nm six, Dns.additionalTarget x = some (nm, six) → PickOk pick x nm → AddrAt held L x nm six) →
          PassKeeps held pick A NS fr.val (n.val + 1) L := by
        rintro L ⟨ha, hns, ht⟩ hnew
        refine ⟨ha, hns, fun j hj h1 h2 nm six hat hp => ?_⟩
        by_cases hjn : j = n.val
        · have e : (A ++ NS)[j]'hj = x := by subst hjn; exact hxe
          rw [e] at hat hp ⊢
          exact hnew nm six hat hp
        · exact ht j hj h1 (by omega) nm six hat hp
      split at h
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have hn1v := add_one_val hn1
        refine ih ph s rp n1 r s' rp' (by omega) hI hph (by omega) (fun L hb => ?_) h
        rw [hn1v]
        refine ⟨extend L (hP L hb).1 fun nm six hat _ => ?_, (hP L hb).2⟩
        obtain ⟨t, ht, -⟩ := target_spec st hflat hmax hat
        rw [ht] at ho; simp at ho
      · rename_i p
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        obtain ⟨taken, htk, h⟩ := bind_eq_ok h
        -- the pass takes every target it is meant to
        have htaken : ∀ nm six, Dns.additionalTarget x = some (nm, six) → PickOk pick x nm →
            taken = true ∧ p = (p.1, six) ∧ nm.Valid ∧
              Dns.Wire.At (wireOf (st.val.take rp.staged.val)) p.1.val nm.flat := by
          intro nm six hat hp
          obtain ⟨t, ht, hnv, hatn⟩ := target_spec st hflat hmax hat
          rw [ht, ok.injEq, Option.some.injEq] at ho
          subst ho
          dsimp only at hb htk ⊢
          refine ⟨?_, rfl, hnv, hatn⟩
          obtain ⟨-, htype, -, -, -, hnat, -, -, -, hxv, -⟩ := hflat
          obtain ⟨r1, hr1⟩ := drop_of_at hatn
          obtain ⟨r2, hr2⟩ := drop_of_at hnat
          obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_below_rfc st st _ _ nm x.name r1 r2 hnv hxv hr1 hr2
          rw [hc, ok.injEq] at hb; subst hb
          cases pick with
          | Glue =>
            obtain ⟨h2, hbl⟩ := hp
            have hK : (rows.val[n.val]'hnr).kind = responder.store.NS :=
              kind_eq (by rw [← htype, h2]) responder.store.NS DnsResponderStore.NS_val
            simp only [ok.injEq] at htk
            rw [← htk, hcv.mpr hbl]; simp [hK]
          | NotGlue =>
            simp only [ok.injEq] at htk
            rw [← htk]
            cases hcb : c
            · simp
            · have hK : (rows.val[n.val]'hnr).kind ≠ responder.store.NS := fun e =>
                hp ⟨by rw [htype, e, DnsResponderStore.NS_val], hcv.mp hcb⟩
              simp [hK]
          | All => simp only [ok.injEq] at htk; exact htk.symm
        split at h
        · rename_i htt
          obtain ⟨glue, hglue, h⟩ := bind_eq_ok h
          have hgp : addrPart glue = pickPart pick := by
            cases pick <;> simp only [ok.injEq] at hglue <;> subst hglue <;> rfl
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hI1⟩ := DnsResponderLookupNegative.addresses_of_ainv MI hlaw hI _ _ _ glue
            (by rw [hgp]; exact hph) h1
          have hkeep := addresses_of_keep MI hlaw hI _ _ _ glue (by rw [hgp]; exact hph)
            (fun L => PassKeeps held pick A NS fr.val n.val L ∧ Q L)
            (fun L y hL => ⟨passKeeps_add (addrPart_cases glue) L y hL.1, hQ L y _ (addrPart_cases glue) hL.2⟩)
            (fun L hb => hP L hb) h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
            have hn1v := add_one_val hn1
            have hr1 := branch_cont hcf
            have I1 := hI1 hr1
            rw [hgp] at I1
            refine ih _ s1 rp1 n1 r s' rp' (by omega) I1 le_rfl (by omega) (fun L hb => ?_) h
            rw [hn1v]
            refine ⟨extend L (hkeep hr1 L hb).1 fun nm six hat hp => ?_, (hkeep hr1 L hb).2⟩
            obtain ⟨-, hpe, hnv, hatn⟩ := htaken nm six hat hp
            have hS : DnsResponderLookupExact.StagedName MI s rp p.1 nm := by
              intro st' hst'; rw [hst, ok.injEq] at hst'; subst hst'; exact hatn
            rw [hpe] at h1
            have hA := addresses_of_addrs MI hlaw hI hRC p.1 six _ glue (by rw [hgp]; exact hph) nm hnv hS h1 hr1 L hb
            obtain ⟨-, -, hcls, -⟩ := hflat
            exact addrAt_of MI hI.data hA (DnsResponderStore.recordRows_length MI (hg.toW MI none)) hcls
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact fun h => by cases h
        · rename_i htf
          obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
          have hn1v := add_one_val hn1
          refine ih ph s rp n1 r s' rp' (by omega) hI hph (by omega) (fun L hb => ?_) h
          rw [hn1v]
          refine ⟨extend L (hP L hb).1 fun nm six hat hp => ?_, (hP L hb).2⟩
          exact absurd (htaken nm six hat hp).1 htf
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rename_i hlt
      have : upto.val ≤ n.val := by simpa using hlt
      intro _ L hb
      obtain ⟨⟨ha, hns, ht⟩, hq⟩ := hP L hb
      exact ⟨⟨ha, hns, fun j hj h1 h2 => ht j hj h1 (by omega)⟩, hq⟩


/-- `additional`: every RR of the answer section `A` with an additional
section target has the target's addresses in the reply after it. -/
theorem additional_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) (hRC : RC held sig A) {r s' rp'}
    (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    r = .Ok () → ∀ L, Built MI s' rp' L → ∀ x ∈ A, ∀ nm six, Dns.additionalTarget x = some (nm, six) →
      AddrAt held L x nm six := by
  obtain ⟨L0, hb0, -, -, hLA⟩ := hI.rows
  have hA0 : L0.an.length = rp.answers.val := by obtain ⟨-, -, -, -, -, hA, -⟩ := hb0; exact hA
  unfold responder.resolve.Server.additional responder.resolve.Server.addresses at h
  have H := addresses_loop_addrs MI hlaw (NS := L0.ns) hRC 0#usize rp.answers .All
    (by rw [← hLA, hA0]; omega) (fun _ => True) (fun _ _ _ _ _ => trivial) _ ph s rp 0#usize r s' rp' le_rfl hI
    (by cases ph <;> simp [rank, pickPart])
    le_rfl (fun L hb => by
      rw [← DnsResponderLookupNegative.built_unique hb0 hb]
      exact ⟨⟨hLA, rfl, fun j hj h1 h2 => absurd h2 (by simp)⟩, trivial⟩) h
  intro hr L hb x hx nm six hat
  obtain ⟨⟨-, -, ht⟩, -⟩ := H hr L hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hjl : j < (A ++ L0.ns).length := by simp; omega
  have e : (A ++ L0.ns)[j]'hjl = A[j]'hj := List.getElem_append_left hj
  have := ht j hjl (Nat.zero_le _) (by rw [← hA0, hLA]; exact hj) nm six (by rw [e]; exact hat) (by simp [PickOk])
  rw [e] at this
  exact this

theorem addrAt_add {held : List Dns.RR} {part : responder.resolve.Part} (hpart : part = .Glue ∨ part = .Extra)
    {L : Secs} (y : Dns.RR) {x : Dns.RR} {nm : Dns.Name} {six : Bool} (h : AddrAt held L x nm six) :
    AddrAt held (L.add part y) x nm six :=
  addrAt_mono h fun z hz => by rcases hpart with rfl | rfl <;> simp [Secs.add] at hz ⊢ <;> tauto

/-- The end of `referral`: the glue pass, then the pass over the other
targets. Every NS RR of the authority section has its target's addresses in
the reply after it (RFC 1034 4.3.2 step 3b, RFC 9471 3.1, RFC 3596 3). -/
theorem referral_tail_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) (hRC : RC held sig A)
    (hph : rank ph ≤ rank .Glue) (fr upto : Usize) (hfr : fr.val = rp.answers.val)
    (hupv : upto.val = rp.answers.val + rp.authorities.val) {r1 s1 rp1}
    (h1 : responder.resolve.Server.addresses MI s rp fr upto .Glue = ok (r1, s1, rp1)) {r' s' rp'}
    (h : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        responder.resolve.Server.addresses MI s1 rp1 fr upto responder.resolve.Pick.NotGlue
      | core.ops.control_flow.ControlFlow.Break residual =>
        do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame responder.resolve.Full) residual
        ok (r2, s1, rp1)) = ok (r', s', rp')) :
    r' = .Ok () → ∀ L, Built MI s' rp' L → ∀ x ∈ L.ns, ∀ nm six, Dns.additionalTarget x = some (nm, six) →
      AddrAt held L x nm six := by
  obtain ⟨L0, hb0, -, -, hLA⟩ := hI.rows
  obtain ⟨-, -, -, -, -, hA, hN, -⟩ := id hb0
  have hph' : rank ph ≤ rank (pickPart .Glue) := by simpa [pickPart] using hph
  unfold responder.resolve.Server.addresses at h1
  have H1 := addresses_loop_addrs MI hlaw (NS := L0.ns) hRC fr upto .Glue (by rw [← hLA]; omega)
    (fun _ => True) (fun _ _ _ _ _ => trivial) _ ph s rp fr r1 s1 rp1 le_rfl hI hph' le_rfl (fun L hb => by
      rw [← DnsResponderLookupNegative.built_unique hb0 hb]
      exact ⟨⟨hLA, rfl, fun j hj h1 h2 => absurd h2 (by omega)⟩, trivial⟩) h1
  obtain ⟨-, hI1⟩ := DnsResponderLookupNegative.addresses_loop_ainv MI hlaw upto .Glue _ ph s rp fr r1 s1 rp1
    le_rfl hI hph' h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · have hr1 := branch_cont hcf
    have I1 := hI1 hr1
    unfold responder.resolve.Server.addresses at h
    have H2 := addresses_loop_addrs MI hlaw (NS := L0.ns) hRC fr upto .NotGlue (by rw [← hLA]; omega)
      (fun L => TargetsIn held .Glue (A ++ L0.ns) L fr.val upto.val)
      (fun L y part hp hL j hj h1 h2 nm six hat hpk => addrAt_add hp y (hL j hj h1 h2 nm six hat hpk))
      _ (pickPart .Glue) s1 rp1 fr r' s' rp' le_rfl I1 (by simp [rank, pickPart]) le_rfl (fun L hb => by
        obtain ⟨⟨ha, hns, ht⟩, -⟩ := H1 hr1 L hb
        exact ⟨⟨ha, hns, fun j hj h1 h2 => absurd h2 (by omega)⟩, ht⟩) h
    intro hr L hb x hx nm six hat
    obtain ⟨⟨hLa, hLn, htN⟩, htG⟩ := H2 hr L hb
    rw [hLn] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hAl : A.length = rp.answers.val := by rw [← hLA, hA]
    have hjl : A.length + j < (A ++ L0.ns).length := by simp; omega
    have e : (A ++ L0.ns)[A.length + j]'hjl = L0.ns[j]'hj := by
      rw [List.getElem_append_right (by omega)]; simp
    have h1 : fr.val ≤ A.length + j := by omega
    have h2 : A.length + j < upto.val := by rw [hupv, ← hAl, ← hN]; omega
    by_cases hpk : PickOk .Glue (L0.ns[j]'hj) nm
    · have := htG (A.length + j) hjl h1 h2 nm six (by rw [e]; exact hat) (by rw [e]; exact hpk)
      rw [e] at this; exact this
    · have := htN (A.length + j) hjl h1 h2 nm six (by rw [e]; exact hat) (by rw [e]; exact hpk)
      rw [e] at this; exact this
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact fun h => by cases h

/-! ## The guards saying no: `same_as_row` false is no SameRR (RFC 2181 5) -/

/-- Names whose labels have 1 to 255 octets have one flat form each. -/
theorem flat_inj_name : ∀ (n m : Dns.Name), (∀ l ∈ n, 1 ≤ l.length ∧ l.length < 256) →
    (∀ l ∈ m, 1 ≤ l.length ∧ l.length < 256) → n.flat = m.flat → n = m
  | [], [], _, _, _ => rfl
  | [], l :: ls, _, hm, h => by
    exfalso
    have hl := hm l (by simp)
    simp only [Dns.Name.flat, List.map_nil, List.flatten_nil, List.nil_append, List.map_cons, List.flatten_cons,
      List.cons_append, List.cons.injEq] at h
    have := congrArg UInt8.toNat h.1
    rw [Dns.Wire.toUInt8_toNat (by omega), show (0 : UInt8).toNat = 0 from rfl] at this
    omega
  | l :: ls, [], hn, _, h => by
    exfalso
    have hl := hn l (by simp)
    simp only [Dns.Name.flat, List.map_nil, List.flatten_nil, List.nil_append, List.map_cons, List.flatten_cons,
      List.cons_append, List.cons.injEq] at h
    have := congrArg UInt8.toNat h.1
    rw [Dns.Wire.toUInt8_toNat (by omega), show (0 : UInt8).toNat = 0 from rfl] at this
    omega
  | l :: ls, l' :: ls', hn, hm, h => by
    have hl := hn l (by simp)
    have hl' := hm l' (by simp)
    simp only [Dns.Name.flat, List.map_cons, List.flatten_cons, List.cons_append, List.cons.injEq,
      List.append_assoc] at h
    obtain ⟨h0, h1⟩ := h
    have hlen : l.length = l'.length := by
      have := congrArg UInt8.toNat h0
      rwa [Dns.Wire.toUInt8_toNat (by omega), Dns.Wire.toUInt8_toNat (by omega)] at this
    obtain ⟨rfl, hrest⟩ := List.append_inj h1 hlen
    have := flat_inj_name ls ls' (fun x hx => hn x (by simp [hx])) (fun x hx => hm x (by simp [hx]))
      (by simpa [Dns.Name.flat] using hrest)
    rw [this]

theorem canon_labels {n : Dns.Name} (hv : n.Valid) : ∀ l ∈ Dns.Name.canon n, 1 ≤ l.length ∧ l.length < 256 := by
  intro l hl
  simp only [Dns.Name.canon, List.mem_map] at hl
  obtain ⟨l0, hl0, rfl⟩ := hl
  have := hv.1 l0 hl0
  unfold Dns.Label.Valid at this
  simp only [Dns.Label.canon, List.length_map]
  omega

/-- The TYPEs whose RDATA format has a name in it. -/
theorem fmt_name_kind (T C : Nat) (f : Dns.RDataFormat)
    (hf : f = .ns ∨ f = .md ∨ f = .mf ∨ f = .cname ∨ f = .soa ∨ f = .mb ∨ f = .mg ∨ f = .mr ∨ f = .ptr ∨
      f = .minfo ∨ f = .mx)
    (h : Dns.rdataFormat T C = f) : (2 ≤ T ∧ T ≤ 9) ∨ T = 12 ∨ T = 14 ∨ T = 15 := by
  unfold Dns.rdataFormat at h
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ite_eq_iff, reduceCtorEq, false_and, and_false, or_false, false_or, and_true, true_and] at h <;>
    simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx] at h <;> omega

/-- RDATA of a TYPE with no name in its format is its own `canon`. -/
theorem canon_id (k c : Nat) (hk : ¬ ((2 ≤ k ∧ k ≤ 9) ∨ k = 12 ∨ k = 14 ∨ k = 15)) {r : Dns.RData}
    (hf : Dns.Wire.RData.Fits (Dns.rdataFormat k c) r) : r.canon = r := by
  generalize hfm : Dns.rdataFormat k c = fmt at hf
  have key : ∀ f : Dns.RDataFormat, (f = .ns ∨ f = .md ∨ f = .mf ∨ f = .cname ∨ f = .soa ∨ f = .mb ∨
      f = .mg ∨ f = .mr ∨ f = .ptr ∨ f = .minfo ∨ f = .mx) → fmt ≠ f :=
    fun f hfl e => hk (fmt_name_kind k c f hfl (hfm.trans e))
  cases r <;> first | rfl | skip
  all_goals (exfalso; (cases fmt <;> simp only [Dns.Wire.RData.Fits] at hf); exact key _ (by simp) rfl)

theorem same_octets_loop_false (x y : Slice U8) (a alen b : Usize) :
    ∀ k (i : Usize), alen.val - i.val ≤ k →
      responder.store.same_octets_loop x a alen y b i = ok false →
      ∃ j, i.val ≤ j ∧ j < alen.val ∧
        Dns.octet (wireOf x.val) (a.val + j) ≠ Dns.octet (wireOf y.val) (b.val + j) := by
  intro k
  induction k with
  | zero =>
    intro i hk h
    rw [responder.store.same_octets_loop] at h
    split at h
    · rename_i hlt
      have : i.val < alen.val := by simpa using hlt
      omega
    · simp at h
  | succ k ih =>
    intro i hk h
    rw [responder.store.same_octets_loop] at h
    split at h
    · rename_i hlt
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
      have hi1v := add_val hi1
      have hi3v := add_val hi3
      obtain ⟨c1', hc1', hc1v⟩ := octet_spec x i1
      obtain ⟨c2', hc2', hc2v⟩ := octet_spec y i3
      rw [hc1', ok.injEq] at hc1; subst hc1
      rw [hc2', ok.injEq] at hc2; subst hc2
      split at h
      · rename_i hne
        simp only [bne_iff_ne, ne_eq] at hne
        refine ⟨i.val, le_rfl, by simpa using hlt, fun e => hne (UScalar.eq_of_val_eq ?_)⟩
        rw [hc1v, hc2v, hi1v, hi3v]; exact e
      · obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
        have := add_one_val hi5
        obtain ⟨j, hj1, hj2, hj3⟩ := ih i5 (by omega) h
        exact ⟨j, by omega, hj2, hj3⟩
    · simp at h

/-- `same_octets` on the same octets at both places says yes. -/
theorem same_octets_eq_false (x y : Slice U8) (a alen b blen : Usize) {p : Dns.Bytes}
    (hax : Dns.Wire.At (wireOf x.val) a.val p) (hay : Dns.Wire.At (wireOf y.val) b.val p)
    (h1 : alen.val = p.length) (h2 : blen.val = p.length)
    (h : responder.store.same_octets x a alen y b blen = ok false) : False := by
  unfold responder.store.same_octets at h
  split at h
  · rename_i hne
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne (UScalar.eq_of_val_eq (by omega))
  · obtain ⟨j, -, hj, hd⟩ := same_octets_loop_false x y a alen b _ 0#usize le_rfl h
    apply hd
    rw [Dns.Wire.at_octet hax (by omega : j < p.length), Dns.Wire.at_octet hay (by omega : j < p.length)]

open DnsResponderLookupExact in
/-- `same_data` saying no: the two RDATAs differ as `RData.canon` compares
them (the converse of `DnsResponderLookupExact.same_data_true`). -/
theorem same_data_false (kind : U16) (c : Nat) (x y : Slice U8) (a alen b blen : Usize) (rx ry : Dns.RData)
    (hfx : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) rx)
    (hfy : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) ry)
    (hax : Dns.Wire.At (wireOf x.val) a.val (Dns.flatRData rx)) (hlx : alen.val = (Dns.flatRData rx).length)
    (hay : Dns.Wire.At (wireOf y.val) b.val (Dns.flatRData ry)) (hly : blen.val = (Dns.flatRData ry).length)
    (hmx : a.val + alen.val ≤ Usize.max) (hmy : b.val + blen.val ≤ Usize.max)
    (hcan : rx.canon = ry.canon)
    (h : responder.store.same_data kind x a alen y b blen = ok false) : False := by
  unfold responder.store.same_data at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  unfold responder.store.one_name at hb1
  rw [ok.injEq] at hb1
  split at h
  · rename_i hb
    have hk : (2 ≤ kind.val ∧ kind.val ≤ 5) ∨ (7 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 := by
      subst hb1; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h3
      · left; constructor <;> scalar_tac
      · right; left; constructor <;> scalar_tac
      · right; right; rw [h3]; rfl
    obtain ⟨C, hC, hCf, hCr⟩ := name_format kind.val c hk
    obtain ⟨n1, rfl, hn1⟩ := hCr rx hfx
    obtain ⟨n2, rfl, hn2⟩ := hCr ry hfy
    rw [hCf] at hax hay
    obtain ⟨r1, hr1⟩ := drop_of_at' hax
    obtain ⟨r2, hr2⟩ := drop_of_at' hay
    obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b n1 n2 r1 r2 hn1 hn2 hr1 hr2
    rw [hres, ok.injEq] at h; subst h
    rw [hC, hC] at hcan
    have hf := congrArg Dns.flatRData hcan
    rw [hCf, hCf] at hf
    exact absurd (hiff.mpr (flat_inj_name _ _ (canon_labels hn1) (canon_labels hn2) hf)) (by simp)
  · rename_i hb
    have hnb : ¬ ((2 ≤ kind.val ∧ kind.val ≤ 5) ∨ (7 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12) := by
      subst hb1; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      intro hk
      rcases hk with ⟨k1, k2⟩ | ⟨k1, k2⟩ | k3
      · exact h1 (by scalar_tac) (by scalar_tac)
      · exact h2 (by scalar_tac) (by scalar_tac)
      · exact h3 (by scalar_tac)
    split at h
    · rename_i hsm
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hsm
      have hk6 : kind.val = 6 ∨ kind.val = 14 := by
        rcases hsm with h1 | h1
        · left; rw [h1]; exact SOA_val
        · right; rw [h1]; rfl
      unfold responder.store.same_two_names at h
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
      rcases hk6 with hk6 | hk6
      · -- SOA: two names and five numbers
        rw [hk6] at hfx hfy
        obtain ⟨mn, rn, s1, s2, s3, s4, s5, rfl, hmn, hrn⟩ := soa_shape hfx
        obtain ⟨mn', rn', t1, t2, t3, t4, t5, rfl, hmn', hrn'⟩ := soa_shape hfy
        simp only [Dns.RData.canon, Dns.RData.soa.injEq] at hcan
        obtain ⟨hcm, hrm, rfl, rfl, rfl, rfl, rfl⟩ := hcan
        simp only [Dns.flatRData, List.append_assoc] at hax hay hlx hly
        obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
        obtain ⟨hax2, hax3⟩ := Dns.Wire.at_append.mp hax2
        obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
        obtain ⟨hay2, hay3⟩ := Dns.Wire.at_append.mp hay2
        obtain ⟨r1, hr1⟩ := drop_of_at' hax1
        obtain ⟨r2, hr2⟩ := drop_of_at' hay1
        obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b mn mn' r1 r2 hmn hmn' hr1 hr2
        rw [hres, ok.injEq] at hc1; subst hc1
        split at h
        swap
        · rename_i hf1; exact absurd (hiff.mpr hcm) hf1
        rename_i hc1
        obtain ⟨a2, ha2, ha2v⟩ := name_end_at x a mn hmn hax1 (by simp only [List.length_append] at hlx; omega)
        obtain ⟨b2, hb2, hb2v⟩ := name_end_at y b mn' hmn' hay1 (by simp only [List.length_append] at hly; omega)
        obtain ⟨a2', ha2', h⟩ := bind_eq_ok h
        rw [ha2, ok.injEq] at ha2'; subst ha2'
        obtain ⟨b2', hb2', h⟩ := bind_eq_ok h
        rw [hb2, ok.injEq] at hb2'; subst hb2'
        rw [← ha2v] at hax2 hax3; rw [← hb2v] at hay2 hay3
        obtain ⟨q1, hq1⟩ := drop_of_at' hax2
        obtain ⟨q2, hq2⟩ := drop_of_at' hay2
        obtain ⟨res2, hres2, hiff2⟩ := DnsEngineNames.zones_same_name_rfc x y a2 b2 rn rn' q1 q2 hrn hrn' hq1 hq2
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
        rw [hres2, ok.injEq] at hc2; subst hc2
        split at h
        swap
        · rename_i hf2; exact absurd (hiff2.mpr hrm) hf2
        rename_i hc2
        split at h
        · rename_i h14; exfalso
          have : kind.val = 14 := by rw [h14]; rfl
          omega
        obtain ⟨a3, ha3, ha3v⟩ := name_end_at x a2 rn hrn hax2
          (by simp only [List.length_append] at hlx; omega)
        obtain ⟨b3, hb3, hb3v⟩ := name_end_at y b2 rn' hrn' hay2
          (by simp only [List.length_append] at hly; omega)
        obtain ⟨a3', ha3', h⟩ := bind_eq_ok h
        rw [ha3, ok.injEq] at ha3'; subst ha3'
        obtain ⟨b3', hb3', h⟩ := bind_eq_ok h
        rw [hb3, ok.injEq] at hb3'; subst hb3'
        obtain ⟨i, hi, h⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        have hiv := sub_val hi
        have hi1v := sub_val hi1
        have hi2v := sub_val hi2
        have hi3v := sub_val hi3
        rw [← ha3v] at hax3; rw [← hb3v] at hay3
        simp only [List.length_append] at hlx hly
        exact same_octets_eq_false x y a3 i1 b3 i3 hax3 hay3 (by omega) (by omega) h
      · -- MINFO: two names
        rw [hk6] at hfx hfy
        obtain ⟨m1, m2, rfl, hm1, hm2⟩ := minfo_shape hfx
        obtain ⟨m1', m2', rfl, hm1', hm2'⟩ := minfo_shape hfy
        simp only [Dns.RData.canon, Dns.RData.minfo.injEq] at hcan
        obtain ⟨hcm, hrm⟩ := hcan
        simp only [Dns.flatRData] at hax hay hlx hly
        obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
        obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
        obtain ⟨r1, hr1⟩ := drop_of_at' hax1
        obtain ⟨r2, hr2⟩ := drop_of_at' hay1
        obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b m1 m1' r1 r2 hm1 hm1' hr1 hr2
        rw [hres, ok.injEq] at hc1; subst hc1
        split at h
        swap
        · rename_i hf1; exact absurd (hiff.mpr hcm) hf1
        rename_i hc1
        obtain ⟨a2, ha2, ha2v⟩ := name_end_at x a m1 hm1 hax1 (by simp only [List.length_append] at hlx; omega)
        obtain ⟨b2, hb2, hb2v⟩ := name_end_at y b m1' hm1' hay1 (by simp only [List.length_append] at hly; omega)
        obtain ⟨a2', ha2', h⟩ := bind_eq_ok h
        rw [ha2, ok.injEq] at ha2'; subst ha2'
        obtain ⟨b2', hb2', h⟩ := bind_eq_ok h
        rw [hb2, ok.injEq] at hb2'; subst hb2'
        rw [← ha2v] at hax2; rw [← hb2v] at hay2
        obtain ⟨q1, hq1⟩ := drop_of_at' hax2
        obtain ⟨q2, hq2⟩ := drop_of_at' hay2
        obtain ⟨res2, hres2, hiff2⟩ := DnsEngineNames.zones_same_name_rfc x y a2 b2 m2 m2' q1 q2 hm2 hm2' hq1 hq2
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
        rw [hres2, ok.injEq] at hc2; subst hc2
        split at h
        swap
        · rename_i hf2; exact absurd (hiff2.mpr hrm) hf2
        rename_i hc2
        split at h
        · simp at h
        · rename_i hn14; exact hn14 (kind_eq hk6 14#u16 (by simp))
    · rename_i hsm
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsm
      split at h
      · -- MX: a preference and a name
        rename_i hmx15
        have hk15 : kind.val = 15 := by rw [hmx15]; unfold responder.store.MX; rfl
        rw [hk15] at hfx hfy
        obtain ⟨p, n, rfl, hn⟩ := mx_shape hfx
        obtain ⟨p', n', rfl, hn'⟩ := mx_shape hfy
        simp only [Dns.RData.canon, Dns.RData.mx.injEq] at hcan
        obtain ⟨rfl, hcm⟩ := hcan
        simp only [Dns.flatRData] at hax hay hlx hly
        have hbl : ∀ q : Fin (2 ^ 16), (Dns.beBytes 2 q.val).length = 2 := fun q => by simp [Dns.Wire.length_beBytes]
        simp only [List.length_append, hbl] at hlx hly
        have hp1 := flat_pos n
        have hp2 := flat_pos n'
        unfold responder.store.same_mx at h
        split at h
        · rename_i hsmall
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hsmall
          exfalso
          rcases hsmall with h1 | h1 <;> scalar_tac
        obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
        obtain ⟨b1', hb1', h⟩ := bind_eq_ok h
        obtain ⟨o4, ho4, h⟩ := bind_eq_ok h
        have ha1v := add_val ha1
        have hb1v := add_val hb1'
        obtain ⟨o1', ho1', ho1v⟩ := octet_spec x a
        obtain ⟨o2', ho2', ho2v⟩ := octet_spec y b
        obtain ⟨o3', ho3', ho3v⟩ := octet_spec x a1
        obtain ⟨o4', ho4', ho4v⟩ := octet_spec y b1'
        rw [ho1', ok.injEq] at ho1; subst ho1
        rw [ho2', ok.injEq] at ho2; subst ho2
        rw [ho3', ok.injEq] at ho3; subst ho3
        rw [ho4', ok.injEq] at ho4; subst ho4
        split at h
        · rename_i hne
          exfalso
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hne
          obtain ⟨hax1, -⟩ := Dns.Wire.at_append.mp hax
          obtain ⟨hay1, -⟩ := Dns.Wire.at_append.mp hay
          have hb2 : 0 < (Dns.beBytes 2 p.val).length := by rw [hbl]; omega
          have hb2' : 1 < (Dns.beBytes 2 p.val).length := by rw [hbl]; omega
          have e0x := Dns.Wire.at_octet hax1 hb2
          have e0y := Dns.Wire.at_octet hay1 hb2
          have e1x := Dns.Wire.at_octet hax1 hb2'
          have e1y := Dns.Wire.at_octet hay1 hb2'
          have ha1' : a1.val = a.val + 1 := by rw [ha1v]; rfl
          have hb1'' : b1'.val = b.val + 1 := by rw [hb1v]; rfl
          rcases hne with hne | hne
          · exact hne (UScalar.eq_of_val_eq (by rw [ho1v, ho2v]; simpa using e0x.trans e0y.symm))
          · exact hne (UScalar.eq_of_val_eq (by rw [ho3v, ho4v, ha1', hb1'']; exact e1x.trans e1y.symm))
        rename_i hne
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hne
        obtain ⟨he0, he1⟩ := hne
        obtain ⟨a6, ha6, h⟩ := bind_eq_ok h
        obtain ⟨b6, hb6, h⟩ := bind_eq_ok h
        have ha6v := add_val ha6
        have hb6v := add_val hb6
        obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
        obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
        rw [hbl] at hax2 hay2
        have ha6' : a6.val = a.val + 2 := by rw [ha6v]; rfl
        have hb6' : b6.val = b.val + 2 := by rw [hb6v]; rfl
        rw [← ha6'] at hax2; rw [← hb6'] at hay2
        obtain ⟨q1, hq1⟩ := drop_of_at' hax2
        obtain ⟨q2, hq2⟩ := drop_of_at' hay2
        obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a6 b6 n n' q1 q2 hn hn' hq1 hq2
        rw [hres, ok.injEq] at h; subst h
        exact absurd (hiff.mpr hcm) (by simp)
      · -- every other TYPE: the same octets
        rename_i hnmx
        have h6 : kind.val ≠ 6 := fun e => hsm.1 (kind_eq e _ SOA_val)
        have h14 : kind.val ≠ 14 := fun e => hsm.2 (kind_eq e 14#u16 (by simp))
        have h15 : kind.val ≠ 15 := fun e => hnmx (kind_eq e _ MX_val)
        have hkn : ¬ ((2 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 ∨ kind.val = 14 ∨ kind.val = 15) := by
          omega
        rw [canon_id _ _ hkn hfx, canon_id _ _ hkn hfy] at hcan
        subst hcan
        exact same_octets_eq_false x y a alen b blen hax hay hlx hly h


/-! ## `add_once`: a zone row in the answer section once -/

open DnsResponderLookupExact in
/-- `same_as_row` saying no: the staged record and the zone row are not the
same RR (the converse of `DnsResponderLookupExact.same_as_row_true`). -/
theorem same_as_row_false (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {k : Nat}
    {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR} (hr : RowFlat (st.val.take k) r x)
    {row : responder.RecordRow} {y : Dns.RR}
    (hy : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.same_as_row MI s r row = ok false) : ¬ Dns.SameRR x y := by
  intro hsr
  obtain ⟨hk41, htype, hcls, httl, hnend, hnat, hdend, hdat, hdle, hxv, hfits⟩ := hr
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨sec, st0, hsec, hst0, -, -, hroom, hmax⟩ := hg.sizes.arenas
  rw [hst, ok.injEq] at hst0; subst hst0
  have hlim := hg.sizes.octets
  have hoclen : (octetsOf MI s).length = oc.val.length := by rw [hov, wireOf_length]
  unfold responder.resolve.Server.same_as_row at h
  split at h
  · rename_i hc
    obtain ⟨hyt, hyc, -⟩ := rrOf_fields hy.rr
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
    rcases hc with hc | hc
    · apply hc; apply UScalar.eq_of_val_eq; rw [← htype, hsr.1.2.2.1, hyt, fin16_val]
    · apply hc; apply UScalar.eq_of_val_eq; rw [← hcls, hsr.1.2.1, hyc, fin16_val]
  rename_i hc
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hc
  obtain ⟨hck, hcc⟩ := hc
  obtain ⟨st', hst', h⟩ := bind_eq_ok h
  rw [hst, ok.injEq] at hst'; subst hst'
  obtain ⟨o', ho', h⟩ := bind_eq_ok h
  rw [hoc, ok.injEq] at ho'; subst ho'
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨rest1, hrest1⟩ := drop_of_at hnat
  obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_same_name_rfc st oc _ _ x.name y.name _ _ hxv hy.owner.1
    hrest1 (drop_of_nameAt oc hov hy.owner)
  rw [hcb, ok.injEq] at hb; subst hb
  split at h
  swap
  · rename_i hf; exact hf (hcv.mpr hsr.1.1)
  rename_i hcb'
  have hname : Dns.Name.Equiv x.name y.name := hcv.mp hcb'
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hiv : i.val = r.data.end.val - r.data.start.val := by
    unfold fictionet_codec.parse.Span.len at hi
    simp only [lift, bind_ok, ok.injEq] at hi
    rw [← hi, DnsEncWalk.usize_sat_val]
  obtain ⟨hyt, hyc, -⟩ := rrOf_fields hy.rr
  have hfy := (rowOk_rrFits hy hlim).1.2.2.1
  rw [hyt, hyc, fin16_val, fin16_val] at hfy
  have hfx : Dns.Wire.RData.Fits (Dns.rdataFormat row.kind.val row.class.val) x.rdata := by
    rw [← hck, ← hcc, ← htype, ← hcls]; exact hfits
  have hylen : row.data_len.val = (Dns.flatRData y.rdata).length := by
    have := congrArg List.length hy.flat
    have hd := hy.data
    simp only [Dns.slice, List.length_take, List.length_drop] at this
    omega
  have hPl : (st.val.take k).length ≤ st.length := by simp [Slice.length]
  have hax : Dns.Wire.At (wireOf st.val) r.data.start.val (Dns.flatRData x.rdata) :=
    at_prefix (List.take_prefix _ _) hdat
  have hay : Dns.Wire.At (wireOf oc.val) row.data.val (Dns.flatRData y.rdata) := by
    rw [← hov]; exact at_of_slice hy.flat
  exact same_data_false row.kind row.class.val st oc r.data.start i row.data row.data_len
    x.rdata y.rdata hfx hfy hax (by rw [hiv, hdend]; omega) hay hylen
    (by
      rw [hiv]
      have h1 := hdle
      have h2 : (st.val.take k).length ≤ st.val.length := by simp
      have h3 : st.length = st.val.length := rfl
      omega)
    (by have := hy.data; omega) hsr.2 h

/-- `record_in_reply` false for zone row `row` (RR `y`): no glue or other
address RR of the reply is the same RR as `y`. -/
theorem record_in_reply_false (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.record_in_reply MI s rp row = ok false) :
    ∀ x ∈ L.gl ++ L.ex, ¬ Dns.SameRR x y := by
  obtain ⟨st, rows, hst, hrows, hstg, hA, hN, hG, hE, hcnt, fA, fN, fG, fE⟩ := hb
  unfold responder.resolve.Server.record_in_reply at h
  obtain ⟨opt, hopt, h⟩ := bind_eq_ok h
  have hoptv : opt.val = optN rp := by
    unfold optN
    cases hro : rp.opt <;> simp [hro] at hopt <;> subst hopt <;> rfl
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨start, hstart, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  have hiv := add_val hi
  have hsv := add_val hstart
  have hi1v := add_val hi1
  have henv := add_val hen
  have H : ∀ k (n : Usize), en.val - n.val ≤ k → start.val ≤ n.val →
      responder.resolve.Server.record_in_reply_loop MI s row en n = ok false →
      ∀ j, n.val ≤ j → j < en.val → ∀ hj : j < rows.val.length,
        responder.resolve.Server.same_as_row MI s (rows.val[j]'hj) row = ok false := by
    intro k
    induction k with
    | zero =>
      intro n hn hsn h j hj1 hj2; omega
    | succ k ih =>
      intro n hn hsn h j hj1 hj2 hj
      rw [responder.resolve.Server.record_in_reply_loop] at h
      split at h
      · rename_i hlt
        have hnv : n.val < en.val := by simpa using hlt
        have hnr : n.val < rows.length := by omega
        have hrs := row_spec MI s rows hrows n hnr
        obtain ⟨r, hr, h⟩ := bind_eq_ok h
        have hr' : responder.write.Server.row MI s n = ok r := hr
        rw [hrs, ok.injEq] at hr'
        subst hr'
        obtain ⟨b, hb', h⟩ := bind_eq_ok h
        split at h
        · simp at h
        · rename_i hbf
          obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
          have := add_one_val hn1
          by_cases hjn : j = n.val
          · subst hjn
            have hbf' : b = false := by revert hbf; cases b <;> simp
            rw [hbf'] at hb'
            exact hb'
          · exact ih n1 (by omega) (by omega) h j (by omega) hj2 hj
      · rename_i hlt
        have : en.val ≤ n.val := by simpa using hlt
        omega
  intro x hx hsr
  have hlr : en.val ≤ rows.val.length := by
    have : rows.length = rows.val.length := rfl
    omega
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
    have hjl : start.val + q < rows.val.length := by omega
    obtain ⟨hk, hf⟩ := forall₂_slice fG (start.val + q) (by omega) (by omega) hjl
    have e : L.gl[start.val + q - (rp.answers.val + rp.authorities.val + optN rp)]'hk = L.gl[q]'hq := by
      simp only [show start.val + q - (rp.answers.val + rp.authorities.val + optN rp) = q by omega]
    rw [e] at hf
    exact same_as_row_false MI hlaw hg hst hf hrow
      (H _ start le_rfl le_rfl h (start.val + q) (by omega) (by omega) hjl) hsr
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
    have hjl : start.val + rp.glue.val + q < rows.val.length := by omega
    obtain ⟨hk, hf⟩ := forall₂_slice fE (start.val + rp.glue.val + q) (by omega) (by omega) hjl
    have e : L.ex[start.val + rp.glue.val + q -
        (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val)]'hk = L.ex[q]'hq := by
      simp only [show start.val + rp.glue.val + q -
        (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val) = q by omega]
    rw [e] at hf
    exact same_as_row_false MI hlaw hg hst hf hrow
      (H _ start le_rfl le_rfl h (start.val + rp.glue.val + q) (by omega) (by omega) hjl) hsr

end DnsResponderLookupSets

#print axioms DnsResponderLookupSets.other_zone_at
#print axioms DnsResponderLookupSets.rc_node
#print axioms DnsResponderLookupSets.rc_cname
#print axioms DnsResponderLookupSets.rc_dname_row
#print axioms DnsResponderLookupSets.none_at
#print axioms DnsResponderLookupSets.rc_none
#print axioms DnsResponderLookupSets.rrset_in_reply_true
#print axioms DnsResponderLookupSets.record_in_reply_true
#print axioms DnsResponderLookupSets.addresses_of_loop_addrs
#print axioms DnsResponderLookupSets.target_spec
#print axioms DnsResponderLookupSets.addresses_loop_addrs
#print axioms DnsResponderLookupSets.additional_addrs
#print axioms DnsResponderLookupSets.referral_tail_addrs
#print axioms DnsResponderLookupSets.same_data_false
#print axioms DnsResponderLookupSets.same_as_row_false
#print axioms DnsResponderLookupSets.record_in_reply_false
