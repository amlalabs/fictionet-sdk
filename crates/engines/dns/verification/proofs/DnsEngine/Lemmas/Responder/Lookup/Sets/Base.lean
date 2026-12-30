import DnsEngine.Effect.Responder.Resolve.AddressesOf
import DnsEngine.Effect.Responder.Resolve.RrsetInReply
import DnsEngine.Effect.Responder.Resolve.RecordInReply
import DnsEngine.Effect.Responder.Resolve.Push
import DnsEngine.Effect.Responder.Store.Kinds
import DnsEngine.Lemmas.Responder.Lookup.Tail.Base
import DnsEngine.Lemmas.Responder.Lookup.Exact.SameData
import DnsEngine.Lemmas.Responder.Lookup.Chain.Visited
import DnsEngine.Lemmas.Responder.Lookup.Referral.Rows
import DnsEngine.Lemmas.Responder.Lookup.Usable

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


variable {M Z R B O S X : Type}

/-! ## Names and RRSets -/

theorem below_congr {a b o : Dns.Name} (h : Dns.Name.Equiv a b) (hb : Dns.Name.AtOrBelow a o) :
    Dns.Name.AtOrBelow b o := by
  unfold Dns.Name.AtOrBelow at *; unfold Dns.Name.Equiv at h; rw [← h]; exact hb

theorem sameRR_refl (a : Dns.RR) : Dns.SameRR a a := by
  have hc : a.covered = a.covered ∧ (a.type.val = 30 → a.rdata = a.rdata) := ⟨rfl, fun _ => rfl⟩
  have hs : Dns.SameRRSet a a := ⟨rfl, rfl, rfl, hc⟩
  exact ⟨hs, rfl⟩

/-- Two RRs that are the same RR are of one RRSet. -/
theorem sameRR_set {a b : Dns.RR} (h : Dns.SameRR a b) : Dns.SameRRSet a b := h.1

/-! ## The zones of a name -/

theorem orgOf_eq (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (k : Nat)
    (hk : k < (zoneRows MI s).length) :
    orgOf MI s k = (zoneOf MI s k ((zoneRows MI s)[k]'hk)).1.origin := by
  simp [orgOf, List.getElem?_eq_getElem hk]

theorem clOf_eq (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (k : Nat)
    (hk : k < (zoneRows MI s).length) : clOf MI s k = fin16 ((zoneRows MI s)[k]'hk).class := by
  simp [clOf, List.getElem?_eq_getElem hk]

/-- Row `j` holds the held RR `b`: of a zone in use, and `b` is among that
zone's RRs. -/
structure HeldAt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (b : Dns.RR)
    (j : Nat) (hj : j < (recordRows MI s).length) : Prop where
  rr : rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some b
  zone_lt : ((recordRows MI s)[j]'hj).zone.val < (zoneRows MI s).length
  mem : b ∈ zoneRRs MI s ((recordRows MI s)[j]'hj).zone.val

/-- A held RR's row: of a zone in use, of the RR's CLASS. -/
theorem held_row (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) {b : Dns.RR}
    (hb : b ∈ (dataOf MI s).held) :
    ∃ j, ∃ hj : j < (recordRows MI s).length, HeldAt MI s b j hj := by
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
  exact ⟨j, hj, { rr := hrb, zone_lt := hzl, mem := (mem_zoneRRs MI s _ y).mpr ⟨j, hj, rfl, hrb⟩ }⟩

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
  have hall := (hg.zones _ (zoneOf_mem MI s j hj)).in_zone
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
    obtain ⟨r, hsr⟩ := hB a ha
    have hr := hsr.mem; have hra := hsr.rr; have hrz := hsr.zone_eq
    have hsel := hsr.selects; have ham := hsr.name_equiv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨hty, -, -⟩ := rrOf_fields hra
    exact ⟨(mem_zoneRRs MI s z.val a).mpr ⟨j, hj, by rw [hrz], hra⟩,
      selects_same hsel (by rw [hty, fin16_val]), ham⟩
  refine rc_append hA (fun a ha b hb hs => ?_) (fun hs1 a ha ht b hb hs => ?_)
  · obtain ⟨haz, hsel, ham⟩ := hBz a ha
    obtain ⟨j, hj, hh⟩ := held_row MI hg hb; have hjl := hh.zone_lt; have hbj := hh.mem
    by_cases hjz : ((recordRows MI s)[j]'hj).zone.val = z.val
    · rw [hjz] at hbj
      exact selIn_row MI s hS hbj (selects_same hsel (congrArg Fin.val hs.2.2.1))
        (eqv_trans (eqv_symm hs.1) ham)
    · obtain ⟨-, c, hcz, hcb⟩ := hg.rrsets z.val _ hz hjl (Ne.symm hjz) a haz b hbj hs
      have hac : Dns.SameRRSet a c := sameRRSet_trans hs (sameRRSet_symm (sameRR_set hcb))
      obtain ⟨x, hx, hxc⟩ := selIn_row MI s hS hcz (selects_same hsel (congrArg Fin.val hac.2.2.1))
        (eqv_trans (eqv_symm hac.1) ham)
      exact ⟨x, hx, sameRR_trans hxc hcb⟩
  · obtain ⟨haz, hsel, ham⟩ := hBz a ha
    obtain ⟨j, hj, hh⟩ := held_row MI hg hb; have hjl := hh.zone_lt; have hbj := hh.mem
    have hbt : b.type.val = 24 := by rw [← hs.2.2]; exact ht
    by_cases hjz : ((recordRows MI s)[j]'hj).zone.val = z.val
    · rw [hjz] at hbj
      exact selIn_row MI s hS hbj (selects_same hsel (congrArg Fin.val hs.2.2))
        (eqv_trans (eqv_symm hs.1) ham)
    · have hall := (hg.zones _ (zoneOf_mem MI s z.val hz)).in_zone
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
    obtain ⟨j, hj, hh⟩ := held_row MI hg hb; have hjl := hh.zone_lt; have hbj := hh.mem
    by_cases hjz : ((recordRows MI s)[j]'hj).zone.val = z
    · rw [hjz] at hbj
      have hcx := (hg.zones _ (zoneOf_mem MI s z hz)).cname_exclusive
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
    obtain ⟨j, hj, hh⟩ := held_row MI hg hb; have hjl := hh.zone_lt; have hbj := hh.mem
    by_cases hjz : ((recordRows MI s)[j]'hj).zone.val = z
    · rw [hjz] at hbj
      have hdn := (hg.zones _ (zoneOf_mem MI s z hz)).dname_rules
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
  obtain ⟨j, hj, hh⟩ := held_row MI hg hb; have hjl := hh.zone_lt; have hbj := hh.mem
  by_cases hjz : ((recordRows MI s)[j]'hj).zone.val = z
  · rw [hjz] at hbj
    exact hnone b hbj (below_of_eqv hbm)
  · obtain ⟨hbo, -⟩ := other_zone_at MI hg z _ hz hjl hjz hc hbj hcl hbm
    obtain ⟨r, hr, hro, -⟩ := ((zoneRules_iff _ _ _).mp (hg.zones _ (zoneOf_mem MI s z hz))).1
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

theorem A_val : responder.store.A.val = 1 := DnsEffect.Responder.Store.A_val
theorem AAAA_val : responder.store.AAAA.val = 28 := DnsEffect.Responder.Store.AAAA_val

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

/-- `rrset_in_reply`'s walk saying yes from answer row `n`: an answer RR has
the zone row's owner, class and type. -/
theorem rrset_in_reply_walk_true (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (_hg : StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) :
    ∀ (n : Usize) b, DnsEffect.Responder.Resolve.RrsetInReply.Walk MI s rp row st n b → b = true →
      ∃ x ∈ L.an, DnsResponderLookupRRSets.SameOwnerClassType x y := by
  obtain ⟨st', rows, _hba⟩ := hb
  have hst' := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hcnt := _hba.sections_fit; have fA := _hba.answers_flat
  rw [hst, ok.injEq] at hst'; subst hst'
  intro n b w
  induction w with
  | done past => exact fun h => by cases h
  | otherType lt read differs step rest ih => exact ih
  | otherOwner lt read kind class_ octets owner step rest ih => exact ih
  | @found n r o lt read kind class_ octets owner =>
    intro _
    have hnr : n.val < rows.length := by omega
    have hrs := row_spec MI s rows hrows n hnr
    rw [hrs, ok.injEq] at read
    subst read
    have hsl : (rows.val.slice 0 rp.answers.val).length = rp.answers.val := by
      simp [List.slice, Slice.length] at hcnt ⊢; omega
    have hna : n.val < L.an.length := by rw [hA]; exact lt
    have hflat : RowFlat (st.val.take rp.staged.val) (rows.val[n.val]'(by simpa [Slice.length] using hnr))
        (L.an[n.val]'hna) := by
      have := DnsResponderLookupRRSets.forall₂_getElem fA n.val (by rw [hsl]; exact lt) hna
      simpa [List.slice] using this
    obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
    rw [hoc, ok.injEq] at octets; subst octets
    have _hs4 := hflat; have hty := _hs4.type_eq; have hcl := _hs4.class_eq; have hat := _hs4.name_at
    have hv := _hs4.name_valid
    obtain ⟨rest, hrest⟩ := drop_of_at hat
    obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_same_name_rfc st oc _ _ _ y.name _ _ hv hrow.owner.1
      hrest (DnsResponderStore.drop_of_nameAt oc hov hrow.owner)
    rw [hc, ok.injEq] at owner; subst owner
    obtain ⟨hyt, hyc, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
    have hso : DnsResponderLookupRRSets.SameOwnerClassType (L.an[n.val]'hna) y :=
      ⟨hcv.mp rfl, Fin.ext (by rw [hcl, class_, hyc, DnsResponderStore.fin16_val]),
        Fin.ext (by rw [hty, kind, hyt, DnsResponderStore.fin16_val])⟩
    exact ⟨_, List.getElem_mem hna, hso⟩

/-- `rrset_in_reply` true for zone row `row` (RR `y`): an answer RR has `y`'s
owner, class and type. -/
theorem rrset_in_reply_true (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.rrset_in_reply MI s rp row = ok true) :
    ∃ x ∈ L.an, DnsResponderLookupRRSets.SameOwnerClassType x y := by
  cases (DnsEffect.Responder.Resolve.rrset_in_reply_effect MI s rp row true).mp h with
  | mk view walk => exact rrset_in_reply_walk_true MI hlaw hg hb row hrow _ view _ _ walk rfl

/-- `record_in_reply` true for zone row `row` (RR `y`): a glue or other
address RR of the reply is the same RR as `y`. -/
theorem record_in_reply_true (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.record_in_reply MI s rp row = ok true) :
    ∃ x ∈ L.gl ++ L.ex, Dns.SameRR x y := by
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
  cases (DnsEffect.Responder.Resolve.record_in_reply_effect MI s rp row true).mp h with
  | @mk start en b start_ stop_ walk =>
    have hoptv : DnsEffect.Responder.Resolve.optRow rp = optN rp := rfl
    rw [hoptv] at start_
    suffices H : ∀ (n : Usize) b, DnsEffect.Responder.Resolve.RecordInReply.Walk MI s row en n b → b = true →
        start.val ≤ n.val → ∃ x ∈ L.gl ++ L.ex, Dns.SameRR x y from H start _ walk rfl le_rfl
    intro n b w
    induction w with
  | done past => exact fun h => by cases h
  | next lt read same step rest ih => exact fun hb hsn => ih hb (by omega)
  | @found n r lt read same =>
    intro _ hsn
    have hnr : n.val < rows.length := by omega
    have hrs := row_spec MI s rows hrows n hnr
    rw [hrs, ok.injEq] at read
    subst read
    have hnl : n.val < rows.val.length := by simpa [Slice.length] using hnr
    by_cases hng : n.val < rp.answers.val + rp.authorities.val + optN rp + rp.glue.val
    · obtain ⟨hk, hf⟩ := forall₂_slice fG n.val (by omega) hng hnl
      exact ⟨_, List.mem_append_left _ (List.getElem_mem hk),
        DnsResponderLookupExact.same_as_row_true MI hlaw hg hst hf hrow same⟩
    · obtain ⟨hk, hf⟩ := forall₂_slice fE n.val (by omega) (by omega) hnl
      exact ⟨_, List.mem_append_right _ (List.getElem_mem hk),
        DnsResponderLookupExact.same_as_row_true MI hlaw hg hst hf hrow same⟩

/-! ## Additional section processing finds every address -/

/-- Every A RR (and with `six` every AAAA RR) of rows `rows` before `bound`
that the server may use (`use`), of CLASS `cls`, owned by `n`, has a copy in
the answer or additional section of `L`. -/
def AddrsIn (use : Dns.RR → Prop) (rows : List responder.RecordRow) (o : Dns.Bytes) (n : Dns.Name) (six : Bool) (cls : U16)
    (L : Secs) (bound : Nat) : Prop :=
  ∀ j (hj : j < rows.length), j < bound → ∀ a, rrOf o (rows[j]'hj) = some a → use a → a.rclass.val = cls.val →
    Dns.Name.Equiv a.name n → (a.type.val = 1 ∨ (six = true ∧ a.type.val = 28)) →
    ∃ x ∈ L.an ++ L.gl ++ L.ex, Dns.SameRR x a

theorem addrsIn_mono {use : Dns.RR → Prop} {rows : List responder.RecordRow} {o : Dns.Bytes} {n : Dns.Name} {six : Bool} {cls : U16}
    {L L' : Secs} {b b' : Nat} (h : AddrsIn use rows o n six cls L b) (hb : b' ≤ b)
    (hL : ∀ x, x ∈ L.an ++ L.gl ++ L.ex → x ∈ L'.an ++ L'.gl ++ L'.ex) : AddrsIn use rows o n six cls L' b' :=
  fun j hj hjb a ha hu hc he ht => by
    obtain ⟨x, hx, hxa⟩ := h j hj (by omega) a ha hu hc he ht
    exact ⟨x, hL x hx, hxa⟩

theorem addrsIn_succ {use : Dns.RR → Prop} {rows : List responder.RecordRow} {o : Dns.Bytes} {n : Dns.Name} {six : Bool} {cls : U16}
    {L : Secs} {i : Nat} (h : AddrsIn use rows o n six cls L i)
    (hi : ∀ (hj : i < rows.length) a, rrOf o (rows[i]'hj) = some a → use a → a.rclass.val = cls.val →
      Dns.Name.Equiv a.name n → (a.type.val = 1 ∨ (six = true ∧ a.type.val = 28)) →
      ∃ x ∈ L.an ++ L.gl ++ L.ex, Dns.SameRR x a) : AddrsIn use rows o n six cls L (i + 1) := by
  intro j hj hjb a ha hu hc he ht
  by_cases hji : j = i
  · subst hji; exact hi hj a ha hu hc he ht
  · exact h j hj (by omega) a ha hu hc he ht

theorem covered_addr {r : Dns.RR} (h : r.type.val = 1 ∨ r.type.val = 28) : r.covered = none := by
  unfold Dns.RR.covered
  split
  · exfalso; omega
  · rfl

/-- Record row `i` read from the store: it is the list's row, stands for the
RR `y`, and `rows` (the record rows) has no other RR there. -/
structure RowAt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rows : List responder.RecordRow) (o : Dns.Bytes) (i : Usize)
    (hil : i.val < (recordRows MI s).length) (y : Dns.RR) : Prop where
  record : responder.store.Server.record MI s i = ok ((recordRows MI s)[i.val]'hil)
  row_ok : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) ((recordRows MI s)[i.val]'hil) y
  unique : ∀ (hj : i.val < rows.length) a, rrOf o (rows[i.val]'hj) = some a → a = y

/-- An answer RR with a zone row's owner, CLASS and TYPE A or AAAA is of the
row's RRSet. -/
theorem sameRRSet_of_addr {x y : Dns.RR} (hxs : DnsResponderLookupRRSets.SameOwnerClassType x y)
    (ht : y.type.val = 1 ∨ (six = true ∧ y.type.val = 28)) : Dns.SameRRSet x y := by
  obtain ⟨hxn, hxc, hxty⟩ := hxs
  have hxt : x.type.val = 1 ∨ x.type.val = 28 := by
    rw [hxty]; rcases ht with h1 | ⟨-, h1⟩ <;> omega
  have hyt' : y.type.val = 1 ∨ y.type.val = 28 := by rcases ht with h1 | ⟨-, h1⟩ <;> omega
  have hc : x.covered = y.covered ∧ (x.type.val = 30 → x.rdata = y.rdata) :=
    ⟨by rw [covered_addr hxt, covered_addr hyt'], fun h30 => absurd h30 (by omega)⟩
  exact ⟨hxn, hxc, hxty, hc⟩

/-- `addresses_of`'s walk, adding into the glue or other addresses, with the
answer section `A` whole (`RC`): afterwards every A (and with `six` AAAA) RR
of the class that the server may use for the name `n` at `t` has a copy in
the answer or additional section (RFC 1035 3.3.11, RFC 3596 3). A row it does
not add is one the server may not use (`usable`), has its RRSet in the answer section (`rrset_in_reply`, then whole) or a copy in
the additional section (`record_in_reply`). -/
theorem addresses_of_walk_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} (t : Usize) (six : Bool)
    (cls : U16) (part : responder.resolve.Part) (hpart : part = .Glue ∨ part = .Extra) (n : Dns.Name)
    (hnv : n.Valid) (use : Dns.RR → Prop) (rows : List responder.RecordRow) (o : Dns.Bytes) (hRC : RC held sig A) :
    ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      DnsResponderLookupNegative.AInv MI config held ph A s rp →
      rank ph ≤ rank part → UsableNow MI s = use → recordRows MI s = rows → octetsOf MI s = o →
      DnsResponderLookupExact.StagedName MI s rp t n →
      (∀ L, Built MI s rp L → AddrsIn use rows o n six cls L i.val) →
      DnsEffect.Responder.Resolve.AddressesOf.Walk MI t six cls part s rp i r s' rp' →
      r = .Ok () → ∀ L, Built MI s' rp' L → AddrsIn use rows o n six cls L s.records_len.val := by
  have hp1 : 1 ≤ rank part := by rcases hpart with rfl | rfl <;> simp [rank]
  have hmemA : ∀ (L : Secs) y x, x ∈ L.an ++ L.gl ++ L.ex → x ∈ (L.add part y).an ++ (L.add part y).gl ++
      (L.add part y).ex := by
    intro L y x hx; rcases hpart with rfl | rfl <;> simp [Secs.add] at hx ⊢ <;> tauto
  have hmemY : ∀ (L : Secs) y, y ∈ (L.add part y).an ++ (L.add part y).gl ++ (L.add part y).ex := by
    intro L y; rcases hpart with rfl | rfl <;> simp [Secs.add]
  intro ph s rp i r s' rp' hI hph huse hrows ho hS hAd w
  -- what row `i` is, and that rows passed over keep `AddrsIn` when they cannot be wanted
  have hrowAt : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) ph,
      DnsResponderLookupNegative.AInv MI config held ph A s rp → recordRows MI s = rows → octetsOf MI s = o →
      i.val < s.records_len.val →
      ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR), RowAt MI s rows o i hil y := by
    intro s rp i ph hI hrows ho hi
    obtain ⟨hil, y, hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) i hi
    refine ⟨hil, y, { record := hrec, row_ok := hrow, unique := fun hj a ha => ?_ }⟩
    subst hrows; subst ho
    exact Option.some.inj (ha.symm.trans hrow.rr)
  induction w generalizing ph with
  | done past => exact fun _ L hb => addrsIn_mono (hAd L hb) past (fun x hx => hx)
  | @pass s s' rp rp' i i1 row res at_ step rest ih =>
    refine ih ph hI hph huse hrows ho hS ?_
    intro L hb
    rw [step]
    cases at_ with
    | unwanted lt read notWanted =>
      obtain ⟨hil, y, hra⟩ := hrowAt s rp i ph hI hrows ho lt
      have hrec := hra.record; have hrow := hra.row_ok; have hyrow := hra.unique
      rw [hrec, ok.injEq] at read; subst read
      obtain ⟨hyt, hyc, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
      refine addrsIn_succ (hAd L hb) fun hj a ha _ hcl _ ht => ?_
      rw [hyrow hj a ha] at hcl ht
      exfalso
      have hcls : y.rclass.val = (fin16 ((recordRows MI s)[i.val]'hil).class).val := by rw [hyc]
      have hc' : ((recordRows MI s)[i.val]'hil).class = cls :=
        UScalar.eq_of_val_eq (by rw [← DnsResponderStore.fin16_val, ← hcls]; exact hcl)
      have hty : y.type.val = ((recordRows MI s)[i.val]'hil).kind.val := by
        rw [hyt, DnsResponderStore.fin16_val]
      revert notWanted
      unfold DnsEffect.Responder.Resolve.wantedB
      rcases ht with h1 | ⟨h6, h1⟩
      · have hk : ((recordRows MI s)[i.val]'hil).kind = responder.store.A :=
          UScalar.eq_of_val_eq (by rw [← hty, h1, A_val])
        simp [hk, hc']
      · have hk : ((recordRows MI s)[i.val]'hil).kind = responder.store.AAAA :=
          UScalar.eq_of_val_eq (by rw [← hty, h1, AAAA_val])
        simp [hk, hc', h6]
    | wanted lt read wanted octets view owner usable =>
      obtain ⟨hil, y, hra⟩ := hrowAt s rp i ph hI hrows ho lt
      have hrow := hra.row_ok; have hyrow := hra.unique
      obtain rfl := DnsEffect.Lib.ok_inj (hra.record.symm.trans read)
      refine addrsIn_succ (hAd L hb) fun hj a ha hu _ _ ht => ?_
      rw [hyrow hj a ha] at hu ht
      have := (usable_rfc MI hlaw hI.good hil hrow (ht.imp_right And.right) usable).mpr (huse ▸ hu)
      cases this
    | other lt read wanted octets view owner =>
      obtain ⟨hil, y, hra⟩ := hrowAt s rp i ph hI hrows ho lt
      have hrec := hra.record; have hrow := hra.row_ok; have hyrow := hra.unique
      rw [hrec, ok.injEq] at read; subst read
      obtain ⟨oc0, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
      rw [hoc, ok.injEq] at octets; subst octets
      obtain ⟨rest2, hrest2⟩ := drop_of_at (hS _ view)
      obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc0 _ _ _ y.name n _ _ hrow.owner.1 hnv
        (DnsResponderStore.drop_of_nameAt oc0 hov hrow.owner) hrest2
      rw [hc, ok.injEq] at owner; subst owner
      refine addrsIn_succ (hAd L hb) fun hj a ha _ _ he _ => ?_
      rw [hyrow hj a ha] at he
      exact absurd (hcv.mpr he) (by simp)
  | @present s s' rp rp' i i1 row b1 b2 res at_ rrset record inReply step rest ih =>
    cases at_ with
    | wanted lt read wanted octets view owner usable =>
      have hg := hI.good
      obtain ⟨hil, y, hra⟩ := hrowAt s rp i ph hI hrows ho lt
      have hrec := hra.record; have hrow := hra.row_ok; have hyrow := hra.unique
      rw [hrec, ok.injEq] at read; subst read
      refine ih ph hI hph huse hrows ho hS ?_
      intro L hb
      rw [step]
      refine addrsIn_succ (hAd L hb) ?_
      intro hj a ha _ hcl he ht
      rw [hyrow hj a ha] at hcl he ht
      rw [hyrow hj a ha]
      rcases inReply with rfl | rfl
      · obtain ⟨x, hx, hxs⟩ := rrset_in_reply_true MI hlaw hg hb _ hrow rrset
        have hss : Dns.SameRRSet x y := sameRRSet_of_addr hxs ht
        obtain ⟨L1, hr1⟩ := hI.rows
        have hb1' := hr1.built; have hLA := hr1.an
        have hLL := DnsResponderLookupNegative.built_unique hb1' hb
        subst hLL
        have hyh : y ∈ held := by
          rw [← hI.data]; exact held_of_row MI s i.val hil hrow.rr
        obtain ⟨x', hx', hx'y⟩ := hRC.1 x (by rw [← hLA]; exact hx) y hyh hss
        exact ⟨x', List.mem_append_left _ (List.mem_append_left _ (by rw [hLA]; exact hx')), hx'y⟩
      · obtain ⟨x, hx, hxy⟩ := record_in_reply_true MI hlaw hg hb _ hrow record
        refine ⟨x, ?_, hxy⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (List.mem_append_right _ hx)
        · exact List.mem_append_right _ hx
  | @added s s1 s' rp rp1 rp' i i1 d row res at_ rrset record add step rest ih =>
    cases at_ with
    | wanted lt read wanted octets view owner usable =>
      have hg := hI.good
      obtain ⟨hil, y, hra⟩ := hrowAt s rp i ph hI hrows ho lt
      have hrec := hra.record; have hrow := hra.row_ok; have hyrow := hra.unique
      obtain ⟨L0, hr0⟩ := hI.rows
      have hb0 := hr0.built; have ho0 := hr0.isOpen
      have _hadd := DnsResponderLookupNegative.add_ainv MI hlaw hI part hph hp1 i .Own []
        lt (fun a l h => by cases h) (addrRow_of_test MI hlaw hg part i lt read wanted) add
      have hm1 := _hadd.moves
      obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
      obtain ⟨hil', y', hA'⟩ := DnsResponderLookupTail.added_at MI hlaw hg rp L0 part i .Own [] lt hb0
        (open_mono ho0 hph) (fun a l h => by cases h) add
      have hy' := hA'.rr; have hbL := hA'.built
      have hyy : y' = y := Option.some.inj (hy'.symm.trans hrow.rr)
      subst hyy
      have hbL' : Built MI s1 rp1 (L0.add part y') := hbL
      obtain ⟨hr1, ho1, hl1, -⟩ := DnsResponderLookupExact.keeps_rows MI hm1.keeps
      have hAd1 : ∀ L, Built MI s1 rp1 L → AddrsIn use rows o n six cls L i1.val := by
        intro L hb
        rw [← DnsResponderLookupNegative.built_unique hbL' hb, step]
        refine addrsIn_succ (addrsIn_mono (hAd L0 hb0) le_rfl (hmemA L0 y')) ?_
        intro hj a ha _ _ _ _
        rw [hyrow hj a ha]
        exact ⟨y', hmemY L0 y', sameRR_refl y'⟩
      have := ih part I1 le_rfl ((usableNow_keeps hm1.keeps).trans huse) (hr1.trans hrows) (ho1.trans ho)
        (DnsResponderLookupExact.StagedName.moves MI hlaw hS hm1) hAd1
      rw [hl1] at this
      exact this
  | full at_ rrset record add => exact fun h => by cases h

end DnsResponderLookupSets
