import DnsEngine.Lemmas.Responder.Lookup.RRSets
import DnsEngine.Lemmas.Responder.Lookup.Exact
import DnsEngine.Lemmas.Responder.Lookup.Chain
import DnsEngine.Lemmas.Responder.Lookup.Misc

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

/-! ## The walk: the answer section's RRSets whole (RFC 2181 5.1, 5.3.1) -/

section RWalk

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
  {qn : Dns.Question}

/-- A SIG or ANY query (RFC 2181 5.3.1). -/
def SigQ (qn : Dns.Question) : Prop := qn.qtype.val = 24 ∨ qn.qtype.val = Dns.RRType.any

/-- What holds before each `one_name` call of the walk, for the answer
section's RRSets: the answer `A` so far, with `RC`. -/
structure RInv (config : responder.Config) (held : List Dns.RR) (qn : Dns.Question) (A : List Dns.RR)
    (m : Dns.Name) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) :
    Prop where
  ainv : DnsResponderLookupNegative.AInv MI config held .Answer A s rp
  named : DnsResponderLookupNegative.NameIs MI s rp at_ len m
  rcode : rp.rcode = responder.write.NOERROR
  qtype : rp.qtype.val = qn.qtype.val
  qclass : rp.qclass.val = qn.qclass.val
  rc : RC held (SigQ qn) A

/-- What the walk gives once the answer completes. -/
def ROut (held : List Dns.RR) (qn : Dns.Question) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop :=
  ∃ L, Built MI s' rp' L ∧ RC held (SigQ qn) L.an

theorem rOut_of {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {A : List Dns.RR}
    {ph : responder.resolve.Part} (hI : DnsResponderLookupNegative.AInv MI config held ph A s' rp')
    (hA : RC held (SigQ qn) A) : ROut MI held qn s' rp' := by
  obtain ⟨-, -, L, hB, -, -, hLA⟩ := hI
  exact ⟨L, hB, by rw [hLA]; exact hA⟩

variable {MI} in
theorem RInv.head {A : List Dns.RR} {m : Dns.Name} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {at_ len : Usize} (hR : RInv MI config held qn A m s rp at_ len) (first : Bool) :
    DnsResponderLookupNegative.AInv MI config held .Answer A s { rp with aa := first || rp.aa } :=
  hR.ainv.head rp.rcode (first || rp.aa) rp.blocked

variable {MI} in
theorem RInv.rcS {A : List Dns.RR} {m : Dns.Name} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {at_ len : Usize} (hR : RInv MI config held qn A m s rp at_ len) :
    RC (dataOf MI s).held (SigQ qn) A := by
  rw [hR.ainv.data]; exact hR.rc

/-- `RC` against `(dataOf MI s).held` is `RC` against `held`. -/
theorem rc_held {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {ph : responder.resolve.Part} {sig : Prop} (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp)
    {A' : List Dns.RR} (h : RC (dataOf MI s).held sig A') : RC held sig A' := by
  rw [← hI.data]; exact h

/-- No RR of zone `z` at or below a name the zone does not hold. -/
theorem none_below {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length) {m : Dns.Name}
    (hnex : ¬ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 m) :
    ∀ y ∈ zoneRRs MI s z.val, ¬ Dns.Name.AtOrBelow y.name m := by
  intro y hy hb
  obtain ⟨j, hj, hjz, hjr⟩ := (mem_zoneRRs MI s z.val y).mp hy
  exact hnex ((DnsResponderLookupNegative.nameExists_iff MI hg z.val hzl m).mpr ⟨j, hj, y, hjr, hjz, hb⟩)

/-- The wildcard copies keep `RC`: each is owned by `m`, of the zone's CLASS. -/
theorem rc_wild {s s1 : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) {k : Nat} (hk : Keeps MI k s s1) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) {m : Dns.Name}
    (hc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains m)
    (hnone : ∀ y ∈ zoneRRs MI s z.val, ¬ Dns.Name.AtOrBelow y.name m) {qtype : U16} {cname : Bool} {src : Dns.Name}
    {sig : Prop} {A an : List Dns.RR} (hA : RC (dataOf MI s).held sig A)
    (hw : DnsResponderLookupNegative.WildAn MI s1 z qtype cname src m A an) : RC (dataOf MI s).held sig an := by
  obtain ⟨N, rfl, hN⟩ := hw
  refine rc_none MI hg z.val hzl hc hnone hA fun a ha => ?_
  obtain ⟨j, y, hat, rfl⟩ := hN a ha
  obtain ⟨hj, hy, hyz, -, -⟩ := DnsResponderLookupNegative.AtSrc.keeps' hk hat
  have hyM : y ∈ zoneRRs MI s z.val := (mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩
  exact ⟨eqv_refl _, (DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y hyM).1⟩

/-- The zone of the name `m` the walk is at, when `cut_of` found no cut. -/
theorem rzone (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) :
    ∃ rest, (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = m.flat ++ rest ∧
      ∃ hzl : z.val < (zoneRows MI s).length, z.val < s.zones_len.val ∧
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains m := by
  obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 st hst)
  obtain ⟨rfl, hzl, -, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hR.ainv.good hst at_ rp.qclass rp.qtype m
    rest hR.named.1 hx hzone hz ho
  exact ⟨rest, hx, hzl, by rw [← DnsResponderStore.zoneRows_length MI (hR.ainv.good.toW MI none)]; exact hzl, hcont⟩

theorem rdone_node (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (.Ok .Done, s', rp')) :
    ROut MI held qn s' rp' := by
  obtain ⟨rest, hx, hzl, hzlen, hcont⟩ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨-, hdone⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  obtain ⟨-, Bs, ph, hI1, hsel, hselin, -⟩ := hdone rfl
  exact rOut_of MI hI1 (rc_held MI hR.ainv (rc_node MI hR.ainv.good hzl (fun _ => hcont) hR.rcS hsel hselin))

theorem rdone_dsNode (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z cut : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok true) (hqd : rp.qtype = responder.store.DS) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (.Ok .Done, s', rp')) :
    ROut MI held qn s' rp' := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 st hst)
  obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
    hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨-, hdone⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  obtain ⟨-, Bs, ph, hI1, hsel, hselin, -⟩ := hdone rfl
  have hnsig : ¬ SigQ qn := by
    have h43 : qn.qtype.val = 43 := by rw [← hR.qtype, hqd, DS_val]
    unfold SigQ; rw [h43]; decide
  exact rOut_of MI hI1 (rc_held MI hR.ainv (rc_node MI hg hzl (fun h => absurd h hnsig) hR.rcS hsel hselin))

theorem rdone_dname (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {s' rp'}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len = ok (.Ok .Done, s', rp')) :
    ROut MI held qn s' rp' := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, hzlen, hcont⟩ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨hj0, y0, hd_lt, hrr0, hzz, hkk, -, -⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hR.named.1 hx d hda
  obtain ⟨hil, y, t, hyr, -, -, hy39, hdone, -⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hR.head first) d at_
    len hd_lt (fun hj => hkk) m hR.named.1 hR.named.2.1 hR.named.2.2 hdn
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hA1, hc⟩ := hdone rfl
  have hym : y0 ∈ zoneRRs MI s z.val := (mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
  have hrc1 := (rc_dname_row MI hg z.val hzl hR.rcS hym hy39 hA1).1
  rcases hc with ⟨hI1, -⟩ | ⟨-, -, -, -, hI1⟩
  · exact rOut_of MI hI1 (rc_held MI hR.ainv hrc1)
  · have hnone := none_below MI hg z hzl
      (DnsResponderLookupChain.not_exists_of MI hlaw hg z hzl st at_ m rest hR.named.1 hx hb3)
    have hrc2 : RC (dataOf MI s).held (SigQ qn) (A1 ++ [DnsResponderLookupExact.synthCname m y0 t]) :=
      rc_none MI hg z.val hzl hcont hnone hrc1 (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx
        exact ⟨eqv_refl _, (DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y0 hym).1⟩)
    exact rOut_of MI hI1 (rc_held MI hR.ainv hrc2)

theorem rdone_absent (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false) (ask : responder.Ask) {s' rp'}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok .Done, s', rp')) :
    ROut MI held qn s' rp' := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, hzlen, hcont⟩ := rzone MI hlaw hR hst hzone hz ho
  have hnone := none_below MI hg z hzl
    (DnsResponderLookupChain.not_exists_of MI hlaw hg z hzl st at_ m rest hR.named.1 hx hb3)
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
    (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hR.head first) hR.rcode z hzlen at_ len m hR.named
    ask habs
  have hnx : DnsResponderLookupAbsent.NxOut MI config held A (first || rp.aa) (.Ok .Done) s' rp' →
      ROut MI held qn s' rp' := fun hn => rOut_of MI (hn.1 rfl).1 hR.rc
  have hwild : ∀ src cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype cn src m A (first || rp.aa)
      (.Ok .Done) s' rp' → ROut MI held qn s' rp' := by
    intro src cn hw
    obtain ⟨L, hB, -, -, -, hwa, -⟩ := hw.1 rfl
    exact ⟨L, hB, rc_held MI hR.ainv (rc_wild MI hg hmv.keeps z hzl hcont hnone hR.rcS hwa)⟩
  rcases hout with ⟨k, -, -, -, -, hw, hn⟩ | ⟨-, hn⟩
  · exact (Classical.em _).elim (fun ho' => (hw ho').elim fun cn h => hwild _ cn h.2) (fun ho' => hnx (hn ho'))
  · exact hnx hn

theorem rwalk_done (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    ROut MI held qn s' rp' := by
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  cases hon with
  | loop hf hfol => exact rOut_of MI (hR.ainv.head responder.write.SERVFAIL rp.aa rp.blocked) hR.rc
  | outsideFirst hf hst hzone hout =>
    obtain ⟨hs1, st', bl, -, -, hrp⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
    rw [hs1, hrp]
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact rOut_of MI (hR.ainv.head responder.write.REFUSED rp.aa rp.blocked) hR.rc
    · simp only [↓reduceIte]
      exact rOut_of MI (hR.ainv.head responder.write.NXDOMAIN rp.aa true) hR.rc
  | outsideLater hf _ hst hzone => exact rOut_of MI hR.ainv hR.rc
  | referral _ hst hzone hz ho hb hnds href =>
    exact rOut_of MI ((DnsResponderLookupNegative.referral_ainv MI hlaw hR.ainv (by simp [rank]) _ _ href).2.2.2 rfl)
      hR.rc
  | dsNode _ hst hzone hz ho hb hqd hn => exact rdone_dsNode MI hlaw q hq hR hst hzone hz ho hb hqd hn
  | node _ hst hzone hz ho hb2 hn => exact rdone_node MI hlaw hR hst hzone hz ho hn
  | ent _ hst hzone hz ho hb2 hb3 hneg =>
    obtain ⟨-, -, hzl, hzlen, -⟩ := rzone MI hlaw hR hst hzone hz ho
    obtain ⟨-, hneg'⟩ := DnsResponderLookupNegative.negative_ainv MI hlaw (hR.head _) (by simp [rank]) _ hzlen
      responder.write.NOERROR hneg
    exact rOut_of MI (hneg' rfl).1 hR.rc
  | dname _ hst hzone hz ho _ hb3 hda hn => exact rdone_dname MI hlaw hR hst hzone hz ho hb3 hda hn
  | absent _ hst hzone hz ho _ hb3 hda hn => exact rdone_absent MI hlaw hR hst hzone hz ho hb3 ask hn

theorem rnext_node (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {z : Usize} (hzl : z.val < (zoneRows MI s).length)
    (hzlen : z.val < s.zones_len.val) {a l : Usize} {s1 rp1}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass) :
    ∃ A1 t, RInv MI config held qn A1 t s1 rp1 a l := by
  obtain ⟨hnext, -⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  obtain ⟨-, -, -, hsh, c, hc, y, hyr, hcz, hck, -, hI1, t, -, htv, hl, hsn⟩ := hnext a l rfl
  have hyM : y ∈ zoneRRs MI s z.val := (DnsResponderLookupChain.mem_rows MI).mpr ⟨c, hc, by rw [hcz], hyr⟩
  have hy5 : y.type.val = Dns.RRType.cname := by rw [(rrOf_fields hyr).1, fin16_val, hck, CNAME_val]; rfl
  exact ⟨A ++ [y], t, hI1, ⟨htv, hl, hsn⟩, by rw [hsh.1]; exact hR.rcode, by rw [hqt]; exact hR.qtype,
    by rw [hqc]; exact hR.qclass, rc_held MI hR.ainv (rc_cname MI hR.ainv.good z.val hzl hR.rcS hyM hy5)⟩

theorem rnext_dname (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {a l : Usize} {s1 rp1}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass) :
    ∃ A1 t, RInv MI config held qn A1 t s1 rp1 a l := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, hzlen, hcont⟩ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨hj0, y0, hd_lt, hrr0, hzz, hkk, -, -⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hR.named.1 hx d hda
  obtain ⟨hil, y, t, hyr, -, -, hy39, -, hnext⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hR.head first) d at_
    len hd_lt (fun hj => hkk) m hR.named.1 hR.named.2.1 hR.named.2.2 hdn
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hA1, hsh, -, hvalid, hl, hsn, hI1, -⟩ := hnext a l rfl
  have hym : y0 ∈ zoneRRs MI s z.val := (mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
  have hnone := none_below MI hg z hzl
    (DnsResponderLookupChain.not_exists_of MI hlaw hg z hzl st at_ m rest hR.named.1 hx hb3)
  have hrc1 := (rc_dname_row MI hg z.val hzl hR.rcS hym hy39 hA1).1
  have hrc2 : RC (dataOf MI s).held (SigQ qn) (A1 ++ [DnsResponderLookupExact.synthCname m y0 t]) :=
    rc_none MI hg z.val hzl hcont hnone hrc1 (fun x hx => by
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨eqv_refl _, (DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y0 hym).1⟩)
  exact ⟨_, _, hI1, ⟨hvalid, hl, hsn⟩, by rw [hsh.1]; exact hR.rcode, by rw [hqt]; exact hR.qtype,
    by rw [hqc]; exact hR.qclass, rc_held MI hR.ainv hrc2⟩

theorem rnext_absent (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false) (ask : responder.Ask) {a l : Usize} {s1 rp1}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok (.Next a l), s1, rp1))
    (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass) :
    ∃ A1 t, RInv MI config held qn A1 t s1 rp1 a l := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, hzlen, hcont⟩ := rzone MI hlaw hR hst hzone hz ho
  have hnone := none_below MI hg z hzl
    (DnsResponderLookupChain.not_exists_of MI hlaw hg z hzl st at_ m rest hR.named.1 hx hb3)
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
    (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hR.head first) hR.rcode z hzlen at_ len m hR.named
    ask habs
  have hwild : ∀ src cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype cn src m A (first || rp.aa)
      (.Ok (.Next a l)) s1 rp1 → ∃ A1 t, RInv MI config held qn A1 t s1 rp1 a l := by
    intro src cn hw
    obtain ⟨t, L, hni, hinv, hB, hrc1, -, hwa, -⟩ := hw.2 a l rfl
    have hI1 : DnsResponderLookupNegative.AInv MI config held .Answer L.an s1 rp1 := by
      obtain ⟨hg', hd', L0, hB0, hf0, ho0⟩ := hinv
      exact ⟨hg', hd', L0, hB0, hf0, ho0, by rw [DnsResponderLookupNegative.built_unique hB0 hB]⟩
    exact ⟨L.an, t, hI1, hni, hrc1, by rw [hqt]; exact hR.qtype, by rw [hqc]; exact hR.qclass,
      rc_held MI hR.ainv (rc_wild MI hg hmv.keeps z hzl hcont hnone hR.rcS hwa)⟩
  rcases hout with ⟨k, -, -, -, -, hw, hn⟩ | ⟨-, hn⟩
  · exact (Classical.em _).elim (fun ho' => (hw ho').elim fun cn h => hwild _ cn h.2) (fun ho' => absurd rfl ((hn ho').2 a l))
  · exact absurd rfl (hn.2 a l)

theorem rwalk_next (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {a l : Usize} {s1 rp1}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1 t, RInv MI config held qn A1 t s1 rp1 a l := by
  have hg := hR.ainv.good
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := DnsResponderLookupFrame.one_name_moves MI hlaw _ Ls s rp at_ len first ask le_rfl hLs
    (DnsResponderLookup.storeGood_rowsShort MI hlaw hg) (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) h
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h (.Next a l) rfl
  cases hon with
  | dsNode _ hst hzone hz ho hb hqd hn =>
    obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 _ hst)
    obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
    exact rnext_node MI hlaw hR hzl (by rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl) hn
      hmv.qtype hmv.qclass
  | node _ hst hzone hz ho _ hn =>
    obtain ⟨-, -, hzl, hzlen, -⟩ := rzone MI hlaw hR hst hzone hz ho
    exact rnext_node MI hlaw hR hzl hzlen hn hmv.qtype hmv.qclass
  | dname _ hst hzone hz ho _ hb3 hda hn => exact rnext_dname MI hlaw hR hst hzone hz ho hb3 hda hn hmv.qtype hmv.qclass
  | absent _ hst hzone hz ho _ hb3 hda hn => exact rnext_absent MI hlaw hR hst hzone hz ho hb3 ask hn hmv.qtype hmv.qclass

/-- The walk of `Server::follow`, name by name (`Follows`), keeps the answer
section's RRSets whole. -/
theorem rwalk (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    {first : Bool} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    ∀ A m, RInv MI config held qn A m s rp at_ len → ROut MI held qn s' rp' := by
  induction hf with
  | done h => intro A m hR; exact rwalk_done MI hlaw q hq ask hR h
  | next h1 _ ih =>
    intro A m hR
    obtain ⟨A1, t, hR1⟩ := rwalk_next MI hlaw q hq ask hR h1
    exact ih A1 t hR1

end RWalk

/-- RFC 2181 5.1 and 5.3.1 for every complete answer of the zone lookup
(`DoneGroups.rrsets`): every RRSet with an RR in the answer section is
there whole, and for a SIG or ANY query every held SIG at the owner of a
SIG there. -/
theorem done_rrsets (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
      DnsResponderLookupContent.DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ addresses, Dns.AnswerRRSetsComplete ((respOf config addresses).withData (dataOf MI s)).held m
        (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L) := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc addresses
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  obtain ⟨-, -, -, -, hq1, -, -, -, -, -, -, hkind, hclass, -, -, -, -, -, -, -, hB, -⟩ := hc
  have hR : RInv MI config (dataOf MI (DnsResponderLookup.staged0 s t)).held q [] q.qname (DnsResponderLookup.staged0 s t)
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked) 0#usize
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len :=
    ⟨I0, hn0, hrc0, hkind, hclass, rc_nil _ _⟩
  obtain ⟨L', hB', hrc⟩ := rwalk MI hlaw m hq1 ask hF [] q.qname hR
  have e := DnsResponderLookupNegative.built_unique hB hB'
  subst e
  have hheld : ((respOf config addresses).withData (dataOf MI s)).held = (dataOf MI (DnsResponderLookup.staged0 s t)).held := rfl
  rw [hheld]
  refine ⟨hrc.1, fun qn hqn hsig a ha hat b hb hs => hrc.2 ?_ a ha hat b hb hs⟩
  rw [hq1, List.mem_singleton] at hqn
  subst hqn
  exact hsig

/-! ## The walk: every answer and authority RR's target has its addresses (RFC 1035 3.3, RFC 3596 3) -/

section AWalk

/-- A TYPE whose RDATA names no host for additional section processing: not
NS, MD, MF, MB, MX or SRV (`Dns.additionalTarget`). -/
def NoTarget (x : Dns.RR) : Prop :=
  x.type.val ≠ 2 ∧ x.type.val ≠ 3 ∧ x.type.val ≠ 4 ∧ x.type.val ≠ 7 ∧ x.type.val ≠ 15 ∧ x.type.val ≠ 33

/-- Every RR of `A` has a `NoTarget` TYPE. -/
def NT (A : List Dns.RR) : Prop := ∀ x ∈ A, NoTarget x

theorem target_none {x : Dns.RR}
    (hfits : Dns.Wire.RData.Fits (Dns.rdataFormat x.type.val x.rclass.val) x.rdata) (hn : NoTarget x) :
    Dns.additionalTarget x = none := by
  obtain ⟨h2, h3, h4, h7, h15, h33⟩ := hn
  unfold Dns.additionalTarget
  split
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).1 hfm) h2
  · rename_i p n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).2.2.2.2 hfm) h15
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).2.2.2.1 hfm) h7
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).2.1 hfm) h3
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).2.2.1 hfm) h4
  · split
    · rename_i hc
      exact absurd hc.1 h33
    · rfl
  · rfl

/-- Every answer and authority RR a reply's rows stand for has RDATA of its
TYPE's format. -/
theorem secs_fits {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) :
    ∀ x ∈ L.an ++ L.ns, Dns.Wire.RData.Fits (Dns.rdataFormat x.type.val x.rclass.val) x.rdata := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨st, rows, hst, hrows, -⟩ := id hb
  obtain ⟨hnr, hx', hr⟩ := row_of_secs hst hrows hb n (by simpa using hn)
  exact hr.2.2.2.2.2.2.2.2.2.2

theorem built_target {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) {x : Dns.RR} (hx : x ∈ L.an ++ L.ns)
    (hn : NoTarget x) : Dns.additionalTarget x = none :=
  target_none (secs_fits hb x hx) hn

theorem ainv_eq {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph ph' : responder.resolve.Part} {A A' : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h1 : DnsResponderLookupNegative.AInv MI config held ph A s rp)
    (h2 : DnsResponderLookupNegative.AInv MI config held ph' A' s rp) : A = A' := by
  obtain ⟨-, -, L, hb, -, -, ha⟩ := h1
  obtain ⟨-, -, L', hb', -, -, ha'⟩ := h2
  rw [← ha, ← ha', DnsResponderLookupNegative.built_unique hb hb']

theorem i32_succ {added a1 : I32} (hp : 0 ≤ added.val) (h : added + 1#i32 = ok a1) :
    0 ≤ a1.val ∧ a1 ≠ 0#i32 := by
  have := DnsResponderLookupExact.i32_add_val h
  have h1v : (1#i32 : I32).val = 1 := rfl
  rw [h1v] at this
  refine ⟨by omega, fun he => ?_⟩
  rw [he] at this
  have h00 : (0#i32 : I32).val = 0 := rfl
  rw [h00] at this
  omega

theorem i32_zero_pos : (0 : Int) ≤ (0#i32 : I32).val := le_of_eq rfl

/-- The answer section as it was, one SOA RR in the authority section and
nothing after it: the end of `negative`. -/
def NegEnd (MI : responder.Memory M Z R B O S X) (A : List Dns.RR) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop :=
  ∀ L', Built MI s' rp' L' → L'.an = A ∧ (∀ x ∈ L'.ns, x.type.val = Dns.RRType.soa) ∧ L'.ns.length = 1 ∧
    L'.gl = [] ∧ L'.ex = []

theorem neg_end (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A s rp)
    (z : Usize) (hz : z.val < s.zones_len.val) (rc : U16) {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rc = ok (.Ok (), s', rp')) : NegEnd MI A s' rp' := by
  obtain ⟨hzl, hsl, y, mn, rn, ser, rf, rt, ex, mi, L, L', sent, -, -, hty, -, hb, -, hb', han, hns, hsent, -⟩ :=
    DnsResponderLookupAbsent.negative_soa MI hlaw hI (by simp [rank]) z hz rc h
  have hfin := (((DnsResponderLookupTail.negative_fin MI hlaw hI.toInv (A := A)
    (fun L2 hb2 => by obtain ⟨-, -, L3, hb3, -, -, ha3⟩ := hI; rw [← DnsResponderLookupNegative.built_unique hb3 hb2]; exact ha3)
    z hz rc h).2 rfl).1 L' hb').1
  obtain ⟨-, -, L0, hb0, -, ho0, -⟩ := hI
  obtain ⟨hn0, -, -⟩ := ho0
  have e := DnsResponderLookupNegative.built_unique hb0 hb
  have hns1 : L'.ns = [sent] := by rw [hns, ← e, hn0, List.nil_append]
  have hsoa : sent.type.val = Dns.RRType.soa := by rw [hsent]; exact hty
  intro L2 hb2
  rw [← DnsResponderLookupNegative.built_unique hb' hb2]
  have hge : L'.gl = [] ∧ L'.ex = [] := by
    rcases hfin with ⟨h0, -⟩ | ⟨hg, he, -⟩ | ⟨on, hn, -⟩
    · rw [hns1] at h0; cases h0
    · exact ⟨hg, he⟩
    · have := (hn sent (by rw [hns1]; exact List.mem_singleton_self _)).1
      rw [hsoa] at this; exact absurd this (by decide)
  refine ⟨han, fun x hx => ?_, by rw [hns1]; rfl, hge⟩
  rw [hns1, List.mem_singleton] at hx
  rw [hx]
  exact hsoa

/-- How a name's scan ends when it completes the answer: `additional` from a
reply with nothing past the answer section, or `negative` (`NegEnd`). -/
def ADone (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (A : List Dns.RR) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  (∃ s1 rp1, Inv MI config held .Answer s1 rp1 ∧
    responder.resolve.Server.additional MI s1 rp1 = ok (.Ok (), s', rp')) ∨ NegEnd MI A s' rp'

/-- `additional` keeps the answer and authority sections. -/
theorem additional_keeps (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) (hr : r = .Ok ()) :
    ∀ L0, Built MI s rp L0 → ∀ L, Built MI s' rp' L → L.an = L0.an ∧ L.ns = L0.ns := by
  have hI0 := hI
  obtain ⟨hg, hd, L, hb, hf, ho⟩ := hI
  obtain ⟨hn0, hg0, he0⟩ := ho
  have hq0 : DnsResponderLookupTail.QK MI s rp (pickPart .All) L.an [] [] held := by
    intro L' hb'
    rw [← DnsResponderLookupNegative.built_unique hb hb']
    exact ⟨fun x hx => by simp [hg0, he0] at hx, rfl, hn0, fun _ => hg0, fun x hx => by simp [hg0, he0] at hx⟩
  unfold responder.resolve.Server.additional at h
  have hq := DnsResponderLookupTail.addresses_loop_q MI hlaw _ .All L.an [] [] _ .Answer s rp _ r s' rp' le_rfl hI0
    (by simp [rank, pickPart]) hq0 h hr
  intro L0 hb0 L' hb'
  rw [← DnsResponderLookupNegative.built_unique hb hb0]
  obtain ⟨-, h2, h3, -, -⟩ := hq L' hb'
  exact ⟨h2, by rw [h3, hn0]⟩

theorem node_loop0_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool)
    (A0 : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      0 ≤ added.val → (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      ¬ i < s.records_len → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
    intro s rp added i r s' rp' hi hI hz h0A h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [hi, ↓reduceIte] at h
    split at h
    · rename_i h0
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hr1 := branch_cont hcf
        subst hr1
        exact fun _ => Or.inr (neg_end MI hlaw (h0A h0) z hz _ h1)
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact DnsResponderLookupTail.fin_res hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hr1 := branch_cont hcf
        subst hr1
        exact fun _ => Or.inl ⟨s, rp, hI, h1⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact DnsResponderLookupTail.fin_res hr2
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz hp h0A h
    exact hend s rp added i r s' rp' (lt_false (by omega)) hI hz h0A h
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hz hp h0A h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i r s' rp' hlt hI hz h0A h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [hlt, ↓reduceIte] at h
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨row, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨oc, -, h⟩ := bind_eq_ok h
      obtain ⟨st, -, h⟩ := bind_eq_ok h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      split at h
      · split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
            (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨hp1, hne1⟩ := i32_succ hp ha1
            have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
              (hadd _ (branch_cont hcf)).1 (by rw [hzl]; exact hz) hp1 (fun he => absurd he hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
          have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨hp1, hne1⟩ := i32_succ hp ha1
            have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hmv.keeps; rfl
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
              (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) hp1 (fun he => absurd he hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz hp h0A h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have := add_one_val hi1
      exact ih s rp added i1 r s' rp' (by omega) hI hz hp h0A h

theorem node_loop1_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool)
    (A0 : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      0 ≤ added.val → (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      ¬ i < s.records_len → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
    intro s rp added i r s' rp' hi hI hz h0A h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [hi, ↓reduceIte] at h
    split at h
    · rename_i h0
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hr1 := branch_cont hcf
        subst hr1
        exact fun _ => Or.inr (neg_end MI hlaw (h0A h0) z hz _ h1)
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact DnsResponderLookupTail.fin_res hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hr1 := branch_cont hcf
        subst hr1
        exact fun _ => Or.inl ⟨s, rp, hI, h1⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact DnsResponderLookupTail.fin_res hr2
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz hp h0A h
    exact hend s rp added i r s' rp' (lt_false (by omega)) hI hz h0A h
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hz hp h0A h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i r s' rp' hlt hI hz h0A h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [hlt, ↓reduceIte] at h
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨row, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨oc, -, h⟩ := bind_eq_ok h
      obtain ⟨st, -, h⟩ := bind_eq_ok h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      split at h
      · split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
            (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨hp1, hne1⟩ := i32_succ hp ha1
            have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
              (hadd _ (branch_cont hcf)).1 (by rw [hzl]; exact hz) hp1 (fun he => absurd he hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
          have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨hp1, hne1⟩ := i32_succ hp ha1
            have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hmv.keeps; rfl
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
              (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) hp1 (fun he => absurd he hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz hp h0A h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have := add_one_val hi1
      exact ih s rp added i1 r s' rp' (by omega) hI hz hp h0A h


theorem wildcard_loop_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ len star : Usize) (qtype : U16) (cname : Bool)
    (A0 : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      NameIn MI s rp at_ len → 0 ≤ added.val →
      (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      ¬ i < s.records_len → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
    intro s rp next added i r s' rp' hi hI hz h0A h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [hi, ↓reduceIte] at h
    split at h
    · split at h
      · rename_i h0
        obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hr1 := branch_cont hcf
          subst hr1
          exact fun _ => Or.inr (neg_end MI hlaw (h0A h0) z hz _ h1)
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact DnsResponderLookupTail.fin_res hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hr1 := branch_cont hcf
          subst hr1
          exact fun _ => Or.inl ⟨s, rp, hI, h1⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact DnsResponderLookupTail.fin_res hr2
    · rename_i pp
      obtain ⟨pa, pl⟩ := pp
      have h' : core.result.Result.Ok (responder.resolve.Step.Next pa pl) = r ∧ s = s' ∧ rp = rp' := by
        simpa using h
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact fun h => (by cases h)
  intro n
  induction n with
  | zero =>
    intro s rp next added i r s' rp' hn hI hz hat hp h0A h
    exact hend s rp next added i r s' rp' (lt_false (by omega)) hI hz h0A h
  | succ n ih =>
    intro s rp next added i r s' rp' hn hI hz hat hp h0A h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp next added i r s' rp' hlt hI hz h0A h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [hlt, ↓reduceIte] at h
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨row, hrow, h⟩ := bind_eq_ok h
    obtain ⟨hil2, -, hrec, -⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) i hi
    rw [hrec, ok.injEq] at hrow; subst hrow
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨oc, -, h⟩ := bind_eq_ok h
      obtain ⟨st, -, h⟩ := bind_eq_ok h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨m, hown⟩ := nameIn_owner hat
        obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl i _ m hi hown
          (addrRow_low _ (by simp [rank])) h1
        have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rename_i val
          obtain ⟨I1, -⟩ := hadd val (branch_cont hcf)
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨nx, -, h⟩ := bind_eq_ok h
          obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          obtain ⟨hp1, hne1⟩ := i32_succ hp ha1
          exact ih s1 rp1 nx a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1
            (by rw [hzl]; exact hz) (hat.moves hm1 hlaw) hp1 (fun he => absurd he hne1) h
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact DnsResponderLookupTail.fin_res hr2
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp next added i1 r s' rp' (by omega) hI hz hat hp h0A h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have := add_one_val hi1
      exact ih s rp next added i1 r s' rp' (by omega) hI hz hat hp h0A h

/-- `AInv` through a step that rewrites only the stage. -/
theorem ainv_staged' {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ a, o = some a → ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    DnsResponderLookupNegative.AInv MI config held ph A s' rp' := by
  refine DnsResponderLookupAbsent.ainv_staged hI hshape hm (fun st hst => ?_)
  obtain ⟨t, -, hc⟩ := hshape
  rcases hc with ⟨-, rfl⟩ | ⟨i, ho, -⟩
  · obtain ⟨-, -, L, ⟨st0, rows, hst', -, hstg, -⟩, -⟩ := hI
    rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
  · exact hle _ ho st hst

theorem nxdomain_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  unfold responder.resolve.Server.nxdomain at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  have tail : ∀ (rp0 : responder.write.Reply), DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp0 →
      ∀ {r1 s1 rp1},
      responder.resolve.Server.negative MI s rp0 z responder.write.NXDOMAIN = ok (r1, s1, rp1) →
      ∀ {res}, (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok responder.resolve.Step.Done, s1, rp1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            responder.resolve.Step (core.convert.FromSame responder.resolve.Full) residual
          ok (r1, s1, rp1)) = ok res → (res.1 = .Ok .Done → ADone MI config held A0 res.2.1 res.2.2) := by
    intro rp0 hI0 r1 s1 rp1 h1 res h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq] at h; subst h
      have hr1 := branch_cont hcf
      subst hr1
      exact fun _ => Or.inr (neg_end MI hlaw hI0 z hz _ h1)
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq] at h; subst h
      exact DnsResponderLookupTail.fin_res hr2
  split at h
  · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact tail _ (hI.head rp.rcode rp.aa true) h1 h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact fun h => (by cases h)
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact tail _ hI h1 h

/-- `closest`: the wildcard below the closest encloser, or NXDOMAIN. -/
theorem closest_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z : Usize) (hz : z.val < s.zones_len.val) (nm : Usize × Usize) (hn : NameIn MI s rp nm.1 nm.2)
    (ancestor : Usize) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.closest MI s rp z nm ancestor ask = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  obtain ⟨at_, len⟩ := nm
  unfold responder.resolve.Server.closest at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨rest, -, h⟩ := bind_eq_ok h
  obtain ⟨x, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hm1, ho1, -⟩ := stage_len_moves MI hlaw s rp x _ _ rp.staged.val le_rfl Ls hLs h1
  have hsh1 := stage_shape MI hlaw s rp x _ _ h1
  have I1 := ainv_staged' hI hsh1 hm1
    (fun a ha => stage_le hLs (by rw [(ho1 a ha).2.1]; exact (ho1 a ha).2.2))
  have hL1 := hm1.keeps.stageLen hLs hlaw
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact fun h => (by cases h)
  · obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ rp1.staged.val le_rfl Ls hL1 h2
    have hsh2 := stage_again_shape MI hlaw s1 rp1 _ _ h2
    have I2 := ainv_staged' I1 hsh2 hm2
      (fun a ha => stage_le hL1 (by rw [(ho2 a ha).2.1]; exact (ho2 a ha).2.2))
    have hn2 := (hn.moves hm1 hlaw).moves hm2 hlaw
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact fun h => (by cases h)
    · obtain ⟨st2, -, h⟩ := bind_eq_ok h
      obtain ⟨b2, -, h⟩ := bind_eq_ok h
      have hz2 : z.val < s2.zones_len.val := by
        obtain ⟨t, t2, rfl, -, -⟩ := (hm1.trans (moves_mono hm2 hm1.staged)).keeps; exact hz
      split at h
      · unfold responder.resolve.Server.wildcard at h
        obtain ⟨bb, -, h⟩ := bind_eq_ok h
        exact wildcard_loop_adone MI hlaw z at_ len rp.staged rp2.qtype _ A0 _ s2 rp2 none 0#i32 0#usize r s' rp'
          le_rfl I2.toInv hz2 hn2 i32_zero_pos (fun _ => I2) h
      · have hm12 := hm1.trans (moves_mono hm2 hm1.staged)
        obtain ⟨t1, hs1, hc1⟩ := hsh1
        obtain ⟨t2, hs2, hc2⟩ := hsh2
        have e : ({ rp2 with staged := rp.staged } : responder.write.Reply) = rp := by
          rcases hc1 with ⟨-, e1⟩ | ⟨i1, -, e1⟩ <;> rcases hc2 with ⟨-, e2⟩ | ⟨i2, -, e2⟩ <;>
            rw [e2, e1]
        have es : s2 = { s with arenas := { s.arenas with stage := t2 } } := by rw [hs2, hs1]
        rw [e] at h
        have hm2' : Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t2 } }
            { rp with staged := rp.staged } := by
          rw [← es]; exact ⟨hm12.keeps, le_rfl, rfl, rfl, rfl, rfl, rfl, hm12.keeps.room (le_refl _)⟩
        have I3 := DnsResponderLookupExact.ainv_restage MI hlaw hI t2 rp.staged hm2' (fun st hst => by
          obtain ⟨-, -, L, ⟨st0, rows, hst', -, hstg, -⟩, -⟩ := hI
          rw [hst, ok.injEq] at hst'; subst hst'; exact hstg)
        rw [← es] at I3
        exact nxdomain_adone MI hlaw I3 z at_ len hz2 ask h

theorem absent_loop_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (stage : Slice U8) (labels : Usize) (hz : z.val < s.zones_len.val) :
    ∀ m (rp : responder.write.Reply) (j : Usize) r s' rp', labels.val + 1 - j.val ≤ m →
      DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp → NameIn MI s rp at_ len →
      responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp z at_ len ask stage labels j = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  intro m
  induction m with
  | zero =>
    intro rp j r s' rp' hn hI hat h
    rw [responder.resolve.Server.absent_loop] at h
    have : ¬ j ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte] at h
    exact nxdomain_adone MI hlaw hI z at_ len hz ask h
  | succ m ih =>
    intro rp j r s' rp' hn hI hat h
    rw [responder.resolve.Server.absent_loop] at h
    split at h
    · obtain ⟨anc, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · exact closest_adone MI hlaw hI z hz (at_, len) hat anc ask h
      · obtain ⟨j1, hj1, h⟩ := bind_eq_ok h
        have := add_one_val hj1
        exact ih rp j1 r s' rp' (by omega) hI hat h
    · exact nxdomain_adone MI hlaw hI z at_ len hz ask h

theorem absent_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hat : NameIn MI s rp at_ len) (ask : responder.Ask)
    {r s' rp'} (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  unfold responder.resolve.Server.absent at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨labels, -, h⟩ := bind_eq_ok h
  exact absent_loop_adone MI hlaw s z at_ len ask st labels hz _ rp 1#usize r s' rp' le_rfl hI hat h

theorem node_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · exact node_loop0_adone MI hlaw z at_ _ _ A0 _ s rp 0#i32 0#usize r s' rp' le_rfl hI.toInv hz i32_zero_pos
        (fun _ => hI) h
    · rename_i c
      obtain ⟨m, hmv, -, hmat⟩ := hn
      obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
      obtain ⟨hil, y, hc, hy, -, hk, -⟩ := first_at_some MI hlaw hI.good z st at_ _ m rest hmv hrest c ho
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI.toInv .Answer le_rfl c .Own [] hc (fun a l h => by cases h)
        (addrRow_low _ (by simp [rank])) h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨row, hrow, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact fun h => (by cases h)
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact DnsResponderLookupTail.fin_res hr2
  · exact node_loop1_adone MI hlaw z at_ _ _ A0 _ s rp 0#i32 0#usize r s' rp' le_rfl hI.toInv hz i32_zero_pos
      (fun _ => hI) h

theorem referral_loop_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} (hRC : RC held sig A)
    (z owner : Usize) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → DnsResponderLookupNegative.AInv MI config held ph A s rp →
      rank ph ≤ rank .Authority →
      responder.resolve.Server.referral_loop MI s rp z owner i = ok (r, s', rp') →
      r = .Ok () → ∀ L, Built MI s' rp' L → ∀ x ∈ L.ns, ∀ nm six, Dns.additionalTarget x = some (nm, six) →
        AddrAt held L x nm six := by
  intro n
  induction n with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.referral_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    obtain ⟨upto, hup, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact referral_tail_addrs MI hlaw hI hRC (by cases ph <;> simp_all [rank]) _ _ rfl
      (DnsResponderStore.add_val hup) h1 h
  | succ n ih =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.referral_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, -, -, -, hadd⟩ := DnsResponderLookupNegative.add_ainv MI hlaw hI .Authority hph
            (by simp [rank]) i .Own [] hi (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
            exact ih .Authority s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact fun h => by cases h
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih ph s rp i1 r s' rp' (by omega) hI hph h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih ph s rp i1 r s' rp' (by omega) hI hph h
    · obtain ⟨upto, hup, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact referral_tail_addrs MI hlaw hI hRC (by cases ph <;> simp_all [rank]) _ _ rfl
        (DnsResponderStore.add_val hup) h1 h

/-- `referral`: every NS RR of the authority section has its target's
addresses in the reply after it. -/
theorem referral_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) (hRC : RC held sig A)
    (hph : rank ph ≤ rank .Authority) (z cut : Usize) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    r = .Ok () → ∀ L, Built MI s' rp' L → ∀ x ∈ L.ns, ∀ nm six, Dns.additionalTarget x = some (nm, six) →
      AddrAt held L x nm six := by
  unfold responder.resolve.Server.referral at h
  obtain ⟨rr, -, h⟩ := bind_eq_ok h
  have hI' := hI.head responder.write.NOERROR rp.aa rp.blocked
  exact referral_loop_addrs MI hlaw hRC z rr.owner _ ph s _ 0#usize r s' rp' le_rfl hI' hph h


theorem noTarget_of {x : Dns.RR} {k : Nat} (h : x.type.val = k)
    (hk : k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 7 ∧ k ≠ 15 ∧ k ≠ 33) : NoTarget x := by
  unfold NoTarget; rw [h]; exact hk

/-- Every answer and authority RR with an additional section target has the
target's addresses in the reply (`Dns.AdditionalAddresses` of `L`). -/
def Addrs (held : List Dns.RR) (L : Secs) : Prop :=
  ∀ x ∈ L.an ++ L.ns, ∀ nm six, Dns.additionalTarget x = some (nm, six) → AddrAt held L x nm six

/-- `Addrs` of whatever RRs the rows of `rp'` stand for. -/
def AOut (MI : responder.Memory M Z R B O S X) (held : List Dns.RR) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop :=
  ∀ L, Built MI s' rp' L → Addrs held L

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
  {qn : Dns.Question}

/-- A reply with nothing past an answer section of `NoTarget` RRs. -/
theorem aout_ainv {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A s rp) (hA : NT A) : AOut MI held s rp := by
  intro L hb x hx nm six hat
  obtain ⟨-, -, L0, hb0, -, ho0, ha0⟩ := hI
  obtain ⟨hn0, -, -⟩ := ho0
  have e := DnsResponderLookupNegative.built_unique hb0 hb
  subst e
  have hx' := hx
  rw [hn0, List.append_nil, ha0] at hx'
  rw [built_target hb0 hx (hA x hx')] at hat
  cases hat

/-- The end of a name's scan (`ADone`) with the answer RRSets whole (`ROut`)
gives `Addrs`: after `additional`, the answer's targets have their addresses
(`additional_addrs`); after `negative`, no answer or authority RR has a
target. -/
theorem aout_of_adone (hlaw : DnsResponderArena.MemoryLawful MI) {A0 : List Dns.RR}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} (hA0 : NT A0)
    (hD : ADone MI config held A0 s' rp') (hR : ROut MI held qn s' rp') : AOut MI held s' rp' := by
  rcases hD with ⟨s1, rp1, hI1, hadd⟩ | hneg
  · have hI1' := hI1
    obtain ⟨hg, hd, L1, hb1, hf1, ho1⟩ := hI1
    have hA1 : DnsResponderLookupNegative.AInv MI config held .Answer L1.an s1 rp1 := ⟨hg, hd, L1, hb1, hf1, ho1, rfl⟩
    obtain ⟨hn1, -, -⟩ := ho1
    obtain ⟨Lf, hbf, hrcf⟩ := hR
    have hkf := additional_keeps MI hlaw hI1' hadd rfl L1 hb1 Lf hbf
    have hRC : RC held (SigQ qn) L1.an := by rw [← hkf.1]; exact hrcf
    have H := additional_addrs MI hlaw hA1 hRC hadd rfl
    intro L hb x hx nm six hat
    have hk := additional_keeps MI hlaw hI1' hadd rfl L1 hb1 L hb
    rw [hk.2, hn1, List.append_nil, hk.1] at hx
    exact H L hb x hx nm six hat
  · intro L hb x hx nm six hat
    obtain ⟨han, hns, -⟩ := hneg L hb
    have hn : NoTarget x := by
      rcases List.mem_append.mp hx with hx' | hx'
      · rw [han] at hx'; exact hA0 x hx'
      · exact noTarget_of (hns x hx') (by decide)
    rw [built_target hb hx hn] at hat
    cases hat

theorem nt_node (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {z : Usize} (hzlen : z.val < s.zones_len.val)
    {a l : Usize} {s1 rp1}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1 := by
  obtain ⟨hnext, -⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  obtain ⟨-, -, -, -, c, -, y, hyr, -, hck, -, hI1, -⟩ := hnext a l rfl
  have hy5 : y.type.val = Dns.RRType.cname := by rw [(rrOf_fields hyr).1, fin16_val, hck, CNAME_val]; rfl
  refine ⟨A ++ [y], hI1, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hA x hx
  · rw [List.mem_singleton] at hx; subst hx; exact noTarget_of hy5 (by decide)

theorem nt_dname (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {r s1 rp1}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len = ok (r, s1, rp1)) :
    (∀ a l, r = .Ok (.Next a l) → ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1) ∧
    (r = .Ok .Done → AOut MI held s1 rp1) := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, hzlen, hcont⟩ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨hj0, y0, hd_lt, hrr0, hzz, hkk, -, -⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hR.named.1 hx d hda
  obtain ⟨hil, y, t, hyr, -, -, hy39, hdone, hnext⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hR.head first) d at_
    len hd_lt (fun hj => hkk) m hR.named.1 hR.named.2.1 hR.named.2.2 hdn
  have hS : (DnsResponderLookupExact.synthCname m y t).type.val = 5 := by
    simp [DnsResponderLookupExact.synthCname, fin16_val, CNAME_val]
  have hNA : ∀ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) → NT A1 := by
    intro A1 hA1 x hx
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact hA x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hA x hx
      · rw [List.mem_singleton] at hx; subst hx; exact noTarget_of hy39 (by decide)
  have hNS : ∀ A1, NT A1 → NT (A1 ++ [DnsResponderLookupExact.synthCname m y t]) := by
    intro A1 hN x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hN x hx
    · rw [List.mem_singleton] at hx; subst hx; exact noTarget_of hS (by decide)
  refine ⟨fun a l hr => ?_, fun hr => ?_⟩
  · obtain ⟨A1, hA1, -, -, -, -, -, hI1, -⟩ := hnext a l hr
    exact ⟨_, hI1, hNS A1 (hNA A1 hA1)⟩
  · obtain ⟨A1, hA1, hc⟩ := hdone hr
    rcases hc with ⟨hI1, -⟩ | ⟨-, -, -, -, hI1⟩
    · exact aout_ainv MI hI1 (hNA A1 hA1)
    · exact aout_ainv MI hI1 (hNS A1 (hNA A1 hA1))

theorem nt_absent (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false) (ask : responder.Ask) {a l : Usize} {s1 rp1}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1 := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, hzlen, hcont⟩ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
    (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hR.head first) hR.rcode z hzlen at_ len m hR.named
    ask habs
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hwild : ∀ src cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype cn src m A (first || rp.aa)
      (.Ok (.Next a l)) s1 rp1 → ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1 := by
    intro src cn hw
    obtain ⟨t, L, -, hinv, hB, -, -, ⟨N, hN, hNs⟩, -, -, -, j, y, hat, hy5, -⟩ := hw.2 a l rfl
    have hsrc : ∀ j y, DnsResponderLookupNegative.AtSrc MI s1 z rp.qtype cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧ Dns.Name.Equiv y.name src := by
      intro j y hat
      obtain ⟨hj, hy, hyz, hys, -⟩ := DnsResponderLookupNegative.AtSrc.keeps' hmv.keeps hat
      exact ⟨(DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩, hys⟩
    obtain ⟨hyM, hys⟩ := hsrc j y hat
    have hI1 : DnsResponderLookupNegative.AInv MI config held .Answer L.an s1 rp1 := by
      obtain ⟨hg', hd', L0, hB0, hf0, ho0⟩ := hinv
      exact ⟨hg', hd', L0, hB0, hf0, ho0, by rw [DnsResponderLookupNegative.built_unique hB0 hB]⟩
    refine ⟨L.an, hI1, fun x hx => ?_⟩
    rw [hN] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x hx
    · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
      obtain ⟨hyM', hys'⟩ := hsrc j' y' hat'
      have hce := (DnsResponderLookupChain.zone_rules MI hg z.val hzl).2.1 y hyM hy5 y' hyM'
        (DnsResponderLookupChain.eqv_trans' hys' (eqv_symm hys)) ((hf y' hyM').1.trans (hf y hyM).1.symm)
      show NoTarget y'
      rcases hce with h | h | h | h | h | ⟨h, -⟩ <;> exact noTarget_of h (by decide)
  rcases hout with ⟨k, -, -, -, -, hw, hn⟩ | ⟨-, hn⟩
  · exact (Classical.em _).elim (fun ho' => (hw ho').elim fun cn h => hwild _ cn h.2) (fun ho' => absurd rfl ((hn ho').2 a l))
  · exact absurd rfl (hn.2 a l)

theorem nt_next (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {a l : Usize} {s1 rp1}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1 := by
  have hg := hR.ainv.good
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h (.Next a l) rfl
  cases hon with
  | dsNode _ hst hzone hz ho hb hqd hn =>
    obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 _ hst)
    obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
    exact nt_node MI hlaw hR hA (by rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl) hn
  | node _ hst hzone hz ho _ hn =>
    obtain ⟨-, -, hzl, hzlen, -⟩ := rzone MI hlaw hR hst hzone hz ho
    exact nt_node MI hlaw hR hA hzlen hn
  | dname _ hst hzone hz ho _ hb3 hda hn => exact (nt_dname MI hlaw hR hA hst hzone hz ho hda hn).1 a l rfl
  | absent _ hst hzone hz ho _ hb3 hda hn => exact nt_absent MI hlaw hR hA hst hzone hz ho hb3 ask hn

theorem awalk_done (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    AOut MI held s' rp' := by
  have hO := rwalk_done MI hlaw q hq ask hR h
  have hg := hR.ainv.good
  have hnI : NameIn MI s { rp with aa := first || rp.aa } at_ len :=
    hR.named.nameIn.head rp.rcode (first || rp.aa) rp.blocked
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  cases hon with
  | loop hf hfol => exact aout_ainv MI (hR.ainv.head responder.write.SERVFAIL rp.aa rp.blocked) hA
  | outsideFirst hf hst hzone hout =>
    obtain ⟨hs1, st', bl, -, -, hrp⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
    rw [hs1, hrp]
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact aout_ainv MI (hR.ainv.head responder.write.REFUSED rp.aa rp.blocked) hA
    · simp only [↓reduceIte]
      exact aout_ainv MI (hR.ainv.head responder.write.NXDOMAIN rp.aa true) hA
  | outsideLater hf _ hst hzone => exact aout_ainv MI hR.ainv hA
  | referral _ hst hzone hz ho hb hnds href =>
    have hI' := (DnsResponderLookupNegative.referral_ainv MI hlaw hR.ainv (by simp [rank]) _ _ href).2.2.2 rfl
    have hN := referral_addrs MI hlaw hR.ainv hR.rc (by simp [rank]) _ _ href rfl
    intro L hbL x hx nm six hat
    rcases List.mem_append.mp hx with hx' | hx'
    · obtain ⟨-, -, L0, hb0, -, -, ha0⟩ := hI'
      rw [← DnsResponderLookupNegative.built_unique hb0 hbL, ha0] at hx'
      rw [built_target hbL hx (hA x hx')] at hat
      cases hat
    · exact hN L hbL x hx' nm six hat
  | dsNode hfr hst hzone hz ho hb hqd hn =>
    rename_i st best z cut
    obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 _ hst)
    obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
    have hzlen : z.val < s.zones_len.val := by
      rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
    exact aout_of_adone MI hlaw hA (node_adone MI hlaw (hR.head first) _ at_ len hzlen hnI hn rfl) hO
  | node _ hst hzone hz ho hb2 hn =>
    obtain ⟨-, -, hzl, hzlen, -⟩ := rzone MI hlaw hR hst hzone hz ho
    exact aout_of_adone MI hlaw hA (node_adone MI hlaw (hR.head first) _ at_ len hzlen hnI hn rfl) hO
  | ent _ hst hzone hz ho hb2 hb3 hneg =>
    obtain ⟨-, -, hzl, hzlen, -⟩ := rzone MI hlaw hR hst hzone hz ho
    exact aout_of_adone MI hlaw (config := config) hA (Or.inr (neg_end MI hlaw (hR.head first) _ hzlen _ hneg)) hO
  | dname _ hst hzone hz ho _ hb3 hda hn => exact (nt_dname MI hlaw hR hA hst hzone hz ho hda hn).2 rfl
  | absent _ hst hzone hz ho _ hb3 hda hn =>
    obtain ⟨-, -, hzl, hzlen, -⟩ := rzone MI hlaw hR hst hzone hz ho
    exact aout_of_adone MI hlaw hA (absent_adone MI hlaw (hR.head first) _ at_ len hzlen hnI ask hn rfl) hO

/-- The walk of `Server::follow`, name by name (`Follows`), ends with every
answer and authority RR's target's addresses in the reply. -/
theorem awalk (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    {first : Bool} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    ∀ A m, RInv MI config held qn A m s rp at_ len → NT A → AOut MI held s' rp' := by
  induction hf with
  | done h => intro A m hR hA; exact awalk_done MI hlaw q hq ask hR hA h
  | next h1 _ ih =>
    intro A m hR hA
    obtain ⟨A1, t, hR1⟩ := rwalk_next MI hlaw q hq ask hR h1
    obtain ⟨A2, hI2, hN2⟩ := nt_next MI hlaw q hq ask hR hA h1
    exact ih A1 t hR1 (by rw [ainv_eq hR1.ainv hI2]; exact hN2)

end AWalk

/-- RFC 1035 3.3 and RFC 3596 3 for every complete answer of the zone lookup
(`DoneGroups.addrs`): for each NS, MD, MF, MB, MX and SRV RR in the answer
or authority section, every A RR (and for NS, MX and SRV every AAAA RR) held
for its target in its CLASS is in the answer or additional section. -/
theorem done_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
      DnsResponderLookupContent.DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ addresses, Dns.AdditionalAddresses ((respOf config addresses).withData (dataOf MI s)).held
        (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L) := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc addresses
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  obtain ⟨-, -, -, -, hq1, -, -, -, -, -, -, hkind, hclass, -, -, -, -, -, -, -, hB, -⟩ := hc
  have hR : RInv MI config (dataOf MI (DnsResponderLookup.staged0 s t)).held q [] q.qname (DnsResponderLookup.staged0 s t)
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked) 0#usize
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len :=
    ⟨I0, hn0, hrc0, hkind, hclass, rc_nil _ _⟩
  have H := awalk MI hlaw m hq1 ask hF [] q.qname hR (fun x hx => by cases hx)
  have hheld : ((respOf config addresses).withData (dataOf MI s)).held =
      (dataOf MI (DnsResponderLookup.staged0 s t)).held := rfl
  rw [hheld]
  intro r hr n six ht a ha hn hcl hty
  obtain ⟨y, hy, hya⟩ := H L hB r hr n six ht a ha hn hcl hty
  refine ⟨y, ?_, hya⟩
  have hadd : (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L).additionalRRs = L.gl ++ L.ex :=
    DnsResponderTrunc.reply_additionalRRs _ _ _ _ _ _
  rw [hadd]
  show y ∈ L.an ++ (L.gl ++ L.ex)
  rw [← List.append_assoc]
  exact hy

/-! ## No two copies of one RR in the reply (RFC 2181 5): from its sections -/

/-- The reply holds no two copies of one RR when each section holds none and
RRs of different sections are of different RRSets. -/
theorem noDup_of_parts {an ns gl ex : List Dns.RR}
    (han : an.Pairwise (fun a b => ¬ Dns.SameRR a b)) (hns : ns.Pairwise (fun a b => ¬ Dns.SameRR a b))
    (hgl : gl.Pairwise (fun a b => ¬ Dns.SameRR a b)) (hex : ex.Pairwise (fun a b => ¬ Dns.SameRR a b))
    (hA : ∀ a ∈ an, ∀ b ∈ ns ++ (gl ++ ex), ¬ Dns.SameRRSet a b)
    (hN : ∀ a ∈ ns, ∀ b ∈ gl ++ ex, ¬ Dns.SameRRSet a b)
    (hE : ∀ r ∈ ex, ∀ x ∈ an ++ ns ++ gl, ¬ Dns.SameRRSet x r) :
    (an ++ ns ++ (gl ++ ex)).Pairwise (fun a b => ¬ Dns.SameRR a b) := by
  have nr : ∀ a b, ¬ Dns.SameRRSet a b → ¬ Dns.SameRR a b := fun a b h h' => h h'.1
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨han, hns, fun a ha b hb =>
    nr _ _ (hA a ha b (List.mem_append_left _ hb))⟩, List.pairwise_append.mpr ⟨hgl, hex, fun a ha b hb =>
    nr _ _ (hE b hb a (List.mem_append_right _ ha))⟩, fun a ha b hb => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact nr _ _ (hA a ha b (List.mem_append_right _ hb))
  · exact nr _ _ (hN a ha b hb)

/-- `DoneGroups.noDup` (RFC 2181 5) of a complete answer from: no two copies
of one RR within the answer, authority, glue and other address sections,
and no answer RR of an authority RR's RRSet (the premise of
`DnsResponderLookupMisc.done_answerSep_of`); the other sections are apart by
`done_answerSep_of`, `done_authoritySep` and `done_extraSep`. -/
theorem done_noDup_of (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DnsResponderLookupContent.DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L)
    (han : L.an.Pairwise (fun a b => ¬ Dns.SameRR a b)) (hns : L.ns.Pairwise (fun a b => ¬ Dns.SameRR a b))
    (hgl : L.gl.Pairwise (fun a b => ¬ Dns.SameRR a b)) (hex : L.ex.Pairwise (fun a b => ¬ Dns.SameRR a b))
    (hans : ∀ a ∈ L.an, ∀ b ∈ L.ns, ¬ Dns.SameRRSet a b) :
    (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L).records.Pairwise
      (fun a b => ¬ Dns.SameRR a b) := by
  have hadd : (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L).additionalRRs = L.gl ++ L.ex :=
    DnsResponderTrunc.reply_additionalRRs _ _ _ _ _ _
  rw [DnsResponderLookupDone.fullOf, DnsResponderTrunc.reply_records]
  exact noDup_of_parts han hns hgl hex
    (fun a ha b hb => DnsResponderLookupMisc.done_answerSep_of MI hlaw hc hans a ha b (by rw [hadd]; exact hb))
    (fun a ha b hb => DnsResponderLookupMisc.done_authoritySep MI hlaw hc a ha b (by rw [hadd]; exact hb))
    (DnsResponderLookupMisc.done_extraSep MI hlaw hc)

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
#print axioms DnsResponderLookupSets.rwalk
#print axioms DnsResponderLookupSets.done_rrsets
#print axioms DnsResponderLookupSets.awalk
#print axioms DnsResponderLookupSets.done_addrs
#print axioms DnsResponderLookupSets.done_noDup_of
