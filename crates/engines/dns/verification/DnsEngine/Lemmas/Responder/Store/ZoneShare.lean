import Dns.Witnesses.Fixtures
import DnsEngine.Lemmas.Responder.Store.SpecFields
import DnsEngine.Lemmas.Responder.Names.Order

/-! # What two zones of the responder's store share

The store keeps a name's data in the zone of its CLASS whose origin is the
closest at or above it (`Server::best_zone`), with one exception at a cut
whose two sides are both held: the NS RRs at the inner zone's origin are in
both zones, as one RRSet, and the DS RRs there are in the outer zone only
(`Server::cut_partner`, `Server::mirror_cut`; RFC 2181 6, RFC 4035 3.1.4.1).
This module states that policy over a view of the store (`n` zones, each
with its origin `org`, CLASS `cl` and RRs `rrs`) and proves the store's writes
keep it:

* `RRSetsV`: two zones hold RRs of one RRSet only for NS, and then the first
  holds every RR of it the second holds.
* `OwnedV`: an outer zone holds nothing at or below an inner zone's origin but
  NS and DS RRs at that origin.
* `MirrorV`: a zone holds every NS RR another zone holds at its origin.
* `NestedV`: an outer zone of the CLASS has a cut at or above an inner
  zone's origin.

`Share.add_own` is a record added to the zone it belongs to,
`Share.add_ds` a DS RR at an inner zone's origin added to the outer zone,
`Share.add_pair` an NS RR at a cut held on both sides added to both zones,
and `Share.add_zone` a new zone with its SOA RR and the NS RRs of the cuts it
shares (`SharesCut`): those other zones hold at its origin, and those of the
zones directly inside it. -/

namespace DnsResponderStoreShare

theorem ns_eq : Dns.RRType.ns = 2 := rfl
theorem soa_eq : Dns.RRType.soa = 6 := rfl

/-! ## Names -/

theorem eqv_tr {a b c : Dns.Name} (h1 : Dns.Name.Equiv a b) (h2 : Dns.Name.Equiv b c) :
    Dns.Name.Equiv a c := by unfold Dns.Name.Equiv at *; rw [h1, h2]

theorem eqv_sy {a b : Dns.Name} (h : Dns.Name.Equiv a b) : Dns.Name.Equiv b a := by
  unfold Dns.Name.Equiv at *; rw [h]

theorem eqv_rf (a : Dns.Name) : Dns.Name.Equiv a a := rfl

theorem below_cg {a a' b b' : Dns.Name} (ha : Dns.Name.Equiv a a') (hb : Dns.Name.Equiv b b')
    (h : Dns.Name.AtOrBelow a b) : Dns.Name.AtOrBelow a' b' := by
  unfold Dns.Name.Equiv at ha hb; unfold Dns.Name.AtOrBelow at *; rw [← ha, ← hb]; exact h

theorem below_tr {a b c : Dns.Name} (h1 : Dns.Name.AtOrBelow a b) (h2 : Dns.Name.AtOrBelow b c) :
    Dns.Name.AtOrBelow a c := by
  unfold Dns.Name.AtOrBelow at *; exact List.IsSuffix.trans h2 h1

theorem below_eqv {a b : Dns.Name} (h : Dns.Name.Equiv a b) : Dns.Name.AtOrBelow a b := by
  unfold Dns.Name.Equiv at h; unfold Dns.Name.AtOrBelow; rw [h]

theorem below_anti {a b : Dns.Name} (h1 : Dns.Name.AtOrBelow a b) (h2 : Dns.Name.AtOrBelow b a) :
    Dns.Name.Equiv a b := by
  have l1 := DnsResponderNames.atOrBelow_length h1
  have l2 := DnsResponderNames.atOrBelow_length h2
  exact DnsResponderNames.atOrBelow_equiv_of_length h1 (by omega)

/-- Two names a name is at or below: one is at or below the other. -/
theorem below_total {n a b : Dns.Name} (ha : Dns.Name.AtOrBelow n a) (hb : Dns.Name.AtOrBelow n b) :
    Dns.Name.AtOrBelow a b ∨ Dns.Name.AtOrBelow b a := by
  unfold Dns.Name.AtOrBelow at *
  rcases List.suffix_or_suffix_of_suffix ha hb with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Below with as many labels: the same name. -/
theorem below_of_length {a b : Dns.Name} (h : Dns.Name.AtOrBelow a b) (hl : a.length ≤ b.length) :
    Dns.Name.Equiv a b :=
  DnsResponderNames.atOrBelow_equiv_of_length h
    (by have := DnsResponderNames.atOrBelow_length h; omega)

/-! ## RRs -/

theorem covered_ns {r : Dns.RR} (h : r.type.val = Dns.RRType.ns) : r.covered = none := by
  have h1 : ¬ (r.type.val = 24 ∨ r.type.val = 46) := by rw [h, ns_eq]; omega
  unfold Dns.RR.covered
  simp [h1]

/-- Two NS RRs of one owner and CLASS are of one RRSet. -/
theorem sameSet_ns {a b : Dns.RR} (ha : a.type.val = Dns.RRType.ns) (hb : b.type.val = Dns.RRType.ns)
    (hn : Dns.Name.Equiv a.name b.name) (hc : a.rclass = b.rclass) : Dns.SameRRSet a b := by
  exact DnsResponderStore.sameRRSet_iff.mpr
    { owner := hn, rclass := hc, type := Fin.ext (by rw [ha, hb])
      covered := by rw [covered_ns ha, covered_ns hb]
      nxt := fun h => absurd h (by rw [ha, ns_eq]; omega) }

theorem mem_ite {c : Prop} [Decidable c] {x y : Dns.RR} :
    y ∈ (if c then [x] else []) ↔ c ∧ y = x := by
  by_cases h : c <;> simp [h]

theorem mem_add {l : List Dns.RR} {c : Prop} [Decidable c] {x y : Dns.RR} :
    y ∈ l ++ (if c then [x] else []) ↔ y ∈ l ∨ (c ∧ y = x) := by
  rw [List.mem_append, mem_ite]

/-! ## The view and the policy -/

/-- What every view of the store has (`StoreGoodW`): each zone's RRs are of
its CLASS at or below its origin, two zones of a CLASS have different
origins, a DS RR is never at its zone's origin (RFC 4034 5: only at a cut),
and each zone has its SOA RR at its origin. -/
structure Base (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16))
    (rrs : Nat → List Dns.RR) : Prop where
  inZone : ∀ k, k < n → ∀ a ∈ rrs k, a.rclass = cl k ∧ Dns.Name.AtOrBelow a.name (org k)
  distinct : ∀ i j, i < n → j < n → i ≠ j → cl i = cl j → ¬ Dns.Name.Equiv (org i) (org j)
  dsOff : ∀ k, k < n → ∀ a ∈ rrs k, a.type.val = 43 → ¬ Dns.Name.Equiv a.name (org k)
  soa : ∀ k, k < n → ∃ a ∈ rrs k, Dns.Name.Equiv a.name (org k) ∧ a.type.val = Dns.RRType.soa

/-- Two zones hold RRs of one RRSet only for NS, and then the first holds
every RR of it the second holds. -/
def RRSetsV (n : Nat) (rrs : Nat → List Dns.RR) : Prop :=
  ∀ i j, i < n → j < n → i ≠ j → ∀ a ∈ rrs i, ∀ b ∈ rrs j, Dns.SameRRSet a b →
    a.type.val = Dns.RRType.ns ∧ ∃ c ∈ rrs i, Dns.SameRR c b

/-- A zone holds nothing at or below the origin of another zone of its CLASS
at or below its own origin, but NS and DS RRs at that origin. -/
def OwnedV (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16)) (rrs : Nat → List Dns.RR) :
    Prop :=
  ∀ i j, i < n → j < n → i ≠ j → cl i = cl j → Dns.Name.AtOrBelow (org j) (org i) →
    ∀ a ∈ rrs i, Dns.Name.AtOrBelow a.name (org j) →
      Dns.Name.Equiv a.name (org j) ∧ (a.type.val = Dns.RRType.ns ∨ a.type.val = 43)

/-- A zone holds every NS RR of its CLASS another zone holds at its origin. -/
def MirrorV (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16)) (rrs : Nat → List Dns.RR) :
    Prop :=
  ∀ p j, p < n → j < n → j ≠ p → ∀ b ∈ rrs j, b.type.val = Dns.RRType.ns → b.rclass = cl p →
    Dns.Name.Equiv b.name (org p) → ∃ c ∈ rrs p, Dns.SameRR c b

/-- A zone of the CLASS with another zone's origin at or below its own has a
cut at or above that origin. -/
def NestedV (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16)) (cuts : Nat → List Dns.Name) :
    Prop :=
  ∀ i j, i < n → j < n → i ≠ j → cl i = cl j → Dns.Name.AtOrBelow (org j) (org i) →
    ∃ c ∈ cuts i, Dns.Name.AtOrBelow (org j) c

/-- The policy the store keeps. -/
structure Share (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16))
    (rrs : Nat → List Dns.RR) : Prop where
  rrsets : RRSetsV n rrs
  owned : OwnedV n org cl rrs
  mirror : MirrorV n org cl rrs

section Lemmas

variable {n : Nat} {org : Nat → Dns.Name} {cl : Nat → Fin (2 ^ 16)} {rrs : Nat → List Dns.RR}

/-- Two zones holding RRs of one owner and CLASS: one is the inner zone and
the owner is its origin, where the other holds only NS and DS RRs. -/
theorem holders (hB : Base n org cl rrs) (hO : OwnedV n org cl rrs) {i j : Nat} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) {a b : Dns.RR} (ha : a ∈ rrs i) (hb : b ∈ rrs j)
    (hn : Dns.Name.Equiv a.name b.name) (hc : a.rclass = b.rclass) :
    (Dns.Name.Equiv a.name (org j) ∧ (a.type.val = Dns.RRType.ns ∨ a.type.val = 43)) ∨
      (Dns.Name.Equiv b.name (org i) ∧ (b.type.val = Dns.RRType.ns ∨ b.type.val = 43)) := by
  obtain ⟨hac, hai⟩ := hB.inZone i hi a ha
  obtain ⟨hbc, hbj⟩ := hB.inZone j hj b hb
  have hcl : cl i = cl j := by rw [← hac, ← hbc, hc]
  have haj : Dns.Name.AtOrBelow a.name (org j) := below_cg (eqv_sy hn) (eqv_rf _) hbj
  rcases below_total hai haj with h | h
  · exact Or.inr (hO j i hj hi (Ne.symm hij) hcl.symm h b hb (below_cg hn (eqv_rf _) hai))
  · exact Or.inl (hO i j hi hj hij hcl h a ha haj)

theorem holder_at (hB : Base n org cl rrs) (hO : OwnedV n org cl rrs) {i j : Nat} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) {a b : Dns.RR} (ha : a ∈ rrs i) (hb : b ∈ rrs j)
    (hn : Dns.Name.Equiv a.name b.name) (hc : a.rclass = b.rclass) :
    Dns.Name.Equiv a.name (org i) ∨ Dns.Name.Equiv a.name (org j) := by
  rcases holders hB hO hi hj hij ha hb hn hc with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inr h
  · exact Or.inl (eqv_tr hn h)

theorem two_origins (hB : Base n org cl rrs) {i j : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (hcl : cl i = cl j) {m : Dns.Name} (h1 : Dns.Name.Equiv m (org i)) (h2 : Dns.Name.Equiv m (org j)) :
    False :=
  hB.distinct i j hi hj hij hcl (eqv_tr (eqv_sy h1) h2)

/-- No three zones hold RRs of one owner and CLASS. -/
theorem no_third (hB : Base n org cl rrs) (hO : OwnedV n org cl rrs) {i j k : Nat} (hi : i < n)
    (hj : j < n) (hk : k < n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b c : Dns.RR}
    (ha : a ∈ rrs i) (hb : b ∈ rrs j) (hc : c ∈ rrs k) (hab : Dns.Name.Equiv a.name b.name)
    (hac : Dns.Name.Equiv a.name c.name) (hcb : a.rclass = b.rclass) (hcc : a.rclass = c.rclass) :
    False := by
  have ci := (hB.inZone i hi a ha).1
  have cj := (hB.inZone j hj b hb).1
  have ck := (hB.inZone k hk c hc).1
  have hij' : cl i = cl j := by rw [← ci, ← cj, hcb]
  have hik' : cl i = cl k := by rw [← ci, ← ck, hcc]
  have hjk' : cl j = cl k := hij'.symm.trans hik'
  have h1 := holder_at hB hO hi hj hij ha hb hab hcb
  have h2 := holder_at hB hO hi hk hik ha hc hac hcc
  have h3 := holder_at hB hO hj hk hjk hb hc (eqv_tr (eqv_sy hab) hac) (hcb.symm.trans hcc)
  rcases h1 with h1 | h1
  · rcases h3 with h3 | h3
    · exact two_origins hB hi hj hij hij' h1 (eqv_tr hab h3)
    · exact two_origins hB hi hk hik hik' h1 (eqv_tr hab h3)
  · rcases h2 with h2 | h2
    · exact two_origins hB hi hj hij hij' h2 h1
    · exact two_origins hB hj hk hjk hjk' h1 h2

/-- Two zones holding RRs of one RRSet: NS RRs. -/
theorem sameSet_type (hB : Base n org cl rrs) (hO : OwnedV n org cl rrs) {i j : Nat} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) {a b : Dns.RR} (ha : a ∈ rrs i) (hb : b ∈ rrs j)
    (hab : Dns.SameRRSet a b) : a.type.val = Dns.RRType.ns := by
  have hf := DnsResponderStore.sameRRSet_iff.mp hab
  have hn := hf.owner
  have hc := hf.rclass
  have ht := hf.type
  rcases holders hB hO hi hj hij ha hb hn hc with ⟨he, hk⟩ | ⟨he, hk⟩
  · exact hk.elim id fun hk =>
      absurd (eqv_tr (eqv_sy hn) he) (hB.dsOff j hj b hb (by rw [← ht]; exact hk))
  · exact hk.elim (fun hk => by rw [ht]; exact hk) fun hk =>
      absurd (eqv_tr hn he) (hB.dsOff i hi a ha (by rw [ht]; exact hk))

/-! ## A record of the zone it belongs to -/

/-- A record `x` added to zone `z`, the zone of its CLASS closest above its
owner (`hmax`), not an NS RR at `z`'s origin when another zone holds NS RRs
there (`hdel`), and not a DS RR at `z`'s origin (`hds`). -/
theorem Share.add_own (hB : Base n org cl rrs) (hS : Share n org cl rrs) {z : Nat} (hz : z < n)
    (x : Dns.RR) (rrs' : Nat → List Dns.RR)
    (hrrs : ∀ k, rrs' k = rrs k ++ (if z = k then [x] else []))
    (hxc : x.rclass = cl z) (hxb : Dns.Name.AtOrBelow x.name (org z))
    (hmax : ∀ j, j < n → cl j = cl z → Dns.Name.AtOrBelow x.name (org j) →
      Dns.Name.AtOrBelow (org j) (org z) → Dns.Name.Equiv (org j) (org z))
    (hdel : x.type.val = Dns.RRType.ns → Dns.Name.Equiv x.name (org z) → ∀ j, j < n → j ≠ z →
      ∀ b ∈ rrs j, b.type.val = Dns.RRType.ns → b.rclass = cl z → ¬ Dns.Name.Equiv b.name (org z))
    (hds : x.type.val = 43 → ¬ Dns.Name.Equiv x.name (org z)) :
    Share n org cl rrs' := by
  have nohold : ∀ j, j < n → j ≠ z → ∀ b ∈ rrs j, Dns.Name.Equiv b.name x.name →
      b.rclass = x.rclass → b.type = x.type → False := by
    intro j hj hjz b hb hn hcb ht
    obtain ⟨hbc, hbj⟩ := hB.inZone j hj b hb
    have hcl : cl j = cl z := by rw [← hbc, hcb, hxc]
    have hxj : Dns.Name.AtOrBelow x.name (org j) := below_cg hn (eqv_rf _) hbj
    rcases below_total hxb hxj with h | h
    · obtain ⟨hbe, hbt⟩ := hS.owned j z hj hz hjz hcl h b hb (below_cg (eqv_sy hn) (eqv_rf _) hxb)
      rcases hbt with hbt | hbt
      · exact hdel (by rw [← ht]; exact hbt) (eqv_tr (eqv_sy hn) hbe) j hj hjz b hb hbt
          (by rw [hcb, hxc]) hbe
      · exact hds (by rw [← ht]; exact hbt) (eqv_tr (eqv_sy hn) hbe)
    · exact hB.distinct j z hj hz hjz hcl (hmax j hj hcl hxj h)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj hij a ha b hb hab
    rw [hrrs] at ha
    rw [hrrs] at hb
    rcases mem_add.mp ha with ha | ⟨hzi, hax⟩ <;> rcases mem_add.mp hb with hb | ⟨hzj, hbx⟩
    · obtain ⟨ht, c, hc, hcb⟩ := hS.rrsets i j hi hj hij a ha b hb hab
      exact ⟨ht, c, by rw [hrrs]; exact List.mem_append_left _ hc, hcb⟩
    · rw [hbx] at hab
      exact (nohold i hi (fun h => hij (h.trans hzj)) a ha hab.1 hab.2.1 hab.2.2.1).elim
    · rw [hax] at hab
      exact (nohold j hj (fun h => hij (hzi.symm.trans h.symm)) b hb (eqv_sy hab.1)
        hab.2.1.symm hab.2.2.1.symm).elim
    · exact absurd (hzi.symm.trans hzj) hij
  · intro i j hi hj hij hcl hji a ha haj
    rw [hrrs] at ha
    rcases mem_add.mp ha with ha | ⟨hzi, hax⟩
    · exact hS.owned i j hi hj hij hcl hji a ha haj
    · rw [hax] at haj
      rw [← hzi] at hcl hji
      exact absurd (hmax j hj hcl.symm haj hji)
        (hB.distinct j z hj hz (fun h => hij (hzi.symm.trans h.symm)) hcl.symm)
  · intro p j hp hj hjp b hb hbt hbc hbe
    rw [hrrs] at hb
    rcases mem_add.mp hb with hb | ⟨hzj, hbx⟩
    · obtain ⟨c, hc, hcb⟩ := hS.mirror p j hp hj hjp b hb hbt hbc hbe
      exact ⟨c, by rw [hrrs]; exact List.mem_append_left _ hc, hcb⟩
    · rw [hbx] at hbc hbe
      have hcl : cl p = cl z := hbc.symm.trans hxc
      exact absurd (hmax p hp hcl (below_eqv hbe) (below_cg hbe (eqv_rf _) hxb))
        (hB.distinct p z hp hz (fun h => hjp (hzj.symm.trans h.symm)) hcl)

/-! ## A DS RR at an inner zone's origin -/

/-- A DS RR `x` added to zone `z` at the origin of zone `b`, which `z`
delegates (it holds the NS RR `y` there). -/
theorem Share.add_ds (hB : Base n org cl rrs) (hS : Share n org cl rrs) {z b : Nat} (hz : z < n)
    (hb : b < n) (hbz : b ≠ z) (hcb : cl b = cl z)
    (x : Dns.RR) (rrs' : Nat → List Dns.RR)
    (hrrs : ∀ k, rrs' k = rrs k ++ (if z = k then [x] else []))
    (hxc : x.rclass = cl z) (hxt : x.type.val = 43) (hxe : Dns.Name.Equiv x.name (org b))
    (y : Dns.RR) (hy : y ∈ rrs z) (hye : Dns.Name.Equiv y.name x.name) :
    Share n org cl rrs' := by
  have hyc : y.rclass = cl z := (hB.inZone z hz y hy).1
  have nohold : ∀ j, j < n → j ≠ z → ∀ r ∈ rrs j, Dns.Name.Equiv r.name x.name →
      r.rclass = x.rclass → r.type = x.type → False := by
    intro j hj hjz r hr hn hcr ht
    have hrc : r.rclass = cl j := (hB.inZone j hj r hr).1
    have hcj : cl j = cl z := by rw [← hrc, hcr, hxc]
    by_cases hjb : j = b
    · rw [hjb] at hr
      exact hB.dsOff b hb r hr (by rw [ht]; exact hxt) (eqv_tr hn hxe)
    · rcases holder_at hB hS.owned hz hj (Ne.symm hjz) hy hr (eqv_tr hye (eqv_sy hn))
        (by rw [hyc, hcr, hxc]) with h | h
      · exact two_origins hB hz hb (Ne.symm hbz) hcb.symm h (eqv_tr hye hxe)
      · exact two_origins hB hj hb hjb (hcj.trans hcb.symm) h (eqv_tr hye hxe)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj hij a ha r hr hab
    rw [hrrs] at ha
    rw [hrrs] at hr
    rcases mem_add.mp ha with ha | ⟨hzi, hax⟩ <;> rcases mem_add.mp hr with hr | ⟨hzj, hrx⟩
    · obtain ⟨ht, c, hc, hcr⟩ := hS.rrsets i j hi hj hij a ha r hr hab
      exact ⟨ht, c, by rw [hrrs]; exact List.mem_append_left _ hc, hcr⟩
    · rw [hrx] at hab
      exact (nohold i hi (fun h => hij (h.trans hzj)) a ha hab.1 hab.2.1 hab.2.2.1).elim
    · rw [hax] at hab
      exact (nohold j hj (fun h => hij (hzi.symm.trans h.symm)) r hr (eqv_sy hab.1)
        hab.2.1.symm hab.2.2.1.symm).elim
    · exact absurd (hzi.symm.trans hzj) hij
  · intro i j hi hj hij hcl hji a ha haj
    rw [hrrs] at ha
    rcases mem_add.mp ha with ha | ⟨hzi, hax⟩
    · exact hS.owned i j hi hj hij hcl hji a ha haj
    · rw [hax]
      rw [hax] at haj
      rw [← hzi] at hcl hji
      have hjz : z ≠ j := fun h => hij (hzi.symm.trans h)
      obtain ⟨he, -⟩ := hS.owned z j hz hj hjz hcl hji y hy (below_cg (eqv_sy hye) (eqv_rf _) haj)
      exact ⟨eqv_tr (eqv_sy hye) he, Or.inr hxt⟩
  · intro p j hp hj hjp r hr hrt hrc hre
    rw [hrrs] at hr
    rcases mem_add.mp hr with hr | ⟨-, hrx⟩
    · obtain ⟨c, hc, hcr⟩ := hS.mirror p j hp hj hjp r hr hrt hrc hre
      exact ⟨c, by rw [hrrs]; exact List.mem_append_left _ hc, hcr⟩
    · rw [hrx, hxt, ns_eq] at hrt
      exact absurd hrt (by omega)

/-! ## An NS RR at a cut held on both sides -/

/-- An NS RR `x` at the origin of zone `I`, added to `I` and to zone `O`,
which holds the NS RR `y` there (in either order: `z` the zone named in the
call, `o` the other). -/
theorem Share.add_pair (hB : Base n org cl rrs) (hS : Share n org cl rrs) {I O z o : Nat}
    (hI : I < n) (hO : O < n) (hIO : I ≠ O) (hcl : cl I = cl O)
    (hzo : (z = I ∧ o = O) ∨ (z = O ∧ o = I))
    (x : Dns.RR) (rrs' : Nat → List Dns.RR)
    (hrrs : ∀ k, rrs' k = rrs k ++ (if z = k then [x] else []) ++ (if o = k then [x] else []))
    (hxc : x.rclass = cl I) (hxt : x.type.val = Dns.RRType.ns) (hxe : Dns.Name.Equiv x.name (org I))
    (y : Dns.RR) (hy : y ∈ rrs O) (hyt : y.type.val = Dns.RRType.ns)
    (hye : Dns.Name.Equiv y.name x.name) :
    Share n org cl rrs' := by
  have hzo' : ∀ k, (z = k ∨ o = k) ↔ (k = I ∨ k = O) := by
    intro k
    rcases hzo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro h <;> omega
  have hmem : ∀ k r, r ∈ rrs' k ↔ r ∈ rrs k ∨ ((k = I ∨ k = O) ∧ r = x) := by
    intro k r
    rw [hrrs, List.mem_append, List.mem_append, mem_ite, mem_ite]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(hzo' k).mp (Or.inl h1), h2⟩
      · exact Or.inr ⟨(hzo' k).mp (Or.inr h1), h2⟩
    · rintro (h | ⟨hk, h2⟩)
      · exact Or.inl (Or.inl h)
      · rcases (hzo' k).mpr hk with h1 | h1
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr ⟨h1, h2⟩
  have hold : ∀ k r, r ∈ rrs k → r ∈ rrs' k := fun k r h => (hmem k r).mpr (Or.inl h)
  have hnew : ∀ k, (k = I ∨ k = O) → x ∈ rrs' k := fun k hk => (hmem k x).mpr (Or.inr ⟨hk, rfl⟩)
  obtain ⟨soa, hsoa, hsoae, -⟩ := hB.soa I hI
  have hsoac : soa.rclass = cl I := (hB.inZone I hI soa hsoa).1
  have hyc : y.rclass = cl O := (hB.inZone O hO y hy).1
  -- a third zone holds nothing at the owner in the CLASS
  have third : ∀ k, k < n → k ≠ I → k ≠ O → ∀ r ∈ rrs k, Dns.Name.Equiv r.name x.name →
      r.rclass = x.rclass → False := by
    intro k hk hkI hkO r hr hn hc
    exact no_third hB hS.owned hI hO hk hIO (Ne.symm hkI) (Ne.symm hkO) hsoa hy hr
      (eqv_tr hsoae (eqv_tr (eqv_sy hxe) (eqv_sy hye)))
      (eqv_tr hsoae (eqv_tr (eqv_sy hxe) (eqv_sy hn)))
      (by rw [hsoac, hyc, hcl]) (by rw [hsoac, hc, hxc])
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj hij a ha b hb hab
    rcases (hmem i a).mp ha with ha | ⟨hi', hax⟩ <;> rcases (hmem j b).mp hb with hb | ⟨hj', hbx⟩
    · obtain ⟨ht, c, hc, hcb⟩ := hS.rrsets i j hi hj hij a ha b hb hab
      exact ⟨ht, c, hold i c hc, hcb⟩
    · -- the new RR is the second
      rw [hbx] at hab
      refine ⟨by rw [hab.2.2.1]; exact hxt, ?_⟩
      by_cases hiIO : i = I ∨ i = O
      · exact ⟨x, hnew i hiIO, by rw [hbx]; exact DnsResponderStore.sameRR_refl x⟩
      · exact (third i hi (fun h => hiIO (Or.inl h)) (fun h => hiIO (Or.inr h)) a ha hab.1
          hab.2.1).elim
    · -- the new RR is the first
      rw [hax] at hab
      refine ⟨by rw [hax]; exact hxt, ?_⟩
      have hbt : b.type.val = Dns.RRType.ns := by rw [← hab.2.2.1]; exact hxt
      by_cases hjIO : j = I ∨ j = O
      · have hcase : (i = I ∧ j = O) ∨ (i = O ∧ j = I) := by omega
        rcases hcase with ⟨hiI, hjO⟩ | ⟨hiO, hjI⟩
        · -- b is O's: I holds it (MirrorV)
          rw [hjO] at hb
          obtain ⟨c, hc, hcb⟩ := hS.mirror I O hI hO (Ne.symm hIO) b hb hbt
            (by rw [← hab.2.1, hxc]) (eqv_tr (eqv_sy hab.1) hxe)
          exact ⟨c, by rw [hiI]; exact hold I c hc, hcb⟩
        · -- b is I's: O holds it (RRSetsV with y)
          rw [hjI] at hb
          have hyb : Dns.SameRRSet y b :=
            sameSet_ns hyt hbt (eqv_tr hye hab.1) (by rw [hyc, ← hcl, ← hxc, hab.2.1])
          obtain ⟨-, c, hc, hcb⟩ := hS.rrsets O I hO hI (Ne.symm hIO) y hy b hb hyb
          exact ⟨c, by rw [hiO]; exact hold O c hc, hcb⟩
      · exact (third j hj (fun h => hjIO (Or.inl h)) (fun h => hjIO (Or.inr h)) b hb
          (eqv_sy hab.1) hab.2.1.symm).elim
    · exact ⟨by rw [hax]; exact hxt, x, hnew i hi', by rw [hbx]; exact DnsResponderStore.sameRR_refl x⟩
  · intro i j hi hj hij hcij hji a ha haj
    rcases (hmem i a).mp ha with ha | ⟨hi', hax⟩
    · exact hS.owned i j hi hj hij hcij hji a ha haj
    · rw [hax]
      rw [hax] at haj
      rcases hi' with hiI | hiO
      · -- I has no zone strictly inside at its own origin
        rw [hiI] at hji hcij hij
        exact absurd (below_anti hji (below_cg hxe (eqv_rf _) haj))
          (hB.distinct j I hj hI (Ne.symm hij) hcij.symm)
      · rw [hiO] at hji hcij hij
        obtain ⟨he, -⟩ := hS.owned O j hO hj hij hcij hji y hy (below_cg (eqv_sy hye) (eqv_rf _) haj)
        exact ⟨eqv_tr (eqv_sy hye) he, Or.inl hxt⟩
  · intro p j hp hj hjp b hb hbt hbc hbe
    rcases (hmem j b).mp hb with hb | ⟨-, hbx⟩
    · obtain ⟨c, hc, hcb⟩ := hS.mirror p j hp hj hjp b hb hbt hbc hbe
      exact ⟨c, hold p c hc, hcb⟩
    · rw [hbx] at hbc hbe
      rw [hbx]
      by_cases hpI : p = I
      · exact ⟨x, hnew p (Or.inl hpI), DnsResponderStore.sameRR_refl x⟩
      · exact absurd (eqv_tr (eqv_sy hbe) hxe)
          (hB.distinct p I hp hI hpI (by rw [← hbc, hxc]))

/-! ## A new zone -/

/-- `a` is below `b` and not the same name. -/
def StrictlyBelow (a b : Dns.Name) : Prop := Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.Equiv a b

/-- Zone `k`'s origin is strictly below `on`, with no zone of CLASS `cls`
between them. -/
structure DirectlyInside (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16))
    (cls : Fin (2 ^ 16)) (on : Dns.Name) (k : Nat) : Prop where
  inside : StrictlyBelow (org k) on
  nearest : ∀ i, i < n → cl i = cls → StrictlyBelow (org i) on → ¬ StrictlyBelow (org k) (org i)

theorem StrictlyBelow.congr {a b on : Dns.Name} (he : Dns.Name.Equiv a b) (h : StrictlyBelow a on) :
    StrictlyBelow b on :=
  ⟨below_cg he (eqv_rf _) h.1, fun hb => h.2 (eqv_tr he hb)⟩

/-- `m` is the origin of zone `k`, `k` is directly inside `on`, and the zone
`up` around `on`, if any, holds no NS RR at `m`. -/
structure InnerCut (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16)) (rrs : Nat → List Dns.RR)
    (cls : Fin (2 ^ 16)) (on : Dns.Name) (up : Option Nat) (k : Nat) (m : Dns.Name) : Prop where
  apex : Dns.Name.Equiv m (org k)
  inside : DirectlyInside n org cl cls on k
  free : ∀ p, up = some p → ∀ a ∈ rrs p, a.type.val = Dns.RRType.ns → ¬ Dns.Name.Equiv a.name m

/-- A new zone at `on` takes a copy of an NS RR of zone `k` at `m`: at `on`
itself, or where `k` begins (`InnerCut`). -/
def SharesCut (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16)) (rrs : Nat → List Dns.RR)
    (cls : Fin (2 ^ 16)) (on : Dns.Name) (up : Option Nat) (k : Nat) (m : Dns.Name) : Prop :=
  Dns.Name.Equiv m on ∨ InnerCut n org cl rrs cls on up k m

/-- `c` is an NS RR of zone `j` and CLASS `cls` that a new zone at `on` takes a
copy of. -/
structure CutRR (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16)) (rrs : Nat → List Dns.RR)
    (cls : Fin (2 ^ 16)) (on : Dns.Name) (up : Option Nat) (c : Dns.RR) (j : Nat) : Prop where
  lt : j < n
  mem : c ∈ rrs j
  ns : c.type.val = Dns.RRType.ns
  rclass : c.rclass = cls
  shares : SharesCut n org cl rrs cls on up j c.name

/-- An RR `r` of zone `j` moves to a new zone at `on`: `j` is the zone `up`
around `on`, and `r` is strictly below `on`. -/
def Moves (on : Dns.Name) (up : Option Nat) (j : Nat) (r : Dns.RR) : Prop :=
  up = some j ∧ StrictlyBelow r.name on

/-- A new zone at `on` holds the RR `r` of zone `j`: a copy, or moved. -/
def Takes (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16)) (rrs : Nat → List Dns.RR)
    (cls : Fin (2 ^ 16)) (on : Dns.Name) (up : Option Nat) (r : Dns.RR) (j : Nat) : Prop :=
  CutRR n org cl rrs cls on up r j ∨ (r ∈ rrs j ∧ Moves on up j r)

/-- `r` is an NS RR of CLASS `cls` that zone `j` holds. -/
structure TakenRR (n : Nat) (rrs : Nat → List Dns.RR) (cls : Fin (2 ^ 16)) (r : Dns.RR) (j : Nat) :
    Prop where
  lt : j < n
  mem : r ∈ rrs j
  ns : r.type.val = Dns.RRType.ns
  rclass : r.rclass = cls

/-- Zone `p` of CLASS `cls` is around `on`. -/
structure Around (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16)) (cls : Fin (2 ^ 16))
    (on : Dns.Name) (p : Nat) : Prop where
  lt : p < n
  cls_eq : cl p = cls
  below : Dns.Name.AtOrBelow on (org p)

/-- `on` may become a zone of CLASS `cls` inside the zone `up`, if any
(`Server::zone_place_ok`): it is not one, a zone of the CLASS above it has a cut
at or above it, and a zone whose origin is not below it holds there only NS and
DS RRs at `on` itself and NS RRs that move. -/
structure Place (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16)) (rrs : Nat → List Dns.RR)
    (cuts : Nat → List Dns.Name) (cls : Fin (2 ^ 16)) (on : Dns.Name) (up : Option Nat) : Prop where
  around : ∀ p, up = some p → Around n org cl cls on p
  fresh : ∀ j, j < n → cl j = cls → ¬ Dns.Name.Equiv (org j) on
  delegated : ∀ i, i < n → cl i = cls → Dns.Name.AtOrBelow on (org i) →
    ∃ c ∈ cuts i, Dns.Name.AtOrBelow on c
  outer : ∀ j, j < n → ∀ a ∈ rrs j, a.rclass = cls → Dns.Name.AtOrBelow a.name on →
    ¬ Dns.Name.AtOrBelow (org j) on →
    ((a.type.val = Dns.RRType.ns ∨ a.type.val = 43) ∧ Dns.Name.Equiv a.name on) ∨
      (a.type.val = Dns.RRType.ns ∧ Moves on up j a)

variable {cuts : Nat → List Dns.Name} {cls : Fin (2 ^ 16)} {on : Dns.Name} {up : Option Nat}

/-- An RR of the CLASS at a place for a new zone is an NS or DS RR. -/
theorem Place.type_at (hB : Base n org cl rrs) (hP : Place n org cl rrs cuts cls on up) {j : Nat}
    (hj : j < n) {a : Dns.RR} (ha : a ∈ rrs j) (hc : a.rclass = cls) (he : Dns.Name.Equiv a.name on) :
    a.type.val = Dns.RRType.ns ∨ a.type.val = 43 := by
  obtain ⟨hac, hai⟩ := hB.inZone j hj a ha
  exact (hP.outer j hj a ha hc (below_eqv he) fun h =>
    hP.fresh j hj (hac.symm.trans hc) (below_anti h (below_cg he (eqv_rf _) hai))).elim (·.1)
      fun h => absurd he h.2.2.2

/-- An RR at the origin of its zone does not move. -/
theorem Place.apex_stays (hP : Place n org cl rrs cuts cls on up) {p : Nat} {r : Dns.RR}
    (he : Dns.Name.Equiv r.name (org p)) : ¬ Moves on up p r := by
  intro h
  have ha := hP.around p h.1
  exact hP.fresh p ha.lt ha.cls_eq (below_anti (below_cg he (eqv_rf _) h.2.1) ha.below)

/-- What a new zone takes is an NS RR of the CLASS another zone holds. -/
theorem Place.taken (hB : Base n org cl rrs) (hP : Place n org cl rrs cuts cls on up) {r : Dns.RR}
    {j : Nat} (h : Takes n org cl rrs cls on up r j) : TakenRR n rrs cls r j := by
  rcases h with h | ⟨hr, hm⟩
  · exact { lt := h.lt, mem := h.mem, ns := h.ns, rclass := h.rclass }
  · have ha := hP.around j hm.1
    have hc : r.rclass = cls := (hB.inZone j ha.lt r hr).1.trans ha.cls_eq
    refine { lt := ha.lt, mem := hr, ns := ?_, rclass := hc }
    exact (hP.outer j ha.lt r hr hc hm.2.1 fun h => hP.fresh j ha.lt ha.cls_eq
      (below_anti h ha.below)).elim (fun h => absurd h.2 hm.2.2) (·.1)

/-- A zone of the CLASS strictly inside `on` is at or below one directly
inside it. -/
theorem exists_directlyInside :
    ∀ l j, (org j).length ≤ l → j < n → cl j = cls → StrictlyBelow (org j) on →
      ∃ k, k < n ∧ cl k = cls ∧ Dns.Name.AtOrBelow (org j) (org k) ∧
        DirectlyInside n org cl cls on k := by
  intro l
  induction l with
  | zero =>
    intro j hl _ _ h
    exact absurd (below_of_length h.1 (by omega)) h.2
  | succ l ih =>
    intro j hl hj hc h
    by_cases hd : DirectlyInside n org cl cls on j
    · exact ⟨j, hj, hc, below_eqv (eqv_rf _), hd⟩
    · have : ∃ i, i < n ∧ cl i = cls ∧ StrictlyBelow (org i) on ∧ StrictlyBelow (org j) (org i) := by
        by_contra hno
        exact hd ⟨h, fun i hi hci hio hji => hno ⟨i, hi, hci, hio, hji⟩⟩
      obtain ⟨i, hi, hci, hio, hji⟩ := this
      have hlt : (org i).length < (org j).length := by
        by_contra hge
        exact hji.2 (below_of_length hji.1 (by omega))
      obtain ⟨k, hk, hck, hik, hdk⟩ := ih i (by omega) hi hci hio
      exact ⟨k, hk, hck, below_tr hji.1 hik, hdk⟩

/-- An RR of the RRSet of one a new zone takes is taken too, from its own zone
or, at the origin of a zone directly inside, from there (`MirrorV`). -/
theorem Takes.of_same (hB : Base n org cl rrs) (hS : Share n org cl rrs)
    (hP : Place n org cl rrs cuts cls on up) {a b : Dns.RR} {k j : Nat}
    (ha : Takes n org cl rrs cls on up a k) (hj : j < n) (hb : b ∈ rrs j) (hstay : ¬ Moves on up j b)
    (hab : Dns.SameRRSet a b) : ∃ c i, Takes n org cl rrs cls on up c i ∧ Dns.SameRR c b := by
  have hk := hP.taken hB ha
  have hbt : b.type.val = Dns.RRType.ns := by rw [← hab.2.2.1]; exact hk.ns
  have hbc : b.rclass = cls := by rw [← hab.2.1]; exact hk.rclass
  have self : SharesCut n org cl rrs cls on up j b.name → ∃ c i, Takes n org cl rrs cls on up c i ∧
      Dns.SameRR c b := fun h =>
    ⟨b, j, Or.inl { lt := hj, mem := hb, ns := hbt, rclass := hbc, shares := h },
      DnsResponderStore.sameRR_refl b⟩
  rcases ha with hc | ⟨ham, hm⟩
  · rcases hc.shares with he | hi
    · exact self (Or.inl (eqv_tr (eqv_sy hab.1) he))
    have hbe := eqv_tr (eqv_sy hab.1) hi.apex
    have hfree := fun p hp r hr ht he => hi.free p hp r hr ht (eqv_tr he (eqv_sy hab.1))
    by_cases hjk : j = k
    · subst hjk
      exact self (Or.inr { apex := hbe, inside := hi.inside, free := hfree })
    · have hck : cl k = cls := by rw [← (hB.inZone k hc.lt a hc.mem).1]; exact hc.rclass
      obtain ⟨c, hcm, hcb⟩ := hS.mirror k j hc.lt hj hjk b hb hbt (hbc.trans hck.symm) hbe
      exact ⟨c, k, Or.inl {
        lt := hc.lt, mem := hcm, ns := by rw [hcb.1.2.2.1]; exact hbt,
        rclass := by rw [hcb.1.2.1]; exact hbc,
        shares := Or.inr {
          apex := eqv_tr hcb.1.1 hbe, inside := hi.inside,
          free := fun p hp r hr ht he => hfree p hp r hr ht (eqv_tr he hcb.1.1) } }, hcb⟩
  · have hjk : k ≠ j := fun h => hstay ⟨h ▸ hm.1, hm.2.congr hab.1⟩
    obtain ⟨-, c, hcm, hcb⟩ := hS.rrsets k j hk.lt hj hjk a ham b hb hab
    exact ⟨c, k, Or.inr ⟨hcm, hm.1, hm.2.congr (eqv_tr hab.1 (eqv_sy hcb.1.1))⟩, hcb⟩

/-- One RR a new zone copies from two zones: they are the same zone. -/
theorem CutRR.same_zone (hB : Base n org cl rrs) (hO : OwnedV n org cl rrs)
    (hP : Place n org cl rrs cuts cls on up) {a b : Dns.RR} {i j : Nat}
    (ha : CutRR n org cl rrs cls on up a i) (hb : CutRR n org cl rrs cls on up b j)
    (hab : Dns.SameRR a b) : i = j := by
  by_contra hij
  have hci : cl i = cls := by rw [← (hB.inZone i ha.lt a ha.mem).1]; exact ha.rclass
  have hcj : cl j = cls := by rw [← (hB.inZone j hb.lt b hb.mem).1]; exact hb.rclass
  have hne : ¬ Dns.Name.Equiv a.name on := fun he =>
    (holder_at hB hO ha.lt hb.lt hij ha.mem hb.mem hab.1.1 hab.1.2.1).elim
      (fun h => hP.fresh i ha.lt hci (eqv_tr (eqv_sy h) he))
      (fun h => hP.fresh j hb.lt hcj (eqv_tr (eqv_sy h) he))
  rcases ha.shares with h | h
  · exact hne h
  · rcases hb.shares with h' | h'
    · exact hne (eqv_tr hab.1.1 h')
    · exact hB.distinct i j ha.lt hb.lt hij (hci.trans hcj.symm)
        (eqv_tr (eqv_sy h.apex) (eqv_tr hab.1.1 h'.apex))

/-- Zone `n`, made at a place for it (`Place`) with its SOA RR `soa` at its
origin `on` and the NS RRs it takes (`Takes`); the other zones keep the RRs that
do not move. -/
theorem Share.add_zone (hB : Base n org cl rrs) (hS : Share n org cl rrs)
    (hP : Place n org cl rrs cuts cls on up) (soa : Dns.RR)
    (org' : Nat → Dns.Name) (cl' : Nat → Fin (2 ^ 16)) (rrs' : Nat → List Dns.RR)
    (horg : ∀ k, k < n → org' k = org k) (horg' : org' n = on)
    (hcl : ∀ k, k < n → cl' k = cl k) (hcl' : cl' n = cls)
    (hrrs : ∀ k, k < n → ∀ r, r ∈ rrs' k ↔ r ∈ rrs k ∧ ¬ Moves on up k r)
    (hrrs' : ∀ r, r ∈ rrs' n ↔ r = soa ∨ ∃ j, Takes n org cl rrs cls on up r j)
    (hsoa : Dns.Name.Equiv soa.name on ∧ soa.type.val = Dns.RRType.soa ∧ soa.rclass = cls) :
    Share (n + 1) org' cl' rrs' := by
  have hsoa_ns : ¬ soa.type.val = Dns.RRType.ns := by rw [hsoa.2.1, soa_eq, ns_eq]; omega
  -- no zone below `n` holds an RR of the SOA RR's RRSet
  have nosoa : ∀ j, j < n → ∀ a ∈ rrs j, ¬ Dns.SameRRSet a soa := by
    intro j hj a ha h
    have := hP.type_at hB hj ha (h.2.1.trans hsoa.2.2) (eqv_tr h.1 hsoa.1)
    rw [h.2.2.1, hsoa.2.1, soa_eq, ns_eq] at this
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj hij a ha b hb hab
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hin' | hin
    · obtain ⟨ha, hma⟩ := (hrrs i hin' a).mp ha
      have keep : ∀ c ∈ rrs i, Dns.SameRR c b → c ∈ rrs' i := fun c hc hcb =>
        (hrrs i hin' c).mpr ⟨hc, fun hm => hma ⟨hm.1, hm.2.congr (eqv_tr hcb.1.1 (eqv_sy hab.1))⟩⟩
      have old : ∀ k, k < n → i ≠ k → b ∈ rrs k →
          a.type.val = Dns.RRType.ns ∧ ∃ c ∈ rrs' i, Dns.SameRR c b := fun k hk hik hb =>
        have ⟨ht, c, hc, hcb⟩ := hS.rrsets i k hin' hk hik a ha b hb hab
        ⟨ht, c, keep c hc hcb, hcb⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjn' | hjn
      · exact old j hjn' hij ((hrrs j hjn' b).mp hb).1
      · rw [hjn] at hb
        rcases (hrrs' b).mp hb with hbs | ⟨k, hk⟩
        · exact absurd (hbs ▸ hab) (nosoa i hin' a ha)
        · have hk := hP.taken hB hk
          by_cases hki : i = k
          · have hr := DnsResponderStore.sameRR_refl b
            exact ⟨by rw [hab.2.2.1]; exact hk.ns, b, keep b (hki ▸ hk.mem) hr, hr⟩
          · exact old k hk.lt hki hk.mem
    · have hjn : j < n := by omega
      rw [hin] at ha ⊢
      obtain ⟨hb, hmb⟩ := (hrrs j hjn b).mp hb
      rcases (hrrs' a).mp ha with has | ⟨k, hk⟩
      · exact absurd (DnsResponderStore.sameRRSet_symm (has ▸ hab)) (nosoa j hjn b hb)
      · obtain ⟨c, i', hc, hcb⟩ := hk.of_same hB hS hP hjn hb hmb hab
        exact ⟨(hP.taken hB hk).ns, c, (hrrs' c).mpr (Or.inr ⟨i', hc⟩), hcb⟩
  · intro i j hi hj hij hcij hji a ha haj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hin' | hin
    · obtain ⟨ha, hma⟩ := (hrrs i hin' a).mp ha
      rw [horg i hin'] at hji
      rw [hcl i hin'] at hcij
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjn' | hjn
      · rw [horg j hjn'] at haj hji ⊢
        rw [hcl j hjn'] at hcij
        exact hS.owned i j hin' hjn' hij hcij hji a ha haj
      · rw [hjn, horg'] at haj hji ⊢
        rw [hjn, hcl'] at hcij
        exact (hP.outer i hin' a ha (by rw [(hB.inZone i hin' a ha).1, hcij]) haj
          fun h => hP.fresh i hin' hcij (below_anti h hji)).elim And.symm fun h => absurd h.2 hma
    · have hjn : j < n := by omega
      rw [hin, hcl', hcl j hjn] at hcij
      rw [horg j hjn] at haj ⊢
      rw [hin, horg', horg j hjn] at hji
      rw [hin] at ha
      have hne := hP.fresh j hjn hcij.symm
      rcases (hrrs' a).mp ha with has | ⟨k, hk | ⟨ham, hm⟩⟩
      · exact absurd (below_anti hji (below_cg (has ▸ hsoa.1) (eqv_rf _) haj)) hne
      · rcases hk.shares with he | hc
        · exact absurd (below_anti hji (below_cg he (eqv_rf _) haj)) hne
        · have hkj := below_cg hc.apex (eqv_rf _) haj
          have hkj' : Dns.Name.Equiv (org k) (org j) := by
            by_contra hno
            exact hc.inside.nearest j hjn hcij.symm ⟨hji, hne⟩ ⟨hkj, hno⟩
          exact ⟨eqv_tr hc.apex hkj', Or.inl hk.ns⟩
      · have hk := hP.around k hm.1
        refine hS.owned k j hk.lt hjn (fun h => hne ?_) (hk.cls_eq.trans hcij) (below_tr hji hk.below)
          a ham haj
        exact below_anti hji (h ▸ hk.below)
  · intro p j hp hj hjp b hb hbt hbc hbe
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hpn' | hpn
    · rw [hcl p hpn'] at hbc
      rw [horg p hpn'] at hbe
      have keep : ∀ c ∈ rrs p, Dns.SameRR c b → ∃ c ∈ rrs' p, Dns.SameRR c b := fun c hc hcb =>
        ⟨c, (hrrs p hpn' c).mpr ⟨hc, hP.apex_stays (eqv_tr hcb.1.1 hbe)⟩, hcb⟩
      have old : ∀ k, k < n → b ∈ rrs k → ∃ c ∈ rrs' p, Dns.SameRR c b := fun k hk hb => by
        by_cases hkp : k = p
        · exact keep b (hkp ▸ hb) (DnsResponderStore.sameRR_refl b)
        · obtain ⟨c, hc, hcb⟩ := hS.mirror p k hpn' hk hkp b hb hbt hbc hbe
          exact keep c hc hcb
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjn' | hjn
      · exact old j hjn' ((hrrs j hjn' b).mp hb).1
      · rw [hjn] at hb
        rcases (hrrs' b).mp hb with hbs | ⟨k, hk⟩
        · exact absurd (hbs ▸ hbt) hsoa_ns
        · have hk := hP.taken hB hk
          exact old k hk.lt hk.mem
    · have hjn : j < n := by omega
      rw [hpn, hcl'] at hbc
      rw [hpn, horg'] at hbe
      rw [hpn]
      exact ⟨b, (hrrs' b).mpr (Or.inr ⟨j, Or.inl {
        lt := hjn, mem := ((hrrs j hjn b).mp hb).1, ns := hbt, rclass := hbc, shares := Or.inl hbe }⟩),
        DnsResponderStore.sameRR_refl b⟩

/-! ## Nested zones -/

/-- Cuts that only cover more keep `NestedV`. -/
theorem NestedV.grow {cuts cuts' : Nat → List Dns.Name} (h : NestedV n org cl cuts)
    (hg : ∀ k, k < n → ∀ c ∈ cuts k, ∃ c' ∈ cuts' k, Dns.Name.AtOrBelow c c') :
    NestedV n org cl cuts' := by
  intro i j hi hj hij hcl hji
  obtain ⟨c, hc, hjc⟩ := h i j hi hj hij hcl hji
  obtain ⟨c', hc', hcc⟩ := hg i hi c hc
  exact ⟨c', hc', below_tr hjc hcc⟩

/-- A new zone `n` at a place for it (`Place`), with a cut at or above the
origin of each zone directly inside it (`hnew`); the cuts of the other zones
cover what they did (`hcuts`). -/
theorem NestedV.add_zone (h : NestedV n org cl cuts) (hP : Place n org cl rrs cuts cls on up)
    (org' : Nat → Dns.Name) (cl' : Nat → Fin (2 ^ 16)) (cuts' : Nat → List Dns.Name)
    (horg : ∀ k, k < n → org' k = org k) (horg' : org' n = on)
    (hcl : ∀ k, k < n → cl' k = cl k) (hcl' : cl' n = cls)
    (hcuts : ∀ k, k < n → ∀ c ∈ cuts k, ∃ c' ∈ cuts' k, Dns.Name.AtOrBelow c c')
    (hnew : ∀ k, k < n → cl k = cls → DirectlyInside n org cl cls on k →
      ∃ c ∈ cuts' n, Dns.Name.AtOrBelow (org k) c) :
    NestedV (n + 1) org' cl' cuts' := by
  intro i j hi hj hij hcij hji
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hin' | hin
  · rw [hcl i hin'] at hcij
    rw [horg i hin'] at hji
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjn' | hjn
    · rw [horg j hjn'] at hji ⊢
      rw [hcl j hjn'] at hcij
      exact h.grow hcuts i j hin' hjn' hij hcij hji
    · rw [hjn, horg'] at hji ⊢
      rw [hjn, hcl'] at hcij
      obtain ⟨c, hc, honc⟩ := hP.delegated i hin' hcij hji
      obtain ⟨c', hc', hcc⟩ := hcuts i hin' c hc
      exact ⟨c', hc', below_tr honc hcc⟩
  · have hjn : j < n := by omega
    rw [hin, hcl', hcl j hjn] at hcij
    rw [hin, horg', horg j hjn] at hji
    rw [hin, horg j hjn]
    obtain ⟨k, hk, hck, hjk, hd⟩ :=
      exists_directlyInside _ j (le_refl _) hjn hcij.symm ⟨hji, hP.fresh j hjn hcij.symm⟩
    obtain ⟨c, hc, hkc⟩ := hnew k hk hck hd
    exact ⟨c, hc, below_tr hjk hkc⟩

end Lemmas

end DnsResponderStoreShare
