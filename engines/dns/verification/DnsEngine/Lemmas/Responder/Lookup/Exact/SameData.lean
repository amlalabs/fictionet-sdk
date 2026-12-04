import DnsEngine.Lemmas.Responder.Lookup.Exact.Node

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupNegative (AInv negative_ainv additional_ainv)

namespace DnsResponderLookupExact
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}
variable (MI : responder.Memory M Z R B O S X)

/-! ## `same_data`: the same RDATA, as `RData.canon` compares it -/

/-- Two RDATAs of one format with the same octets are the same RDATA. -/
theorem flat_inj {fmt : Dns.RDataFormat} {r1 r2 : Dns.RData} (h1 : Dns.Wire.RData.Fits fmt r1)
    (h2 : Dns.Wire.RData.Fits fmt r2) (he : Dns.flatRData r1 = Dns.flatRData r2) : r1 = r2 := by
  obtain ⟨t1, e1⟩ := Dns.Wire.decodeRData_enc (Dns.flatRData r1) false [] fmt r1 h1 (s := 0)
    (Dns.Wire.at_whole _)
  obtain ⟨t2, e2⟩ := Dns.Wire.decodeRData_enc (Dns.flatRData r1) false [] fmt r2 h2 (s := 0)
    (by rw [he]; exact Dns.Wire.at_whole _)
  rw [← he, e1] at e2
  simp only [Except.ok.injEq, Prod.mk.injEq] at e2
  exact e2.1

/-- The octets at `a` of `x` and at `b` of `y` agree for `alen` octets. -/
theorem same_octets_loop_true (x y : Slice U8) (a alen b : Usize) :
    ∀ k (i : Usize), alen.val - i.val ≤ k →
      responder.store.same_octets_loop x a alen y b i = ok true →
      ∀ j, i.val ≤ j → j < alen.val →
        Dns.octet (wireOf x.val) (a.val + j) = Dns.octet (wireOf y.val) (b.val + j) := by
  intro k
  induction k with
  | zero =>
    intro i hk h j hj1 hj2; omega
  | succ k ih =>
    intro i hk h j hj1 hj2
    rw [responder.store.same_octets_loop] at h
    split at h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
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
      · rw [ok.injEq] at h; cases h
      · rename_i hne
        simp only [bne_iff_ne, ne_eq, not_not] at hne
        obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
        have hi5v := add_one_val hi5
        by_cases hji : j = i.val
        · subst hji
          rw [← hi1v, ← hi3v, ← hc1v, ← hc2v, hne]
        · exact ih i5 (by omega) h j (by omega) hj2
    · rename_i hlt
      have : alen.val ≤ i.val := by simpa using hlt
      omega

/-- Octets that agree one by one, read from two places that hold `p` and
`q` of one length, are the same list. -/
theorem eq_of_octets {x y p q : Dns.Bytes} {a b : Nat} (hp : Dns.Wire.At x a p) (hq : Dns.Wire.At y b q)
    (hl : p.length = q.length)
    (h : ∀ j, j < p.length → Dns.octet x (a + j) = Dns.octet y (b + j)) : p = q := by
  apply List.ext_getElem hl
  intro j h1 h2
  have e1 := Dns.Wire.at_octet hp h1
  have e2 := Dns.Wire.at_octet hq h2
  have := h j h1
  rw [e1, e2] at this
  exact UInt8.toNat_inj.mp this

theorem same_octets_true (x y : Slice U8) (a alen b blen : Usize)
    (h : responder.store.same_octets x a alen y b blen = ok true) :
    alen.val = blen.val ∧ ∀ j, j < alen.val →
      Dns.octet (wireOf x.val) (a.val + j) = Dns.octet (wireOf y.val) (b.val + j) := by
  unfold responder.store.same_octets at h
  split at h
  · rw [ok.injEq] at h; cases h
  · rename_i hne
    simp only [bne_iff_ne, ne_eq, not_not] at hne
    subst hne
    exact ⟨rfl, fun j hj => same_octets_loop_true x y a alen b _ 0#usize le_rfl h j (by simp) hj⟩


/-- `same_data` saying yes: the two RDATAs are the same as `RData.canon`
compares them, and the same RDATA outright for a TYPE whose RDATA is not
compared without case (RFC 1035 3.3, RFC 3597 6). -/
theorem same_data_true (kind : U16) (c : Nat) (x y : Slice U8) (a alen b blen : Usize) (rx ry : Dns.RData)
    (hfx : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) rx)
    (hfy : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) ry)
    (hax : Dns.Wire.At (wireOf x.val) a.val (Dns.flatRData rx)) (hlx : alen.val = (Dns.flatRData rx).length)
    (hay : Dns.Wire.At (wireOf y.val) b.val (Dns.flatRData ry)) (hly : blen.val = (Dns.flatRData ry).length)
    (hmx : a.val + alen.val ≤ Usize.max) (hmy : b.val + blen.val ≤ Usize.max)
    (h : responder.store.same_data kind x a alen y b blen = ok true) :
    rx.canon = ry.canon ∧
      (¬ ((2 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 ∨ kind.val = 14 ∨ kind.val = 15) → rx = ry) := by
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
    have he : Dns.Name.canon n1 = Dns.Name.canon n2 := hiff.mp rfl
    refine ⟨by rw [hC, hC, he], fun hnot => absurd ?_ hnot⟩
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
    · left; omega
    · left; omega
    · right; left; exact h3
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
        obtain ⟨mn, rn, s1, _hr18⟩ := soa_shape hfx; obtain ⟨s2, s3, s4, _hr19⟩ := _hr18
        obtain ⟨s5, rfl, hmn, hrn⟩ := _hr19
        obtain ⟨mn', rn', t1, _hr16⟩ := soa_shape hfy; obtain ⟨t2, t3, t4, _hr17⟩ := _hr16
        obtain ⟨t5, rfl, hmn', hrn'⟩ := _hr17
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
        · rw [ok.injEq] at h; cases h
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
        · rw [ok.injEq] at h; cases h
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
        obtain ⟨heql, hoct⟩ := same_octets_true x y a3 i1 b3 i3 h
        rw [← ha3v] at hax3; rw [← hb3v] at hay3
        simp only [List.length_append] at hlx hly
        have htl : ([s1, s2, s3, s4, s5].flatMap fun n => Dns.beBytes 4 n.val) =
            ([t1, t2, t3, t4, t5].flatMap fun n => Dns.beBytes 4 n.val) := by
          refine eq_of_octets hax3 hay3 ?_ ?_
          · simp [Dns.Wire.length_beBytes]
          · intro j hj
            have hj' : j < i1.val := by
              have : i1.val = ([s1, s2, s3, s4, s5].flatMap fun n => Dns.beBytes 4 n.val).length := by omega
              omega
            exact hoct j hj'
        have hz : Dns.RData.soa mn rn t1 t2 t3 t4 t5 = Dns.RData.soa mn rn s1 s2 s3 s4 s5 := by
          refine flat_inj (fmt := .soa)
            (show Dns.Wire.RData.Fits .soa (.soa mn rn t1 t2 t3 t4 t5) from ⟨hmn, hrn⟩)
            (show Dns.Wire.RData.Fits .soa (.soa mn rn s1 s2 s3 s4 s5) from ⟨hmn, hrn⟩) ?_
          show mn.flat ++ rn.flat ++ _ = mn.flat ++ rn.flat ++ _
          rw [htl]
        simp only [Dns.RData.soa.injEq] at hz
        obtain ⟨_, _, rfl, _hr15⟩ := hz; obtain ⟨rfl, rfl, rfl, rfl⟩ := _hr15
        have he1 : Dns.Name.canon mn = Dns.Name.canon mn' := hiff.mp hc1
        have he2 : Dns.Name.canon rn = Dns.Name.canon rn' := hiff2.mp hc2
        refine ⟨by simp only [Dns.RData.canon, he1, he2], fun hnot => absurd (Or.inl ⟨by omega, by omega⟩) hnot⟩
      · -- MINFO: two names
        rw [hk6] at hfx hfy
        obtain ⟨m1, m2, rfl, _hr14⟩ := minfo_shape hfx; obtain ⟨hm1, hm2⟩ := _hr14
        obtain ⟨m1', m2', rfl, _hr13⟩ := minfo_shape hfy; obtain ⟨hm1', hm2'⟩ := _hr13
        simp only [Dns.flatRData] at hax hay hlx hly
        obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
        obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
        obtain ⟨r1, hr1⟩ := drop_of_at' hax1
        obtain ⟨r2, hr2⟩ := drop_of_at' hay1
        obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b m1 m1' r1 r2 hm1 hm1' hr1 hr2
        rw [hres, ok.injEq] at hc1; subst hc1
        split at h
        swap
        · rw [ok.injEq] at h; cases h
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
        · rw [ok.injEq] at h; cases h
        rename_i hc2
        have he1 : Dns.Name.canon m1 = Dns.Name.canon m1' := hiff.mp hc1
        have he2 : Dns.Name.canon m2 = Dns.Name.canon m2' := hiff2.mp hc2
        exact ⟨by simp only [Dns.RData.canon, he1, he2], fun hnot => absurd (Or.inr (Or.inr (Or.inl hk6))) hnot⟩
    · rename_i hsm
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsm
      split at h
      · -- MX: a preference and a name
        rename_i hmx15
        have hk15 : kind.val = 15 := by rw [hmx15]; unfold responder.store.MX; rfl
        rw [hk15] at hfx hfy
        obtain ⟨p, n, rfl, hn⟩ := mx_shape hfx
        obtain ⟨p', n', rfl, hn'⟩ := mx_shape hfy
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
        · rw [ok.injEq] at h; cases h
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
        have hpp : Dns.beBytes 2 p.val = Dns.beBytes 2 p'.val := by
          refine eq_of_octets hax1 hay1 (by rw [hbl, hbl]) ?_
          intro j hj
          rw [hbl] at hj
          have hj' : j = 0 ∨ j = 1 := by omega
          rcases hj' with rfl | rfl
          · simp only [Nat.add_zero]; rw [← ho1v, ← ho2v, he0]
          · have e1 : a1.val = a.val + 1 := by rw [ha1v]; rfl
            have e2 : b1'.val = b.val + 1 := by rw [hb1v]; rfl
            rw [← e1, ← e2, ← ho3v, ← ho4v, he1]
        have hz : Dns.RData.mx p' n = Dns.RData.mx p n := by
          refine flat_inj (fmt := .mx) (show Dns.Wire.RData.Fits .mx (.mx p' n) from hn)
            (show Dns.Wire.RData.Fits .mx (.mx p n) from hn) ?_
          show Dns.beBytes 2 p'.val ++ n.flat = Dns.beBytes 2 p.val ++ n.flat
          rw [hpp]
        simp only [Dns.RData.mx.injEq] at hz
        obtain ⟨rfl, -⟩ := hz
        have he : Dns.Name.canon n = Dns.Name.canon n' := hiff.mp rfl
        exact ⟨by simp only [Dns.RData.canon, he], fun hnot => absurd (Or.inr (Or.inr (Or.inr hk15))) hnot⟩
      · -- every other TYPE: the same octets
        obtain ⟨hl, hoct⟩ := same_octets_true x y a alen b blen h
        have hfe : Dns.flatRData rx = Dns.flatRData ry :=
          eq_of_octets hax hay (by omega) (fun j hj => hoct j (by omega))
        have hr := flat_inj hfx hfy hfe
        subst hr
        exact ⟨rfl, fun _ => rfl⟩


/-! ## `add_once`: a zone row in the answer section once -/

/-- `same_as_row` saying yes: the staged record and the zone row stand for
the same RR (`SameRR`, RFC 2181 5). -/
theorem same_as_row_true (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {k : Nat}
    {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR} (hr : RowFlat (st.val.take k) r x)
    {row : responder.RecordRow} {y : Dns.RR}
    (hy : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.same_as_row MI s r row = ok true) : Dns.SameRR x y := by
  have htype := hr.type_eq; have hcls := hr.class_eq
  have hnend := hr.name_end; have hnat := hr.name_at; have hdend := hr.data_end
  have hdat := hr.data_at; have hdle := hr.data_le; have hxv := hr.name_valid; have hfits := hr.rdata_fits
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨sec, st0, _har⟩ := hg.sizes.arenas
  have hsec := _har.sections_ref; have hst0 := _har.stage_ref; have hroom := _har.stage_room; have hmax := _har.stage_max
  rw [hst, ok.injEq] at hst0; subst hst0
  have hlim := hg.sizes.octets
  have hoclen : (octetsOf MI s).length = oc.val.length := by rw [hov, wireOf_length]
  unfold responder.resolve.Server.same_as_row at h
  split at h
  · rw [ok.injEq] at h; cases h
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
  · rw [ok.injEq] at h; cases h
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
  obtain ⟨hcan, heq⟩ := same_data_true row.kind row.class.val st oc r.data.start i row.data row.data_len
    x.rdata y.rdata hfx hfy hax (by rw [hiv, hdend]; omega) hay hylen
    (by
      rw [hiv]
      have h1 := hdle
      have h2 : (st.val.take k).length ≤ st.val.length := by simp
      have h3 : st.length = st.val.length := rfl
      omega)
    (by have := hy.data; omega) h
  have htv : x.type = y.type := by
    apply Fin.ext; rw [hyt, fin16_val, htype, hck]
  have hcv' : x.rclass = y.rclass := by
    apply Fin.ext; rw [hyc, fin16_val, hcls, hcc]
  have hrd : (x.type.val = 24 ∨ x.type.val = 46 ∨ x.type.val = 30) → x.rdata = y.rdata := by
    intro ht
    apply heq
    rw [htype, hck] at ht
    omega
  refine ⟨⟨hname, hcv', htv, ⟨?_, fun h30 => hrd (Or.inr (Or.inr h30))⟩⟩, hcan⟩
  unfold Dns.RR.covered
  rw [← htv]
  split
  · rename_i h2446
    rw [hrd (by rcases h2446 with h | h <;> simp [h])]
  · rfl


theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ n (h1 : n < l1.length) (h2 : n < l2.length), R (l1[n]'h1) (l2[n]'h2)
  | _, _, .nil, n, h1, _ => absurd h1 (by simp)
  | _, _, .cons hab _, 0, _, _ => hab
  | _, _, .cons _ hl, n + 1, h1, h2 => forall₂_getElem hl n (by simpa using h1) (by simpa using h2)

/-- `add_once` of zone row `d`, with the answer section's RRs: the row's RR
`y` is already there (a SameRR copy, RFC 2181 5: "servers should suppress
such duplicates") and nothing changes, or it goes at the end. -/
theorem add_once_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (d : Usize) (hd : d.val < s.records_len.val) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) :
    SameHead rp rp' ∧ Moves MI rp.staged.val s rp s' rp' ∧
    (r = .Ok () → ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y ∧
      ((AInv MI config held .Answer A s' rp' ∧ ∃ x ∈ A, Dns.SameRR x y) ∨
        AInv MI config held .Answer (A ++ [y]) s' rp')) := by
  have hmv := add_once_moves MI hlaw rp.staged.val _ s rp d le_rfl (stageLen_of MI hlaw s).choose_spec h
  refine ⟨?_, hmv, ?_⟩
  · exact (DnsResponderLookupBuilt.add_once_inv MI hlaw hI.toInv d hd h).1
  have hg := hI.good
  obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) d hd
  unfold responder.resolve.Server.add_once at h
  obtain ⟨row, hrow', h⟩ := bind_eq_ok h
  rw [hrec, ok.injEq] at hrow'; subst hrow'
  have hI' := hI
  have _hs11 := hI'; obtain ⟨L, hb, hf, _hr12⟩ := _hs11.rows; obtain ⟨ho, ha⟩ := _hr12
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hcnt := _hba.sections_fit; have fA := _hba.answers_flat
  suffices H : ∀ m (n : Usize) r s' rp', rp.answers.val - n.val ≤ m →
      responder.resolve.Server.add_once_loop MI s rp d ((recordRows MI s)[d.val]'hil) n = ok (r, s', rp') →
      r = .Ok () → ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR),
        rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y ∧
        ((AInv MI config held .Answer A s' rp' ∧ ∃ x ∈ A, Dns.SameRR x y) ∨
          AInv MI config held .Answer (A ++ [y]) s' rp') from H _ 0#usize r s' rp' le_rfl h
  intro m
  induction m with
  | zero =>
    intro n r s' rp' hn h hr
    rw [responder.resolve.Server.add_once_loop] at h
    simp only [lt_false (by omega : rp.answers.val ≤ n.val), ↓reduceIte] at h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨-, -, hadd⟩ := add_answer_ainv MI hlaw hI d hd h1
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hil', y', hy', _hr10⟩ := hadd _ (branch_cont hcf); obtain ⟨I1, -, -⟩ := _hr10
      exact ⟨hil', y', hy', Or.inr I1⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      cases hr
  | succ m ih =>
    intro n r s' rp' hn h hr
    rw [responder.resolve.Server.add_once_loop] at h
    split at h
    · rename_i hlt
      have hnl : n.val < rp.answers.val := by simpa using hlt
      have hnr : n.val < rows.length := by have := optN_le rp; omega
      obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
      rw [row_spec MI s rows hrows n hnr, ok.injEq] at hr0; subst hr0
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      split at h
      · rename_i hbt
        subst hbt
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        have hsl : n.val < (rows.val.slice 0 rp.answers.val).length := by
          rw [List.slice_length]; simp [Slice.length] at hnr ⊢; omega
        have hal : n.val < L.an.length := by rw [hA]; exact hnl
        have hrf := forall₂_getElem fA n.val hsl hal
        have e : (rows.val.slice 0 rp.answers.val)[n.val]'hsl = rows.val[n.val]'(by simpa [Slice.length] using hnr) := by
          simp [List.slice]
        rw [e] at hrf
        have hsame := same_as_row_true MI hlaw hg hst hrf hrow hb
        refine ⟨hil, y, hrow.rr, Or.inl ⟨hI, L.an[n.val]'hal, ?_, hsame⟩⟩
        rw [← ha]; exact List.getElem_mem hal
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih n1 r s' rp' (by omega) h hr
    · rename_i hlt
      have hnl : rp.answers.val ≤ n.val := by simpa using hlt
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, -, hadd⟩ := add_answer_ainv MI hlaw hI d hd h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hil', y', hy', _hr9⟩ := hadd _ (branch_cont hcf); obtain ⟨I1, -, -⟩ := _hr9
        exact ⟨hil', y', hy', Or.inr I1⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        cases hr

/-- `node`'s scan (node_loop0): every row of zone `z` owned by the name `m` that the
QTYPE selects has a SameRR copy in the answer section after it, and the
answer section gains such rows only; RCODE kept, or NOERROR (NODATA). -/
theorem node_loop0_scan (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (A0 : List Dns.RR) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val - i.val ≤ n →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val → StagedName MI s rp at_ m →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val ≤ i.val →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
    intro s rp added i Bs r s' rp' hi hI hz hB hS h st hst
    obtain ⟨hdn, ph, I1, _hr8⟩ := node_loop0_end MI hlaw hI z at_ qtype fresh hz added i hi h st hst
    obtain ⟨haa, hbl, h0, h1⟩ := _hr8
    have hlen : (recordRows MI s).length ≤ i.val := by
      rw [recordRows_length MI (hI.good.toW MI none)]; exact hi
    rw [List.take_of_length_le hlen] at hS
    refine ⟨hdn, Bs, ph, ⟨I1, hB, hS, ⟨haa, hbl, ?_⟩⟩⟩
    by_cases ha0 : added = 0#i32
    · exact Or.inr (h0 ha0)
    · exact Or.inl (h1 ha0)
  intro n
  induction n with
  | zero =>
    intro s rp added i Bs r s' rp' hn hI hz hm hB hS h
    exact hend s rp added i Bs r s' rp' (by omega) hI hz hB hS h
  | succ n ih =>
    intro s rp added i Bs r s' rp' hn hI hz hm hB hS h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i Bs r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hI hz
        hB hS h
    have hi : i.val < s.records_len.val := by simpa using hlt
    have hg := hI.good
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i hi
    have htk : (recordRows MI s).take (i.val + 1) =
        (recordRows MI s).take i.val ++ [(recordRows MI s)[i.val]'hil] := List.take_succ_eq_append_getElem hil
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    rw [responder.resolve.Server.node_loop0] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok, hsb] at h
    -- a row that is not selected leaves everything as it is
    have hskip : ∀ (i1 : Usize), i1.val = i.val + 1 →
        (∀ y', rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y' →
          ((recordRows MI s)[i.val]'hil).zone = z →
          Dns.QuestionSelectsType qtype.val ((recordRows MI s)[i.val]'hil).kind.val →
          ¬ Dns.Name.Equiv y'.name m) →
        responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i1 = ok (r, s', rp') →
        ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
          (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
          SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
          rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
          (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
      intro i1 hi1 hnot h'
      refine ih s rp added i1 Bs r s' rp' (by omega) hI hz hm hB ?_ h'
      rw [hi1, htk]
      intro r0 hr0 y' hy' hz' hs' he'
      rcases List.mem_append.mp hr0 with hr0 | hr0
      · exact hS r0 hr0 y' hy' hz' hs' he'
      · rw [List.mem_singleton] at hr0; subst hr0
        exact absurd he' (hnot y' hy' hz' hs')
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hcz, hcb⟩ := hc
      have hsel := hsbv.mp hcb
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      rw [hoc, ok.injEq] at ho1; subst ho1
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ at_ y.name m _ _ hrow.owner.1 hmv
        (drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at hb1; subst hb1
      split at h
      · rename_i hb1
        have heqv := hcv.mp hb1
        have hselrow : SelRR (recordRows MI s) (octetsOf MI s) z qtype m y :=
          ⟨_, { mem := List.getElem_mem hil, rr := hrow.rr, zone_eq := hcz, selects := hsel, name_equiv := heqv }⟩
        -- the rest of the scan from the state after this row
        have hnext : ∀ (s1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply) (a1 : I32) (i1 : Usize)
            (Bs1 : List Dns.RR), Moves MI rp.staged.val s rp s1 rp1 → SameHead rp rp1 → i1.val = i.val + 1 →
            AInv MI config held .Answer (A0 ++ Bs1) s1 rp1 →
            (∀ x ∈ Bs1, x ∈ Bs ∨ x = y) → (∃ x ∈ A0 ++ Bs1, Dns.SameRR x y) → (∀ x ∈ A0 ++ Bs, x ∈ A0 ++ Bs1) →
            responder.resolve.Server.node_loop0 MI s1 rp1 z at_ qtype fresh a1 i1 = ok (r, s', rp') →
            ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
              (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
              SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
              rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
              (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
          intro s1 rp1 a1 i1 Bs1 hm1 hsh hi1v I1 hBs1 hcopy hsub h
          obtain ⟨e1, e2, e3⟩ := hsh
          obtain ⟨erows, eoct, erl, ezl⟩ := keeps_rows MI hm1.keeps
          have := ih s1 rp1 a1 i1 Bs1 r s' rp' (by rw [erl]; omega) I1 (by rw [ezl]; exact hz)
            (StagedName.moves MI hlaw hm hm1)
            (by
              rw [erows, eoct]
              intro x hx
              rcases hBs1 x hx with hx | rfl
              · exact hB x hx
              · exact hselrow)
            (by
              rw [erows, eoct, hi1v, htk]
              intro r0 hr0 y0 hy0 hz0 hs0 he0
              rcases List.mem_append.mp hr0 with hr0 | hr0
              · obtain ⟨x, hx, hxy⟩ := hS r0 hr0 y0 hy0 hz0 hs0 he0
                exact ⟨x, hsub x hx, hxy⟩
              · rw [List.mem_singleton] at hr0; subst hr0
                rw [hrow.rr, Option.some.injEq] at hy0; subst hy0
                exact hcopy)
            h
          rw [erows, eoct] at this
          intro st0 hst0
          obtain ⟨hdn, Bs', ph, _hr6⟩ := this st0 hst0; obtain ⟨I', hB', hS', _hr7⟩ := _hr6
          obtain ⟨haa, hbl, hrc⟩ := _hr7
          exact ⟨hdn, Bs', ph, ⟨I', hB', hS', ⟨haa.trans e2, hbl.trans e3,
            hrc.elim (fun h1 => Or.inl (h1.trans e1)) Or.inr⟩⟩⟩
        split at h
        · -- fresh: `add`
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, hsh, hadd1⟩ := add_answer_ainv MI hlaw hI i hi h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            obtain ⟨hil', y', hy', _hr5⟩ := hadd1 val (branch_cont hcf); obtain ⟨I1, -, -⟩ := _hr5
            rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            exact hnext s1 rp1 a1 i1 (Bs ++ [y]) hm1 hsh (add_one_val hi1)
              (by rw [← List.append_assoc]; exact I1)
              (fun x hx => by
                rcases List.mem_append.mp hx with hx | hx
                · exact Or.inl hx
                · exact Or.inr (List.mem_singleton.mp hx))
              ⟨y, by simp, sameRR_refl' _⟩
              (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            intro st0 hst0; cases hst0
        · -- not fresh: `add_once`
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hsh, hm1, hadd1⟩ := add_once_ainv MI hlaw hI i hi h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨hil', y', hy', hcase⟩ := hadd1 (branch_cont hcf)
            rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            rcases hcase with ⟨I1, hcopy⟩ | I1
            · exact hnext s1 rp1 a1 i1 Bs hm1 hsh (add_one_val hi1) I1 (fun x hx => Or.inl hx) hcopy
                (fun x hx => hx) h
            · exact hnext s1 rp1 a1 i1 (Bs ++ [y]) hm1 hsh (add_one_val hi1)
                (by rw [← List.append_assoc]; exact I1)
                (fun x hx => by
                  rcases List.mem_append.mp hx with hx | hx
                  · exact Or.inl hx
                  · exact Or.inr (List.mem_singleton.mp hx))
                ⟨y, by simp, sameRR_refl' _⟩
                (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            intro st0 hst0; cases hst0
      · rename_i hb1
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        exact hskip i1 (add_one_val hi1) (fun y' hy' _ _ he => by
          rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
          exact hb1 (hcv.mpr he)) h
    · rename_i hc
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      exact hskip i1 (add_one_val hi1) (fun y' hy' hz' hs' _ => hc (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hz', hsbv.mpr hs'⟩)) h


/-- `node`'s scan (node_loop1): every row of zone `z` owned by the name `m` that the
QTYPE selects has a SameRR copy in the answer section after it, and the
answer section gains such rows only; RCODE kept, or NOERROR (NODATA). -/
theorem node_loop1_scan (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (A0 : List Dns.RR) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val - i.val ≤ n →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val → StagedName MI s rp at_ m →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val ≤ i.val →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
    intro s rp added i Bs r s' rp' hi hI hz hB hS h st hst
    obtain ⟨hdn, ph, I1, _hr4⟩ := node_loop1_end MI hlaw hI z at_ qtype fresh hz added i hi h st hst
    obtain ⟨haa, hbl, h0, h1⟩ := _hr4
    have hlen : (recordRows MI s).length ≤ i.val := by
      rw [recordRows_length MI (hI.good.toW MI none)]; exact hi
    rw [List.take_of_length_le hlen] at hS
    refine ⟨hdn, Bs, ph, ⟨I1, hB, hS, ⟨haa, hbl, ?_⟩⟩⟩
    by_cases ha0 : added = 0#i32
    · exact Or.inr (h0 ha0)
    · exact Or.inl (h1 ha0)
  intro n
  induction n with
  | zero =>
    intro s rp added i Bs r s' rp' hn hI hz hm hB hS h
    exact hend s rp added i Bs r s' rp' (by omega) hI hz hB hS h
  | succ n ih =>
    intro s rp added i Bs r s' rp' hn hI hz hm hB hS h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i Bs r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hI hz
        hB hS h
    have hi : i.val < s.records_len.val := by simpa using hlt
    have hg := hI.good
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i hi
    have htk : (recordRows MI s).take (i.val + 1) =
        (recordRows MI s).take i.val ++ [(recordRows MI s)[i.val]'hil] := List.take_succ_eq_append_getElem hil
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    rw [responder.resolve.Server.node_loop1] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok, hsb] at h
    -- a row that is not selected leaves everything as it is
    have hskip : ∀ (i1 : Usize), i1.val = i.val + 1 →
        (∀ y', rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y' →
          ((recordRows MI s)[i.val]'hil).zone = z →
          Dns.QuestionSelectsType qtype.val ((recordRows MI s)[i.val]'hil).kind.val →
          ¬ Dns.Name.Equiv y'.name m) →
        responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i1 = ok (r, s', rp') →
        ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
          (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
          SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
          rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
          (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
      intro i1 hi1 hnot h'
      refine ih s rp added i1 Bs r s' rp' (by omega) hI hz hm hB ?_ h'
      rw [hi1, htk]
      intro r0 hr0 y' hy' hz' hs' he'
      rcases List.mem_append.mp hr0 with hr0 | hr0
      · exact hS r0 hr0 y' hy' hz' hs' he'
      · rw [List.mem_singleton] at hr0; subst hr0
        exact absurd he' (hnot y' hy' hz' hs')
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hcz, hcb⟩ := hc
      have hsel := hsbv.mp hcb
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      rw [hoc, ok.injEq] at ho1; subst ho1
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ at_ y.name m _ _ hrow.owner.1 hmv
        (drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at hb1; subst hb1
      split at h
      · rename_i hb1
        have heqv := hcv.mp hb1
        have hselrow : SelRR (recordRows MI s) (octetsOf MI s) z qtype m y :=
          ⟨_, { mem := List.getElem_mem hil, rr := hrow.rr, zone_eq := hcz, selects := hsel, name_equiv := heqv }⟩
        -- the rest of the scan from the state after this row
        have hnext : ∀ (s1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply) (a1 : I32) (i1 : Usize)
            (Bs1 : List Dns.RR), Moves MI rp.staged.val s rp s1 rp1 → SameHead rp rp1 → i1.val = i.val + 1 →
            AInv MI config held .Answer (A0 ++ Bs1) s1 rp1 →
            (∀ x ∈ Bs1, x ∈ Bs ∨ x = y) → (∃ x ∈ A0 ++ Bs1, Dns.SameRR x y) → (∀ x ∈ A0 ++ Bs, x ∈ A0 ++ Bs1) →
            responder.resolve.Server.node_loop1 MI s1 rp1 z at_ qtype fresh a1 i1 = ok (r, s', rp') →
            ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
              (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
              SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
              rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
              (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
          intro s1 rp1 a1 i1 Bs1 hm1 hsh hi1v I1 hBs1 hcopy hsub h
          obtain ⟨e1, e2, e3⟩ := hsh
          obtain ⟨erows, eoct, erl, ezl⟩ := keeps_rows MI hm1.keeps
          have := ih s1 rp1 a1 i1 Bs1 r s' rp' (by rw [erl]; omega) I1 (by rw [ezl]; exact hz)
            (StagedName.moves MI hlaw hm hm1)
            (by
              rw [erows, eoct]
              intro x hx
              rcases hBs1 x hx with hx | rfl
              · exact hB x hx
              · exact hselrow)
            (by
              rw [erows, eoct, hi1v, htk]
              intro r0 hr0 y0 hy0 hz0 hs0 he0
              rcases List.mem_append.mp hr0 with hr0 | hr0
              · obtain ⟨x, hx, hxy⟩ := hS r0 hr0 y0 hy0 hz0 hs0 he0
                exact ⟨x, hsub x hx, hxy⟩
              · rw [List.mem_singleton] at hr0; subst hr0
                rw [hrow.rr, Option.some.injEq] at hy0; subst hy0
                exact hcopy)
            h
          rw [erows, eoct] at this
          intro st0 hst0
          obtain ⟨hdn, Bs', ph, _hr2⟩ := this st0 hst0; obtain ⟨I', hB', hS', _hr3⟩ := _hr2
          obtain ⟨haa, hbl, hrc⟩ := _hr3
          exact ⟨hdn, Bs', ph, ⟨I', hB', hS', ⟨haa.trans e2, hbl.trans e3,
            hrc.elim (fun h1 => Or.inl (h1.trans e1)) Or.inr⟩⟩⟩
        split at h
        · -- fresh: `add`
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, hsh, hadd1⟩ := add_answer_ainv MI hlaw hI i hi h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            obtain ⟨hil', y', hy', _hr1⟩ := hadd1 val (branch_cont hcf); obtain ⟨I1, -, -⟩ := _hr1
            rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            exact hnext s1 rp1 a1 i1 (Bs ++ [y]) hm1 hsh (add_one_val hi1)
              (by rw [← List.append_assoc]; exact I1)
              (fun x hx => by
                rcases List.mem_append.mp hx with hx | hx
                · exact Or.inl hx
                · exact Or.inr (List.mem_singleton.mp hx))
              ⟨y, by simp, sameRR_refl' _⟩
              (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            intro st0 hst0; cases hst0
        · -- not fresh: `add_once`
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hsh, hm1, hadd1⟩ := add_once_ainv MI hlaw hI i hi h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨hil', y', hy', hcase⟩ := hadd1 (branch_cont hcf)
            rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            rcases hcase with ⟨I1, hcopy⟩ | I1
            · exact hnext s1 rp1 a1 i1 Bs hm1 hsh (add_one_val hi1) I1 (fun x hx => Or.inl hx) hcopy
                (fun x hx => hx) h
            · exact hnext s1 rp1 a1 i1 (Bs ++ [y]) hm1 hsh (add_one_val hi1)
                (by rw [← List.append_assoc]; exact I1)
                (fun x hx => by
                  rcases List.mem_append.mp hx with hx | hx
                  · exact Or.inl hx
                  · exact Or.inr (List.mem_singleton.mp hx))
                ⟨y, by simp, sameRR_refl' _⟩
                (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            intro st0 hst0; cases hst0
      · rename_i hb1
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        exact hskip i1 (add_one_val hi1) (fun y' hy' _ _ he => by
          rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
          exact hb1 (hcv.mpr he)) h
    · rename_i hc
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      exact hskip i1 (add_one_val hi1) (fun y' hy' hz' hs' _ => hc (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hz', hsbv.mpr hs'⟩)) h



end DnsResponderLookupExact
