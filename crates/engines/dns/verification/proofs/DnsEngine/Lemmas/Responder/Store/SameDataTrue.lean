import DnsEngine.Lemmas.Responder.Store.SameData

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

namespace DnsResponderLookupExact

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

/-- The walk of `same_octets` that answers true from octet `i`: the octets at
`a` of `x` and at `b` of `y` agree from `i` up to `alen`. -/
theorem sameOctets_agree {x y : Slice U8} {a alen b i : Usize} {v : Bool}
    (w : DnsEffect.Responder.Store.SameOctets x a alen y b i v) (hv : v = true) :
    ∀ j, i.val ≤ j → j < alen.val →
      Dns.octet (wireOf x.val) (a.val + j) = Dns.octet (wireOf y.val) (b.val + j) := by
  induction w with
  | found lt answer => obtain ⟨hf, -⟩ := answer; rw [hv] at hf; cases hf
  | @next i i1 v lt pass succ rest ih =>
    intro j hj1 hj2
    by_cases hji : j = i.val
    · subst hji
      cases pass with
      | @mk ai bi p q posA atA posB atB same =>
        obtain ⟨p', hp', hpv⟩ := octet_spec x ai
        obtain ⟨q', hq', hqv⟩ := octet_spec y bi
        rw [atA, ok.injEq] at hp'
        rw [atB, ok.injEq] at hq'
        have hpq : p = q := by
          by_contra hne; exact same (bne_iff_ne.mpr hne)
        rw [← add_val posA, ← add_val posB, ← hpv, ← hqv, ← hp', ← hq', hpq]
    · exact ih hv j (by omega) hj2
  | done ge => intro j hj1 hj2; omega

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
  cases (DnsEffect.Responder.Store.same_octets_effect x a alen y b blen true).mp h with
  | walk same walk =>
    have hl : alen = blen := by
      by_contra hne; exact same (bne_iff_ne.mpr hne)
    exact ⟨by rw [hl], fun j hj => sameOctets_agree walk rfl j (by simp) hj⟩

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
  cases (DnsEffect.Responder.Store.same_data_effect kind x a alen y b blen true).mp h with
  | oneName oneName same =>
    rw [DnsEffect.Responder.Store.one_name_eq, ok.injEq] at oneName
    have hk : (2 ≤ kind.val ∧ kind.val ≤ 5) ∨ (7 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 := by
      simp only [DnsEffect.Responder.Store.oneNameB, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at oneName
      rcases oneName with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h3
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
    rw [hres, ok.injEq] at same
    have he : Dns.Name.canon n1 = Dns.Name.canon n2 := hiff.mp same
    refine ⟨by rw [hC, hC, he], fun hnot => absurd ?_ hnot⟩
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
    · left; omega
    · left; omega
    · right; left; exact h3
  | twoNames oneName soa same =>
    cases (DnsEffect.Responder.Store.same_two_names_effect kind x a alen y b blen true).mp same with
    | minfo first second isMinfo =>
      -- MINFO: two names
      have hk14 : kind.val = 14 := by rw [isMinfo]; rfl
      rw [hk14] at hfx hfy
      match minfo_form hfx with
      | .mk (rmailbx := m1) (emailbx := m2) (rdata_eq := e) (rmailbx_valid := hm1) (emailbx_valid := hm2) =>
        subst e
        match minfo_form hfy with
        | .mk (rmailbx := m1') (emailbx := m2') (rdata_eq := e') (rmailbx_valid := hm1') (emailbx_valid := hm2') =>
          subst e'
          simp only [Dns.flatRData] at hax hay hlx hly
          obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
          obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
          obtain ⟨r1, hr1⟩ := drop_of_at' hax1
          obtain ⟨r2, hr2⟩ := drop_of_at' hay1
          obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b m1 m1' r1 r2 hm1 hm1' hr1 hr2
          rw [hres, ok.injEq] at first
          cases second with
          | mk endA endB test =>
            obtain ⟨a2', ha2, ha2v⟩ := name_end_at x a m1 hm1 hax1 (by simp only [List.length_append] at hlx; omega)
            obtain ⟨b2', hb2, hb2v⟩ := name_end_at y b m1' hm1' hay1 (by simp only [List.length_append] at hly; omega)
            rw [endA, ok.injEq] at ha2; subst ha2
            rw [endB, ok.injEq] at hb2; subst hb2
            rw [← ha2v] at hax2; rw [← hb2v] at hay2
            obtain ⟨q1, hq1⟩ := drop_of_at' hax2
            obtain ⟨q2, hq2⟩ := drop_of_at' hay2
            obtain ⟨res2, hres2, hiff2⟩ := DnsEngineNames.zones_same_name_rfc x y _ _ m2 m2' q1 q2 hm2 hm2' hq1 hq2
            rw [hres2, ok.injEq] at test
            have he1 : Dns.Name.canon m1 = Dns.Name.canon m1' := hiff.mp first
            have he2 : Dns.Name.canon m2 = Dns.Name.canon m2' := hiff2.mp test
            exact ⟨by simp only [Dns.RData.canon, he1, he2], fun hnot => absurd (Or.inr (Or.inr (Or.inl hk14))) hnot⟩
    | soa first second notMinfo rest same' =>
      -- SOA: two names and five numbers
      have hk6 : kind.val = 6 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at soa
        rcases soa with h1 | h1
        · rw [h1]; exact DnsEffect.Responder.Store.SOA_val
        · exact absurd h1 notMinfo
      rw [hk6] at hfx hfy
      match soa_form hfx with
      | .mk (mname := mn) (rname := rn) (serial := s1) (refresh := s2) (retry := s3) (expire := s4)
          (minimum := s5) (rdata_eq := e) (mname_valid := hmn) (rname_valid := hrn) =>
        subst e
        match soa_form hfy with
        | .mk (mname := mn') (rname := rn') (serial := t1) (refresh := t2) (retry := t3) (expire := t4)
            (minimum := t5) (rdata_eq := e') (mname_valid := hmn') (rname_valid := hrn') =>
          subst e'
          simp only [Dns.flatRData, List.append_assoc] at hax hay hlx hly
          obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
          obtain ⟨hax2, hax3⟩ := Dns.Wire.at_append.mp hax2
          obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
          obtain ⟨hay2, hay3⟩ := Dns.Wire.at_append.mp hay2
          obtain ⟨r1, hr1⟩ := drop_of_at' hax1
          obtain ⟨r2, hr2⟩ := drop_of_at' hay1
          obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b mn mn' r1 r2 hmn hmn' hr1 hr2
          rw [hres, ok.injEq] at first
          cases second with
          | mk endA endB test =>
            obtain ⟨a2', ha2, ha2v⟩ := name_end_at x a mn hmn hax1 (by simp only [List.length_append] at hlx; omega)
            obtain ⟨b2', hb2, hb2v⟩ := name_end_at y b mn' hmn' hay1 (by simp only [List.length_append] at hly; omega)
            rw [endA, ok.injEq] at ha2; subst ha2
            rw [endB, ok.injEq] at hb2; subst hb2
            rw [← ha2v] at hax2 hax3; rw [← hb2v] at hay2 hay3
            obtain ⟨q1, hq1⟩ := drop_of_at' hax2
            obtain ⟨q2, hq2⟩ := drop_of_at' hay2
            obtain ⟨res2, hres2, hiff2⟩ := DnsEngineNames.zones_same_name_rfc x y _ _ rn rn' q1 q2 hrn hrn' hq1 hq2
            rw [hres2, ok.injEq] at test
            cases rest with
            | mk endA3 endB3 usedA leftA usedB leftB =>
              obtain ⟨a3', ha3, ha3v⟩ := name_end_at x _ rn hrn hax2
                (by simp only [List.length_append] at hlx; omega)
              obtain ⟨b3', hb3, hb3v⟩ := name_end_at y _ rn' hrn' hay2
                (by simp only [List.length_append] at hly; omega)
              rw [endA3, ok.injEq] at ha3; subst ha3
              rw [endB3, ok.injEq] at hb3; subst hb3
              have hdav := sub_val usedA
              have hrav := sub_val leftA
              have hdbv := sub_val usedB
              have hrbv := sub_val leftB
              obtain ⟨heql, hoct⟩ := same_octets_true x y _ _ _ _ same'
              rw [← ha3v] at hax3; rw [← hb3v] at hay3
              simp only [List.length_append] at hlx hly
              have htl : ([s1, s2, s3, s4, s5].flatMap fun n => Dns.beBytes 4 n.val) =
                  ([t1, t2, t3, t4, t5].flatMap fun n => Dns.beBytes 4 n.val) := by
                refine eq_of_octets hax3 hay3 ?_ ?_
                · simp []
                · intro j hj
                  exact hoct j (by omega)
              have hz : Dns.RData.soa mn rn t1 t2 t3 t4 t5 = Dns.RData.soa mn rn s1 s2 s3 s4 s5 := by
                refine flat_inj (fmt := .soa)
                  (show Dns.Wire.RData.Fits .soa (.soa mn rn t1 t2 t3 t4 t5) from ⟨hmn, hrn⟩)
                  (show Dns.Wire.RData.Fits .soa (.soa mn rn s1 s2 s3 s4 s5) from ⟨hmn, hrn⟩) ?_
                show mn.flat ++ rn.flat ++ _ = mn.flat ++ rn.flat ++ _
                rw [htl]
              cases hz
              have he1 : Dns.Name.canon mn = Dns.Name.canon mn' := hiff.mp first
              have he2 : Dns.Name.canon rn = Dns.Name.canon rn' := hiff2.mp test
              refine ⟨by simp only [Dns.RData.canon, he1, he2], fun hnot => absurd (Or.inl ⟨by omega, by omega⟩) hnot⟩
  | mx oneName notSoa isMx same =>
    -- MX: a preference and a name
    have hk15 : kind.val = 15 := by rw [isMx]; exact DnsEffect.Responder.Store.MX_val
    rw [hk15] at hfx hfy
    obtain ⟨p, n, rfl, hn⟩ := mx_shape hfx
    obtain ⟨p', n', rfl, hn'⟩ := mx_shape hfy
    simp only [Dns.flatRData] at hax hay hlx hly
    have hbl : ∀ q : Fin (2 ^ 16), (Dns.beBytes 2 q.val).length = 2 := fun q => by simp []
    simp only [List.length_append, hbl] at hlx hly
    have hp1 := flat_pos n
    have hp2 := flat_pos n'
    cases (DnsEffect.Responder.Store.same_mx_effect x a alen y b blen true).mp same with
    | short short same =>
      exfalso
      simp only [Bool.or_eq_true, decide_eq_true_eq] at short
      rcases short with h1 | h1 <;> scalar_tac
    | @names o1 o2 o3 o4 a6 b6 v long pref agree nameA nameB same =>
      cases pref with
      | @mk a1 b1' firstA firstB posA secondA posB secondB =>
      have ha1v := add_val posA
      have hb1v := add_val posB
      obtain ⟨o1', ho1', ho1v⟩ := octet_spec x a
      obtain ⟨o2', ho2', ho2v⟩ := octet_spec y b
      obtain ⟨o3', ho3', ho3v⟩ := octet_spec x a1
      obtain ⟨o4', ho4', ho4v⟩ := octet_spec y b1'
      rw [firstA, ok.injEq] at ho1'; subst ho1'
      rw [firstB, ok.injEq] at ho2'; subst ho2'
      rw [secondA, ok.injEq] at ho3'; subst ho3'
      rw [secondB, ok.injEq] at ho4'; subst ho4'
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at agree
      obtain ⟨he0, he1⟩ := agree
      have ha6v := add_val nameA
      have hb6v := add_val nameB
      obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
      obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
      rw [hbl] at hax2 hay2
      have ha6' : a6.val = a.val + 2 := by rw [ha6v]; rfl
      have hb6' : b6.val = b.val + 2 := by rw [hb6v]; rfl
      rw [← ha6'] at hax2; rw [← hb6'] at hay2
      obtain ⟨q1, hq1⟩ := drop_of_at' hax2
      obtain ⟨q2, hq2⟩ := drop_of_at' hay2
      obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a6 b6 n n' q1 q2 hn hn' hq1 hq2
      rw [hres, ok.injEq] at same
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
      cases hz
      have he : Dns.Name.canon n = Dns.Name.canon n' := hiff.mp same
      exact ⟨by simp only [Dns.RData.canon, he], fun hnot => absurd (Or.inr (Or.inr (Or.inr hk15))) hnot⟩
  | octets oneName notSoa notMx same =>
    -- every other TYPE: the same octets
    obtain ⟨hl, hoct⟩ := same_octets_true x y a alen b blen same
    have hr := flat_inj hfx hfy (eq_of_octets hax hay (by omega) (fun j hj => hoct j (by omega)))
    subst hr
    exact ⟨rfl, fun _ => rfl⟩

/-- For a TYPE whose RDATA is compared octet for octet, `same_data` saying yes: the octets are the same. -/
theorem same_data_octets {kind : U16} (octetwise : ¬ ((2 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 ∨ kind.val = 14 ∨ kind.val = 15))
    {x y : Slice U8} {a alen b blen : Usize} {p q : Dns.Bytes} (hax : Dns.Wire.At (wireOf x.val) a.val p) (hlx : alen.val = p.length)
    (hay : Dns.Wire.At (wireOf y.val) b.val q) (hly : blen.val = q.length)
    (h : responder.store.same_data kind x a alen y b blen = ok true) : p = q := by
  cases (DnsEffect.Responder.Store.same_data_effect kind x a alen y b blen true).mp h with
  | octets oneName notSoa notMx same =>
    obtain ⟨hl, hoct⟩ := same_octets_true x y a alen b blen same
    exact eq_of_octets hax hay (by omega) (fun j hj => hoct j (by omega))
  | oneName oneName same =>
    rw [DnsEffect.Responder.Store.one_name_eq, ok.injEq] at oneName
    simp only [DnsEffect.Responder.Store.oneNameB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at oneName
    exact absurd oneName (by scalar_tac)
  | twoNames oneName soa same =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at soa
    have := SOA_val
    exact absurd octetwise (by rcases soa with rfl | rfl <;> simp [*])
  | mx oneName notSoa isMx same => subst isMx; exact absurd octetwise (by simp [DnsResponderLookupSets.MX_val])

/-- Two RRs with one owner, CLASS and TYPE whose data `same_data` finds the same are one RR (RFC 2181 5). -/
theorem sameRR_of_data {x y : Dns.RR} (owner : Dns.Name.Equiv x.name y.name) (rclass : x.rclass = y.rclass)
    (type : x.type = y.type) (data : x.rdata.canon = y.rdata.canon ∧
      (¬ ((2 ≤ x.type.val ∧ x.type.val ≤ 9) ∨ x.type.val = 12 ∨ x.type.val = 14 ∨ x.type.val = 15) → x.rdata = y.rdata)) :
    Dns.SameRR x y := by
  have equal : (x.type.val = 24 ∨ x.type.val = 46 ∨ x.type.val = 30) → x.rdata = y.rdata :=
    fun signed => data.2 (by omega)
  refine ⟨⟨owner, rclass, type, ?_, fun nxt => equal (by omega)⟩, data.1⟩
  unfold Dns.RR.covered
  rw [← type]
  split
  · rename_i signature
    rw [equal (by rcases signature with h | h <;> simp [h])]
  · rfl

end DnsResponderLookupExact
