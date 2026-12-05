import DnsEngine.Lemmas.Responder.Lookup.Exact.Node
import DnsEngine.Effect.Codec.Span
import DnsEngine.Effect.Responder.Store.OneName
import DnsEngine.Effect.Responder.Store.SameOctets
import DnsEngine.Effect.Responder.Store.SameData
import DnsEngine.Effect.Responder.Store.SameTwoNames
import DnsEngine.Effect.Responder.Store.SameMx
import DnsEngine.Effect.Responder.Resolve.SameAsRow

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
                · simp [Dns.Wire.length_beBytes]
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
    have hbl : ∀ q : Fin (2 ^ 16), (Dns.beBytes 2 q.val).length = 2 := fun q => by simp [Dns.Wire.length_beBytes]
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
  cases (DnsEffect.Responder.Resolve.same_as_row_effect MI s r row true).mp h with
  | @data st' o' i b hck hcc view octets owner len same =>
  rw [hst, ok.injEq] at view; subst view
  rw [hoc, ok.injEq] at octets; subst octets
  obtain ⟨rest1, hrest1⟩ := drop_of_at hnat
  obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_same_name_rfc st oc _ _ x.name y.name _ _ hxv hy.owner.1
    hrest1 (drop_of_nameAt oc hov hy.owner)
  rw [hcb, ok.injEq] at owner
  have hname : Dns.Name.Equiv x.name y.name := hcv.mp owner
  have hiv : i.val = r.data.end.val - r.data.start.val := by
    rw [DnsEffect.Codec.span_len_eq, ok.injEq] at len
    rw [← len, DnsEffect.Codec.spanLen_val]
  obtain ⟨hyt, hyc, -⟩ := rrOf_fields hy.rr
  obtain ⟨hyfits, -⟩ := rowOk_rrFits hy hlim
  obtain ⟨-, -, hfy, -⟩ := hyfits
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
    (by have := hy.data; omega) same
  have htv : x.type = y.type := by
    apply Fin.ext; rw [hyt, fin16_val, htype, hck]
  have hcv' : x.rclass = y.rclass := by
    apply Fin.ext; rw [hyc, fin16_val, hcls, hcc]
  have hrd : (x.type.val = 24 ∨ x.type.val = 46 ∨ x.type.val = 30) → x.rdata = y.rdata := by
    intro ht
    apply heq
    rw [htype, hck] at ht
    omega
  have hcov : x.covered = y.covered := by
    unfold Dns.RR.covered
    rw [← htv]
    split
    · rename_i h2446
      rw [hrd (by rcases h2446 with h | h <;> simp [h])]
    · rfl
  refine ⟨?_, hcan⟩
  simp only [Dns.SameRRSet, hname, hcv', htv, true_and]
  exact ⟨hcov, fun h30 => hrd (Or.inr (Or.inr (by rw [htv]; exact h30)))⟩


theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ n (h1 : n < l1.length) (h2 : n < l2.length), R (l1[n]'h1) (l2[n]'h2)
  | _, _, .nil, n, h1, _ => absurd h1 (by simp)
  | _, _, .cons hab _, 0, _, _ => hab
  | _, _, .cons _ hl, n + 1, h1, h2 => forall₂_getElem hl n (by simpa using h1) (by simpa using h2)

/-- The walk of `add_once` over the answer's rows for zone row `d`, read as
`row`, with the answer section's RRs: the row's RR `y` is there already (a
SameRR copy) and nothing changes, or it goes at the end. -/
theorem add_once_walk_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) {d : Usize} (hd : d.val < s.records_len.val)
    (hil : d.val < (recordRows MI s).length) {y : Dns.RR}
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) ((recordRows MI s)[d.val]'hil) y)
    {n : Usize} {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.AddOnce.Walk MI s rp d ((recordRows MI s)[d.val]'hil) n r s' rp') :
    r = .Ok () → ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y ∧
      ((AInv MI config held .Answer A s' rp' ∧ ∃ x ∈ A, Dns.SameRR x y) ∨
        AInv MI config held .Answer (A ++ [y]) s' rp') := by
  induction w with
  | @present n r0 lt read same =>
    intro _
    obtain ⟨L, hR106⟩ := hI.rows; have hb := hR106.built
    obtain ⟨st, rows, hba⟩ := hb
    have hnr : n.val < rows.length := by have := hba.sections_fit; have := optN_le rp; omega
    rw [row_spec MI s rows hba.sections_ref n hnr, ok.injEq] at read
    subst read
    have hsl : n.val < (rows.val.slice 0 rp.answers.val).length := by
      rw [List.slice_length]; simp [Slice.length] at hnr ⊢; omega
    have hal : n.val < L.an.length := by rw [hba.answers_len]; exact lt
    have hrf := forall₂_getElem hba.answers_flat n.val hsl hal
    have e : (rows.val.slice 0 rp.answers.val)[n.val]'hsl =
        rows.val[n.val]'(by simpa [Slice.length] using hnr) := by
      simp [List.slice]
    rw [e] at hrf
    have hsame := same_as_row_true MI hlaw hI.good hba.stage_ref hrf hrow same
    refine ⟨hil, y, hrow.rr, Or.inl ⟨hI, L.an[n.val]'hal, ?_, hsame⟩⟩
    rw [← hR106.an]; exact List.getElem_mem hal
  | next lt read same step rest ih => exact ih
  | added past add =>
    intro _
    obtain ⟨-, -, hadd⟩ := add_answer_ainv MI hlaw hI d hd add
    obtain ⟨hil', y', hy', hin⟩ := hadd _ rfl
    exact ⟨hil', y', hy', Or.inr hin.1⟩
  | full past add => intro hr; cases hr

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
  refine ⟨(DnsResponderLookupBuilt.add_once_inv MI hlaw hI.toInv d hd h).1, hmv, ?_⟩
  obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hI.good.toW MI none) d hd
  cases (DnsEffect.Responder.Resolve.add_once_effect MI s rp d r s' rp').mp h with
  | mk read walk =>
  rw [hrec, ok.injEq] at read
  subst read
  exact add_once_walk_ainv MI hlaw hI hd hil hrow walk

/-- What `node`'s walk over the zone rows ends with, from the reply `rp0`
it started on: the answer section `A0` gained the RRs `Bs` (each a row of
zone `z` owned by `m` that the QTYPE selects), every such row has a copy in
it, AA and the blocked flag kept, RCODE kept or NOERROR (NODATA). -/
structure NodeSel (config : responder.Config) (held A0 Bs : List Dns.RR) (ph : responder.resolve.Part)
    (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (qtype : U16) (m : Dns.Name)
    (rp0 : responder.write.Reply) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    Prop where
  inv : AInv MI config held ph (A0 ++ Bs) s' rp'
  sel : ∀ x ∈ Bs, SelRR rows o z qtype m x
  selIn : SelIn rows o z qtype m (A0 ++ Bs)
  aa : rp'.aa = rp0.aa
  blocked : rp'.blocked = rp0.blocked
  rcode : rp'.rcode = rp0.rcode ∨ rp'.rcode = responder.write.NOERROR

/-- Zone row `i`, read as `row`, that `node`'s walk passes by: no RR of it
is one the QTYPE selects at `m` in zone `z`, so the rows that are have
copies in `A` past it as before it. -/
theorem selIn_pass (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hg : StoreGood MI config s)
    {z at_ : Usize} {qtype : U16} {m : Dns.Name} (hmv : m.Valid) (hm : StagedName MI s rp at_ m)
    {i i1 : Usize} {row : responder.RecordRow} {A : List Dns.RR}
    (cell : DnsEffect.Responder.Resolve.Node.At MI s z at_ qtype i row false) (step : i1.val = i.val + 1)
    (hS : SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m A) :
    SelIn ((recordRows MI s).take i1.val) (octetsOf MI s) z qtype m A := by
  have hlt : i.val < s.records_len.val := by
    cases cell with
    | untaken lt read selects untaken => exact lt
    | taken lt read selects taken octets view owner => exact lt
  obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i hlt
  have htk : (recordRows MI s).take (i.val + 1) =
      (recordRows MI s).take i.val ++ [(recordRows MI s)[i.val]'hil] := List.take_succ_eq_append_getElem hil
  obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
  have hnot : ∀ y', rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y' →
      ((recordRows MI s)[i.val]'hil).zone = z →
      Dns.QuestionSelectsType qtype.val ((recordRows MI s)[i.val]'hil).kind.val → ¬ Dns.Name.Equiv y'.name m := by
    intro y' hy' hz' hs' he'
    rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
    cases cell with
    | untaken lt read selects untaken =>
      rw [hrec, ok.injEq] at read; subst read
      rw [hsb, ok.injEq] at selects; subst selects
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at untaken
      rcases untaken with hz0 | hs0
      · exact hz0 hz'
      · rw [hsbv.mpr hs'] at hs0; cases hs0
    | taken lt read selects taken octets view owner =>
      rw [hrec, ok.injEq] at read; subst read
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      rw [hoc, ok.injEq] at octets; subst octets
      obtain ⟨rest, hrest⟩ := drop_of_at (hm _ view)
      obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc _ _ at_ y.name m _ _ hrow.owner.1 hmv
        (drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb, ok.injEq] at owner
      rw [owner] at hcv
      exact absurd (hcv.mpr he') Bool.false_ne_true
  rw [step, htk]
  intro r0 hr0 y' hy' hz' hs' he'
  rcases List.mem_append.mp hr0 with hr0 | hr0
  · exact hS r0 hr0 y' hy' hz' hs' he'
  · rw [List.mem_singleton] at hr0; subst hr0
    exact absurd he' (hnot y' hy' hz' hs')

/-- `node`'s walk over the zone rows from row `i`, the reply `rp0` it
started on: every row of zone `z` owned by the name `m` that the QTYPE
selects has a SameRR copy in the answer section after it, and the answer
section gains such rows only (`NodeSel`). -/
theorem node_walk_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {z at_ : Usize} {qtype : U16} {m : Dns.Name} (hmv : m.Valid) (A0 : List Dns.RR)
    (rows0 : List responder.RecordRow) (o0 : Dns.Bytes) (rp0 : responder.write.Reply) {fresh : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {added : I32} {i : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s rp added i res s' rp') :
    ∀ Bs, AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val → StagedName MI s rp at_ m →
      recordRows MI s = rows0 → octetsOf MI s = o0 → SameHead rp0 rp →
      (∀ x ∈ Bs, SelRR rows0 o0 z qtype m x) → SelIn (rows0.take i.val) o0 z qtype m (A0 ++ Bs) →
      ∀ st, res = .Ok st → st = .Done ∧
        ∃ Bs' ph, NodeSel MI config held A0 Bs' ph rows0 o0 z qtype m rp0 s' rp' := by
  induction w with
  | pass cell step rest ih =>
    intro Bs hI hz hm hrows hoct hsh hB hS
    subst hrows hoct
    exact ih Bs hI hz hm rfl rfl hsh hB (selIn_pass MI hlaw hI.good hmv hm cell step hS)
  | @put s s1 s' rp rp1 rp' added added1 i i1 row res cell put count step rest ih =>
    intro Bs hI hz hm hrows hoct hsh hB hS
    subst hrows hoct
    have hi : i.val < s.records_len.val := DnsResponderLookupBuilt.node_at_lt cell
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hI.good.toW MI none) i hi
    have htk : (recordRows MI s).take (i.val + 1) =
        (recordRows MI s).take i.val ++ [(recordRows MI s)[i.val]'hil] := List.take_succ_eq_append_getElem hil
    -- the row is one the QTYPE selects at `m`
    have hselrow : SelRR (recordRows MI s) (octetsOf MI s) z qtype m y := by
      cases cell with
      | taken lt read selects taken octets view owner =>
        rw [hrec, ok.injEq] at read; subst read
        obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
        rw [hsb, ok.injEq] at selects; subst selects
        simp only [Bool.and_eq_true, decide_eq_true_eq] at taken
        obtain ⟨hcz, hcb⟩ := taken
        obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
        rw [hoc, ok.injEq] at octets; subst octets
        obtain ⟨rest, hrest⟩ := drop_of_at (hm _ view)
        obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc _ _ at_ y.name m _ _ hrow.owner.1 hmv
          (drop_of_nameAt oc hov hrow.owner) hrest
        rw [hcb1, ok.injEq] at owner; subst owner
        have hsel : SelRRAt (recordRows MI s) (octetsOf MI s) z qtype m y ((recordRows MI s)[i.val]'hil) := {
          mem := List.getElem_mem hil
          rr := hrow.rr
          zone_eq := hcz
          selects := hsbv.mp hcb
          name_equiv := hcv.mp rfl }
        exact ⟨_, hsel⟩
    -- the rest of the walk, from the state after the row
    have hnext : ∀ Bs1, Moves MI rp.staged.val s rp s1 rp1 → SameHead rp rp1 →
        AInv MI config held .Answer (A0 ++ Bs1) s1 rp1 →
        (∀ x ∈ Bs1, x ∈ Bs ∨ x = y) → (∃ x ∈ A0 ++ Bs1, Dns.SameRR x y) → (∀ x ∈ A0 ++ Bs, x ∈ A0 ++ Bs1) →
        ∀ st, res = .Ok st → st = .Done ∧
          ∃ Bs' ph, NodeSel MI config held A0 Bs' ph (recordRows MI s) (octetsOf MI s) z qtype m rp0 s' rp' := by
      intro Bs1 hm1 hsh1 I1 hBs1 hcopy hsub
      obtain ⟨erows, eoct, erl, ezl⟩ := keeps_rows MI hm1.keeps
      refine ih Bs1 I1 (by rw [ezl]; exact hz) (StagedName.moves MI hlaw hm hm1) erows eoct
        (SameHead.trans hsh hsh1) ?_ ?_
      · intro x hx
        rcases hBs1 x hx with hx | rfl
        · exact hB x hx
        · exact hselrow
      · rw [step, htk]
        intro r0 hr0 y0 hy0 hz0 hs0 he0
        rcases List.mem_append.mp hr0 with hr0 | hr0
        · obtain ⟨x, hx, hxy⟩ := hS r0 hr0 y0 hy0 hz0 hs0 he0
          exact ⟨x, hsub x hx, hxy⟩
        · rw [List.mem_singleton] at hr0; subst hr0
          rw [hrow.rr, Option.some.injEq] at hy0; subst hy0
          exact hcopy
    have hgain : ∀ x ∈ Bs ++ [y], x ∈ Bs ∨ x = y := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_singleton.mp hx)
    cases put with
    | add isFresh add =>
      obtain ⟨hm1, hsh1, hadd1⟩ := add_answer_ainv MI hlaw hI i hi add
      obtain ⟨hil', y', hy', hin⟩ := hadd1 _ rfl
      rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
      exact hnext (Bs ++ [y]) hm1 hsh1 (by rw [← List.append_assoc]; exact hin.1) hgain
        ⟨y, by simp, DnsResponderStore.sameRR_refl _⟩ (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx)
    | once notFresh once =>
      obtain ⟨hsh1, hm1, hadd1⟩ := add_once_ainv MI hlaw hI i hi once
      obtain ⟨hil', y', hy', hcase⟩ := hadd1 rfl
      rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
      rcases hcase with ⟨I1, hcopy⟩ | I1
      · exact hnext Bs hm1 hsh1 I1 (fun x hx => Or.inl hx) hcopy (fun x hx => hx)
      · exact hnext (Bs ++ [y]) hm1 hsh1 (by rw [← List.append_assoc]; exact I1) hgain
          ⟨y, by simp, DnsResponderStore.sameRR_refl _⟩ (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx)
  | full cell put => intro _ _ _ _ _ _ _ _ _ st hst; cases hst
  | @nodata s s1 rp rp1 i r past neg =>
    intro Bs hI hz hm hrows hoct hsh hB hS st hst
    subst hrows hoct
    cases r with
    | Err u => simp [DnsEffect.Responder.Resolve.doneOr] at hst
    | Ok u =>
    cases u
    have hdone : st = .Done := by
      simp only [DnsEffect.Responder.Resolve.doneOr, core.result.Result.Ok.injEq] at hst; exact hst.symm
    obtain ⟨-, hn1⟩ := negative_ainv MI hlaw hI (by simp [rank]) z hz _ neg
    obtain ⟨I1, hrc, haa, hbl⟩ := hn1 rfl
    have hlen : (recordRows MI s).length ≤ i.val := by
      rw [recordRows_length MI (hI.good.toW MI none)]; exact past
    rw [List.take_of_length_le hlen] at hS
    exact ⟨hdone, Bs, _, {
      inv := I1
      sel := hB
      selIn := hS
      aa := haa.trans hsh.2.1
      blocked := hbl.trans hsh.2.2
      rcode := Or.inr hrc }⟩
  | @answered s s1 rp rp1 added i r past some addl =>
    intro Bs hI hz hm hrows hoct hsh hB hS st hst
    subst hrows hoct
    cases r with
    | Err u => simp [DnsEffect.Responder.Resolve.doneOr] at hst
    | Ok u =>
    cases u
    have hdone : st = .Done := by
      simp only [DnsEffect.Responder.Resolve.doneOr, core.result.Result.Ok.injEq] at hst; exact hst.symm
    obtain ⟨hsh1, hn1⟩ := additional_ainv MI hlaw hI addl
    have hlen : (recordRows MI s).length ≤ i.val := by
      rw [recordRows_length MI (hI.good.toW MI none)]; exact past
    rw [List.take_of_length_le hlen] at hS
    have hsh2 := SameHead.trans hsh hsh1
    exact ⟨hdone, Bs, _, {
      inv := hn1 rfl
      sel := hB
      selIn := hS
      aa := hsh2.2.1
      blocked := hsh2.2.2
      rcode := Or.inl hsh2.1 }⟩

end DnsResponderLookupExact
