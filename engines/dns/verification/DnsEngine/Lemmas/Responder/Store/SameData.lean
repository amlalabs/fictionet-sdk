import DnsEngine.Lemmas.Responder.Store.Push
import DnsEngine.Effect.Responder.Store.SameOctets
import DnsEngine.Effect.Responder.Store.SameData
import DnsEngine.Effect.Responder.Store.OneName
import DnsEngine.Effect.Responder.Store.SameTwoNames
import DnsEngine.Effect.Responder.Store.SameMx

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

/-! ## RDATA comparison (`same_data`), read in place

Moved here from `DnsResponderLookupExact` and `DnsResponderLookupSets`,
names and statements unchanged, so that `add_record`'s `held` check can
say no copy of the new RR is in the zone (`StoreGood.nodup`). -/

namespace DnsResponderLookupExact

open DnsResponderStore

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

theorem fields_exists (f : Dns.Bytes) (ns : List Dns.Name) (t : Dns.Bytes) :
    ∃ f' ns' t', Dns.RData.fields f ns t = .fields f' ns' t' :=
  ⟨f, ns, t, rfl⟩

/-- The formats whose RDATA is one name (RFC 1035 3.3): NS, MD, MF, CNAME,
MB, MG, MR, PTR. -/
theorem name_format (k c : Nat) (hk : (2 ≤ k ∧ k ≤ 5) ∨ (7 ≤ k ∧ k ≤ 9) ∨ k = 12) :
    ∃ C : Dns.Name → Dns.RData, (∀ n, (C n).canon = C (Dns.Name.canon n)) ∧
      (∀ n, Dns.flatRData (C n) = n.flat) ∧
      ∀ r, Dns.Wire.RData.Fits (Dns.rdataFormat k c) r → ∃ n, r = C n ∧ n.Valid := by
  have key : ∀ (fmt : Dns.RDataFormat) (C : Dns.Name → Dns.RData),
      (∀ n, (C n).canon = C (Dns.Name.canon n)) → (∀ n, Dns.flatRData (C n) = n.flat) →
      (∀ r, Dns.Wire.RData.Fits fmt r → ∃ n, r = C n ∧ n.Valid) → Dns.rdataFormat k c = fmt →
      ∃ C : Dns.Name → Dns.RData, (∀ n, (C n).canon = C (Dns.Name.canon n)) ∧
        (∀ n, Dns.flatRData (C n) = n.flat) ∧
        ∀ r, Dns.Wire.RData.Fits (Dns.rdataFormat k c) r → ∃ n, r = C n ∧ n.Valid := by
    intro fmt C h1 h2 h3 hf; rw [hf]; exact ⟨C, h1, h2, h3⟩
  have ext : ∀ fmt f ns t, (fmt = .ns ∨ fmt = .md ∨ fmt = .mf ∨ fmt = .cname ∨ fmt = .mb ∨ fmt = .mg ∨
      fmt = .mr ∨ fmt = .ptr) → ¬ Dns.Wire.RData.Fits fmt (.fields f ns t) := by
    intro fmt f ns t hfm hf
    rcases hfm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (obtain ⟨-, hl, -⟩ := hf; simp [Dns.Wire.ExtLayout] at hl)
  have one : ∀ (fmt : Dns.RDataFormat) (C : Dns.Name → Dns.RData),
      (fmt = .ns ∨ fmt = .md ∨ fmt = .mf ∨ fmt = .cname ∨ fmt = .mb ∨ fmt = .mg ∨ fmt = .mr ∨ fmt = .ptr) →
      (∀ r, Dns.Wire.RData.Fits fmt r → (∃ n, r = C n ∧ n.Valid) ∨ ∃ f ns t, r = .fields f ns t) →
      ∀ r, Dns.Wire.RData.Fits fmt r → ∃ n, r = C n ∧ n.Valid := by
    intro fmt C hfm h r hr
    rcases h r hr with h | ⟨f, ns, t, rfl⟩
    · exact h
    · exact absurd hr (ext fmt f ns t hfm)
  have hk' : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 12 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key .ns .ns (fun _ => rfl) (fun _ => rfl) (one .ns .ns (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr (fields_exists _ _ _))) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns])
  · exact key .md .md (fun _ => rfl) (fun _ => rfl) (one .md .md (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr (fields_exists _ _ _))) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md])
  · exact key .mf .mf (fun _ => rfl) (fun _ => rfl) (one .mf .mf (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr (fields_exists _ _ _))) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf])
  · exact key .cname .cname (fun _ => rfl) (fun _ => rfl) (one .cname .cname (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr (fields_exists _ _ _))) (by unfold Dns.rdataFormat; simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname])
  · exact key .mb .mb (fun _ => rfl) (fun _ => rfl) (one .mb .mb (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr (fields_exists _ _ _))) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb])
  · exact key .mg .mg (fun _ => rfl) (fun _ => rfl) (one .mg .mg (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr (fields_exists _ _ _))) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg])
  · exact key .mr .mr (fun _ => rfl) (fun _ => rfl) (one .mr .mr (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr (fields_exists _ _ _))) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg,
        Dns.RRType.mr])
  · exact key .ptr .ptr (fun _ => rfl) (fun _ => rfl) (one .ptr .ptr (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr (fields_exists _ _ _))) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg,
        Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr])


/-- A name at `a` of `x`, read as `zones_same_name_rfc` asks. -/
theorem drop_of_at' {x : Slice U8} {a : Nat} {b : Dns.Bytes} (h : Dns.Wire.At (wireOf x.val) a b) :
    ∃ rest, (x.val.drop a).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = b ++ rest := by
  obtain ⟨post, hp⟩ := h
  exact ⟨post, by simpa [wireOf, List.map_drop] using hp⟩

theorem name_end_at (x : Slice U8) (a : Usize) (n : Dns.Name) (hv : n.Valid)
    (h : Dns.Wire.At (wireOf x.val) a.val n.flat) (hm : a.val + n.flat.length ≤ Usize.max) :
    ∃ e, zones.name_end x a = ok e ∧ e.val = a.val + n.flat.length := by
  exact name_end_flat x n a hv.1 h hm

theorem rdataFormat_soa (c : Nat) : Dns.rdataFormat 6 c = .soa := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa]

theorem rdataFormat_minfo (c : Nat) : Dns.rdataFormat 14 c = .minfo := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa,
    Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr,
    Dns.RRType.hinfo, Dns.RRType.minfo]

theorem rdataFormat_mx (c : Nat) : Dns.rdataFormat 15 c = .mx := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa,
    Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr,
    Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx]

/-- SOA RDATA with valid MNAME and RNAME. -/
@[mk_iff soaForm_iff]
inductive SoaForm (r : Dns.RData) : Prop
  | mk {mname rname : Dns.Name} {serial refresh retry expire minimum : Fin (2 ^ 32)}
      (rdata_eq : r = .soa mname rname serial refresh retry expire minimum)
      (mname_valid : mname.Valid) (rname_valid : rname.Valid)

/-- MINFO RDATA with valid RMAILBX and EMAILBX. -/
@[mk_iff minfoForm_iff]
inductive MinfoForm (r : Dns.RData) : Prop
  | mk {rmailbx emailbx : Dns.Name} (rdata_eq : r = .minfo rmailbx emailbx) (rmailbx_valid : rmailbx.Valid)
      (emailbx_valid : emailbx.Valid)

theorem soa_form {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 6 c) r) :
    SoaForm r := by
  rw [rdataFormat_soa] at h
  cases r <;> simp only [Dns.Wire.RData.Fits] at h
  all_goals first
    | exact .mk (rdata_eq := rfl) (mname_valid := h.1) (rname_valid := h.2)
    | (obtain ⟨-, hl, -⟩ := h; simp [Dns.Wire.ExtLayout] at hl)

/-- `soa_form` in the form the lookup proofs read. -/
theorem soa_shape {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 6 c) r) :
    ∃ mn rn s1 s2 s3 s4 s5, r = .soa mn rn s1 s2 s3 s4 s5 ∧ mn.Valid ∧ rn.Valid :=
  (soaForm_iff r).mp (soa_form h)

theorem minfo_form {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 14 c) r) :
    MinfoForm r := by
  rw [rdataFormat_minfo] at h
  cases r <;> simp only [Dns.Wire.RData.Fits] at h
  all_goals first
    | exact .mk (rdata_eq := rfl) (rmailbx_valid := h.1) (emailbx_valid := h.2)
    | (obtain ⟨-, hl, -⟩ := h; simp [Dns.Wire.ExtLayout] at hl)

/-- `minfo_form` in the form the lookup proofs read. -/
theorem minfo_shape {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 14 c) r) :
    ∃ m1 m2, r = .minfo m1 m2 ∧ m1.Valid ∧ m2.Valid :=
  (minfoForm_iff r).mp (minfo_form h)

/-- Two SOA RDATAs equal under `RData.canon`, by field. -/
@[mk_iff soaCanonEq_iff]
structure SoaCanonEq (mn rn mn' rn' : Dns.Name) (s1 s2 s3 s4 s5 t1 t2 t3 t4 t5 : Fin (2 ^ 32)) : Prop where
  mname : mn.canon = mn'.canon
  rname : rn.canon = rn'.canon
  serial : s1 = t1
  refresh : s2 = t2
  retry : s3 = t3
  expire : s4 = t4
  minimum : s5 = t5

theorem mx_shape {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 15 c) r) :
    ∃ p n, r = .mx p n ∧ n.Valid := by
  rw [rdataFormat_mx] at h
  cases r <;> simp only [Dns.Wire.RData.Fits] at h
  all_goals first
    | exact ⟨_, _, rfl, h⟩
    | (obtain ⟨-, hl, -⟩ := h; simp [Dns.Wire.ExtLayout] at hl)

theorem flat_pos (n : Dns.Name) : 0 < n.flat.length := by
  rw [Dns.Wire.length_flat]; cases n <;> simp [Dns.Name.wireLength]

end DnsResponderLookupExact

namespace DnsResponderLookupSets

open DnsResponderStore

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

theorem sameRRSet_trans {a b c : Dns.RR} (h1 : Dns.SameRRSet a b) (h2 : Dns.SameRRSet b c) :
    Dns.SameRRSet a c := by
  have f1 := sameRRSet_iff.mp h1
  have f2 := sameRRSet_iff.mp h2
  exact sameRRSet_iff.mpr { owner := eqv_trans f1.owner f2.owner, rclass := f1.rclass.trans f2.rclass,
                            type := f1.type.trans f2.type, covered := f1.covered.trans f2.covered,
                            nxt := fun ht => (f1.nxt ht).trans (f2.nxt (f1.type ▸ ht)) }

theorem sameRR_trans {a b c : Dns.RR} (h1 : Dns.SameRR a b) (h2 : Dns.SameRR b c) : Dns.SameRR a c :=
  ⟨sameRRSet_trans h1.1 h2.1, h1.2.trans h2.2⟩

theorem sameRR_symm {a b : Dns.RR} (h : Dns.SameRR a b) : Dns.SameRR b a :=
  ⟨sameRRSet_symm h.1, h.2.symm⟩

theorem MX_val : responder.store.MX.val = 15 := DnsEffect.Responder.Store.MX_val

theorem kind_eq {k : U16} {n : Nat} (hk : k.val = n) (c : U16) (hc : c.val = n) : k = c :=
  UScalar.eq_of_val_eq (by rw [hk, hc])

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

/-- The walk of `same_octets`'s loop saying no: two octets differ. -/
theorem same_octets_walk_false (x y : Slice U8) (a alen b : Usize) {i : Usize} {v : Bool}
    (hw : DnsEffect.Responder.Store.SameOctets x a alen y b i v) (hv : v = false) :
    ∃ j, i.val ≤ j ∧ j < alen.val ∧
      Dns.octet (wireOf x.val) (a.val + j) ≠ Dns.octet (wireOf y.val) (b.val + j) := by
  rcases DnsEffect.Responder.Store.Scan.firstHit hw with ⟨k, hk⟩ | ⟨hm, -⟩
  · have hik := hk.from_i; have hkn := hk.lt
    obtain ⟨-, hd⟩ := hk.answer
    match hd with
    | .mk (ai := ai) (bi := bi) (posA := posA) (atA := atA) (posB := posB) (atB := atB) (differ := differ) =>
      have hav := add_val posA
      have hbv := add_val posB
      obtain ⟨c1, hc1, hc1v⟩ := octet_spec x ai
      obtain ⟨c2, hc2, hc2v⟩ := octet_spec y bi
      rw [hc1, ok.injEq] at atA
      subst atA
      rw [hc2, ok.injEq] at atB
      subst atB
      simp only [bne_iff_ne, ne_eq] at differ
      refine ⟨k.val, hik, hkn, fun e => differ (UScalar.eq_of_val_eq ?_)⟩
      rw [hc1v, hc2v, hav, hbv]; exact e
  · rw [hv] at hm; cases hm

/-- `same_octets` on the same octets at both places says yes. -/
theorem same_octets_eq_false (x y : Slice U8) (a alen b blen : Usize) {p : Dns.Bytes}
    (hax : Dns.Wire.At (wireOf x.val) a.val p) (hay : Dns.Wire.At (wireOf y.val) b.val p)
    (h1 : alen.val = p.length) (h2 : blen.val = p.length)
    (h : responder.store.same_octets x a alen y b blen = ok false) : False := by
  cases (DnsEffect.Responder.Store.same_octets_effect x a alen y b blen false).mp h with
  | lengths hne =>
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne (UScalar.eq_of_val_eq (by omega))
  | walk _ hw =>
    obtain ⟨j, -, hj, hd⟩ := same_octets_walk_false x y a alen b hw rfl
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
  -- a TYPE whose RDATA is not one name
  have hnb_of : responder.store.one_name kind = ok false →
      ¬ ((2 ≤ kind.val ∧ kind.val ≤ 5) ∨ (7 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12) := by
    intro hon
    rw [DnsEffect.Responder.Store.one_name_eq, ok.injEq] at hon
    have hb : ¬ (DnsEffect.Responder.Store.oneNameB kind = true) := by rw [hon]; simp
    unfold DnsEffect.Responder.Store.oneNameB at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    intro hk
    rcases hk with ⟨k1, k2⟩ | ⟨k1, k2⟩ | k3
    · exact h1 (by scalar_tac) (by scalar_tac)
    · exact h2 (by scalar_tac) (by scalar_tac)
    · exact h3 (by scalar_tac)
  match (DnsEffect.Responder.Store.same_data_effect kind x a alen y b blen false).mp h with
  | .oneName (oneName := hon) (same := hsame) =>
    rw [DnsEffect.Responder.Store.one_name_eq, ok.injEq] at hon
    have hk : (2 ≤ kind.val ∧ kind.val ≤ 5) ∨ (7 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 := by
      unfold DnsEffect.Responder.Store.oneNameB at hon
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hon
      rcases hon with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h3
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
    rw [hres, ok.injEq] at hsame; subst hsame
    rw [hC, hC] at hcan
    have hf := congrArg Dns.flatRData hcan
    rw [hCf, hCf] at hf
    exact absurd (hiff.mpr (flat_inj_name _ _ (canon_labels hn1) (canon_labels hn2) hf)) (by simp)
  | .twoNames (soa := hsm) (same := hsame) .. =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hsm
    have hk6 : kind.val = 6 ∨ kind.val = 14 := by
      rcases hsm with h1 | h1
      · left; rw [h1]; exact SOA_val
      · right; rw [h1]; rfl
    rcases hk6 with hk6 | hk6
    · -- SOA: two names and five numbers
      rw [hk6] at hfx hfy
      match soa_form hfx, soa_form hfy with
      | .mk (mname := mn) (rname := rn) (rdata_eq := hrx) (mname_valid := hmn) (rname_valid := hrn),
        .mk (mname := mn') (rname := rn') (rdata_eq := hry) (mname_valid := hmn') (rname_valid := hrn') =>
      subst hrx hry
      simp only [Dns.RData.canon, Dns.RData.soa.injEq] at hcan
      have he := (soaCanonEq_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr hcan
      have hcm := he.mname; have hrm := he.rname
      obtain rfl := he.serial; obtain rfl := he.refresh; obtain rfl := he.retry
      obtain rfl := he.expire; obtain rfl := he.minimum
      simp only [Dns.flatRData, List.append_assoc] at hax hay hlx hly
      obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
      obtain ⟨hax2, hax3⟩ := Dns.Wire.at_append.mp hax2
      obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
      obtain ⟨hay2, hay3⟩ := Dns.Wire.at_append.mp hay2
      obtain ⟨r1, hr1⟩ := drop_of_at' hax1
      obtain ⟨r2, hr2⟩ := drop_of_at' hay1
      obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b mn mn' r1 r2 hmn hmn' hr1 hr2
      have hres1 : res = true := hiff.mpr hcm
      subst hres1
      obtain ⟨a2, ha2, ha2v⟩ := name_end_at x a mn hmn hax1 (by simp only [List.length_append] at hlx; omega)
      obtain ⟨b2, hb2, hb2v⟩ := name_end_at y b mn' hmn' hay1 (by simp only [List.length_append] at hly; omega)
      rw [← ha2v] at hax2 hax3; rw [← hb2v] at hay2 hay3
      obtain ⟨q1, hq1⟩ := drop_of_at' hax2
      obtain ⟨q2, hq2⟩ := drop_of_at' hay2
      obtain ⟨res2, hres2, hiff2⟩ := DnsEngineNames.zones_same_name_rfc x y a2 b2 rn rn' q1 q2 hrn hrn' hq1 hq2
      have hres2' : res2 = true := hiff2.mpr hrm
      subst hres2'
      match (DnsEffect.Responder.Store.same_two_names_effect kind x a alen y b blen false).mp hsame with
      | .first (first := hfirst) =>
        rw [hres, ok.injEq] at hfirst; cases hfirst
      | .second (second := hsec) .. =>
        match hsec with
        | .mk (endA := endA) (endB := endB) (test := test) .. =>
        rw [ha2, ok.injEq] at endA; subst endA
        rw [hb2, ok.injEq] at endB; subst endB
        rw [hres2, ok.injEq] at test; cases test
      | .soa (second := hsec) (rest := hrest) (same := hoct) .. =>
        match hsec with
        | .mk (endA := endA) (endB := endB) .. =>
        rw [ha2, ok.injEq] at endA; subst endA
        rw [hb2, ok.injEq] at endB; subst endB
        match hrest with
        | .mk (endA := endA3) (endB := endB3) (usedA := usedA) (leftA := leftA) (usedB := usedB)
            (leftB := leftB) .. =>
        obtain ⟨a3, ha3, ha3v⟩ := name_end_at x a2 rn hrn hax2
          (by simp only [List.length_append] at hlx; omega)
        obtain ⟨b3, hb3, hb3v⟩ := name_end_at y b2 rn' hrn' hay2
          (by simp only [List.length_append] at hly; omega)
        rw [ha3, ok.injEq] at endA3; subst endA3
        rw [hb3, ok.injEq] at endB3; subst endB3
        have hiv := sub_val usedA
        have hi1v := sub_val leftA
        have hi2v := sub_val usedB
        have hi3v := sub_val leftB
        rw [← ha3v] at hax3; rw [← hb3v] at hay3
        simp only [List.length_append] at hlx hly
        exact same_octets_eq_false x y a3 _ b3 _ hax3 hay3 (by omega) (by omega) hoct
    · -- MINFO: two names
      rw [hk6] at hfx hfy
      match minfo_form hfx, minfo_form hfy with
      | .mk (rmailbx := m1) (emailbx := m2) (rdata_eq := hrx) (rmailbx_valid := hm1) (emailbx_valid := hm2),
        .mk (rmailbx := m1') (emailbx := m2') (rdata_eq := hry) (rmailbx_valid := hm1') (emailbx_valid := hm2') =>
      subst hrx hry
      simp only [Dns.RData.canon, Dns.RData.minfo.injEq] at hcan
      obtain ⟨hcm, hrm⟩ := hcan
      simp only [Dns.flatRData] at hax hay hlx hly
      obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
      obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
      obtain ⟨r1, hr1⟩ := drop_of_at' hax1
      obtain ⟨r2, hr2⟩ := drop_of_at' hay1
      obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b m1 m1' r1 r2 hm1 hm1' hr1 hr2
      have hres1 : res = true := hiff.mpr hcm
      subst hres1
      obtain ⟨a2, ha2, ha2v⟩ := name_end_at x a m1 hm1 hax1 (by simp only [List.length_append] at hlx; omega)
      obtain ⟨b2, hb2, hb2v⟩ := name_end_at y b m1' hm1' hay1 (by simp only [List.length_append] at hly; omega)
      rw [← ha2v] at hax2; rw [← hb2v] at hay2
      obtain ⟨q1, hq1⟩ := drop_of_at' hax2
      obtain ⟨q2, hq2⟩ := drop_of_at' hay2
      obtain ⟨res2, hres2, hiff2⟩ := DnsEngineNames.zones_same_name_rfc x y a2 b2 m2 m2' q1 q2 hm2 hm2' hq1 hq2
      have hres2' : res2 = true := hiff2.mpr hrm
      subst hres2'
      match (DnsEffect.Responder.Store.same_two_names_effect kind x a alen y b blen false).mp hsame with
      | .first (first := hfirst) =>
        rw [hres, ok.injEq] at hfirst; cases hfirst
      | .second (second := hsec) .. =>
        match hsec with
        | .mk (endA := endA) (endB := endB) (test := test) .. =>
        rw [ha2, ok.injEq] at endA; subst endA
        rw [hb2, ok.injEq] at endB; subst endB
        rw [hres2, ok.injEq] at test; cases test
      | .soa (notMinfo := hn14) .. => exact hn14 (kind_eq hk6 14#u16 (by simp))
  | .mx (notSoa := hsm) (isMx := hismx) (same := hsame) .. =>
    -- MX: a preference and a name
    have hk15 : kind.val = 15 := by rw [hismx]; exact MX_val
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
    match (DnsEffect.Responder.Store.same_mx_effect x a alen y b blen false).mp hsame with
    | .short (short := hsmall) .. =>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hsmall
      rcases hsmall with h1 | h1 <;> scalar_tac
    | .prefDiffer (pref := hpref) (differ := hne) .. =>
      match hpref with
      | .mk (a1 := a1) (b1 := b1') (firstA := ho1) (firstB := ho2) (posA := ha1) (secondA := ho3) (posB := hb1')
          (secondB := ho4) =>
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
    | .names (a2 := a6) (b2 := b6) (nameA := ha6) (nameB := hb6) (same := hres0) .. =>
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
      rw [hres, ok.injEq] at hres0; subst hres0
      exact absurd (hiff.mpr hcm) (by simp)
  | .octets (oneName := hon) (notSoa := hsm) (notMx := hnmx) (same := hsame) .. =>
    -- every other TYPE: the same octets
    have hnb := hnb_of hon
    simp only [ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or] at hsm
    have h6 : kind.val ≠ 6 := fun e => hsm.1 (kind_eq e _ SOA_val)
    have h14 : kind.val ≠ 14 := fun e => hsm.2 (kind_eq e 14#u16 (by simp))
    have h15 : kind.val ≠ 15 := fun e => hnmx (kind_eq e _ MX_val)
    have hkn : ¬ ((2 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 ∨ kind.val = 14 ∨ kind.val = 15) := by
      omega
    rw [canon_id _ _ hkn hfx, canon_id _ _ hkn hfy] at hcan
    subst hcan
    exact same_octets_eq_false x y a alen b blen hax hay hlx hly hsame

end DnsResponderLookupSets
