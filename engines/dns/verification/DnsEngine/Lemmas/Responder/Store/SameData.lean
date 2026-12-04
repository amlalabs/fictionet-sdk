import DnsEngine.Lemmas.Responder.Store.Push

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

private theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-! ## RDATA comparison (`same_data`), read in place

Moved here from `DnsResponderLookupExact` and `DnsResponderLookupSets`,
names and statements unchanged, so that `add_record`'s `held` check can
say no copy of the new RR is in the zone (`StoreGood.nodup`). -/

namespace DnsResponderLookupExact

open DnsResponderStore

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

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
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns])
  · exact key .md .md (fun _ => rfl) (fun _ => rfl) (one .md .md (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md])
  · exact key .mf .mf (fun _ => rfl) (fun _ => rfl) (one .mf .mf (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf])
  · exact key .cname .cname (fun _ => rfl) (fun _ => rfl) (one .cname .cname (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by unfold Dns.rdataFormat; simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname])
  · exact key .mb .mb (fun _ => rfl) (fun _ => rfl) (one .mb .mb (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb])
  · exact key .mg .mg (fun _ => rfl) (fun _ => rfl) (one .mg .mg (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg])
  · exact key .mr .mr (fun _ => rfl) (fun _ => rfl) (one .mr .mr (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg,
        Dns.RRType.mr])
  · exact key .ptr .ptr (fun _ => rfl) (fun _ => rfl) (one .ptr .ptr (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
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
  unfold zones.name_end
  exact name_end_loop_flat x n a hv.1 h hm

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

theorem soa_shape {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 6 c) r) :
    ∃ mn rn s1 s2 s3 s4 s5, r = .soa mn rn s1 s2 s3 s4 s5 ∧ mn.Valid ∧ rn.Valid := by
  rw [rdataFormat_soa] at h
  cases r <;> simp only [Dns.Wire.RData.Fits] at h
  all_goals first
    | exact ⟨_, _, _, ⟨_, _, _, ⟨_, rfl, h⟩⟩⟩
    | (obtain ⟨-, hl, -⟩ := h; simp [Dns.Wire.ExtLayout] at hl)

theorem minfo_shape {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 14 c) r) :
    ∃ m1 m2, r = .minfo m1 m2 ∧ m1.Valid ∧ m2.Valid := by
  rw [rdataFormat_minfo] at h
  cases r <;> simp only [Dns.Wire.RData.Fits] at h
  all_goals first
    | exact ⟨_, _, rfl, h⟩
    | (obtain ⟨-, hl, -⟩ := h; simp [Dns.Wire.ExtLayout] at hl)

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
  obtain ⟨n1, c1, t1, _hr9⟩ := h1; obtain ⟨v1, d1⟩ := _hr9
  obtain ⟨n2, c2, t2, _hr8⟩ := h2; obtain ⟨v2, d2⟩ := _hr8
  exact ⟨eqv_trans n1 n2, c1.trans c2, t1.trans t2, ⟨v1.trans v2, fun ht => (d1 ht).trans (d2 (t1 ▸ ht))⟩⟩

theorem sameRR_trans {a b c : Dns.RR} (h1 : Dns.SameRR a b) (h2 : Dns.SameRR b c) : Dns.SameRR a c :=
  ⟨sameRRSet_trans h1.1 h2.1, h1.2.trans h2.2⟩

theorem sameRR_symm {a b : Dns.RR} (h : Dns.SameRR a b) : Dns.SameRR b a :=
  ⟨sameRRSet_symm h.1, h.2.symm⟩

theorem MX_val : responder.store.MX.val = 15 := by unfold responder.store.MX; rfl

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
        have := add_val hi5; simp at this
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
        obtain ⟨mn, rn, s1, _hr6⟩ := soa_shape hfx; obtain ⟨s2, s3, s4, _hr7⟩ := _hr6
        obtain ⟨s5, rfl, hmn, hrn⟩ := _hr7
        obtain ⟨mn', rn', t1, _hr4⟩ := soa_shape hfy; obtain ⟨t2, t3, t4, _hr5⟩ := _hr4
        obtain ⟨t5, rfl, hmn', hrn'⟩ := _hr5
        simp only [Dns.RData.canon, Dns.RData.soa.injEq] at hcan
        obtain ⟨hcm, hrm, rfl, _hr3⟩ := hcan; obtain ⟨rfl, rfl, rfl, rfl⟩ := _hr3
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
        obtain ⟨m1, m2, rfl, _hr2⟩ := minfo_shape hfx; obtain ⟨hm1, hm2⟩ := _hr2
        obtain ⟨m1', m2', rfl, _hr1⟩ := minfo_shape hfy; obtain ⟨hm1', hm2'⟩ := _hr1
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

end DnsResponderLookupSets
