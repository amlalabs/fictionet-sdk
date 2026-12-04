import DnsEngine.Lemmas.Responder.Lookup.Sets.Base

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupSets
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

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

structure FmtKind (T C : Nat) : Prop where
  ns : Dns.rdataFormat T C = .ns → T = 2
  md : Dns.rdataFormat T C = .md → T = 3
  mf : Dns.rdataFormat T C = .mf → T = 4
  mb : Dns.rdataFormat T C = .mb → T = 7
  mx : Dns.rdataFormat T C = .mx → T = 15

theorem fmt_kind (T C : Nat) : FmtKind T C := {
  ns := fmt_kind_one T C 2 .ns (by simp),
  md := fmt_kind_one T C 3 .md (by simp),
  mf := fmt_kind_one T C 4 .mf (by simp),
  mb := fmt_kind_one T C 7 .mb (by simp),
  mx := fmt_kind_one T C 15 .mx (by simp) }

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
  have htype := hr.type_eq; have hdend := hr.data_end; have hdat := hr.data_at
  have hdle := hr.data_le; have hfits := hr.rdata_fits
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
    have hT := (fmt_kind _ _).ns hfm
    have hK : r.kind = responder.store.NS := kind_eq (by rw [← htype, hT]) responder.store.NS hNS
    unfold responder.resolve.target
    exact ⟨r.data.start, by simp [hK], hfits, hdat⟩
  · rename_i p n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).mx hfm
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
    have hT := (fmt_kind _ _).mb hfm
    have hK : r.kind = 7#u16 := kind_eq (by rw [← htype, hT]) 7#u16 (by simp)
    have h1 := kind_ne (by rw [← htype, hT]) responder.store.NS 2 hNS (by omega)
    unfold responder.resolve.target
    exact ⟨r.data.start, by simp [h1, eq_true hK], hfits, hdat⟩
  · rename_i n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).md hfm
    have hK : r.kind = 3#u16 := kind_eq (by rw [← htype, hT]) 3#u16 (by simp)
    have h1 := kind_ne (by rw [← htype, hT]) responder.store.NS 2 hNS (by omega)
    unfold responder.resolve.target
    exact ⟨r.data.start, by simp [h1, eq_true hK], hfits, hdat⟩
  · rename_i n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).mf hfm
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
            obtain ⟨L0, hb0, _, _hr10⟩ := hI.rows; obtain ⟨ho0, -⟩ := _hr10
            have _hadd := DnsResponderLookupNegative.add_ainv MI hlaw hI part hph hp1 i .Own []
              hi (fun a l h => by cases h) (addrRow_of_test MI hlaw hI.good part i hi hrow hcond) h1
            have hm1 := _hadd.moves; have hadd := _hadd.on_ok
            obtain ⟨-, -, -, hadd'⟩ := add_built MI hlaw hI.good rp L0 part i .Own [] hi hb0 (open_mono ho0 hph)
              (fun a l h => by cases h) h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
              obtain ⟨_, y, _, _hr9⟩ := hadd' _ (branch_cont hcf); obtain ⟨hbL, -, -⟩ := _hr9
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
  obtain ⟨st', rows', _hba⟩ := hb
  have hst' := _hba.stage_ref; have hrows' := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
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
      obtain ⟨L0, hb0, _, _hr8⟩ := hI.rows; obtain ⟨-, hLA⟩ := _hr8
      obtain ⟨⟨-, hLN, -⟩, -⟩ := hP L0 hb0
      obtain ⟨st, rows, _hba⟩ := id hb0; have hst := _hba.stage_ref; have hrows := _hba.sections_ref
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
          have _hs6 := hflat; have htype := _hs6.type_eq; have hnat := _hs6.name_at
          have hxv := _hs6.name_valid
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
  obtain ⟨L0, hb0, _, _hr5⟩ := hI.rows; obtain ⟨-, hLA⟩ := _hr5
  have hA0 : L0.an.length = rp.answers.val := by
    obtain ⟨_, _, _hba⟩ := hb0; exact _hba.answers_len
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
  obtain ⟨L0, hb0, _, _hr3⟩ := hI.rows; obtain ⟨-, hLA⟩ := _hr3
  obtain ⟨_, _, _hba⟩ := id hb0; have hA := _hba.answers_len; have hN := _hba.authorities_len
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
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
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
