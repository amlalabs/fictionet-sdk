import IpLayer.Top.Routes.Lookup4Loop
import IpLayer.Lemmas.SpecFields.Routing

/-! # Static CIDR Routing (LPM + Expiry), `any_ip`, and RFC 6724 Source Selection

This file: `Sel6Inv`, `select_source6_loop_spec`, `select_source6_rfc`, `toCand4`, `Sel4Inv`, `select_source4_loop_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerRoutes

private def Sel6Inv (cs : List Ip6Candidate) (dst : BitVec 128)
    (found : Bool) (bestAddr : U128) (bestPref : U8) : Prop :=
  (found = false → ∀ c ∈ cs, ¬ rfc6724CandidateValid6 c) ∧
  (found = true →
    let best : Ip6Candidate := ⟨bestAddr.bv, bestPref.val⟩
    best ∈ cs ∧ rfc6724CandidateValid6 best ∧
    ∀ c ∈ cs, rfc6724CandidateValid6 c → ¬ Rfc6724Prefer6 c best dst)

private theorem select_source6_loop_spec (s : Slice Cidr6) (dst : U128)
    (lim : Usize) (hlim : lim.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (found : Bool) (ba : U128) (bp : U8),
      lim.val - k.val ≤ n →
      k.val ≤ lim.val →
      Sel6Inv ((s.val.take k.val).map toCand6) dst.bv found ba bp →
      routes.select_source6_loop s dst lim found ba bp k ⦃ p =>
        Rfc6724SourceSelect6 ((s.val.take lim.val).map toCand6) dst.bv
          (if p.1 then some p.2.bv else none) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k found ba bp hn hkle hinv
    rw [routes.select_source6_loop]
    have hge : ¬ k < lim := by scalar_tac
    have hkeq : k.val = lim.val := by omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [← hkeq]
    cases found with
    | false => exact hinv.1 rfl
    | true =>
      obtain ⟨hmem, hval, hmax⟩ := hinv.2 rfl
      exact Rfc6724SourceSelect6Best.spec (s := ⟨ba.bv, bp.val⟩)
          { mem := hmem, valid := hval, address_eq := rfl, most_preferred := hmax }
  | succ n ih =>
    intro k found ba bp hn hkle hinv
    rw [routes.select_source6_loop]
    by_cases hlt : k < lim
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < lim.val := by scalar_tac
      have hks : k.val < s.length := by omega
      step with Slice.index_usize_spec s k hks as ⟨cand, hcand⟩
      step as ⟨sh, hsh⟩
      have hshv : sh.val = cand.address.val / 2 ^ 120 := by rw [hsh, Nat.shiftRight_eq_div_pow]
      have hval_iff : ((cand.address != 0#u128) && (sh != 255#u128)) = true ↔
          rfc6724CandidateValid6 (toCand6 cand) := by
        simp only [Bool.and_eq_true, bne_iff_ne, rfc6724CandidateValid6, toCand6]
        have hbv : cand.address.bv.toNat = cand.address.val := rfl
        rw [hbv]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun e => h1 (UScalar.eq_of_val_eq (by show cand.address.bv.toNat = (0#128).toNat; rw [e])),
                 fun e => h2 (UScalar.eq_of_val_eq (by rw [hshv, e]; rfl))⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun e => h1 (by rw [e]; rfl),
                 fun e => h2 (by rw [← hshv, e]; rfl)⟩
      have htake_succ : (s.val.take (k.val + 1)).map toCand6 =
          (s.val.take k.val).map toCand6 ++ [toCand6 cand] := by
        rw [List.take_succ_eq_append_getElem (by simpa [Slice.length] using hks),
          List.map_append, List.map_singleton, ← hcand]
      have hstep :
          (if (cand.address != 0#u128) && (sh != 255#u128) then
            if found then do
              let b ← routes.prefer6 cand { address := ba, «prefix» := bp } dst
              let (i5, i6) ← if b then ok (cand.address, cand.prefix) else ok (ba, bp)
              ok (found, i5, i6)
            else ok (true, cand.address, cand.prefix)
           else ok (found, ba, bp)) ⦃ st =>
            Sel6Inv ((s.val.take (k.val + 1)).map toCand6) dst.bv st.1 st.2.1 st.2.2 ⦄ := by
        by_cases hv : ((cand.address != 0#u128) && (sh != 255#u128)) = true
        · have hcv := hval_iff.mp hv
          simp only [hv, ↓reduceIte]
          cases found with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Sel6Inv, htake_succ]
            refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨by simp [toCand6], hcv, ?_⟩⟩
            intro c hc hcv'
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact absurd hcv' (hinv.1 rfl c hprev)
            · exact prefer6_irrefl _ _
          | true =>
            simp only [↓reduceIte]
            step with prefer6_spec cand { address := ba, «prefix» := bp } dst as ⟨b, hb⟩
            obtain ⟨hmem0, hval0, hmax0⟩ := hinv.2 rfl
            by_cases hbt : b = true
            · have hpref : Rfc6724Prefer6 (toCand6 cand) ⟨ba.bv, bp.val⟩ dst.bv := hb.mp hbt
              simp only [hbt, ↓reduceIte, bind_ok]
              change ok (true, cand.address, cand.«prefix») ⦃ _ ⦄
              rw [WP.spec_ok]
              simp only [Sel6Inv, htake_succ]
              refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨by simp [toCand6], hcv, ?_⟩⟩
              intro c hc hcv'
              simp only [List.mem_append, List.mem_singleton] at hc
              rcases hc with hprev | rfl
              · intro hcp
                exact hmax0 c hprev hcv' (prefer6_trans hcp hpref)
              · exact prefer6_irrefl _ _
            · have hnpref : ¬ Rfc6724Prefer6 (toCand6 cand) ⟨ba.bv, bp.val⟩ dst.bv :=
                fun h => hbt (hb.mpr h)
              simp only [hbt, Bool.false_eq_true, ↓reduceIte, bind_ok]
              change ok (true, ba, bp) ⦃ _ ⦄
              rw [WP.spec_ok]
              simp only [Sel6Inv, htake_succ]
              refine ⟨fun h => Bool.noConfusion h,
                fun _ => ⟨List.mem_append_left _ hmem0, hval0, ?_⟩⟩
              intro c hc hcv'
              simp only [List.mem_append, List.mem_singleton] at hc
              rcases hc with hprev | rfl
              · exact hmax0 c hprev hcv'
              · exact hnpref
        · have hncv : ¬ rfc6724CandidateValid6 (toCand6 cand) := fun h => hv (hval_iff.mpr h)
          simp only [hv, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Sel6Inv, htake_succ]
          refine ⟨fun hf c hc => ?_, fun ht => ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact hinv.1 hf c hprev
            · exact hncv
          · obtain ⟨hmem0, hval0, hmax0⟩ := hinv.2 ht
            refine ⟨List.mem_append_left _ hmem0, hval0, ?_⟩
            intro c hc hcv'
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact hmax0 c hprev hcv'
            · exact absurd hcv' hncv
      step with hstep as ⟨f1, ba1, bp1, hst⟩
      step as ⟨k1, hk1⟩
      have hinv1 : Sel6Inv ((s.val.take k1.val).map toCand6) dst.bv f1 ba1 bp1 := by
        rw [hk1]; exact hst
      exact ih k1 f1 ba1 bp1 (by omega) (by omega) hinv1
    · have hkeq : k.val = lim.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [← hkeq]
      cases found with
      | false => exact hinv.1 rfl
      | true =>
        obtain ⟨hmem, hval, hmax⟩ := hinv.2 rfl
        exact Rfc6724SourceSelect6Best.spec (s := ⟨ba.bv, bp.val⟩)
          { mem := hmem, valid := hval, address_eq := rfl, most_preferred := hmax }

/-- RFC 6724 §5 (Rules 1, 2, 8): `routes.select_source6` selects a maximal valid
IPv6 source address for `destination`, or `none` when no valid candidate exists. -/
theorem select_source6_rfc (s : Slice Cidr6) (len : Usize) (dst : U128) :
    ∃ res, routes.select_source6 s len dst = ok res ∧
      Rfc6724SourceSelect6
        ((s.val.take len.val).map (fun c => ⟨c.address.bv, c.«prefix».val⟩))
        dst.bv (res.map UScalar.bv) := by
  have hspec : routes.select_source6 s len dst ⦃ res =>
      Rfc6724SourceSelect6 ((s.val.take len.val).map toCand6) dst.bv (res.map UScalar.bv) ⦄ := by
    unfold routes.select_source6
    dsimp only
    let lim : Usize := if len < Slice.len s then len else Slice.len s
    have hlim_le : lim.val ≤ s.length := by
      dsimp only [lim]; split_ifs with h <;> [scalar_tac; exact le_refl _]
    have htake_eq : s.val.take lim.val = s.val.take len.val := by
      dsimp only [lim]
      split_ifs with h
      · rfl
      · have hge : s.val.length ≤ len.val := by
          have : s.length ≤ len.val := by scalar_tac
          simpa [Slice.length] using this
        show s.val.take s.val.length = s.val.take len.val
        rw [List.take_length, List.take_of_length_le hge]
    have hlim_step : (if len < Slice.len s then ok len else ok (Slice.len s)) ⦃ r => r = lim ⦄ := by
      dsimp only [lim]; split_ifs <;> simp [WP.spec_ok]
    step with hlim_step as ⟨lim', hlim'⟩
    have hinit : Sel6Inv ((s.val.take (0#usize).val).map toCand6) dst.bv false 0#u128 0#u8 := by
      simp [Sel6Inv]
    have hlim'_le : lim'.val ≤ s.length := by rw [hlim']; exact hlim_le
    step with select_source6_loop_spec s dst lim' hlim'_le lim'.val 0#usize false 0#u128 0#u8
      (by simp) (by simp) hinit as ⟨pf, pa, hp⟩
    rw [hlim', htake_eq] at hp
    cases pf with
    | false => simpa [WP.spec_ok] using hp
    | true => simpa [WP.spec_ok] using hp
  exact ok_of_spec hspec

/-! ## Multi-homed IPv4 Source Selection (RFC 1122 §3.3.4.2) -/

private def toCand4 (c : Cidr4) : Ip4Candidate := ⟨c.address.bv, c.«prefix».val⟩

/-- The longest-prefix match `c` the `select_source4` loop has found so far, by name. -/
private structure Sel4Best (cs : List Ip4Candidate) (dst : BitVec 32) (bp : U8) (ba : U32)
    (c : Ip4Candidate) : Prop where
  mem : c ∈ cs
  prefix_matches : ip4PrefixMatches dst c
  address_eq : c.address = ba.bv
  prefix_len_eq : c.prefixLen = bp.val
  longest : ∀ c' ∈ cs, ip4PrefixMatches dst c' → c'.prefixLen ≤ bp.val

/-- The loop of `select_source4` after the candidates `cs`: none valid is the destination, `fa` is the first
valid one (`fv`), and `ba` the longest-prefix match with prefix `bp` (`m`). -/
private structure Sel4Inv (cs : List Ip4Candidate) (dst : BitVec 32)
    (fv : Bool) (fa : U32) (m : Bool) (bp : U8) (ba : U32) : Prop where
  not_dst : ∀ c ∈ cs, validUnicast4 c.address → c.address ≠ dst
  none_valid : fv = false → ∀ c ∈ cs, ¬ validUnicast4 c.address
  first_valid : fv = true → ∃ c ∈ cs, validUnicast4 c.address ∧ c.address = fa.bv
  none_match : m = false → ∀ c ∈ cs, ¬ ip4PrefixMatches dst c
  best_match : m = true → ∃ c, Sel4Best cs dst bp ba c

private theorem select_source4_loop_spec (s : Slice Cidr4) (dst : U32)
    (lim : Usize) (hlim : lim.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (fv : Bool) (fa : U32) (m : Bool) (bp : U8) (ba : U32),
      lim.val - k.val ≤ n →
      k.val ≤ lim.val →
      Sel4Inv ((s.val.take k.val).map toCand4) dst.bv fv fa m bp ba →
      routes.select_source4_loop s dst lim fv fa m bp ba k ⦃ res =>
        SourceSelect4 ((s.val.take lim.val).map toCand4) dst.bv (res.map UScalar.bv) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k fv fa m bp ba hn hkle hinv
    rw [routes.select_source4_loop]
    have hge : ¬ k < lim := by scalar_tac
    have hkeq : k.val = lim.val := by omega
    simp only [hge, ↓reduceIte]
    rw [← hkeq]
    have hnoeq := hinv.not_dst
    have hfv0 := hinv.none_valid
    have hfv1 := hinv.first_valid
    have hm0 := hinv.none_match
    have hm1 := hinv.best_match
    cases m with
    | true =>
      simp only [↓reduceIte, WP.spec_ok, SourceSelect4]
      obtain ⟨c, hbest⟩ := hm1 rfl
      refine ⟨⟨c, hbest.mem, hbest.prefix_matches.1, hbest.address_eq⟩,
        fun ⟨c', hc', hcv', hceq⟩ => absurd hceq (hnoeq c' hc' hcv'),
        fun _ _ => SourceSelect4Best.spec (s := c)
            { mem := hbest.mem, prefix_matches := hbest.prefix_matches,
              address_eq := hbest.address_eq,
              longest := fun c' hc' hm' => by rw [hbest.prefix_len_eq]; exact hbest.longest c' hc' hm' }⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases fv with
      | true =>
        simp only [↓reduceIte, WP.spec_ok, SourceSelect4]
        obtain ⟨c, hc, hcv, hca⟩ := hfv1 rfl
        refine ⟨⟨c, hc, hcv, hca⟩,
          fun ⟨c', hc', hcv', hceq⟩ => absurd hceq (hnoeq c' hc' hcv'),
          fun _ ⟨c', hc', hm'⟩ => absurd hm' (hm0 rfl c' hc')⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, SourceSelect4]
        exact hfv0 rfl
  | succ n ih =>
    intro k fv fa m bp ba hn hkle hinv
    rw [routes.select_source4_loop]
    by_cases hlt : k < lim
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < lim.val := by scalar_tac
      have hks : k.val < s.length := by omega
      step with Slice.index_usize_spec s k hks as ⟨cand, hcand⟩
      have htake_succ : (s.val.take (k.val + 1)).map toCand4 =
          (s.val.take k.val).map toCand4 ++ [toCand4 cand] := by
        rw [List.take_succ_eq_append_getElem (by simpa [Slice.length] using hks),
          List.map_append, List.map_singleton, ← hcand]
      step with is_unicast4_spec cand.address as ⟨bu, hbu⟩
      by_cases hbut : bu = true
      · have huni : validUnicast4 cand.address.bv := hbu.mp hbut
        simp only [hbut, ↓reduceIte]
        let fv1 : Bool := if fv then fv else true
        let fa1 : U32 := if fv then fa else cand.address
        have hfv_step : (if fv then ok (fv, fa) else ok (true, cand.address)) = ok (fv1, fa1) := by
          dsimp only [fv1, fa1]; split_ifs <;> rfl
        rw [hfv_step, bind_ok]
        by_cases heq : cand.address = dst
        · simp only [heq, ↓reduceIte]
          change ok (some dst) ⦃ _ ⦄
          rw [WP.spec_ok]
          simp only [SourceSelect4]
          have hmem_lim : toCand4 cand ∈ (s.val.take lim.val).map toCand4 := by
            refine List.mem_map.mpr ⟨cand, ?_, rfl⟩
            have : cand = (s.val.take lim.val)[k.val]'(by rw [List.length_take]; simp only [Slice.length] at hlim; omega) := by
              rw [List.getElem_take, hcand]
            rw [this]
            exact List.getElem_mem _
          refine ⟨⟨toCand4 cand, hmem_lim, huni, by simp [toCand4, heq]⟩,
            fun _ => rfl,
            fun hno _ => absurd ⟨toCand4 cand, hmem_lim, huni, by simp [toCand4, heq]⟩ hno⟩
        · simp only [heq, ↓reduceIte]
          have hne_bv : cand.address.bv ≠ dst.bv :=
            fun e => heq (UScalar.eq_of_val_eq (congrArg BitVec.toNat e))
          have hfv1_inv : (fv1 = false → ∀ c ∈ (s.val.take (k.val + 1)).map toCand4, ¬ validUnicast4 c.address) ∧
              (fv1 = true → ∃ c ∈ (s.val.take (k.val + 1)).map toCand4, validUnicast4 c.address ∧ c.address = fa1.bv) := by
            rw [htake_succ]
            cases fv with
            | false =>
              dsimp only [fv1, fa1]
              exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨toCand4 cand, by simp, huni, rfl⟩⟩
            | true =>
              dsimp only [fv1, fa1]
              obtain ⟨c0, hc0, hcv0, hca0⟩ := hinv.first_valid rfl
              exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨c0, List.mem_append_left _ hc0, hcv0, hca0⟩⟩
          have hnoeq1 : ∀ c ∈ (s.val.take (k.val + 1)).map toCand4, validUnicast4 c.address → c.address ≠ dst.bv := by
            rw [htake_succ]
            intro c hc hcv
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact hinv.not_dst c hprev hcv
            · exact hne_bv
          have hm_step :
              (if cand.prefix <= 32#u8 then do
                let mask ← mask4 cand.prefix
                let i ← lift (cand.address &&& mask)
                let i1 ← lift (dst &&& mask)
                if i = i1 then
                  if (¬ m) || (cand.prefix > bp)
                  then ok (true, cand.prefix, cand.address)
                  else ok (m, bp, ba)
                else ok (m, bp, ba)
               else ok (m, bp, ba)) ⦃ st =>
                (st.1 = false → ∀ c ∈ (s.val.take (k.val + 1)).map toCand4, ¬ ip4PrefixMatches dst.bv c) ∧
                (st.1 = true → ∃ c, Sel4Best ((s.val.take (k.val + 1)).map toCand4) dst.bv st.2.1 st.2.2 c) ⦄ := by
            by_cases hle32 : cand.«prefix» <= 32#u8
            · have hplen : cand.«prefix».val ≤ 32 := by scalar_tac
              simp only [hle32, ↓reduceIte]
              step with mask4_bv cand.«prefix» as ⟨mask, hmask⟩
              simp only [lift, bind_ok]
              have hbv1 : (cand.address &&& mask).bv = cand.address.bv &&& cidrMask4 cand.«prefix».val := by
                rw [← hmask]; rfl
              have hbv2 : (dst &&& mask).bv = dst.bv &&& cidrMask4 cand.«prefix».val := by
                rw [← hmask]; rfl
              have heq_iff : (cand.address &&& mask) = (dst &&& mask) ↔
                  (cand.address.bv &&& cidrMask4 cand.«prefix».val) = (dst.bv &&& cidrMask4 cand.«prefix».val) := by
                rw [← hbv1, ← hbv2]
                exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
              by_cases hm : (cand.address &&& mask) = (dst &&& mask)
              · have hcm : ip4PrefixMatches dst.bv (toCand4 cand) := ⟨huni, hplen, heq_iff.mp hm⟩
                simp only [hm, ↓reduceIte]
                by_cases hbetter : ((¬ m) || (cand.«prefix» > bp)) = true
                · simp only [hbetter, ↓reduceIte, WP.spec_ok, htake_succ]
                  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨toCand4 cand,
                      { mem := by simp, prefix_matches := hcm, address_eq := rfl,
                        prefix_len_eq := rfl, longest := ?_ }⟩⟩
                  intro c' hc' hcm'
                  simp only [List.mem_append, List.mem_singleton] at hc'
                  rcases hc' with hprev | rfl
                  · cases m with
                    | false => exact absurd hcm' (hinv.none_match rfl c' hprev)
                    | true =>
                      have hgt : bp.val < cand.«prefix».val := by
                        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbetter
                        rcases hbetter with hnf | hgt'
                        · exact absurd trivial hnf
                        · scalar_tac
                      obtain ⟨_, hbest⟩ := hinv.best_match rfl
                      have := hbest.longest c' hprev hcm'
                      omega
                  · exact le_refl _
                · simp only [hbetter, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, htake_succ]
                  have hmt : m = true := by
                    cases m with
                    | false => simp at hbetter
                    | true => rfl
                  have hle_bp : cand.«prefix».val ≤ bp.val := by
                    subst hmt
                    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbetter
                    scalar_tac
                  refine ⟨fun hf => Bool.noConfusion (hmt.symm.trans hf), fun _ => ?_⟩
                  obtain ⟨c0, hb0⟩ := hinv.best_match hmt
                  refine ⟨c0,
                      { mem := List.mem_append_left _ hb0.mem, prefix_matches := hb0.prefix_matches,
                        address_eq := hb0.address_eq, prefix_len_eq := hb0.prefix_len_eq, longest := ?_ }⟩
                  intro c' hc' hm'
                  simp only [List.mem_append, List.mem_singleton] at hc'
                  rcases hc' with hprev | rfl
                  · exact hb0.longest c' hprev hm'
                  · exact hle_bp
              · have hncm : ¬ ip4PrefixMatches dst.bv (toCand4 cand) :=
                  fun h => hm (heq_iff.mpr h.2.2)
                simp only [hm, ↓reduceIte, WP.spec_ok, htake_succ]
                refine ⟨fun hf c' hc' => ?_, fun ht => ?_⟩
                · simp only [List.mem_append, List.mem_singleton] at hc'
                  rcases hc' with hprev | rfl
                  · exact hinv.none_match hf c' hprev
                  · exact hncm
                · obtain ⟨c0, hb0⟩ := hinv.best_match ht
                  refine ⟨c0,
                      { mem := List.mem_append_left _ hb0.mem, prefix_matches := hb0.prefix_matches,
                        address_eq := hb0.address_eq, prefix_len_eq := hb0.prefix_len_eq, longest := ?_ }⟩
                  intro c' hc' hm'
                  simp only [List.mem_append, List.mem_singleton] at hc'
                  rcases hc' with hprev | rfl
                  · exact hb0.longest c' hprev hm'
                  · exact absurd hm' hncm
            · have hncm : ¬ ip4PrefixMatches dst.bv (toCand4 cand) := by
                intro h; exact hle32 (show cand.«prefix».val ≤ 32 from h.2.1)
              simp only [hle32, ↓reduceIte, WP.spec_ok, htake_succ]
              refine ⟨fun hf c' hc' => ?_, fun ht => ?_⟩
              · simp only [List.mem_append, List.mem_singleton] at hc'
                rcases hc' with hprev | rfl
                · exact hinv.none_match hf c' hprev
                · exact hncm
              · obtain ⟨c0, hb0⟩ := hinv.best_match ht
                refine ⟨c0,
                    { mem := List.mem_append_left _ hb0.mem, prefix_matches := hb0.prefix_matches,
                      address_eq := hb0.address_eq, prefix_len_eq := hb0.prefix_len_eq, longest := ?_ }⟩
                intro c' hc' hm'
                simp only [List.mem_append, List.mem_singleton] at hc'
                rcases hc' with hprev | rfl
                · exact hb0.longest c' hprev hm'
                · exact absurd hm' hncm
          step with hm_step as ⟨m1, bp1, ba1, hst1, hst2⟩
          step as ⟨k1, hk1⟩
          have hinv1 : Sel4Inv ((s.val.take k1.val).map toCand4) dst.bv fv1 fa1 m1 bp1 ba1 := by
            rw [hk1]
            exact {
              not_dst := hnoeq1, none_valid := hfv1_inv.1, first_valid := hfv1_inv.2, none_match := hst1,
              best_match := hst2 }
          exact ih k1 fv1 fa1 m1 bp1 ba1 (by omega) (by omega) hinv1
      · have hnuni : ¬ validUnicast4 cand.address.bv := fun h => hbut (hbu.mpr h)
        simp only [hbut, Bool.false_eq_true, ↓reduceIte]
        step as ⟨k1, hk1⟩
        have hinv1 : Sel4Inv ((s.val.take k1.val).map toCand4) dst.bv fv fa m bp ba := by
          rw [hk1, htake_succ]
          refine { not_dst := ?_, none_valid := ?_, first_valid := ?_, none_match := ?_, best_match := ?_ }
          · intro c hc hcv
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact hinv.not_dst c hprev hcv
            · exact absurd hcv hnuni
          · intro hf c hc
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact hinv.none_valid hf c hprev
            · exact hnuni
          · intro ht
            obtain ⟨c0, hc0, hcv0, hca0⟩ := hinv.first_valid ht
            exact ⟨c0, List.mem_append_left _ hc0, hcv0, hca0⟩
          · intro hf c hc
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact hinv.none_match hf c hprev
            · exact fun h => hnuni h.1
          · intro ht
            obtain ⟨c0, hb0⟩ := hinv.best_match ht
            refine ⟨c0,
                { mem := List.mem_append_left _ hb0.mem, prefix_matches := hb0.prefix_matches,
                  address_eq := hb0.address_eq, prefix_len_eq := hb0.prefix_len_eq, longest := ?_ }⟩
            intro c' hc' hm'
            simp only [List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hprev | rfl
            · exact hb0.longest c' hprev hm'
            · exact absurd hm'.1 hnuni
        exact ih k1 fv fa m bp ba (by omega) (by omega) hinv1
    · have hkeq : k.val = lim.val := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [← hkeq]
      have hnoeq := hinv.not_dst
      have hfv0 := hinv.none_valid
      have hfv1 := hinv.first_valid
      have hm0 := hinv.none_match
      have hm1 := hinv.best_match
      cases m with
      | true =>
        simp only [↓reduceIte, WP.spec_ok, SourceSelect4]
        obtain ⟨c, hbest⟩ := hm1 rfl
        refine ⟨⟨c, hbest.mem, hbest.prefix_matches.1, hbest.address_eq⟩,
          fun ⟨c', hc', hcv', hceq⟩ => absurd hceq (hnoeq c' hc' hcv'),
          fun _ _ => SourceSelect4Best.spec (s := c)
              { mem := hbest.mem, prefix_matches := hbest.prefix_matches,
                address_eq := hbest.address_eq,
                longest := fun c' hc' hm' => by rw [hbest.prefix_len_eq]; exact hbest.longest c' hc' hm' }⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases fv with
        | true =>
          simp only [↓reduceIte, WP.spec_ok, SourceSelect4]
          obtain ⟨c, hc, hcv, hca⟩ := hfv1 rfl
          refine ⟨⟨c, hc, hcv, hca⟩,
            fun ⟨c', hc', hcv', hceq⟩ => absurd hceq (hnoeq c' hc' hcv'),
            fun _ ⟨c', hc', hm'⟩ => absurd hm' (hm0 rfl c' hc')⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, SourceSelect4]
          exact hfv0 rfl

/-- RFC 1122 §3.3.4.2: `routes.select_source4` selects an appropriate IPv4 source
address on a multi-homed host (exact match, else longest matching connected
prefix, else first valid unicast interface address). -/
theorem select_source4_rfc (s : Slice Cidr4) (len : Usize) (dst : U32) :
    ∃ res, routes.select_source4 s len dst = ok res ∧
      SourceSelect4
        ((s.val.take len.val).map (fun c => ⟨c.address.bv, c.«prefix».val⟩))
        dst.bv (res.map UScalar.bv) := by
  have hspec : routes.select_source4 s len dst ⦃ res =>
      SourceSelect4 ((s.val.take len.val).map toCand4) dst.bv (res.map UScalar.bv) ⦄ := by
    unfold routes.select_source4
    dsimp only
    let lim : Usize := if len < Slice.len s then len else Slice.len s
    have hlim_le : lim.val ≤ s.length := by
      dsimp only [lim]; split_ifs with h <;> [scalar_tac; exact le_refl _]
    have htake_eq : s.val.take lim.val = s.val.take len.val := by
      dsimp only [lim]
      split_ifs with h
      · rfl
      · have hge : s.val.length ≤ len.val := by
          have : s.length ≤ len.val := by scalar_tac
          simpa [Slice.length] using this
        show s.val.take s.val.length = s.val.take len.val
        rw [List.take_length, List.take_of_length_le hge]
    have hlim_step : (if len < Slice.len s then ok len else ok (Slice.len s)) ⦃ r => r = lim ⦄ := by
      dsimp only [lim]; split_ifs <;> simp [WP.spec_ok]
    step with hlim_step as ⟨lim', hlim'⟩
    have hinit : Sel4Inv ((s.val.take (0#usize).val).map toCand4) dst.bv false 0#u32 false 0#u8 0#u32 :=
      { not_dst := by simp, none_valid := by simp, first_valid := by simp, none_match := by simp,
        best_match := by simp }
    have hlim'_le : lim'.val ≤ s.length := by rw [hlim']; exact hlim_le
    have hlim'_eq : lim' = lim := hlim'
    rw [← htake_eq, ← hlim'_eq]
    exact select_source4_loop_spec s dst lim' hlim'_le lim'.val 0#usize false 0#u32 false 0#u8 0#u32
      (by simp) (by simp) hinit
  exact ok_of_spec hspec

#print axioms lookup4_rfc
#print axioms lookup6_rfc
#print axioms any_ip_ours4_rfc
#print axioms any_ip_ours6_rfc
#print axioms select_source6_rfc
#print axioms select_source4_rfc

end IpLayerRoutes
