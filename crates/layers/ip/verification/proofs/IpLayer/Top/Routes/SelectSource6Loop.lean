import IpLayer.Top.Routes.Lookup4Loop
import IpLayer.Lemmas.SpecFields.Routing

/-! # RFC 6724 IPv6 source selection (Rules 1, 2, 3, 6, 8)

`select_source6_avoiding_rfc`: `routes::select_source6_avoiding` chooses, over the first `len`
held addresses, one no valid candidate is strictly preferred over, each candidate deprecated
exactly when it is in the list of deprecated addresses (`listed6_eq`). `select_source6_rfc`:
`routes::select_source6`, with none deprecated. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerRoutes

/-- A held address as a candidate source, deprecated when it is in `dl`. -/
def candOf (dl : List U128) (c : Cidr6) : Ip6Candidate := toCand6D (decide (c.address ∈ dl)) c

private theorem spec_ok_exists {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- `routes::listed6`'s loop from place `k`: whether `address` is in the list from `k` on. -/
private theorem listed6_loop_eq (list : Slice U128) (address : U128) :
    ∀ (n : Nat) (k : Usize), list.length - k.val ≤ n →
      routes.listed6_loop list address k = ok (decide (address ∈ list.val.drop k.val)) := by
  intro n
  induction n with
  | zero =>
    intro k hn
    rw [routes.listed6_loop]
    have hge : ¬ k < Slice.len list := by scalar_tac
    simp only [hge, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp only [Slice.length] at hn; omega)]
    simp
  | succ n ih =>
    intro k hn
    rw [routes.listed6_loop]
    by_cases hlt : k < Slice.len list
    · simp only [hlt, ↓reduceIte]
      have hk : k.val < list.length := by scalar_tac
      obtain ⟨x, hx, hxv⟩ := spec_ok_exists (Slice.index_usize_spec list k hk)
      rw [hx, bind_ok]
      have hd : list.val.drop k.val = list.val[k.val] :: list.val.drop (k.val + 1) :=
        List.drop_eq_getElem_cons hk
      by_cases he : x = address
      · simp only [he, ↓reduceIte]
        subst hxv
        have hin : address ∈ list.val.drop k.val := by rw [hd, he]; exact List.mem_cons_self
        simp [hin]
      · simp only [he, ↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := spec_ok_exists (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hk1, bind_ok, ih k1 (by scalar_tac)]
        have hne : address ≠ list.val[k.val] := fun h => he (by rw [hxv, h])
        have hk1' : k1.val = k.val + 1 := by scalar_tac
        have hiff : address ∈ list.val.drop (k.val + 1) ↔ address ∈ list.val.drop k.val := by
          rw [hd, List.mem_cons]; exact ⟨Or.inr, fun h => h.resolve_left hne⟩
        simp only [hk1', hiff]
    · simp only [hlt, ↓reduceIte]
      rw [List.drop_eq_nil_of_le (by scalar_tac)]
      simp

/-- `routes::listed6` answers whether `address` is in the list. -/
theorem listed6_eq (list : Slice U128) (address : U128) :
    routes.listed6 list address = ok (decide (address ∈ list.val)) := by
  unfold routes.listed6
  rw [listed6_loop_eq list address list.length 0#usize (by simp)]
  rfl

private def Sel6Inv (cs : List Ip6Candidate) (dst : BitVec 128)
    (found : Bool) (bestAddr : U128) (bestPref : U8) (bestDep : Bool) : Prop :=
  (found = false → ∀ c ∈ cs, ¬ rfc6724CandidateValid6 c) ∧
  (found = true →
    let best : Ip6Candidate := ⟨bestAddr.bv, bestPref.val, bestDep⟩
    best ∈ cs ∧ rfc6724CandidateValid6 best ∧
    ∀ c ∈ cs, rfc6724CandidateValid6 c → ¬ Rfc6724Prefer6 c best dst)

private theorem select_source6_loop_spec (s : Slice Cidr6) (dl : Slice U128) (dst : U128)
    (lim : Usize) (hlim : lim.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (found : Bool) (ba : U128) (bp : U8) (bd : Bool),
      lim.val - k.val ≤ n →
      k.val ≤ lim.val →
      Sel6Inv ((s.val.take k.val).map (candOf dl.val)) dst.bv found ba bp bd →
      routes.select_source6_avoiding_loop s dl dst lim found ba bp bd k ⦃ p =>
        Rfc6724SourceSelect6 ((s.val.take lim.val).map (candOf dl.val)) dst.bv
          (if p.1 then some p.2.bv else none) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k found ba bp bd hn hkle hinv
    rw [routes.select_source6_avoiding_loop]
    have hge : ¬ k < lim := by scalar_tac
    have hkeq : k.val = lim.val := by omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [← hkeq]
    cases found with
    | false => exact hinv.1 rfl
    | true =>
      obtain ⟨hmem, hval, hmax⟩ := hinv.2 rfl
      exact Rfc6724SourceSelect6Best.spec (s := ⟨ba.bv, bp.val, bd⟩)
          { mem := hmem, valid := hval, address_eq := rfl, most_preferred := hmax }
  | succ n ih =>
    intro k found ba bp bd hn hkle hinv
    rw [routes.select_source6_avoiding_loop]
    by_cases hlt : k < lim
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < lim.val := by scalar_tac
      have hks : k.val < s.length := by omega
      step with Slice.index_usize_spec s k hks as ⟨cand, hcand⟩
      step as ⟨sh, hsh⟩
      have hshv : sh.val = cand.address.val / 2 ^ 120 := by rw [hsh, Nat.shiftRight_eq_div_pow]
      have hval_iff : ((cand.address != 0#u128) && (sh != 255#u128)) = true ↔
          rfc6724CandidateValid6 (candOf dl.val cand) := by
        simp only [Bool.and_eq_true, bne_iff_ne, rfc6724CandidateValid6, candOf, toCand6D]
        have hbv : cand.address.bv.toNat = cand.address.val := rfl
        rw [hbv]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun e => h1 (UScalar.eq_of_val_eq (by show cand.address.bv.toNat = (0#128).toNat; rw [e])),
                 fun e => h2 (UScalar.eq_of_val_eq (by rw [hshv, e]; rfl))⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun e => h1 (by rw [e]; rfl),
                 fun e => h2 (by rw [← hshv, e]; rfl)⟩
      have htake_succ : (s.val.take (k.val + 1)).map (candOf dl.val) =
          (s.val.take k.val).map (candOf dl.val) ++ [candOf dl.val cand] := by
        rw [List.take_succ_eq_append_getElem (by simpa [Slice.length] using hks),
          List.map_append, List.map_singleton, ← hcand]
      have hcd : candOf dl.val cand =
          ⟨cand.address.bv, cand.«prefix».val, decide (cand.address ∈ dl.val)⟩ := rfl
      have hstep :
          (if (cand.address != 0#u128) && (sh != 255#u128) then do
            let cand_deprecated ← routes.listed6 dl cand.address
            if found then do
              let b ← routes.prefer6_avoiding cand cand_deprecated
                { address := ba, «prefix» := bp } bd dst
              let (i5, i6, b1) ← if b then ok (cand.address, cand.prefix, cand_deprecated)
                else ok (ba, bp, bd)
              ok (found, i5, i6, b1)
            else ok (true, cand.address, cand.prefix, cand_deprecated)
           else ok (found, ba, bp, bd)) ⦃ st =>
            Sel6Inv ((s.val.take (k.val + 1)).map (candOf dl.val)) dst.bv st.1 st.2.1 st.2.2.1
              st.2.2.2 ⦄ := by
        by_cases hv : ((cand.address != 0#u128) && (sh != 255#u128)) = true
        · have hcv := hval_iff.mp hv
          simp only [hv, ↓reduceIte, listed6_eq, bind_ok]
          cases found with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Sel6Inv, htake_succ]
            refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨by simp [hcd], by rw [← hcd]; exact hcv, ?_⟩⟩
            intro c hc hcv'
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact absurd hcv' (hinv.1 rfl c hprev)
            · rw [← hcd]; exact prefer6_irrefl _ _
          | true =>
            simp only [↓reduceIte]
            step with prefer6_avoiding_spec cand (decide (cand.address ∈ dl.val))
              { address := ba, «prefix» := bp } bd dst as ⟨b, hb⟩
            obtain ⟨hmem0, hval0, hmax0⟩ := hinv.2 rfl
            by_cases hbt : b = true
            · have hpref : Rfc6724Prefer6 (candOf dl.val cand) ⟨ba.bv, bp.val, bd⟩ dst.bv :=
                hcd ▸ hb.mp hbt
              simp only [hbt, ↓reduceIte, bind_ok]
              change ok (true, cand.address, cand.«prefix», decide (cand.address ∈ dl.val)) ⦃ _ ⦄
              rw [WP.spec_ok]
              simp only [Sel6Inv, htake_succ]
              refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨by simp [hcd], by rw [← hcd]; exact hcv, ?_⟩⟩
              intro c hc hcv'
              simp only [List.mem_append, List.mem_singleton] at hc
              rw [← hcd]
              rcases hc with hprev | rfl
              · intro hcp
                exact hmax0 c hprev hcv' (prefer6_trans hcp hpref)
              · exact prefer6_irrefl _ _
            · have hnpref : ¬ Rfc6724Prefer6 (candOf dl.val cand) ⟨ba.bv, bp.val, bd⟩ dst.bv :=
                fun h => hbt (hb.mpr (hcd ▸ h))
              simp only [hbt, Bool.false_eq_true, ↓reduceIte, bind_ok]
              change ok (true, ba, bp, bd) ⦃ _ ⦄
              rw [WP.spec_ok]
              simp only [Sel6Inv, htake_succ]
              refine ⟨fun h => Bool.noConfusion h,
                fun _ => ⟨List.mem_append_left _ hmem0, hval0, ?_⟩⟩
              intro c hc hcv'
              simp only [List.mem_append, List.mem_singleton] at hc
              rcases hc with hprev | rfl
              · exact hmax0 c hprev hcv'
              · exact hnpref
        · have hncv : ¬ rfc6724CandidateValid6 (candOf dl.val cand) := fun h => hv (hval_iff.mpr h)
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
      step with hstep as ⟨f1, ba1, bp1, bd1, hst⟩
      step as ⟨k1, hk1⟩
      have hinv1 : Sel6Inv ((s.val.take k1.val).map (candOf dl.val)) dst.bv f1 ba1 bp1 bd1 := by
        rw [hk1]; exact hst
      exact ih k1 f1 ba1 bp1 bd1 (by omega) (by omega) hinv1
    · have hkeq : k.val = lim.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [← hkeq]
      cases found with
      | false => exact hinv.1 rfl
      | true =>
        obtain ⟨hmem, hval, hmax⟩ := hinv.2 rfl
        exact Rfc6724SourceSelect6Best.spec (s := ⟨ba.bv, bp.val, bd⟩)
          { mem := hmem, valid := hval, address_eq := rfl, most_preferred := hmax }

/-- RFC 6724 §5 (Rules 1, 2, 3, 6, 8): `routes.select_source6_avoiding` selects a maximal valid
IPv6 source address for `destination` among the first `len` held addresses, each deprecated
exactly when it is in `dl`, or `none` when no valid candidate exists. -/
theorem select_source6_avoiding_rfc (s : Slice Cidr6) (len : Usize) (dl : Slice U128) (dst : U128) :
    ∃ res, routes.select_source6_avoiding s len dl dst = ok res ∧
      Rfc6724SourceSelect6 ((s.val.take len.val).map (candOf dl.val)) dst.bv (res.map UScalar.bv) := by
  have hspec : routes.select_source6_avoiding s len dl dst ⦃ res =>
      Rfc6724SourceSelect6 ((s.val.take len.val).map (candOf dl.val)) dst.bv (res.map UScalar.bv) ⦄ := by
    unfold routes.select_source6_avoiding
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
    have hinit : Sel6Inv ((s.val.take (0#usize).val).map (candOf dl.val)) dst.bv false 0#u128 0#u8 false := by
      simp [Sel6Inv]
    have hlim'_le : lim'.val ≤ s.length := by rw [hlim']; exact hlim_le
    step with select_source6_loop_spec s dl dst lim' hlim'_le lim'.val 0#usize false 0#u128 0#u8 false
      (by simp) (by simp) hinit as ⟨pf, pa, hp⟩
    rw [hlim', htake_eq] at hp
    cases pf with
    | false => simpa [WP.spec_ok] using hp
    | true => simpa [WP.spec_ok] using hp
  exact ok_of_spec hspec

/-- RFC 6724 §5 (Rules 1, 2, 6, 8): `routes.select_source6` selects a maximal valid
IPv6 source address for `destination`, or `none` when no valid candidate exists; none of the
addresses is deprecated. -/
theorem select_source6_rfc (s : Slice Cidr6) (len : Usize) (dst : U128) :
    ∃ res, routes.select_source6 s len dst = ok res ∧
      Rfc6724SourceSelect6
        ((s.val.take len.val).map (fun c => ⟨c.address.bv, c.«prefix».val, false⟩))
        dst.bv (res.map UScalar.bv) := by
  obtain ⟨res, hrun, hsel⟩ := select_source6_avoiding_rfc s len
    (Array.to_slice (Std.Array.empty U128)) dst
  refine ⟨res, ?_, ?_⟩
  · unfold routes.select_source6
    simp only [lift, bind_ok]
    exact hrun
  · have hnil : (Array.to_slice (Std.Array.empty U128)).val = [] := rfl
    have hc : candOf (Array.to_slice (Std.Array.empty U128)).val =
        (fun c : Cidr6 => (⟨c.address.bv, c.«prefix».val, false⟩ : Ip6Candidate)) := by
      funext c; rw [hnil]; rfl
    rw [← hc]
    exact hsel

end IpLayerRoutes
