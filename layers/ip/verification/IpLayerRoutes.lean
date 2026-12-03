import FictionetLayerIp
import Ip.Facts.Routing

/-! # Static CIDR Routing (LPM + Expiry), `any_ip`, and RFC 6724 Source Selection

Proves the translated `layers/ip` routing and source-selection functions against
`rfc/ip/IpRoutingSpec.lean` with 0 axioms:
* `lookup4_rfc` (RFC 1812 §5.2.4.3, RFC 4632 §5.1): `routes.lookup4` finds a
  longest-prefix unexpired IPv4 route, or `none` when none matches.
* `lookup6_rfc` (RFC 4632 §5.1): `routes.lookup6` finds a longest-prefix
  unexpired IPv6 route, or `none` when none matches.
* `any_ip_ours4_rfc` (RFC 1122 §3.2.1.3 / §3.3.6): `v4.Host.any_ip_ours4`
  refines `AnyIpAccepts4` (and `v4.Host.addressed4` rejects link-layer
  broadcasts).
* `any_ip_ours6_rfc` (RFC 4291): `v6.Host.any_ip_ours6` refines `AnyIpAccepts6`.
* `select_source6_rfc` (RFC 6724 §§2.2, 3.1, 4, 5): `routes.select_source6`
  refines `Rfc6724SourceSelect6` (Rules 1, 2, and 8).
* `select_source4_rfc` (RFC 1122 §3.3.4.2): `routes.select_source4` refines
  `SourceSelect4` (exact match, longest connected prefix, fallback).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerRoutes

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## Mask and unicast helper lemmas -/

private theorem mask4_bv (p : U8) :
    mask4 p ⦃ r => r.bv = cidrMask4 p.val ⦄ := by
  unfold mask4 cidrMask4
  by_cases h0 : p = 0#u8
  · simp [h0, WP.spec_ok]
  · have hv0 : p.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp only [h0, hv0, ↓reduceIte]
    by_cases h32 : p >= 32#u8
    · have hv32 : 32 ≤ p.val := by scalar_tac
      simp only [h32, hv32, ↓reduceIte, WP.spec_ok]; rfl
    · have hv32 : ¬ 32 ≤ p.val := by scalar_tac
      simp only [h32, hv32, ↓reduceIte]
      step as ⟨i, hi, _⟩
      step as ⟨r, _, hrbv⟩
      exact Eq.trans hrbv (by rw [hi]; rfl)

private theorem mask6_bv (p : U8) :
    mask6 p ⦃ r => r.bv = cidrMask6 p.val ⦄ := by
  unfold mask6 cidrMask6
  by_cases h0 : p = 0#u8
  · simp [h0, WP.spec_ok]
  · have hv0 : p.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp only [h0, hv0, ↓reduceIte]
    by_cases h128 : p >= 128#u8
    · have hv128 : 128 ≤ p.val := by scalar_tac
      simp only [h128, hv128, ↓reduceIte, WP.spec_ok]; rfl
    · have hv128 : ¬ 128 ≤ p.val := by scalar_tac
      simp only [h128, hv128, ↓reduceIte]
      step as ⟨i, hi, _⟩
      step as ⟨r, _, hrbv⟩
      exact Eq.trans hrbv (by rw [hi]; rfl)

private theorem is_unicast4_spec (a : U32) :
    routes.is_unicast4 a ⦃ b => b = true ↔ validUnicast4 a.bv ⦄ := by
  unfold routes.is_unicast4 validUnicast4
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  have h1 : i.val = a.val / 2 ^ 24 := by rw [hi, Nat.shiftRight_eq_div_pow]
  have h2 : i1.val = a.val / 2 ^ 28 := by rw [hi1, Nat.shiftRight_eq_div_pow]
  have hbv : a.bv.toNat = a.val := rfl
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, hbv]
  constructor
  · rintro ⟨⟨hne0, hne127⟩, hlt14⟩
    refine ⟨fun e => hne0 (UScalar.eq_of_val_eq (by rw [h1, e]; rfl)),
            fun e => hne127 (UScalar.eq_of_val_eq (by rw [h1, e]; rfl)),
            by rw [← h2]; scalar_tac⟩
  · rintro ⟨h0, h127, h14⟩
    refine ⟨⟨fun e => h0 (by rw [← h1, e]; rfl),
             fun e => h127 (by rw [← h1, e]; rfl)⟩,
            by scalar_tac⟩

private theorem is_unicast6_spec (a : U128) :
    routes.is_unicast6 a ⦃ b => b = true ↔ validUnicast6 a.bv ⦄ := by
  unfold routes.is_unicast6 validUnicast6
  step as ⟨i, hi, _⟩
  have h1 : i.val = a.val / 2 ^ 120 := by rw [hi, Nat.shiftRight_eq_div_pow]
  have hbv : a.bv.toNat = a.val := rfl
  simp only [Bool.and_eq_true, bne_iff_ne, hbv]
  constructor
  · rintro ⟨⟨hne0, hne1⟩, hne255⟩
    refine ⟨fun e => hne0 (UScalar.eq_of_val_eq (by show a.bv.toNat = (0#128).toNat; rw [e])),
            fun e => hne1 (UScalar.eq_of_val_eq (by show a.bv.toNat = (1#128).toNat; rw [e])),
            fun e => hne255 (UScalar.eq_of_val_eq (by rw [h1, e]; rfl))⟩
  · rintro ⟨h0, h1', h255⟩
    refine ⟨⟨fun e => h0 (by rw [e]; rfl),
             fun e => h1' (by rw [e]; rfl)⟩,
            fun e => h255 (by rw [← h1, e]; rfl)⟩

/-! ## Static IPv4 CIDR Routing (LPM + Expiry, RFC 1812 §5.2.4.3 / RFC 4632 §5.1) -/

private def toRoute4 (r : routes.Route4) : StaticRoute4 :=
  ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

private def LpmInv4 (rs : List StaticRoute4) (dst : BitVec 32) (now : Nat)
    (found : Bool) (bestLen : U8) (bestGw : U32) : Prop :=
  (found = false → ∀ r ∈ rs, ¬ routeMatches4 now dst r) ∧
  (found = true → ∃ r ∈ rs, routeMatches4 now dst r ∧ r.gateway = bestGw.bv ∧
    r.prefixLen = bestLen.val ∧
    ∀ r' ∈ rs, routeMatches4 now dst r' → r'.prefixLen ≤ bestLen.val)

private theorem lookup4_loop_spec (s : Slice routes.Route4) (dst : U32) (now : U64)
    (lim : Usize) (hlim : lim.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (found : Bool) (bl : U8) (bg : U32),
      lim.val - k.val ≤ n →
      k.val ≤ lim.val →
      LpmInv4 ((s.val.take k.val).map toRoute4) dst.bv now.val found bl bg →
      routes.lookup4_loop s dst now lim found bl bg k ⦃ p =>
        LongestPrefixRoute4 ((s.val.take lim.val).map toRoute4) dst.bv now.val
          (if p.1 then some p.2.bv else none) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k found bl bg hn hkle hinv
    rw [routes.lookup4_loop]
    have hge : ¬ k < lim := by scalar_tac
    have hkeq : k.val = lim.val := by omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [← hkeq]
    cases found with
    | false => exact hinv.1 rfl
    | true =>
      obtain ⟨r, hr, hm, hgw, hpl, hmax⟩ := hinv.2 rfl
      exact ⟨r, hr, hm, hgw, fun r' hr' hm' => by rw [hpl]; exact hmax r' hr' hm'⟩
  | succ n ih =>
    intro k found bl bg hn hkle hinv
    rw [routes.lookup4_loop]
    by_cases hlt : k < lim
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < lim.val := by scalar_tac
      have hks : k.val < s.length := by omega
      step with Slice.index_usize_spec s k hks as ⟨r, hr⟩
      have htake_succ : (s.val.take (k.val + 1)).map toRoute4 =
          (s.val.take k.val).map toRoute4 ++ [toRoute4 r] := by
        rw [List.take_succ_eq_append_getElem (by simpa [Slice.length] using hks),
          List.map_append, List.map_singleton, ← hr]
      have hcond :
          (((r.expires_at > now) && (r.prefix_len <= 32#u8)) && (r.gateway != 0#u32)) = true ↔
            now.val < r.expires_at.val ∧ r.prefix_len.val ≤ 32 ∧ r.gateway.bv ≠ 0#32 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨by scalar_tac, by scalar_tac,
            fun e => h3 (UScalar.eq_of_val_eq (by show r.gateway.bv.toNat = (0#32).toNat; rw [e]))⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨by scalar_tac, by scalar_tac⟩, fun e => h3 (by rw [e]; rfl)⟩
      have hstep :
          (if ((r.expires_at > now) && (r.prefix_len <= 32#u8)) && (r.gateway != 0#u32) then do
            let mask ← mask4 r.prefix_len
            let i ← lift (r.prefix &&& mask)
            let i1 ← lift (dst &&& mask)
            if i = i1 then
              if (¬ found) || (r.prefix_len > bl)
              then ok (true, r.prefix_len, r.gateway)
              else ok (found, bl, bg)
            else ok (found, bl, bg)
           else ok (found, bl, bg)) ⦃ st =>
            LpmInv4 ((s.val.take (k.val + 1)).map toRoute4) dst.bv now.val st.1 st.2.1 st.2.2 ⦄ := by
        by_cases hc : (((r.expires_at > now) && (r.prefix_len <= 32#u8)) && (r.gateway != 0#u32)) = true
        · simp only [hc, ↓reduceIte]
          obtain ⟨hexp, hplen, hgwne⟩ := hcond.mp hc
          step with mask4_bv r.prefix_len as ⟨mask, hmask⟩
          simp only [lift, bind_ok]
          have hbv1 : (r.«prefix» &&& mask).bv = r.«prefix».bv &&& cidrMask4 r.prefix_len.val := by
            rw [← hmask]; rfl
          have hbv2 : (dst &&& mask).bv = dst.bv &&& cidrMask4 r.prefix_len.val := by
            rw [← hmask]; rfl
          have heq_iff : (r.«prefix» &&& mask) = (dst &&& mask) ↔
              (r.«prefix».bv &&& cidrMask4 r.prefix_len.val) = (dst.bv &&& cidrMask4 r.prefix_len.val) := by
            rw [← hbv1, ← hbv2]
            exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
          by_cases hm : (r.«prefix» &&& mask) = (dst &&& mask)
          · have hrm : routeMatches4 now.val dst.bv (toRoute4 r) :=
              ⟨hexp, hplen, hgwne, heq_iff.mp hm⟩
            simp only [hm, ↓reduceIte]
            by_cases hbetter : ((¬ found) || (r.prefix_len > bl)) = true
            · simp only [hbetter, ↓reduceIte, WP.spec_ok, LpmInv4, htake_succ]
              refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨toRoute4 r, by simp, hrm, rfl, rfl, ?_⟩⟩
              intro r' hr' hm'
              simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · cases found with
                | false => exact absurd hm' (hinv.1 rfl r' hprev)
                | true =>
                  have hgt : bl.val < r.prefix_len.val := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbetter
                    rcases hbetter with hnf | hgt'
                    · exact absurd trivial hnf
                    · scalar_tac
                  obtain ⟨_, _, _, _, _, hmax⟩ := hinv.2 rfl
                  have := hmax r' hprev hm'
                  omega
              · exact le_refl _
            · simp only [hbetter, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, LpmInv4, htake_succ]
              have hft : found = true := by
                cases found with
                | false => simp at hbetter
                | true => rfl
              have hle_bl : r.prefix_len.val ≤ bl.val := by
                subst hft
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbetter
                scalar_tac
              refine ⟨fun hf => Bool.noConfusion (hft.symm.trans hf), fun _ => ?_⟩
              obtain ⟨r0, hr0, hm0, hgw0, hpl0, hmax0⟩ := hinv.2 hft
              refine ⟨r0, List.mem_append_left _ hr0, hm0, hgw0, hpl0, ?_⟩
              intro r' hr' hm'
              simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hmax0 r' hprev hm'
              · exact hle_bl
          · have hnrm : ¬ routeMatches4 now.val dst.bv (toRoute4 r) :=
              fun h => hm (heq_iff.mpr h.2.2.2)
            simp only [hm, ↓reduceIte, WP.spec_ok, LpmInv4, htake_succ]
            refine ⟨fun hf r' hr' => ?_, fun ht => ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hinv.1 hf r' hprev
              · exact hnrm
            · obtain ⟨r0, hr0, hm0, hgw0, hpl0, hmax0⟩ := hinv.2 ht
              refine ⟨r0, List.mem_append_left _ hr0, hm0, hgw0, hpl0, ?_⟩
              intro r' hr' hm'
              simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hmax0 r' hprev hm'
              · exact absurd hm' hnrm
        · have hnrm : ¬ routeMatches4 now.val dst.bv (toRoute4 r) := by
            intro h; exact hc (hcond.mpr ⟨h.1, h.2.1, h.2.2.1⟩)
          simp only [hc, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, LpmInv4, htake_succ]
          refine ⟨fun hf r' hr' => ?_, fun ht => ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hr'
            rcases hr' with hprev | rfl
            · exact hinv.1 hf r' hprev
            · exact hnrm
          · obtain ⟨r0, hr0, hm0, hgw0, hpl0, hmax0⟩ := hinv.2 ht
            refine ⟨r0, List.mem_append_left _ hr0, hm0, hgw0, hpl0, ?_⟩
            intro r' hr' hm'
            simp only [List.mem_append, List.mem_singleton] at hr'
            rcases hr' with hprev | rfl
            · exact hmax0 r' hprev hm'
            · exact absurd hm' hnrm
      step with hstep as ⟨f1, bl1, bg1, hst⟩
      step as ⟨k1, hk1⟩
      have hinv1 : LpmInv4 ((s.val.take k1.val).map toRoute4) dst.bv now.val f1 bl1 bg1 := by
        rw [hk1]; exact hst
      exact ih k1 f1 bl1 bg1 (by omega) (by omega) hinv1
    · have hkeq : k.val = lim.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [← hkeq]
      cases found with
      | false => exact hinv.1 rfl
      | true =>
        obtain ⟨r, hr, hm, hgw, hpl, hmax⟩ := hinv.2 rfl
        exact ⟨r, hr, hm, hgw, fun r' hr' hm' => by rw [hpl]; exact hmax r' hr' hm'⟩

/-- RFC 1812 §5.2.4.3 & RFC 4632 §5.1: `routes.lookup4` finds a longest-prefix
unexpired static IPv4 route, or `none` when no active route matches. -/
theorem lookup4_rfc (s : Slice routes.Route4) (len : Usize) (dst : U32) (now : U64) :
    ∃ res, routes.lookup4 s len dst now = ok res ∧
      LongestPrefixRoute4
        ((s.val.take len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv now.val (res.map UScalar.bv) := by
  have hspec : routes.lookup4 s len dst now ⦃ res =>
      LongestPrefixRoute4
        ((s.val.take len.val).map toRoute4) dst.bv now.val (res.map UScalar.bv) ⦄ := by
    unfold routes.lookup4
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
    have hinit : LpmInv4 ((s.val.take (0#usize).val).map toRoute4) dst.bv now.val false 0#u8 0#u32 := by
      simp [LpmInv4]
    have hlim'_le : lim'.val ≤ s.length := by rw [hlim']; exact hlim_le
    step with lookup4_loop_spec s dst now lim' hlim'_le lim'.val 0#usize false 0#u8 0#u32
      (by simp) (by simp) hinit as ⟨pf, pg, hp⟩
    rw [hlim', htake_eq] at hp
    cases pf with
    | false => simpa [WP.spec_ok] using hp
    | true => simpa [WP.spec_ok] using hp
  exact ok_of_spec hspec

/-! ## Static IPv6 CIDR Routing (LPM + Expiry, RFC 4632 §5.1) -/

private def toRoute6 (r : routes.Route6) : StaticRoute6 :=
  ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

private def LpmInv6 (rs : List StaticRoute6) (dst : BitVec 128) (now : Nat)
    (found : Bool) (bestLen : U8) (bestGw : U128) : Prop :=
  (found = false → ∀ r ∈ rs, ¬ routeMatches6 now dst r) ∧
  (found = true → ∃ r ∈ rs, routeMatches6 now dst r ∧ r.gateway = bestGw.bv ∧
    r.prefixLen = bestLen.val ∧
    ∀ r' ∈ rs, routeMatches6 now dst r' → r'.prefixLen ≤ bestLen.val)

private theorem lookup6_loop_spec (s : Slice routes.Route6) (dst : U128) (now : U64)
    (lim : Usize) (hlim : lim.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (found : Bool) (bl : U8) (bg : U128),
      lim.val - k.val ≤ n →
      k.val ≤ lim.val →
      LpmInv6 ((s.val.take k.val).map toRoute6) dst.bv now.val found bl bg →
      routes.lookup6_loop s dst now lim found bl bg k ⦃ p =>
        LongestPrefixRoute6 ((s.val.take lim.val).map toRoute6) dst.bv now.val
          (if p.1 then some p.2.bv else none) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k found bl bg hn hkle hinv
    rw [routes.lookup6_loop]
    have hge : ¬ k < lim := by scalar_tac
    have hkeq : k.val = lim.val := by omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [← hkeq]
    cases found with
    | false => exact hinv.1 rfl
    | true =>
      obtain ⟨r, hr, hm, hgw, hpl, hmax⟩ := hinv.2 rfl
      exact ⟨r, hr, hm, hgw, fun r' hr' hm' => by rw [hpl]; exact hmax r' hr' hm'⟩
  | succ n ih =>
    intro k found bl bg hn hkle hinv
    rw [routes.lookup6_loop]
    by_cases hlt : k < lim
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < lim.val := by scalar_tac
      have hks : k.val < s.length := by omega
      step with Slice.index_usize_spec s k hks as ⟨r, hr⟩
      have htake_succ : (s.val.take (k.val + 1)).map toRoute6 =
          (s.val.take k.val).map toRoute6 ++ [toRoute6 r] := by
        rw [List.take_succ_eq_append_getElem (by simpa [Slice.length] using hks),
          List.map_append, List.map_singleton, ← hr]
      have hcond :
          (((r.expires_at > now) && (r.prefix_len <= 128#u8)) && (r.gateway != 0#u128)) = true ↔
            now.val < r.expires_at.val ∧ r.prefix_len.val ≤ 128 ∧ r.gateway.bv ≠ 0#128 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨by scalar_tac, by scalar_tac,
            fun e => h3 (UScalar.eq_of_val_eq (by show r.gateway.bv.toNat = (0#128).toNat; rw [e]))⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨by scalar_tac, by scalar_tac⟩, fun e => h3 (by rw [e]; rfl)⟩
      have hstep :
          (if ((r.expires_at > now) && (r.prefix_len <= 128#u8)) && (r.gateway != 0#u128) then do
            let mask ← mask6 r.prefix_len
            let i ← lift (r.prefix &&& mask)
            let i1 ← lift (dst &&& mask)
            if i = i1 then
              if (¬ found) || (r.prefix_len > bl)
              then ok (true, r.prefix_len, r.gateway)
              else ok (found, bl, bg)
            else ok (found, bl, bg)
           else ok (found, bl, bg)) ⦃ st =>
            LpmInv6 ((s.val.take (k.val + 1)).map toRoute6) dst.bv now.val st.1 st.2.1 st.2.2 ⦄ := by
        by_cases hc : (((r.expires_at > now) && (r.prefix_len <= 128#u8)) && (r.gateway != 0#u128)) = true
        · simp only [hc, ↓reduceIte]
          obtain ⟨hexp, hplen, hgwne⟩ := hcond.mp hc
          step with mask6_bv r.prefix_len as ⟨mask, hmask⟩
          simp only [lift, bind_ok]
          have hbv1 : (r.«prefix» &&& mask).bv = r.«prefix».bv &&& cidrMask6 r.prefix_len.val := by
            rw [← hmask]; rfl
          have hbv2 : (dst &&& mask).bv = dst.bv &&& cidrMask6 r.prefix_len.val := by
            rw [← hmask]; rfl
          have heq_iff : (r.«prefix» &&& mask) = (dst &&& mask) ↔
              (r.«prefix».bv &&& cidrMask6 r.prefix_len.val) = (dst.bv &&& cidrMask6 r.prefix_len.val) := by
            rw [← hbv1, ← hbv2]
            exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
          by_cases hm : (r.«prefix» &&& mask) = (dst &&& mask)
          · have hrm : routeMatches6 now.val dst.bv (toRoute6 r) :=
              ⟨hexp, hplen, hgwne, heq_iff.mp hm⟩
            simp only [hm, ↓reduceIte]
            by_cases hbetter : ((¬ found) || (r.prefix_len > bl)) = true
            · simp only [hbetter, ↓reduceIte, WP.spec_ok, LpmInv6, htake_succ]
              refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨toRoute6 r, by simp, hrm, rfl, rfl, ?_⟩⟩
              intro r' hr' hm'
              simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · cases found with
                | false => exact absurd hm' (hinv.1 rfl r' hprev)
                | true =>
                  have hgt : bl.val < r.prefix_len.val := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbetter
                    rcases hbetter with hnf | hgt'
                    · exact absurd trivial hnf
                    · scalar_tac
                  obtain ⟨_, _, _, _, _, hmax⟩ := hinv.2 rfl
                  have := hmax r' hprev hm'
                  omega
              · exact le_refl _
            · simp only [hbetter, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, LpmInv6, htake_succ]
              have hft : found = true := by
                cases found with
                | false => simp at hbetter
                | true => rfl
              have hle_bl : r.prefix_len.val ≤ bl.val := by
                subst hft
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbetter
                scalar_tac
              refine ⟨fun hf => Bool.noConfusion (hft.symm.trans hf), fun _ => ?_⟩
              obtain ⟨r0, hr0, hm0, hgw0, hpl0, hmax0⟩ := hinv.2 hft
              refine ⟨r0, List.mem_append_left _ hr0, hm0, hgw0, hpl0, ?_⟩
              intro r' hr' hm'
              simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hmax0 r' hprev hm'
              · exact hle_bl
          · have hnrm : ¬ routeMatches6 now.val dst.bv (toRoute6 r) :=
              fun h => hm (heq_iff.mpr h.2.2.2)
            simp only [hm, ↓reduceIte, WP.spec_ok, LpmInv6, htake_succ]
            refine ⟨fun hf r' hr' => ?_, fun ht => ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hinv.1 hf r' hprev
              · exact hnrm
            · obtain ⟨r0, hr0, hm0, hgw0, hpl0, hmax0⟩ := hinv.2 ht
              refine ⟨r0, List.mem_append_left _ hr0, hm0, hgw0, hpl0, ?_⟩
              intro r' hr' hm'
              simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hmax0 r' hprev hm'
              · exact absurd hm' hnrm
        · have hnrm : ¬ routeMatches6 now.val dst.bv (toRoute6 r) := by
            intro h; exact hc (hcond.mpr ⟨h.1, h.2.1, h.2.2.1⟩)
          simp only [hc, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, LpmInv6, htake_succ]
          refine ⟨fun hf r' hr' => ?_, fun ht => ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hr'
            rcases hr' with hprev | rfl
            · exact hinv.1 hf r' hprev
            · exact hnrm
          · obtain ⟨r0, hr0, hm0, hgw0, hpl0, hmax0⟩ := hinv.2 ht
            refine ⟨r0, List.mem_append_left _ hr0, hm0, hgw0, hpl0, ?_⟩
            intro r' hr' hm'
            simp only [List.mem_append, List.mem_singleton] at hr'
            rcases hr' with hprev | rfl
            · exact hmax0 r' hprev hm'
            · exact absurd hm' hnrm
      step with hstep as ⟨f1, bl1, bg1, hst⟩
      step as ⟨k1, hk1⟩
      have hinv1 : LpmInv6 ((s.val.take k1.val).map toRoute6) dst.bv now.val f1 bl1 bg1 := by
        rw [hk1]; exact hst
      exact ih k1 f1 bl1 bg1 (by omega) (by omega) hinv1
    · have hkeq : k.val = lim.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [← hkeq]
      cases found with
      | false => exact hinv.1 rfl
      | true =>
        obtain ⟨r, hr, hm, hgw, hpl, hmax⟩ := hinv.2 rfl
        exact ⟨r, hr, hm, hgw, fun r' hr' hm' => by rw [hpl]; exact hmax r' hr' hm'⟩

/-- RFC 4632 §5.1: `routes.lookup6` finds a longest-prefix unexpired static IPv6
route, or `none` when no active route matches. -/
theorem lookup6_rfc (s : Slice routes.Route6) (len : Usize) (dst : U128) (now : U64) :
    ∃ res, routes.lookup6 s len dst now = ok res ∧
      LongestPrefixRoute6
        ((s.val.take len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv now.val (res.map UScalar.bv) := by
  have hspec : routes.lookup6 s len dst now ⦃ res =>
      LongestPrefixRoute6
        ((s.val.take len.val).map toRoute6) dst.bv now.val (res.map UScalar.bv) ⦄ := by
    unfold routes.lookup6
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
    have hinit : LpmInv6 ((s.val.take (0#usize).val).map toRoute6) dst.bv now.val false 0#u8 0#u128 := by
      simp [LpmInv6]
    have hlim'_le : lim'.val ≤ s.length := by rw [hlim']; exact hlim_le
    step with lookup6_loop_spec s dst now lim' hlim'_le lim'.val 0#usize false 0#u8 0#u128
      (by simp) (by simp) hinit as ⟨pf, pg, hp⟩
    rw [hlim', htake_eq] at hp
    cases pf with
    | false => simpa [WP.spec_ok] using hp
    | true => simpa [WP.spec_ok] using hp
  exact ok_of_spec hspec

/-! ## `any_ip` non-local routed unicast acceptance (IPv4 & IPv6) -/

private theorem holds4_mem_loop (len : Usize) (addr : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      Host.holds4_loop len addr s k ⦃ b =>
        b = true ↔ addr.bv ∈ ((s.val.take len.val).drop k.val).map (fun c => c.address.bv) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Host.holds4_loop]
    have hge : ¬ k < len := by scalar_tac
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hge, hnil, WP.spec_ok]
  | succ n ih =>
    intro k hk
    rw [Host.holds4_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hks : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hks as ⟨c, hc⟩
      by_cases heq : c.address = addr
      · simp only [heq, ↓reduceIte, WP.spec_ok, hdrop, List.map_cons, List.mem_cons]
        exact ⟨fun _ => Or.inl (by rw [← hc, heq]), fun _ => trivial⟩
      · simp only [heq, ↓reduceIte]
        step as ⟨k1, hk1⟩
        apply WP.spec_mono (ih k1 (by omega))
        intro b hb
        rw [hb, hdrop, List.map_cons, List.mem_cons, hk1, ← hc]
        have hne : addr.bv ≠ c.address.bv := fun e =>
          heq (UScalar.eq_of_val_eq (by show c.address.bv.toNat = addr.bv.toNat; rw [e]))
        simp [hne]
    · have hnil : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      simp [hlt, hnil, WP.spec_ok]

private theorem own6_mem_loop (len : Usize) (addr : U128) (s : Slice Cidr6)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      v6.Host.own6_loop len addr s k ⦃ b =>
        b = true ↔ addr.bv ∈ ((s.val.take len.val).drop k.val).map (fun c => c.address.bv) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [v6.Host.own6_loop]
    have hge : ¬ k < len := by scalar_tac
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hge, hnil, WP.spec_ok]
  | succ n ih =>
    intro k hk
    rw [v6.Host.own6_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hks : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hks as ⟨c, hc⟩
      by_cases heq : c.address = addr
      · simp only [heq, ↓reduceIte, WP.spec_ok, hdrop, List.map_cons, List.mem_cons]
        exact ⟨fun _ => Or.inl (by rw [← hc, heq]), fun _ => trivial⟩
      · simp only [heq, ↓reduceIte]
        step as ⟨k1, hk1⟩
        apply WP.spec_mono (ih k1 (by omega))
        intro b hb
        rw [hb, hdrop, List.map_cons, List.mem_cons, hk1, ← hc]
        have hne : addr.bv ≠ c.address.bv := fun e =>
          heq (UScalar.eq_of_val_eq (by show c.address.bv.toNat = addr.bv.toNat; rw [e]))
        simp [hne]
    · have hnil : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      simp [hlt, hnil, WP.spec_ok]

/-- IPv4 `any_ip` acceptance (`v4.Host.any_ip_ours4`): accepts a valid unicast
destination iff `any_ip` is enabled and its longest-prefix unexpired static
route points to one of this host's own IPv4 addresses. -/
theorem any_ip_ours4_rfc {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s4 : Slice Cidr4) (sr4 : Slice routes.Route4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hsr4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok sr4)
    (hle4 : h.v4_len.val ≤ s4.length) (dst : U32) :
    ∃ b, v4.Host.any_ip_ours4 mem h dst = ok b ∧
      AnyIpAccepts4 h.config.any_ip
        ((s4.val.take h.v4_len.val).map (fun c => c.address.bv))
        ((sr4.val.take h.routes4_len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv h.now.val false b := by
  have hspec : v4.Host.any_ip_ours4 mem h dst ⦃ b =>
      AnyIpAccepts4 h.config.any_ip
        ((s4.val.take h.v4_len.val).map (fun c => c.address.bv))
        ((sr4.val.take h.routes4_len.val).map toRoute4)
        dst.bv h.now.val false b ⦄ := by
    unfold v4.Host.any_ip_ours4
    by_cases hany : h.config.any_ip = true
    · simp only [hany, ↓reduceIte]
      step with is_unicast4_spec dst as ⟨bu, hbu⟩
      by_cases hbu_t : bu = true
      · simp only [hbu_t, ↓reduceIte, hsr4, bind_ok]
        have huni : validUnicast4 dst.bv := hbu.mp hbu_t
        obtain ⟨res, hres, hlpm⟩ := lookup4_rfc sr4 h.routes4_len dst h.now
        change LongestPrefixRoute4 ((sr4.val.take h.routes4_len.val).map toRoute4)
          dst.bv h.now.val (res.map UScalar.bv) at hlpm
        rw [hres, bind_ok]
        cases res with
        | none =>
          simp only [WP.spec_ok, AnyIpAccepts4]
          refine ⟨fun hf => Bool.noConfusion hf, ?_⟩
          rintro ⟨_, _, _, ⟨gw, hgw⟩, _⟩
          obtain ⟨r, hr, hm, _, _⟩ := hgw
          exact absurd hm (hlpm r hr)
        | some gw =>
          unfold Host.holds4
          rw [hs4]
          simp only [bind_ok]
          apply WP.spec_mono (holds4_mem_loop h.v4_len gw s4 hle4 h.v4_len.val 0#usize (by simp))
          intro b hb
          simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hb
          refine ⟨fun hbt => ⟨rfl, rfl, huni, gw.bv, hlpm, hb.mp hbt⟩, ?_⟩
          rintro ⟨_, _, _, _, hall⟩
          exact hb.mpr (hall gw.bv hlpm)
      · simp only [hbu_t, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AnyIpAccepts4]
        refine ⟨fun hf => False.elim hf, ?_⟩
        rintro ⟨_, _, huni, _⟩
        exact absurd (hbu.mpr huni) hbu_t
    · have hany_f : h.config.any_ip = false := Bool.eq_false_iff.mpr hany
      simp only [hany_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AnyIpAccepts4]
      exact ⟨fun hf => False.elim hf, fun ⟨ha, _⟩ => False.elim ha⟩
  exact ok_of_spec hspec

/-- IPv6 `any_ip` acceptance (`v6.Host.any_ip_ours6`): accepts a valid unicast
destination iff `any_ip` is enabled and its longest-prefix unexpired static
route points to one of this node's own IPv6 addresses. -/
theorem any_ip_ours6_rfc {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s6 : Slice Cidr6) (sr6 : Slice routes.Route6)
    (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hsr6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok sr6)
    (hle6 : h.v6_len.val ≤ s6.length) (dst : U128) :
    ∃ b, v6.Host.any_ip_ours6 mem h dst = ok b ∧
      AnyIpAccepts6 h.config.any_ip
        ((s6.val.take h.v6_len.val).map (fun c => c.address.bv))
        ((sr6.val.take h.routes6_len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv h.now.val b := by
  have hspec : v6.Host.any_ip_ours6 mem h dst ⦃ b =>
      AnyIpAccepts6 h.config.any_ip
        ((s6.val.take h.v6_len.val).map (fun c => c.address.bv))
        ((sr6.val.take h.routes6_len.val).map toRoute6)
        dst.bv h.now.val b ⦄ := by
    unfold v6.Host.any_ip_ours6
    by_cases hany : h.config.any_ip = true
    · simp only [hany, ↓reduceIte]
      step with is_unicast6_spec dst as ⟨bu, hbu⟩
      by_cases hbu_t : bu = true
      · simp only [hbu_t, ↓reduceIte, hsr6, bind_ok]
        have huni : validUnicast6 dst.bv := hbu.mp hbu_t
        obtain ⟨res, hres, hlpm⟩ := lookup6_rfc sr6 h.routes6_len dst h.now
        change LongestPrefixRoute6 ((sr6.val.take h.routes6_len.val).map toRoute6)
          dst.bv h.now.val (res.map UScalar.bv) at hlpm
        rw [hres, bind_ok]
        cases res with
        | none =>
          simp only [WP.spec_ok, AnyIpAccepts6]
          refine ⟨fun hf => Bool.noConfusion hf, ?_⟩
          rintro ⟨_, _, ⟨gw, hgw⟩, _⟩
          obtain ⟨r, hr, hm, _, _⟩ := hgw
          exact absurd hm (hlpm r hr)
        | some gw =>
          unfold v6.Host.own6
          rw [hs6]
          simp only [bind_ok]
          apply WP.spec_mono (own6_mem_loop h.v6_len gw s6 hle6 h.v6_len.val 0#usize (by simp))
          intro b hb
          simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hb
          refine ⟨fun hbt => ⟨rfl, huni, gw.bv, hlpm, hb.mp hbt⟩, ?_⟩
          rintro ⟨_, _, _, hall⟩
          exact hb.mpr (hall gw.bv hlpm)
      · simp only [hbu_t, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AnyIpAccepts6]
        refine ⟨fun hf => False.elim hf, ?_⟩
        rintro ⟨_, huni, _⟩
        exact absurd (hbu.mpr huni) hbu_t
    · have hany_f : h.config.any_ip = false := Bool.eq_false_iff.mpr hany
      simp only [hany_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AnyIpAccepts6]
      exact ⟨fun hf => False.elim hf, fun ⟨ha, _⟩ => False.elim ha⟩
  exact ok_of_spec hspec

/-! ## RFC 6724 IPv6 Source Address Selection (Rules 1, 2, and 8) -/

private theorem scope6_spec (a : U128) :
    routes.scope6 a ⦃ r => r.val = rfc6724Scope6 a.bv ⦄ := by
  unfold routes.scope6 rfc6724Scope6
  step as ⟨sh120, hsh120⟩
  have h120 : sh120.val = a.val / 2 ^ 120 := by rw [hsh120, Nat.shiftRight_eq_div_pow]
  have hbv : a.bv.toNat = a.val := rfl
  rw [hbv]
  by_cases hmc : sh120 = 255#u128
  · have hmc' : a.val / 2 ^ 120 = 255 := by rw [← h120, hmc]; rfl
    simp only [hmc, hmc', ↓reduceIte]
    step as ⟨sh112, hsh112⟩
    have h112 : sh112.val = a.val / 2 ^ 112 := by rw [hsh112, Nat.shiftRight_eq_div_pow]
    simp only [lift, bind_ok, WP.spec_ok]
    have hcast : (UScalar.cast .U8 sh112 : U8).val = sh112.val % 256 := by
      rw [UScalar.cast_val_eq]; rfl
    have hand : ((UScalar.cast .U8 sh112 : U8) &&& 15#u8).val = (sh112.val % 256) % 16 := by
      simp only [UScalar.val_and, hcast]
      have : (15#u8).val = 2 ^ 4 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    rw [hand, h112]
    omega
  · have hmc' : a.val / 2 ^ 120 ≠ 255 := fun e => hmc (UScalar.eq_of_val_eq (by rw [h120, e]; rfl))
    simp only [hmc, hmc', ↓reduceIte]
    step as ⟨sh118, hsh118⟩
    have h118 : sh118.val = a.val / 2 ^ 118 := by rw [hsh118, Nat.shiftRight_eq_div_pow]
    have heq1 : a = 1#u128 ↔ a.bv = 1#128 :=
      ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by show a.bv.toNat = (1#128).toNat; rw [h])⟩
    have heqll : sh118 = 1018#u128 ↔ a.val / 2 ^ 118 = 1018 :=
      ⟨fun h => by rw [← h118, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h118, h]; rfl)⟩
    have heqsl : sh118 = 1019#u128 ↔ a.val / 2 ^ 118 = 1019 :=
      ⟨fun h => by rw [← h118, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h118, h]; rfl)⟩
    by_cases hll : ((a = 1#u128) || (sh118 = 1018#u128)) = true
    · have hll' : a.bv = 1#128 ∨ a.val / 2 ^ 118 = 1018 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, heq1, heqll] at hll; exact hll
      simp only [hll, hll', ↓reduceIte, WP.spec_ok]; rfl
    · have hll' : ¬ (a.bv = 1#128 ∨ a.val / 2 ^ 118 = 1018) := by
        intro h; apply hll; simp only [Bool.or_eq_true, decide_eq_true_eq, heq1, heqll]; exact h
      simp only [hll, hll', Bool.false_eq_true, ↓reduceIte]
      by_cases hsl : sh118 = 1019#u128
      · have hsl' := heqsl.mp hsl
        simp only [hsl, hsl', ↓reduceIte, WP.spec_ok]; rfl
      · have hsl' : a.val / 2 ^ 118 ≠ 1019 := fun e => hsl (heqsl.mpr e)
        simp only [hsl, hsl', ↓reduceIte, WP.spec_ok]; rfl

private theorem cpl6_loop_spec (src dst : U128) (lim : U8) (hlim : lim.val ≤ 128) :
    ∀ (fuel : Nat) (n : U8),
      n.val + fuel = lim.val →
      routes.common_prefix_len6_loop lim (src ^^^ dst) n ⦃ r =>
        r.val = if fuel = 0 then lim.val
                else commonPrefixFrom6 src.bv dst.bv lim.val fuel ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hsum
    rw [routes.common_prefix_len6_loop]
    have hge : ¬ n < lim := by scalar_tac
    simp [hge, WP.spec_ok]
  | succ fuel ih =>
    intro n hsum
    rw [routes.common_prefix_len6_loop]
    have hlt : n < lim := by scalar_tac
    simp only [hlt, ↓reduceIte]
    have hn127 : n.val ≤ 127 := by omega
    step as ⟨sh, hsh⟩
    step as ⟨shifted, hshifted⟩
    simp only [lift, bind_ok]
    have hdiff_bv : (src ^^^ dst).bv = src.bv ^^^ dst.bv := rfl
    have hbit : (((shifted &&& 1#u128) != 0#u128) = true) ↔
        (src.bv ^^^ dst.bv).getLsbD (127 - n.val) = true := by
      have hval : (shifted &&& 1#u128).val = (src ^^^ dst).val / 2 ^ (127 - n.val) % 2 := by
        simp only [UScalar.val_and, show (1#u128).val = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, hshifted, Nat.shiftRight_eq_div_pow, hsh]
      have hlsb : (src.bv ^^^ dst.bv).getLsbD (127 - n.val) =
          decide ((src ^^^ dst).val / 2 ^ (127 - n.val) % 2 = 1) := by
        rw [← hdiff_bv]
        simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hbv_eq : (src ^^^ dst).bv.toNat = (src ^^^ dst).val := rfl
        rw [hbv_eq, Nat.and_comm 1, Nat.and_one_is_mod]
        rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
        omega
      rw [hlsb]
      simp only [bne_iff_ne, decide_eq_true_eq]
      constructor
      · intro hne
        have hlt2 : (shifted &&& 1#u128).val < 2 := by rw [hval]; exact Nat.mod_lt _ (by decide)
        have hne0 : (shifted &&& 1#u128).val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq (by rw [e]; rfl))
        omega
      · intro heq1 heq0
        have : (shifted &&& 1#u128).val = 0 := by rw [heq0]; rfl
        omega
    have hidx : lim.val - (fuel + 1) = n.val := by omega
    unfold commonPrefixFrom6
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hidx]
    by_cases hb : ((shifted &&& 1#u128) != 0#u128) = true
    · have hb' := hbit.mp hb
      simp [hb, hb', WP.spec_ok]
    · have hb' : (src.bv ^^^ dst.bv).getLsbD (127 - n.val) = false :=
        Bool.eq_false_iff.mpr (fun ht => hb (hbit.mpr ht))
      simp only [hb, hb', Bool.false_eq_true, ↓reduceIte]
      step as ⟨n1, hn1⟩
      exact ih n1 (by omega)

private theorem common_prefix_len6_spec (src : U128) (plen : U8) (dst : U128) :
    routes.common_prefix_len6 src plen dst ⦃ r =>
      r.val = rfc6724CommonPrefixLen6 src.bv plen.val dst.bv ⦄ := by
  unfold routes.common_prefix_len6 rfc6724CommonPrefixLen6
  let lim : U8 := if plen > 128#u8 then 128#u8 else plen
  have hlim_eq : (if plen > 128#u8 then ok 128#u8 else ok plen) = ok lim := by
    dsimp only [lim]; split_ifs <;> rfl
  have hlim_val : lim.val = min plen.val 128 := by
    dsimp only [lim]; split_ifs with h <;> scalar_tac
  have hlim_le : lim.val ≤ 128 := by omega
  rw [hlim_eq, bind_ok]
  simp only [lift, bind_ok]
  apply WP.spec_mono (cpl6_loop_spec src dst lim hlim_le lim.val 0#u8 (by simp))
  intro r hr
  rw [hr, ← hlim_val]
  cases hlv : lim.val with
  | zero => simp [commonPrefixFrom6]
  | succ m => simp

private theorem prefer6_spec (sa sb : Cidr6) (dst : U128) :
    routes.prefer6 sa sb dst ⦃ b =>
      b = true ↔ Rfc6724Prefer6 ⟨sa.address.bv, sa.«prefix».val⟩
        ⟨sb.address.bv, sb.«prefix».val⟩ dst.bv ⦄ := by
  unfold routes.prefer6 Rfc6724Prefer6
  have ha_iff : sa.address = dst ↔ sa.address.bv = dst.bv :=
    ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
  have hb_iff : sb.address = dst ↔ sb.address.bv = dst.bv :=
    ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
  by_cases ha : sa.address = dst
  · simp only [ha, ↓reduceIte, WP.spec_ok, bne_iff_ne]
    exact ⟨fun h e => h (hb_iff.mpr e), fun h e => h (hb_iff.mp e)⟩
  · have ha' : sa.address.bv ≠ dst.bv := fun e => ha (ha_iff.mpr e)
    simp only [ha, ha', ↓reduceIte]
    by_cases hb : sb.address = dst
    · simp [hb, WP.spec_ok]
    · have hb' : sb.address.bv ≠ dst.bv := fun e => hb (hb_iff.mpr e)
      simp only [hb, hb', ↓reduceIte]
      step with scope6_spec sa.address as ⟨sca, hsca⟩
      step with scope6_spec sb.address as ⟨scb, hscb⟩
      step with scope6_spec dst as ⟨scd, hscd⟩
      by_cases hlt1 : sca < scb
      · have hlt1' : rfc6724Scope6 sa.address.bv < rfc6724Scope6 sb.address.bv := by
          rw [← hsca, ← hscb]; scalar_tac
        simp only [hlt1, hlt1', ↓reduceIte, WP.spec_ok, decide_eq_true_eq]
        rw [← hsca, ← hscd]
        constructor <;> intro h <;> scalar_tac
      · have hlt1' : ¬ rfc6724Scope6 sa.address.bv < rfc6724Scope6 sb.address.bv := by
          rw [← hsca, ← hscb]; scalar_tac
        simp only [hlt1, hlt1', ↓reduceIte]
        by_cases hlt2 : scb < sca
        · have hlt2' : rfc6724Scope6 sb.address.bv < rfc6724Scope6 sa.address.bv := by
            rw [← hsca, ← hscb]; scalar_tac
          simp only [hlt2, hlt2', ↓reduceIte, WP.spec_ok, decide_eq_true_eq]
          rw [← hscb, ← hscd]
          constructor <;> intro h <;> scalar_tac
        · have hlt2' : ¬ rfc6724Scope6 sb.address.bv < rfc6724Scope6 sa.address.bv := by
            rw [← hsca, ← hscb]; scalar_tac
          simp only [hlt2, hlt2', ↓reduceIte]
          step with common_prefix_len6_spec sa.address sa.«prefix» dst as ⟨ca, hca⟩
          step with common_prefix_len6_spec sb.address sb.«prefix» dst as ⟨cb, hcb⟩
          simp only [decide_eq_true_eq]
          rw [← hca, ← hcb]
          constructor <;> intro h <;> scalar_tac

/-- Ranking key for RFC 6724 §5 Rules 1, 2, 8: a larger 4-tuple means strictly
preferred, so `Rfc6724Prefer6` is a strict weak order (transitive + irreflexive). -/
private def rfc6724Key (dst : BitVec 128) (c : Ip6Candidate) : Nat × Nat × Int × Nat :=
  if c.address = dst then (1, 0, 0, 0)
  else
    let sc := rfc6724Scope6 c.address
    let scD := rfc6724Scope6 dst
    (0,
     if scD ≤ sc then 1 else 0,
     if scD ≤ sc then -(sc : Int) else (sc : Int),
     rfc6724CommonPrefixLen6 c.address c.prefixLen dst)

private def keyLt (a b : Nat × Nat × Int × Nat) : Prop :=
  a.1 < b.1 ∨
  (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨
    (a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨
      (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)))))

private theorem prefer6_iff_keyLt (sa sb : Ip6Candidate) (dst : BitVec 128) :
    Rfc6724Prefer6 sa sb dst ↔ keyLt (rfc6724Key dst sb) (rfc6724Key dst sa) := by
  unfold Rfc6724Prefer6 keyLt rfc6724Key
  by_cases ha : sa.address = dst <;> by_cases hb : sb.address = dst
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp only [ha, hb, ↓reduceIte]
    set scA := rfc6724Scope6 sa.address
    set scB := rfc6724Scope6 sb.address
    set scD := rfc6724Scope6 dst
    by_cases hA : scD ≤ scA <;> by_cases hB : scD ≤ scB <;>
      by_cases h1 : scA < scB <;> by_cases h2 : scB < scA <;>
      simp [hA, hB, h1, h2] <;> omega

private theorem prefer6_trans {a b c : Ip6Candidate} {dst : BitVec 128}
    (hab : Rfc6724Prefer6 a b dst) (hbc : Rfc6724Prefer6 b c dst) :
    Rfc6724Prefer6 a c dst := by
  rw [prefer6_iff_keyLt] at hab hbc ⊢
  unfold keyLt at hab hbc ⊢
  omega

private theorem prefer6_irrefl (a : Ip6Candidate) (dst : BitVec 128) :
    ¬ Rfc6724Prefer6 a a dst := by
  rw [prefer6_iff_keyLt]
  unfold keyLt
  omega

private def toCand6 (c : Cidr6) : Ip6Candidate := ⟨c.address.bv, c.«prefix».val⟩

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
      exact ⟨⟨ba.bv, bp.val⟩, hmem, hval, rfl, hmax⟩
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
        exact ⟨⟨ba.bv, bp.val⟩, hmem, hval, rfl, hmax⟩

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

private def Sel4Inv (cs : List Ip4Candidate) (dst : BitVec 32)
    (fv : Bool) (fa : U32) (m : Bool) (bp : U8) (ba : U32) : Prop :=
  (∀ c ∈ cs, validUnicast4 c.address → c.address ≠ dst) ∧
  (fv = false → ∀ c ∈ cs, ¬ validUnicast4 c.address) ∧
  (fv = true → ∃ c ∈ cs, validUnicast4 c.address ∧ c.address = fa.bv) ∧
  (m = false → ∀ c ∈ cs, ¬ ip4PrefixMatches dst c) ∧
  (m = true → ∃ c ∈ cs, ip4PrefixMatches dst c ∧ c.address = ba.bv ∧
    c.prefixLen = bp.val ∧ ∀ c' ∈ cs, ip4PrefixMatches dst c' → c'.prefixLen ≤ bp.val)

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
    obtain ⟨hnoeq, hfv0, hfv1, hm0, hm1⟩ := hinv
    cases m with
    | true =>
      simp only [↓reduceIte, WP.spec_ok, SourceSelect4]
      obtain ⟨c, hc, hcm, hca, hcp, hcmax⟩ := hm1 rfl
      refine ⟨⟨c, hc, hcm.1, hca⟩,
        fun ⟨c', hc', hcv', hceq⟩ => absurd hceq (hnoeq c' hc' hcv'),
        fun _ _ => ⟨c, hc, hcm, hca, fun c' hc' hm' => by rw [hcp]; exact hcmax c' hc' hm'⟩⟩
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
              obtain ⟨c0, hc0, hcv0, hca0⟩ := hinv.2.2.1 rfl
              exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨c0, List.mem_append_left _ hc0, hcv0, hca0⟩⟩
          have hnoeq1 : ∀ c ∈ (s.val.take (k.val + 1)).map toCand4, validUnicast4 c.address → c.address ≠ dst.bv := by
            rw [htake_succ]
            intro c hc hcv
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact hinv.1 c hprev hcv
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
                (st.1 = true → ∃ c ∈ (s.val.take (k.val + 1)).map toCand4, ip4PrefixMatches dst.bv c ∧
                  c.address = st.2.2.bv ∧ c.prefixLen = st.2.1.val ∧
                  ∀ c' ∈ (s.val.take (k.val + 1)).map toCand4, ip4PrefixMatches dst.bv c' → c'.prefixLen ≤ st.2.1.val) ⦄ := by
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
                  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨toCand4 cand, by simp, hcm, rfl, rfl, ?_⟩⟩
                  intro c' hc' hcm'
                  simp only [List.mem_append, List.mem_singleton] at hc'
                  rcases hc' with hprev | rfl
                  · cases m with
                    | false => exact absurd hcm' (hinv.2.2.2.1 rfl c' hprev)
                    | true =>
                      have hgt : bp.val < cand.«prefix».val := by
                        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbetter
                        rcases hbetter with hnf | hgt'
                        · exact absurd trivial hnf
                        · scalar_tac
                      obtain ⟨_, _, _, _, _, hmax⟩ := hinv.2.2.2.2 rfl
                      have := hmax c' hprev hcm'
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
                  obtain ⟨c0, hc0, hm0, hca0, hcp0, hmax0⟩ := hinv.2.2.2.2 hmt
                  refine ⟨c0, List.mem_append_left _ hc0, hm0, hca0, hcp0, ?_⟩
                  intro c' hc' hm'
                  simp only [List.mem_append, List.mem_singleton] at hc'
                  rcases hc' with hprev | rfl
                  · exact hmax0 c' hprev hm'
                  · exact hle_bp
              · have hncm : ¬ ip4PrefixMatches dst.bv (toCand4 cand) :=
                  fun h => hm (heq_iff.mpr h.2.2)
                simp only [hm, ↓reduceIte, WP.spec_ok, htake_succ]
                refine ⟨fun hf c' hc' => ?_, fun ht => ?_⟩
                · simp only [List.mem_append, List.mem_singleton] at hc'
                  rcases hc' with hprev | rfl
                  · exact hinv.2.2.2.1 hf c' hprev
                  · exact hncm
                · obtain ⟨c0, hc0, hm0, hca0, hcp0, hmax0⟩ := hinv.2.2.2.2 ht
                  refine ⟨c0, List.mem_append_left _ hc0, hm0, hca0, hcp0, ?_⟩
                  intro c' hc' hm'
                  simp only [List.mem_append, List.mem_singleton] at hc'
                  rcases hc' with hprev | rfl
                  · exact hmax0 c' hprev hm'
                  · exact absurd hm' hncm
            · have hncm : ¬ ip4PrefixMatches dst.bv (toCand4 cand) := by
                intro h; exact hle32 (show cand.«prefix».val ≤ 32 from h.2.1)
              simp only [hle32, ↓reduceIte, WP.spec_ok, htake_succ]
              refine ⟨fun hf c' hc' => ?_, fun ht => ?_⟩
              · simp only [List.mem_append, List.mem_singleton] at hc'
                rcases hc' with hprev | rfl
                · exact hinv.2.2.2.1 hf c' hprev
                · exact hncm
              · obtain ⟨c0, hc0, hm0, hca0, hcp0, hmax0⟩ := hinv.2.2.2.2 ht
                refine ⟨c0, List.mem_append_left _ hc0, hm0, hca0, hcp0, ?_⟩
                intro c' hc' hm'
                simp only [List.mem_append, List.mem_singleton] at hc'
                rcases hc' with hprev | rfl
                · exact hmax0 c' hprev hm'
                · exact absurd hm' hncm
          step with hm_step as ⟨m1, bp1, ba1, hst1, hst2⟩
          step as ⟨k1, hk1⟩
          have hinv1 : Sel4Inv ((s.val.take k1.val).map toCand4) dst.bv fv1 fa1 m1 bp1 ba1 := by
            rw [hk1]
            exact ⟨hnoeq1, hfv1_inv.1, hfv1_inv.2, hst1, hst2⟩
          exact ih k1 fv1 fa1 m1 bp1 ba1 (by omega) (by omega) hinv1
      · have hnuni : ¬ validUnicast4 cand.address.bv := fun h => hbut (hbu.mpr h)
        simp only [hbut, Bool.false_eq_true, ↓reduceIte]
        step as ⟨k1, hk1⟩
        have hinv1 : Sel4Inv ((s.val.take k1.val).map toCand4) dst.bv fv fa m bp ba := by
          rw [hk1, htake_succ]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro c hc hcv
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact hinv.1 c hprev hcv
            · exact absurd hcv hnuni
          · intro hf c hc
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact hinv.2.1 hf c hprev
            · exact hnuni
          · intro ht
            obtain ⟨c0, hc0, hcv0, hca0⟩ := hinv.2.2.1 ht
            exact ⟨c0, List.mem_append_left _ hc0, hcv0, hca0⟩
          · intro hf c hc
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact hinv.2.2.2.1 hf c hprev
            · exact fun h => hnuni h.1
          · intro ht
            obtain ⟨c0, hc0, hm0, hca0, hcp0, hmax0⟩ := hinv.2.2.2.2 ht
            refine ⟨c0, List.mem_append_left _ hc0, hm0, hca0, hcp0, ?_⟩
            intro c' hc' hm'
            simp only [List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hprev | rfl
            · exact hmax0 c' hprev hm'
            · exact absurd hm'.1 hnuni
        exact ih k1 fv fa m bp ba (by omega) (by omega) hinv1
    · have hkeq : k.val = lim.val := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [← hkeq]
      obtain ⟨hnoeq, hfv0, hfv1, hm0, hm1⟩ := hinv
      cases m with
      | true =>
        simp only [↓reduceIte, WP.spec_ok, SourceSelect4]
        obtain ⟨c, hc, hcm, hca, hcp, hcmax⟩ := hm1 rfl
        refine ⟨⟨c, hc, hcm.1, hca⟩,
          fun ⟨c', hc', hcv', hceq⟩ => absurd hceq (hnoeq c' hc' hcv'),
          fun _ _ => ⟨c, hc, hcm, hca, fun c' hc' hm' => by rw [hcp]; exact hcmax c' hc' hm'⟩⟩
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
    have hinit : Sel4Inv ((s.val.take (0#usize).val).map toCand4) dst.bv false 0#u32 false 0#u8 0#u32 := by
      simp [Sel4Inv]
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
