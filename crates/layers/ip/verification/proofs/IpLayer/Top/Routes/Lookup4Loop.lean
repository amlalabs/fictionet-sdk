import FictionetLayerIp
import Ip.Facts.Routing
import IpLayer.Lemmas.SpecFields.Routing
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Effect.Host.AnyIp

/-! # Static CIDR Routing (LPM + Expiry), `any_ip`, and RFC 6724 Source Selection

This file: `ok_of_spec`, `mask4_bv`, `mask6_bv`, `is_unicast4_spec`, `toRoute4`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerRoutes

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## Mask and unicast helper lemmas -/

theorem mask4_bv (p : U8) :
    mask4 p ⦃ r => r.bv = cidrMask4 p.val ⦄ := by
  exact WP.spec_mono (IpLayerHost.mask4_spec p) fun _ value => value

private theorem mask6_bv (p : U8) :
    mask6 p ⦃ r => r.bv = cidrMask6 p.val ⦄ := by
  exact WP.spec_mono (IpLayerHost.mask6_spec p) fun _ value => value

theorem is_unicast4_spec (a : U32) :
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

/-! ## Static IPv4 CIDR Routing (LPM + Expiry, RFC 1812 §5.2.4.3 / RFC 4632 §5.1) -/

private def toRoute4 (r : routes.Route4) : StaticRoute4 :=
  ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

/-- The best route `r` the IPv4 lookup loop has found so far, by name. -/
private structure LpmBest4 (rs : List StaticRoute4) (dst : BitVec 32) (now : Nat)
    (bestLen : U8) (bestGw : U32) (r : StaticRoute4) : Prop where
  mem : r ∈ rs
  route_matches : routeMatches4 now dst r
  gateway_eq : r.gateway = bestGw.bv
  prefix_len_eq : r.prefixLen = bestLen.val
  longest : ∀ r' ∈ rs, routeMatches4 now dst r' → r'.prefixLen ≤ bestLen.val

private def LpmInv4 (rs : List StaticRoute4) (dst : BitVec 32) (now : Nat)
    (found : Bool) (bestLen : U8) (bestGw : U32) : Prop :=
  (found = false → ∀ r ∈ rs, ¬ routeMatches4 now dst r) ∧
  (found = true → ∃ r, LpmBest4 rs dst now bestLen bestGw r)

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
      obtain ⟨r, hbest⟩ := hinv.2 rfl
      exact LongestPrefixRoute4Best.spec (r := r)
          { mem := hbest.mem, route_matches := hbest.route_matches,
            gateway_eq := hbest.gateway_eq,
            longest := fun r' hr' hm' => by rw [hbest.prefix_len_eq]; exact hbest.longest r' hr' hm' }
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
              refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨toRoute4 r,
                  { mem := by simp, route_matches := hrm, gateway_eq := rfl,
                    prefix_len_eq := rfl, longest := ?_ }⟩⟩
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
                  obtain ⟨_, hbest⟩ := hinv.2 rfl
                  have := hbest.longest r' hprev hm'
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
              obtain ⟨r0, hb0⟩ := hinv.2 hft
              refine ⟨r0,
                  { mem := List.mem_append_left _ hb0.mem, route_matches := hb0.route_matches,
                    gateway_eq := hb0.gateway_eq, prefix_len_eq := hb0.prefix_len_eq, longest := ?_ }⟩
              intro r' hr' hm'
              simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hb0.longest r' hprev hm'
              · exact hle_bl
          · have hnrm : ¬ routeMatches4 now.val dst.bv (toRoute4 r) :=
              fun h => hm (heq_iff.mpr h.2.2.2)
            simp only [hm, ↓reduceIte, WP.spec_ok, LpmInv4, htake_succ]
            refine ⟨fun hf r' hr' => ?_, fun ht => ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hinv.1 hf r' hprev
              · exact hnrm
            · obtain ⟨r0, hb0⟩ := hinv.2 ht
              refine ⟨r0,
                  { mem := List.mem_append_left _ hb0.mem, route_matches := hb0.route_matches,
                    gateway_eq := hb0.gateway_eq, prefix_len_eq := hb0.prefix_len_eq, longest := ?_ }⟩
              intro r' hr' hm'
              simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hb0.longest r' hprev hm'
              · exact absurd hm' hnrm
        · have hnrm : ¬ routeMatches4 now.val dst.bv (toRoute4 r) := by
            intro h; exact hc (hcond.mpr ⟨h.1, h.2.1, h.2.2.1⟩)
          simp only [hc, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, LpmInv4, htake_succ]
          refine ⟨fun hf r' hr' => ?_, fun ht => ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hr'
            rcases hr' with hprev | rfl
            · exact hinv.1 hf r' hprev
            · exact hnrm
          · obtain ⟨r0, hb0⟩ := hinv.2 ht
            refine ⟨r0,
                { mem := List.mem_append_left _ hb0.mem, route_matches := hb0.route_matches,
                  gateway_eq := hb0.gateway_eq, prefix_len_eq := hb0.prefix_len_eq, longest := ?_ }⟩
            intro r' hr' hm'
            simp only [List.mem_append, List.mem_singleton] at hr'
            rcases hr' with hprev | rfl
            · exact hb0.longest r' hprev hm'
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
        obtain ⟨r, hbest⟩ := hinv.2 rfl
        exact LongestPrefixRoute4Best.spec (r := r)
            { mem := hbest.mem, route_matches := hbest.route_matches,
              gateway_eq := hbest.gateway_eq,
              longest := fun r' hr' hm' => by rw [hbest.prefix_len_eq]; exact hbest.longest r' hr' hm' }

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

/-- The best route `r` the IPv6 lookup loop has found so far, by name. -/
private structure LpmBest6 (rs : List StaticRoute6) (dst : BitVec 128) (now : Nat)
    (bestLen : U8) (bestGw : U128) (r : StaticRoute6) : Prop where
  mem : r ∈ rs
  route_matches : routeMatches6 now dst r
  gateway_eq : r.gateway = bestGw.bv
  prefix_len_eq : r.prefixLen = bestLen.val
  longest : ∀ r' ∈ rs, routeMatches6 now dst r' → r'.prefixLen ≤ bestLen.val

private def LpmInv6 (rs : List StaticRoute6) (dst : BitVec 128) (now : Nat)
    (found : Bool) (bestLen : U8) (bestGw : U128) : Prop :=
  (found = false → ∀ r ∈ rs, ¬ routeMatches6 now dst r) ∧
  (found = true → ∃ r, LpmBest6 rs dst now bestLen bestGw r)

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
      obtain ⟨r, hbest⟩ := hinv.2 rfl
      exact LongestPrefixRoute6Best.spec (r := r)
          { mem := hbest.mem, route_matches := hbest.route_matches,
            gateway_eq := hbest.gateway_eq,
            longest := fun r' hr' hm' => by rw [hbest.prefix_len_eq]; exact hbest.longest r' hr' hm' }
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
              refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨toRoute6 r,
                  { mem := by simp, route_matches := hrm, gateway_eq := rfl,
                    prefix_len_eq := rfl, longest := ?_ }⟩⟩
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
                  obtain ⟨_, hbest⟩ := hinv.2 rfl
                  have := hbest.longest r' hprev hm'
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
              obtain ⟨r0, hb0⟩ := hinv.2 hft
              refine ⟨r0,
                  { mem := List.mem_append_left _ hb0.mem, route_matches := hb0.route_matches,
                    gateway_eq := hb0.gateway_eq, prefix_len_eq := hb0.prefix_len_eq, longest := ?_ }⟩
              intro r' hr' hm'
              simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hb0.longest r' hprev hm'
              · exact hle_bl
          · have hnrm : ¬ routeMatches6 now.val dst.bv (toRoute6 r) :=
              fun h => hm (heq_iff.mpr h.2.2.2)
            simp only [hm, ↓reduceIte, WP.spec_ok, LpmInv6, htake_succ]
            refine ⟨fun hf r' hr' => ?_, fun ht => ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hinv.1 hf r' hprev
              · exact hnrm
            · obtain ⟨r0, hb0⟩ := hinv.2 ht
              refine ⟨r0,
                  { mem := List.mem_append_left _ hb0.mem, route_matches := hb0.route_matches,
                    gateway_eq := hb0.gateway_eq, prefix_len_eq := hb0.prefix_len_eq, longest := ?_ }⟩
              intro r' hr' hm'
              simp only [List.mem_append, List.mem_singleton] at hr'
              rcases hr' with hprev | rfl
              · exact hb0.longest r' hprev hm'
              · exact absurd hm' hnrm
        · have hnrm : ¬ routeMatches6 now.val dst.bv (toRoute6 r) := by
            intro h; exact hc (hcond.mpr ⟨h.1, h.2.1, h.2.2.1⟩)
          simp only [hc, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, LpmInv6, htake_succ]
          refine ⟨fun hf r' hr' => ?_, fun ht => ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hr'
            rcases hr' with hprev | rfl
            · exact hinv.1 hf r' hprev
            · exact hnrm
          · obtain ⟨r0, hb0⟩ := hinv.2 ht
            refine ⟨r0,
                { mem := List.mem_append_left _ hb0.mem, route_matches := hb0.route_matches,
                  gateway_eq := hb0.gateway_eq, prefix_len_eq := hb0.prefix_len_eq, longest := ?_ }⟩
            intro r' hr' hm'
            simp only [List.mem_append, List.mem_singleton] at hr'
            rcases hr' with hprev | rfl
            · exact hb0.longest r' hprev hm'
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
        obtain ⟨r, hbest⟩ := hinv.2 rfl
        exact LongestPrefixRoute6Best.spec (r := r)
            { mem := hbest.mem, route_matches := hbest.route_matches,
              gateway_eq := hbest.gateway_eq,
              longest := fun r' hr' hm' => by rw [hbest.prefix_len_eq]; exact hbest.longest r' hr' hm' }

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

/-- An address is among the configured ones exactly when its bits are. -/
private theorem any_address4 (held : List Cidr4) (a : U32) :
    held.any (fun c => decide (c.address = a)) = true ↔ a.bv ∈ held.map (fun c => c.address.bv) := by
  simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq]
  exact ⟨fun ⟨c, inside, same⟩ => ⟨c, inside, congrArg _ same⟩,
    fun ⟨c, inside, same⟩ => ⟨c, inside, UScalar.eq_of_val_eq (congrArg BitVec.toNat same)⟩⟩

/-- An address is among the configured ones exactly when its bits are. -/
private theorem any_address6 (held : List Cidr6) (a : U128) :
    held.any (fun c => decide (c.address = a)) = true ↔ a.bv ∈ held.map (fun c => c.address.bv) := by
  simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq]
  exact ⟨fun ⟨c, inside, same⟩ => ⟨c, inside, congrArg _ same⟩,
    fun ⟨c, inside, same⟩ => ⟨c, inside, UScalar.eq_of_val_eq (congrArg BitVec.toNat same)⟩⟩

/-- IPv4 `any_ip` acceptance (`v4.Host.any_ip_ours4`): accepts a valid unicast
destination iff `any_ip` is enabled and its longest-prefix unexpired static
route points to one of this host's own IPv4 addresses. -/
theorem any_ip_ours4_rfc
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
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
  obtain ⟨unicast, isUnicast, valid⟩ := ok_of_spec (is_unicast4_spec dst)
  obtain ⟨gateway, lookedUp, longest⟩ := lookup4_rfc sr4 h.routes4_len dst h.now
  choose own holds held using fun g => ok_of_spec (IpLayerHost.holds4_spec mem h s4 hs4 hle4 g)
  refine ⟨_, IpEffect.any_ip_ours4_answers mem isUnicast hsr4 lookedUp fun g _ => holds g, ?_⟩
  refine AnyIpAccepts4Fields.spec ⟨fun accepted => ?_, fun routed => ?_⟩
  · simp only [Bool.and_eq_true] at accepted
    obtain ⟨⟨anyIp, isValid⟩, found⟩ := accepted
    cases gateway with
    | none => simp at found
    | some gw => exact
        { any_ip := anyIp, not_link_broadcast := rfl, unicast := valid.mp isValid,
          routed_own := ⟨gw.bv, longest, (any_address4 _ gw).mp ((Bool.eq_iff_iff.mp (held gw)).mp found)⟩ }
  · rw [show h.config.any_ip = true from routed.any_ip, valid.mpr routed.unicast]
    cases gateway with
    | none =>
      obtain ⟨gw, best⟩ := routed.routed
      obtain ⟨r, best⟩ := best.best
      exact absurd best.route_matches (longest r best.mem)
    | some gw =>
      exact (Bool.eq_iff_iff.mp (held gw)).mpr ((any_address4 _ gw).mpr (routed.routes_own gw.bv longest))

/-- IPv6 `any_ip` acceptance (`v6.Host.any_ip_ours6`): accepts a valid unicast
destination iff `any_ip` is enabled and its longest-prefix unexpired static
route points to one of this node's own IPv6 addresses. -/
theorem any_ip_ours6_rfc
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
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
  obtain ⟨unicast, isUnicast, valid⟩ := ok_of_spec (IpLayerHost.is_unicast6_spec dst)
  obtain ⟨gateway, lookedUp, longest⟩ := lookup6_rfc sr6 h.routes6_len dst h.now
  choose own holds held using fun g => ok_of_spec (IpLayerHost.own6_spec mem h s6 hs6 hle6 g)
  refine ⟨_, IpEffect.any_ip_ours6_answers mem isUnicast hsr6 lookedUp fun g _ => holds g, ?_⟩
  refine AnyIpAccepts6Fields.spec ⟨fun accepted => ?_, fun routed => ?_⟩
  · simp only [Bool.and_eq_true] at accepted
    obtain ⟨⟨anyIp, isValid⟩, found⟩ := accepted
    cases gateway with
    | none => simp at found
    | some gw => exact
        { any_ip := anyIp, unicast := valid.mp isValid,
          routed_own := ⟨gw.bv, longest, (any_address6 _ gw).mp ((Bool.eq_iff_iff.mp (held gw)).mp found)⟩ }
  · rw [show h.config.any_ip = true from routed.any_ip, valid.mpr routed.unicast]
    cases gateway with
    | none =>
      obtain ⟨gw, best⟩ := routed.routed
      obtain ⟨r, best⟩ := best.best
      exact absurd best.route_matches (longest r best.mem)
    | some gw =>
      exact (Bool.eq_iff_iff.mp (held gw)).mpr ((any_address6 _ gw).mpr (routed.routes_own gw.bv longest))

/-! ## RFC 6724 IPv6 Source Address Selection (Rules 1, 2, 3, 6, and 8) -/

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

private theorem ite_label {p q : Prop} [Decidable p] [Decidable q] (same : p ↔ q)
    {x y : Result U8} {m n : Nat} (yes : x ⦃ r => r.val = m ⦄) (no : y ⦃ r => r.val = n ⦄) :
    (if p then x else y) ⦃ r => r.val = if q then m else n ⦄ := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left (same.mp h)]; exact yes
  · rw [ite_eq_right h, ite_eq_right (mt same.mpr h)]; exact no

private theorem label6_spec (a : U128) :
    routes.label6 a ⦃ r => r.val = rfc6724Label6 a.bv ⦄ := by
  have literal : ∀ {i k : U128} {n : Nat}, i.val = n → (i = k ↔ n = k.val) := fun is =>
    ⟨fun e => by rw [← is, e], fun e => UScalar.eq_of_val_eq (is.trans e)⟩
  have loop : a = 1#u128 ↔ a.bv = 1#128 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
  unfold routes.label6 rfc6724Label6
  refine ite_label loop (by simp only [WP.spec_ok]; rfl) ?_
  step as ⟨top96, is96⟩
  rw [Nat.shiftRight_eq_div_pow] at is96
  refine ite_label (literal is96) (by simp only [WP.spec_ok]; rfl) ?_
  refine ite_label (literal is96) (by simp only [WP.spec_ok]; rfl) ?_
  step as ⟨top32, is32⟩
  rw [Nat.shiftRight_eq_div_pow] at is32
  refine ite_label (literal is32) (by simp only [WP.spec_ok]; rfl) ?_
  step as ⟨top16, is16⟩
  rw [Nat.shiftRight_eq_div_pow] at is16
  refine ite_label (literal is16) (by simp only [WP.spec_ok]; rfl) ?_
  refine ite_label (literal is16) (by simp only [WP.spec_ok]; rfl) ?_
  step as ⟨top10, is10⟩
  rw [Nat.shiftRight_eq_div_pow] at is10
  refine ite_label (literal is10) (by simp only [WP.spec_ok]; rfl) ?_
  step as ⟨top7, is7⟩
  rw [Nat.shiftRight_eq_div_pow] at is7
  exact ite_label (literal is7) (by simp only [WP.spec_ok]; rfl) (by simp only [WP.spec_ok]; rfl)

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

theorem prefer6_avoiding_spec (sa : Cidr6) (da : Bool) (sb : Cidr6) (db : Bool) (dst : U128) :
    routes.prefer6_avoiding sa da sb db dst ⦃ b =>
      b = true ↔ Rfc6724Prefer6 ⟨sa.address.bv, sa.«prefix».val, da⟩
        ⟨sb.address.bv, sb.«prefix».val, db⟩ dst.bv ⦄ := by
  unfold routes.prefer6_avoiding Rfc6724Prefer6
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
          by_cases hd : da = db
          · subst hd
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hn1 : ¬ (da = true ∧ da = false) := by cases da <;> simp
            have hn2 : ¬ (da = true ∧ da = false) := hn1
            simp only [hn1, ↓reduceIte]
            step with label6_spec dst as ⟨ld, hld⟩
            step with label6_spec sa.address as ⟨la, hla⟩
            step with label6_spec sb.address as ⟨lb, hlb⟩
            have sameA : rfc6724Label6 sa.address.bv = rfc6724Label6 dst.bv ↔ la = ld := by
              rw [← hla, ← hld]; exact ⟨UScalar.eq_of_val_eq, congrArg _⟩
            have sameB : rfc6724Label6 sb.address.bv = rfc6724Label6 dst.bv ↔ lb = ld := by
              rw [← hlb, ← hld]; exact ⟨UScalar.eq_of_val_eq, congrArg _⟩
            simp only [ne_eq, sameA, sameB]
            by_cases matches_ : (la = ld ↔ lb = ld)
            · have equal : (decide (la = ld) != decide (lb = ld)) = false := by simp [matches_]
              have noA : ¬ (la = ld ∧ ¬ lb = ld) := fun h => h.2 (matches_.mp h.1)
              have noB : ¬ (lb = ld ∧ ¬ la = ld) := fun h => h.2 (matches_.mpr h.1)
              simp only [equal, noA, noB, Bool.false_eq_true, ↓reduceIte]
              step with common_prefix_len6_spec sa.address sa.«prefix» dst as ⟨ca, hca⟩
              step with common_prefix_len6_spec sb.address sb.«prefix» dst as ⟨cb, hcb⟩
              simp only [decide_eq_true_eq]
              rw [← hca, ← hcb]
              constructor <;> intro h <;> scalar_tac
            · by_cases hA : la = ld <;> by_cases hB : lb = ld <;> simp_all [WP.spec_ok]
          · have hne : (da != db) = true := by simpa using hd
            simp only [hne, ↓reduceIte, WP.spec_ok]
            cases da <;> cases db <;> simp_all

/-- Rules 1, 2, 6 and 8 with neither candidate deprecated. -/
theorem prefer6_spec (sa sb : Cidr6) (dst : U128) :
    routes.prefer6 sa sb dst ⦃ b =>
      b = true ↔ Rfc6724Prefer6 ⟨sa.address.bv, sa.«prefix».val, false⟩
        ⟨sb.address.bv, sb.«prefix».val, false⟩ dst.bv ⦄ := by
  unfold routes.prefer6
  exact prefer6_avoiding_spec sa false sb false dst

/-- Ranking key for RFC 6724 §5 Rules 1, 2, 3, 6, 8: a larger tuple means strictly
preferred, so `Rfc6724Prefer6` is a strict weak order (transitive + irreflexive). -/
private def rfc6724Key (dst : BitVec 128) (c : Ip6Candidate) :
    Nat × Nat × Int × Nat × Nat × Nat :=
  if c.address = dst then (1, 0, 0, 0, 0, 0)
  else
    let sc := rfc6724Scope6 c.address
    let scD := rfc6724Scope6 dst
    (0,
     if scD ≤ sc then 1 else 0,
     if scD ≤ sc then -(sc : Int) else (sc : Int),
     if c.deprecated then 0 else 1,
     if rfc6724Label6 c.address = rfc6724Label6 dst then 1 else 0,
     rfc6724CommonPrefixLen6 c.address c.prefixLen dst)

private def keyLt (a b : Nat × Nat × Int × Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨
  (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨
    (a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨
      (a.2.2.1 = b.2.2.1 ∧ (a.2.2.2.1 < b.2.2.2.1 ∨
        (a.2.2.2.1 = b.2.2.2.1 ∧ (a.2.2.2.2.1 < b.2.2.2.2.1 ∨
          (a.2.2.2.2.1 = b.2.2.2.2.1 ∧ a.2.2.2.2.2 < b.2.2.2.2.2)))))))))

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
    by_cases lA : rfc6724Label6 sa.address = rfc6724Label6 dst <;>
      by_cases lB : rfc6724Label6 sb.address = rfc6724Label6 dst <;>
      by_cases hA : scD ≤ scA <;> by_cases hB : scD ≤ scB <;>
      by_cases h1 : scA < scB <;> by_cases h2 : scB < scA <;>
      cases sa.deprecated <;> cases sb.deprecated <;>
      simp [lA, lB, hA, hB, h1, h2] <;> omega

theorem prefer6_trans {a b c : Ip6Candidate} {dst : BitVec 128}
    (hab : Rfc6724Prefer6 a b dst) (hbc : Rfc6724Prefer6 b c dst) :
    Rfc6724Prefer6 a c dst := by
  rw [prefer6_iff_keyLt] at hab hbc ⊢
  unfold keyLt at hab hbc ⊢
  omega

theorem prefer6_irrefl (a : Ip6Candidate) (dst : BitVec 128) :
    ¬ Rfc6724Prefer6 a a dst := by
  rw [prefer6_iff_keyLt]
  unfold keyLt
  omega

/-- A native IPv6 address as a candidate source, deprecated or not (`d`). -/
def toCand6D (d : Bool) (c : Cidr6) : Ip6Candidate := ⟨c.address.bv, c.«prefix».val, d⟩

/-- A native IPv6 address as a candidate source, not deprecated. -/
def toCand6 (c : Cidr6) : Ip6Candidate := toCand6D false c

end IpLayerRoutes
