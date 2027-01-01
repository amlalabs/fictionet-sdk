import FictionetLayerIp
import Ip.Facts.Routing
import IpLayer.Lemmas.SpecFields.Routing
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Effect.Host.AnyIp
import IpLayer.Effect.IsUnicast4
import IpLayer.Effect.V4.BroadcastEverywhere4
import IpLayer.Top.Routes.Select4
import IpLayer.Top.Routes.Select6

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

theorem is_unicast4_spec (a : U32) :
    routes.is_unicast4 a ⦃ b => b = true ↔ validUnicast4 a.bv ⦄ := by
  rw [IpEffect.is_unicast4_run, WP.spec_ok, decide_eq_true_eq]
  simp only [validUnicast4, ne_eq, IpEffect.link_local_broadcast_bv]
  rfl

/-! ## Static CIDR Routing (LPM + Expiry) -/

/-- RFC 1812 §5.2.4.3 & RFC 4632 §5.1: `routes.lookup4` finds a longest-prefix
unexpired static IPv4 route, or `none` when no active route matches. -/
theorem lookup4_rfc (s : Slice routes.Route4) (len first : Usize) (dst : U32) (now : U64) :
    ∃ res, routes.lookup4 s len first dst now = ok res ∧
      LongestPrefixRoute4
        ((s.val.take len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv now.val (res.map UScalar.bv) :=
  ⟨_, IpLayerTop.lookup4_eq_selectRoute4 .., IpLayerTop.selectRoute4_longest_of_mem (fun _ => IpLayerTop.mem_triedOrder) ..⟩

/-- RFC 4632 §5.1: `routes.lookup6` finds a longest-prefix
unexpired static IPv6 route, or `none` when no active route matches. -/
theorem lookup6_rfc (s : Slice routes.Route6) (len first : Usize) (dst : U128) (now : U64) :
    ∃ res, routes.lookup6 s len first dst now = ok res ∧
      LongestPrefixRoute6
        ((s.val.take len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv now.val (res.map UScalar.bv) :=
  ⟨_, IpLayerTop.lookup6_eq_selectRoute6 .., IpLayerTop.selectRoute6_longest_of_mem (fun _ => IpLayerTop.mem_triedOrder) ..⟩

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
  obtain ⟨gateway, lookedUp, longest⟩ := lookup4_rfc sr4 h.routes4_len h.default4 dst h.now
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

/-- An address is marked duplicate in `six` iff its bits are in the duplicate list. -/
private theorem isDuplicate_iff (six : Configured6) (a : U128) :
    IpLayerHost.isDuplicate six a = true ↔
      a.bv ∈ (IpLayerHost.duplicateCidrs six).map UScalar.bv := by
  simp only [IpLayerHost.isDuplicate, List.any_eq_true, List.mem_map, decide_eq_true_eq]
  exact ⟨fun ⟨c, inside, same⟩ => ⟨c, inside, congrArg _ same⟩,
    fun ⟨c, inside, same⟩ => ⟨c, inside, UScalar.eq_of_val_eq (congrArg BitVec.toNat same)⟩⟩

/-- IPv6 `any_ip` acceptance (`v6.Host.any_ip_ours6`): accepts a valid unicast
destination not reported as a duplicate iff `any_ip` is enabled and its
longest-prefix unexpired static route points to one of this node's own IPv6
addresses. -/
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
        ((((h.six.addresses.val.zip h.six.duplicate.val).take h.six.len.val).filterMap fun p =>
          if p.2 then some p.1.address else none).map UScalar.bv)
        ((sr6.val.take h.routes6_len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv h.now.val b := by
  obtain ⟨unicast, isUnicast, valid⟩ := ok_of_spec (IpLayerHost.is_unicast6_spec dst)
  obtain ⟨gateway, lookedUp, longest⟩ := lookup6_rfc sr6 h.routes6_len h.default6 dst h.now
  choose own holds held using fun g => ok_of_spec (IpLayerHost.own6_spec mem h s6 hs6 hle6 g)
  refine ⟨_, IpEffect.any_ip_ours6_answers mem isUnicast hsr6 lookedUp fun g _ => holds g, ?_⟩
  refine AnyIpAccepts6Fields.spec ⟨fun accepted => ?_, fun routed => ?_⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at accepted
    obtain ⟨⟨⟨anyIp, isValid⟩, notDup⟩, found⟩ := accepted
    cases gateway with
    | none => simp at found
    | some gw => exact
        { any_ip := anyIp, unicast := valid.mp isValid,
          not_duplicate := fun memDup => Bool.false_ne_true (notDup.symm.trans ((isDuplicate_iff h.six dst).mpr memDup)),
          routed_own := ⟨gw.bv, longest, (any_address6 _ gw).mp ((Bool.eq_iff_iff.mp (held gw)).mp found)⟩ }
  · have notDup : IpLayerHost.isDuplicate h.six dst = false :=
      Bool.eq_false_iff.mpr fun dup => routed.not_duplicate ((isDuplicate_iff h.six dst).mp dup)
    rw [show h.config.any_ip = true from routed.any_ip, valid.mpr routed.unicast, notDup]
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
