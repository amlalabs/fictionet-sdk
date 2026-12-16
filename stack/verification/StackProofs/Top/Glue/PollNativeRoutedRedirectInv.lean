import StackProofs.Top.Glue.PollEntryIpNativeArrivalSettle
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Icmp
import StackProofs.Top.Glue.PollEntryIpNativePrepareRoutes4
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRedirectEvict
import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop

/-! Routed native IPv4 Redirect invariant, first-hop bridge, and static-route
rerouting relation over arbitrary installed IPv4 routes, including zero or
unusable default IPv4 routers. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedRedirectInv

variable {R MB : Usize}

/-- The zero IPv4 address (`0.0.0.0`) is never a limited or directed broadcast
address of any IPv4 interface prefix list. -/
theorem bcastHop4_zero_false (e4 : List Cidr4) : bcastHop4 e4 0#u32 = false := by
  unfold bcastHop4
  rw [show decide ((0#u32 : U32).val = 4294967295) = false by decide, Bool.false_or]
  rw [List.any_eq_false]
  intro e _
  simp only [decide_eq_true_eq, not_and]
  intro hlt hdir
  unfold directed RfcFormIpReading.ipDirected at hdir
  have hlow : (~~~RfcFormIpReading.ipMask4 e.«prefix».val).getLsbD 0 = true := by
    unfold RfcFormIpReading.ipMask4
    simp only [BitVec.getLsbD_not, show (0 : Nat) < 32 by decide, decide_true, Bool.true_and, Bool.not_eq_true']
    by_cases hp0 : e.«prefix».val = 0
    · simp [hp0]
    · have hlt32 : ¬ (32 ≤ e.«prefix».val) := by omega
      simp only [hp0, hlt32, ↓reduceIte, BitVec.getLsbD_shiftLeft, show (0 : Nat) < 32 by decide]
      simp; omega
  have hbit : (((e.address.bv &&& RfcFormIpReading.ipMask4 e.«prefix».val) ||| ~~~RfcFormIpReading.ipMask4 e.«prefix».val).getLsbD 0) = true := by
    rw [BitVec.getLsbD_or, hlow, Bool.or_true]
  have hzero : ((e.address.bv &&& RfcFormIpReading.ipMask4 e.«prefix».val) ||| ~~~RfcFormIpReading.ipMask4 e.«prefix».val) = 0#32 :=
    BitVec.eq_of_toNat_eq (by simpa using hdir)
  rw [hzero] at hbit; simp at hbit

/-- The invariant of a host with static IPv4 routes. It is the native one, which asks for no
default router beside a Redirect. -/
abbrev IpNativeRoutedInv
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) : Prop :=
  IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q

/-- `PathsInv` asks for a default router beside a Redirect. -/
theorem not_pathsInv_of_zero_default_redirect {c : Config} {st : HostPaths}
    {rs rd : U32} {rt : U8} {rg : U32} (hzero : c.gateway4 = 0#u32) :
    ¬ PathsInv c (some (rs, rd, rt, rg)) st := fun hp => (hp.2.2.2 rs rd rt rg rfl).1 hzero

theorem IpNativeRoutedInv.redirUsable {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeRoutedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    RedirectUsable e4 (redirOf s.host) := by
  intro rs rd rt rg hr; unfold redirOf at hr; split_ifs at hr with hs
  have hrg : s.host.redirect4_gw = rg := congrArg (fun x => x.2.2.2) (Option.some.inj hr)
  rw [← hrg]; exact h.redirGateway hs

theorem IpNativeRoutedInv.with_now {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeRoutedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) {now' : U64}
    (hle : s.host.now.val ≤ now'.val) (hlt : now'.val < U64.max) :
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := now' } } q :=
  { h with
    pmax := h.pmax.frame rfl rfl rfl, routeCache := h.routeCache.advance_now hle
    limitLeNow := le_trans h.limitLeNow hle, nowBelowMax := hlt
    ident4Clock := h.ident4Clock.advance hle
    ident4Deadline := le_trans h.ident4Deadline (Nat.add_le_add_right hle _)
    sent4Ids := h.sent4Ids.advance hle, agedLe := le_trans h.agedLe hle }

theorem IpNativeRoutedInv.age_step {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeRoutedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) (t : Nat)
    (after : q.aged ≤ t) (by_now : t ≤ s.host.now.val) :
    ∃ keep4 keep6 qa,
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age t keep4 keep6) qa ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s qa ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths }, aged := t } := by
  obtain ⟨entries4, view4, cache4, floor4, times4⟩ := h.pmtu4
  obtain ⟨entries6, view6, count6, paths6, table6⟩ := h.pmtu
  let keep4 := IpLayerPmtu.keep4At entries4 t s.host.config.path_mtu_expiry_ms.1
  let keep6 := IpLayerPmtu.keep6At t s.host.config.path_mtu_expiry_ms.2
  let qa : Whole.State :=
    { q with pmtu4 := Whole.Pmtu4Cache.keep q.pmtu4 keep4
             paths := { q.paths with paths := q.paths.paths.filter keep6 }, aged := t }
  have floor6 : 300000 ≤ s.host.config.path_mtu_expiry_ms.2.val := by
    have := h.expiry6Min; rw [← h.cfgEq] at this; exact this
  have hAged : Whole.Aged q t keep4 keep6 qa :=
    ⟨fun i hdrop hsome => IpLayerPmtu.keep4At_dropped cache4 times4 i hdrop hsome,
     fun e he hdrop => IpLayerPmtu.keep6At_dropped floor6 _ 0 e (paths6 ▸ he) hdrop, rfl⟩
  refine ⟨keep4, keep6, qa, hAged, { h with
    pmax := h.pmax.frame rfl rfl rfl
    paths := by
      exact { h.paths with learned := fun e he => h.paths.learned e (List.mem_of_mem_filter he) }
    agedLe := by_now
    pmtu := ⟨entries6, view6, count6, by
      change q.paths.paths.filter keep6 = _; rw [paths6]; exact (IpLayerPmtu.pmtuPaths_held6_age after _).symm, table6⟩
    pmtu4 := ⟨entries4, view4, by
      change IpLayerPmtu.estimates4 (Whole.Pmtu4Cache.keep q.pmtu4 keep4) = _
      rw [IpLayerPmtu.estimates4_keep, cache4]; exact (IpLayerPmtu.ipv4CacheAtN_age after _ _ _).symm,
      floor4, IpLayerPmtu.times4_later after times4⟩ }, rfl⟩

theorem IpNativeRoutedInv.with_set_now {c e4 e6 r4 r6 g4 g6 s q}
    (hinv : IpNativeRoutedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (hle : s.host.now.val ≤ (callNow now).val) :
    ∃ h',
      Host.set_now (ipMem R MB) s.host now = ok h' ∧ h'.now = callNow now ∧ h'.limit = s.host.limit ∧
      h'.icmp = s.host.icmp ∧ redirOf h' = redirOf s.host ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  have hct : fictionet_core.layer.call_time now = ok (callNow now) := call_time_eq now
  have hlt : (callNow now).val < U64.max := by rw [callNow_val]; have := hinv.nowBelowMax; omega
  let p4 := if now >= s.host.last4_until then (0#u32, none) else s.host.last4
  let u4 := if now >= s.host.last4_until then core.num.U64.MAX else s.host.last4_until
  let p6 := if now >= s.host.last6_until then (0#u128, 0#u128, none) else s.host.last6
  let u6 := if now >= s.host.last6_until then core.num.U64.MAX else s.host.last6_until
  let h' : StackHost R MB :=
    { s.host with last4 := p4, last6 := p6, now := callNow now, last4_until := u4, last6_until := u6 }
  have hrun : Host.set_now (ipMem R MB) s.host now = ok h' := by
    unfold Host.set_now; rw [hct, bind_ok]
    by_cases h4 : now >= s.host.last4_until <;> by_cases h6 : now >= s.host.last6_until <;>
      simp [h4, h6, h', p4, u4, p6, u6]
  have hinvNow := hinv.with_now hle hlt
  have hrc' : IpConfiguredRouteCache c e6 r4 r6 { s with host := h' } := by
    refine ⟨fun hr => ?_, fun src dst nh h6 => ?_⟩
    · dsimp only [h', p4]; by_cases h4 : now >= s.host.last4_until
      · simp [h4]
      · simp [h4, hinv.routeCache.last4_empty hr]
    · dsimp only [h', p6, u6] at h6 ⊢; split_ifs at h6 with hexp
      · cases h6
      · obtain ⟨hsrc, t₀, ht₀, hhop, hlim⟩ := hinv.routeCache.last6_valid src dst nh h6
        exact ⟨hsrc, t₀, le_trans ht₀ hle, hhop, by simp only [hexp, ↓reduceIte]; exact hlim⟩
  refine ⟨h', hrun, rfl, rfl, rfl, rfl, { hinvNow with
    pmax := hinv.pmax.frame rfl rfl rfl
    last4 := fun d nh h => by
      dsimp only [h', p4] at h; by_cases h4 : now >= s.host.last4_until
      · simp [h4] at h
      · simp only [h4, ↓reduceIte] at h; exact hinv.last4 d nh h
    last4Redir := fun hr => by
      dsimp only [h', p4]; by_cases h4 : now >= s.host.last4_until
      · simp [h4]
      · simp [h4, hinv.last4Redir hr]
    routeCache := hrc' }⟩

/-! ## First-hop and static-route rerouting bridges on `ConfiguredPaths` -/

private def fallbackHop4Routed (c : Config) (e4 : List Cidr4) (sg : Option U32) : Option U32 :=
  match sg with
  | none => if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4
  | some gw => gatewayHop4 e4 gw

private theorem hop4WithStatic_eq_fallback_routed (c : Config) (e4 : List Cidr4)
    (redir : Option (U32 × U32 × U8 × U32)) (sg : Option U32) (src dst : U32) (tos : U8) :
    hop4WithStatic c e4 redir sg src dst tos =
      if direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then some dst
      else match redir with
        | some (rs, rd, rt, rg) =>
          if rs = src ∧ rd = dst ∧ rt = tos then gatewayHop4 e4 rg else fallbackHop4Routed c e4 sg
        | none => fallbackHop4Routed c e4 sg := rfl

private theorem hop4WithStatic_split_some_routed
    {c : Config} {e4 : List Cidr4} {r4 : List routes.Route4}
    {redir : Option (U32 × U32 × U8 × U32)} (usable : RedirectUsable e4 redir)
    {sg : Option U32} {src dst y : U32} {tos : U8}
    (hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false)
    (hhop : hop4WithStatic c e4 redir sg src dst tos = some y) :
    (∃ rg, redir = some (src, dst, tos, rg) ∧ y = rg) ∨
    ((∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) ∧
      fallbackHop4Routed c e4 sg = some y) := by
  rw [hop4WithStatic_eq_fallback_routed, hdir] at hhop; simp only [Bool.false_eq_true, ↓reduceIte] at hhop
  cases hred : redir with
  | none => rw [hred] at hhop; exact Or.inr ⟨(fun _ _ _ _ h => by cases h), hhop⟩
  | some qr =>
    rcases qr with ⟨rs, rd, rt, rg⟩; rw [hred] at hhop
    by_cases hm : rs = src ∧ rd = dst ∧ rt = tos
    · obtain ⟨rfl, rfl, rfl⟩ := hm; have hnb := usable rs rd rt rg hred
      simp only [and_self, ↓reduceIte, gatewayHop4, hnb, Bool.false_eq_true, Option.some.injEq] at hhop
      exact Or.inl ⟨rg, rfl, hhop.symm⟩
    · simp only [hm, ↓reduceIte] at hhop
      refine Or.inr ⟨fun rs' rd' rt' rg' h' => ?_, hhop⟩
      injection h' with hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ : rs = rs' ∧ rd = rd' ∧ rt = rt' ∧ rg = rg' :=
        ⟨congrArg Prod.fst hp, congrArg (fun x => x.2.1) hp,
         congrArg (fun x => x.2.2.1) hp, congrArg (fun x => x.2.2.2) hp⟩
      exact hm

/-- Exact equivalence between RFC `FirstHop` under `hostConfigWithStatic ... sg none`
and native `hop4WithStatic`, directly on `ConfiguredPaths` + `RedirectUsable`. -/
theorem firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {paths : HostPaths}
    (consistent : ConfiguredPaths c redir paths) (usable : RedirectUsable e4 redir)
    (hns : r4 = [] ∨ NoStaleRoute4 redir paths) (sg : Option U32) (hsg_nil : r4 = [] → sg = none)
    (src dst : U32) (tos : U8) (hop : List UInt8) :
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) paths
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
    ∃ y, hop4WithStatic c e4 redir sg src dst tos = some y ∧ hop = natBytes 4 y.val := by
  rcases hns with rfl | hns_ok
  · have hsg := hsg_nil rfl; subst hsg
    exact consistent.firstHop4_iff c e4 e6 g4 g6 redir paths src dst tos hop
  · let cfg' := hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    have hdir_cfg' : direct cfg' false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      unfold direct cfg' hostConfigWithStatic; simp only [Bool.false_eq_true, ↓reduceIte]
      exact direct4_indep c e4 e6 g4 g6 _ _
    have hnot_rep : ∀ g, ¬ Replaceable cfg' paths false g := fun g hr => by
      unfold Replaceable at hr; rw [consistent.failed] at hr; simp at hr
    constructor
    · intro hfh
      cases hfh with
      | onLink here =>
        rw [hdir_cfg'] at here; exact ⟨dst, by rw [hop4WithStatic_eq_fallback_routed, here]; simp, rfl⟩
      | cached e remote found _ _ =>
        rw [hdir_cfg'] at remote
        have hmem : e ∈ paths.routes := List.mem_of_find?_eq_some found
        have hkey : e.key = k := by unfold HostPaths.route at found; simpa using List.find?_some found
        obtain ⟨rs, rd, rt, rg, hred, hk, hgw⟩ := hns_ok e hmem (by rw [hkey])
        rw [hkey] at hk
        have hrs : rs = src := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (by injection hk)).symm
        have hrd : rd = dst := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (by injection hk)).symm
        have hrt : rt = tos := UScalar.eq_of_val_eq (by injection hk : tos.val = rt.val).symm
        subst hrs hrd hrt; have hnb := usable rs rd rt rg hred
        exact ⟨rg, by rw [hop4WithStatic_eq_fallback_routed, remote, hred]; simp [gatewayHop4, hnb], hgw⟩
      | byDefault _ remote noEntry listed _ legal =>
        rw [hdir_cfg'] at remote
        have hrem_h : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
          unfold direct; simp only [Bool.false_eq_true, ↓reduceIte]; rw [direct4_indep]; exact remote
        have hmiss : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos) := by
          intro rs rd rt rg hred ⟨rfl, rfl, rfl⟩
          exact hnot_rep _ (noEntry _ (consistent.inForce rs rd rt rg hred))
        have hred_fall : ∀ y, fallbackHop4Routed c e4 sg = some y →
            hop4WithStatic c e4 redir sg src dst tos = some y := by
          intro y hy; rw [hop4WithStatic_eq_fallback_routed, remote]; simp only [Bool.false_eq_true, ↓reduceIte]
          cases hred : redir with
          | none => exact hy
          | some qr => rcases qr with ⟨rs, rd, rt, rg⟩; simp only [hmiss rs rd rt rg hred, ↓reduceIte]; exact hy
        cases sg with
        | some gw =>
          have hgw_eq : hop = natBytes 4 gw.val := by simpa [cfg', hostConfigWithStatic, defaultGateways] using listed
          subst hgw_eq
          exact ⟨gw, hred_fall gw (by simp [fallbackHop4Routed, gatewayHop4,
            not_bcastHop4_of_legal c e4 e6 g4 g6 k rfl hrem_h gw legal]), rfl⟩
        | none =>
          by_cases hgw0 : c.gateway4 = 0#u32
          · simp [hostConfigWithStatic, defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw0] at listed
          · have hgw_eq : hop = natBytes 4 c.gateway4.val := by
              simpa [cfg', hostConfigWithStatic, defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw0] using listed
            subst hgw_eq
            exact ⟨c.gateway4, hred_fall c.gateway4 (by simp [fallbackHop4Routed, hgw0, gatewayHop4,
              not_bcastHop4_of_legal c e4 e6 g4 g6 k rfl hrem_h c.gateway4 legal]), rfl⟩
    · rintro ⟨y, hhop, rfl⟩
      cases hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
      | true =>
        rw [hop4WithStatic_eq_fallback_routed, hdir] at hhop
        simp only [↓reduceIte, Option.some.injEq] at hhop; subst hhop
        exact .onLink (by rw [hdir_cfg', hdir])
      | false =>
        have hrem : direct cfg' false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by rw [hdir_cfg', hdir]
        rcases hop4WithStatic_split_some_routed usable hdir hhop with ⟨rg, hred, hrg_eq⟩ | ⟨hmiss, hfb⟩
        · subst y
          exact .cached ⟨k, natBytes 4 rg.val⟩ hrem (consistent.inForce src dst tos rg hred) (hnot_rep _)
            (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl rg (usable src dst tos rg hred))
        · have hno_ent : ∀ e, paths.route k = some e → Replaceable cfg' paths false e.gateway := by
            intro e he; rw [route_none_of_noStaleRoute4 hns_ok src dst tos hmiss] at he; cases he
          cases sg with
          | some gw =>
            simp only [fallbackHop4Routed, gatewayHop4] at hfb
            by_cases hbc : bcastHop4 e4 gw = true
            · simp [hbc] at hfb
            · have hnb : bcastHop4 e4 gw = false := Bool.eq_false_iff.mpr hbc
              simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
              exact .byDefault (natBytes 4 gw.val) hrem hno_ent (by simp [hostConfigWithStatic, defaultGateways])
                (hnot_rep _) (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl gw hnb)
          | none =>
            simp only [fallbackHop4Routed, gatewayHop4] at hfb
            by_cases h0 : c.gateway4 = 0#u32
            · simp [h0] at hfb
            · simp only [h0, ↓reduceIte] at hfb
              by_cases hbc : bcastHop4 e4 c.gateway4 = true
              · simp [hbc] at hfb
              · have hnb : bcastHop4 e4 c.gateway4 = false := Bool.eq_false_iff.mpr hbc
                simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
                exact .byDefault (natBytes 4 c.gateway4.val) hrem hno_ent
                  (by simp [hostConfigWithStatic, defaultGateways, hostOf, RfcFormIpReading.ipHostOf, h0])
                  (hnot_rep _) (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl c.gateway4 hnb)

/-- Any next hop selected by native `hop4WithStatic` with longest-prefix witness
`hlpm` satisfies RFC `FirstHopWithStatic` on `ConfiguredPaths`. -/
theorem firstHopWithStatic_of_hop4WithStatic_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {paths : HostPaths}
    (consistent : ConfiguredPaths c redir paths) (usable : RedirectUsable e4 redir)
    (hns : r4 = [] ∨ NoStaleRoute4 redir paths) {now : Nat} {sg : Option U32} {src dst nh : U32} {tos : U8}
    (hlpm : LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now (sg.map UScalar.bv))
    (hhop : hop4WithStatic c e4 redir sg src dst tos = some nh) :
    FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 nh.val) := by
  rcases hns with rfl | hns_ok
  · have hsg : sg = none := by
      cases sg with
      | none => rfl
      | some g => simp only [List.map_nil, LongestPrefixRoute4] at hlpm; obtain ⟨_, hm, _⟩ := hlpm; cases hm
    subst hsg
    have hfh0 := (firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed (e6 := e6) (g4 := g4) (g6 := g6)
      consistent usable (Or.inl rfl) none (fun _ => rfl) src dst tos (natBytes 4 nh.val)).mpr ⟨nh, hhop, rfl⟩
    generalize hnhB : natBytes 4 nh.val = nhB at hfh0 ⊢
    cases hfh0 with
    | onLink here => exact .onLink here
    | cached e rem found unrep legal => exact .cached e rem found unrep legal
    | byDefault => exact .byDefault _ ‹_› ‹_› (by simp [LongestPrefixRoute4]) ‹_› ‹_› ‹_›
  · let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    have hdir_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      unfold direct; simp only [Bool.false_eq_true, ↓reduceIte]; exact direct4_indep c e4 e6 g4 g6 _ _
    have hnot_rep : ∀ g, ¬ Replaceable (hostOf c e4 e6 g4 g6) paths false g := fun g hr => by
      unfold Replaceable at hr; rw [consistent.failed] at hr; simp at hr
    cases hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
    | true =>
      rw [hop4WithStatic_eq_fallback_routed, hdir] at hhop
      simp only [↓reduceIte, Option.some.injEq] at hhop; subst hhop
      exact .onLink (by rw [hdir_eq, hdir])
    | false =>
      have hrem : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
        rw [hdir_eq, hdir]
      rcases hop4WithStatic_split_some_routed usable hdir hhop with ⟨rg, hred, hrg_eq⟩ | ⟨hmiss, hfb⟩
      · subst nh
        exact .cached ⟨k, natBytes 4 rg.val⟩ hrem (consistent.inForce src dst tos rg hred) (hnot_rep _)
          (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl rg (usable src dst tos rg hred))
      · have hno_ent : ∀ e, paths.route k = some e → Replaceable (hostOf c e4 e6 g4 g6) paths false e.gateway := by
          intro e he; rw [route_none_of_noStaleRoute4 hns_ok src dst tos hmiss] at he; cases he
        cases sg with
        | some gw =>
          simp only [fallbackHop4Routed, gatewayHop4] at hfb
          by_cases hbc : bcastHop4 e4 gw = true
          · simp [hbc] at hfb
          · have hnb : bcastHop4 e4 gw = false := Bool.eq_false_iff.mpr hbc
            simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
            exact .static4 gw.bv rfl hrem hno_ent (by dsimp only [k]; rw [addr4_natBytes dst]; exact hlpm)
              (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl gw hnb)
        | none =>
          simp only [fallbackHop4Routed, gatewayHop4] at hfb
          by_cases h0 : c.gateway4 = 0#u32
          · simp [h0] at hfb
          · simp only [h0, ↓reduceIte] at hfb
            by_cases hbc : bcastHop4 e4 c.gateway4 = true
            · simp [hbc] at hfb
            · have hnb : bcastHop4 e4 c.gateway4 = false := Bool.eq_false_iff.mpr hbc
              simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
              exact .byDefault (natBytes 4 c.gateway4.val) hrem hno_ent
                (by dsimp only [k]; rw [addr4_natBytes dst]; exact hlpm)
                (by simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, h0]) (hnot_rep _)
                (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl c.gateway4 hnb)

/-- When native `hop4WithStatic` returns `none`, no RFC `FirstHopWithStatic`
exists under `ConfiguredPaths`, `RedirectUsable`, `NoStaleRoute4`, and `Routes4NoBcastTie`. -/
theorem no_firstHopWithStatic_of_hop4WithStatic_none_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {paths : HostPaths}
    (consistent : ConfiguredPaths c redir paths) (usable : RedirectUsable e4 redir)
    (hns : r4 = [] ∨ NoStaleRoute4 redir paths) (htie : Routes4NoBcastTie e4 r4)
    {now : Nat} {sg : Option U32} {src dst : U32} {tos : U8}
    (hlpm : LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now (sg.map UScalar.bv))
    (hnone : hop4WithStatic c e4 redir sg src dst tos = none) :
    ¬ ∃ hop, FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop := by
  rintro ⟨hop, hfh⟩
  rcases hns with rfl | hns_ok
  · have hsg : sg = none := by
      cases sg with
      | none => rfl
      | some g => simp only [List.map_nil, LongestPrefixRoute4] at hlpm; obtain ⟨_, hm, _⟩ := hlpm; cases hm
    subst hsg
    have hfh0 : FirstHop (hostOf c e4 e6 g4 g6) paths ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop := by
      cases hfh with
      | onLink here => exact .onLink here
      | cached e rem found unrep legal => exact .cached e rem found unrep legal
      | static4 _ _ _ _ matched =>
        simp only [List.map_nil, LongestPrefixRoute4] at matched; obtain ⟨_, hm, _⟩ := matched; cases hm
      | static6 _ hv6 => cases hv6
      | byDefault => exact .byDefault _ ‹_› ‹_› ‹_› ‹_› ‹_›
    obtain ⟨y, hy, _⟩ := (firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed consistent usable (Or.inl rfl)
      none (fun _ => rfl) src dst tos hop).mp hfh0
    rw [hnone] at hy; cases hy
  · let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    have hdir_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      unfold direct; simp only [Bool.false_eq_true, ↓reduceIte]; exact direct4_indep c e4 e6 g4 g6 _ _
    have hdir_f : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
      cases hd : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
      | false => rfl
      | true => rw [hop4WithStatic_eq_fallback_routed, hd] at hnone; simp at hnone
    have hrem : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
      rw [hdir_eq, hdir_f]
    have hmiss : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos) := by
      intro rs rd rt rg hred ⟨rfl, rfl, rfl⟩
      rw [hop4WithStatic_eq_fallback_routed, hdir_f, hred] at hnone
      simp [gatewayHop4, (usable rs rd rt rg hred)] at hnone
    have hfb_none : fallbackHop4Routed c e4 sg = none := by
      rw [hop4WithStatic_eq_fallback_routed, hdir_f] at hnone; simp only [Bool.false_eq_true, ↓reduceIte] at hnone
      cases hred : redir with
      | none => rw [hred] at hnone; exact hnone
      | some qr =>
        rcases qr with ⟨rs, rd, rt, rg⟩; rw [hred] at hnone
        simp only [hmiss rs rd rt rg hred, ↓reduceIte] at hnone; exact hnone
    have hdst_a4 : addr4 k.destination = dst.bv := by dsimp only [k]; rw [addr4_natBytes dst]
    cases hfh with
    | onLink here => rw [hrem] at here; cases here
    | cached e _ found _ _ => rw [route_none_of_noStaleRoute4 hns_ok src dst tos hmiss] at found; cases found
    | static6 _ hv6 => cases hv6
    | static4 gw' _ _ _ matched legal =>
      rw [hdst_a4] at matched
      cases sg with
      | none => exact lpm4_some_not_none matched hlpm
      | some gw =>
        have hbc_gw : bcastHop4 e4 gw = true := by
          simp only [fallbackHop4Routed, gatewayHop4] at hfb_none
          by_contra hnb; simp [Bool.eq_false_iff.mpr hnb] at hfb_none
        let gw'U : U32 := UScalar.ofNat gw'.toNat (by have := gw'.isLt; change gw'.toNat ≤ 4294967295; omega)
        have hbc_gw' : bcastHop4 e4 gw'U = true := by
          have hte := htie dst.bv now gw.bv gw' hlpm matched
          have hgw_eq : UScalar.ofNat gw.bv.toNat (by have := gw.bv.isLt; change gw.bv.toNat ≤ 4294967295; omega) = gw :=
            UScalar.eq_of_val_eq (by simp)
          rw [hgw_eq, hbc_gw] at hte; exact hte.symm
        exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hrem gw'U hbc_gw' (by simpa [gw'U] using legal)
    | byDefault _ _ _ noStatic listed _ legal =>
      simp only [Bool.false_eq_true, ↓reduceIte] at noStatic; rw [addr4_natBytes dst] at noStatic
      cases sg with
      | some gw => exact lpm4_some_not_none hlpm noStatic
      | none =>
        by_cases hgw0 : c.gateway4 = 0#u32
        · simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw0] at listed
        · have hbc : bcastHop4 e4 c.gateway4 = true := by
            simp only [fallbackHop4Routed, hgw0, ↓reduceIte, gatewayHop4] at hfb_none
            by_contra hnb; simp [Bool.eq_false_iff.mpr hnb] at hfb_none
          have hg_eq : hop = natBytes 4 c.gateway4.val := by
            simpa [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw0] using listed
          subst hg_eq; exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hrem c.gateway4 hbc legal

/-- Owed-frame rerouting relation honoring live IPv4 and IPv6 static routes at
time `now`, reducing verbatim to `Whole.Rerouted` when static routes are empty. -/
def ReroutedWithStatic (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (st : HostPaths) (now : Nat)
    (owed owed' : List StackBoundary.Frame) : Prop :=
  List.Forall₂ (fun f f' =>
    f'.bytes = f.bytes ∧ f'.tos = f.tos ∧
    (f'.nextHop = f.nextHop ∨ FirstHopWithStatic cfg r4 r6 st now (Whole.frameKey f) f'.nextHop))
    owed owed'

theorem reroutedWithStatic_refl (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (st : HostPaths) (now : Nat) (owed : List StackBoundary.Frame) :
    ReroutedWithStatic cfg r4 r6 st now owed owed := by
  induction owed with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨rfl, rfl, Or.inl rfl⟩ ih

theorem reroutedWithStatic_map (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (st : HostPaths) (now : Nat)
    (owed : List StackBoundary.Frame) (r : StackBoundary.Frame → StackBoundary.Frame)
    (h : ∀ f ∈ owed, (r f).bytes = f.bytes ∧ (r f).tos = f.tos ∧
      ((r f).nextHop = f.nextHop ∨ FirstHopWithStatic cfg r4 r6 st now (Whole.frameKey f) (r f).nextHop)) :
    ReroutedWithStatic cfg r4 r6 st now owed (owed.map r) := by
  induction owed with
  | nil => exact .nil
  | cons f _ ih => exact .cons (h f List.mem_cons_self) (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem reroutedWithStatic_nil_iff (cfg : HostConfig) (st : HostPaths) (now : Nat)
    (owed owed' : List StackBoundary.Frame) :
    ReroutedWithStatic cfg [] [] st now owed owed' ↔ Whole.Rerouted cfg st owed owed' :=
  ⟨fun h => h.imp fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.imp id (firstHopWithStatic_nil_iff cfg st now _ _).mp⟩,
   fun h => h.imp fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.imp id (firstHopWithStatic_nil_iff cfg st now _ _).mpr⟩⟩

end RoutedRedirectInv

#print axioms bcastHop4_zero_false
#print axioms not_pathsInv_of_zero_default_redirect
#print axioms IpNativeRoutedInv.redirUsable
#print axioms IpNativeRoutedInv.with_now
#print axioms IpNativeRoutedInv.age_step
#print axioms IpNativeRoutedInv.with_set_now
#print axioms firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed
#print axioms firstHopWithStatic_of_hop4WithStatic_routed
#print axioms no_firstHopWithStatic_of_hop4WithStatic_none_routed
#print axioms reroutedWithStatic_refl
#print axioms reroutedWithStatic_map
#print axioms reroutedWithStatic_nil_iff

end StackGlue.Poll
