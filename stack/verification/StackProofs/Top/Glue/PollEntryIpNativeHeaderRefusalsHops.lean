import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsAux

/-! Operative and candidate provisional `FirstHop` and no-route witnesses for
pre-offer `.Never (.TooLarge _)` and `.Never .NoRoute` refusals across
arbitrary installed IPv4 and IPv6 static route tables. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderRefusalsHops

/-- Unconditional operative IPv6 `FirstHop` witness from `ConfiguredHop6 ... (some nh)`
for arbitrary installed static routes `r6`: returns either a direct `.normal`
`FirstHop` on `hostOf` (on-link, cached, or default gateway) or a `.routed`
`FirstHop` on `hostConfigWithStatic ... none (some gw)` (off-link, uncached,
static route matched). -/
theorem ipNative_firstHop6_of_configuredHop6_some
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    {now : U64} {src : List UInt8} {dst nh : U128} {tos : Nat}
    (valid : ConfiguredPaths c redir st)
    (hConf : ConfiguredHop6 c e6 r6 now dst (some nh)) :
    let k : PathKey := ⟨true, src, natBytes 16 dst.val, tos⟩
    (∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st k hop) ∨
      ∃ gw, LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv now.val (some gw.bv) ∧
        FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some gw)) st k
          (natBytes 16 gw.val) := by
  dsimp only
  set k : PathKey := ⟨true, src, natBytes 16 dst.val, tos⟩
  obtain ⟨sg, hlpm, hhop⟩ := hConf
  by_cases hdir : direct6 (hostOf c e4 e6 g4 g6) (natBytes 16 dst.val) = true
  · exact Or.inl ⟨k.destination, .onLink hdir⟩
  · have hremote : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) = false :=
      Bool.eq_false_iff.mpr hdir
    cases hfound : st.route k with
    | some entry =>
      refine Or.inl ⟨entry.gateway, .cached entry hremote hfound ?_ rfl⟩
      intro hrep
      have hmem : entry.gateway ∈ st.failed := hrep.2.1
      rw [valid.failed] at hmem
      exact List.not_mem_nil hmem
    | none =>
      have hnotdir : ¬ (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
          e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
            (dst.bv &&& mask6Of cidr.«prefix».val)) = true) := fun hd =>
        hdir ((direct6_iff c e4 e6 g4 g6 dst).mpr hd)
      unfold hop6Of at hhop
      simp only [hnotdir, ↓reduceIte] at hhop
      cases sg with
      | none =>
        simp only [Option.getD_none] at hhop
        by_cases hg0 : c.gateway6 = 0#u128
        · simp [hg0] at hhop
        · refine Or.inl ⟨natBytes 16 c.gateway6.val,
            .byDefault (natBytes 16 c.gateway6.val) hremote (fun _ h => by rw [hfound] at h; cases h)
              ?_ (fun hrep => by have hm := hrep.2.1; rw [valid.failed] at hm; exact List.not_mem_nil hm) rfl⟩
          simp [k, defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg0]
      | some gw =>
        simp only [Option.getD_some] at hhop
        refine Or.inr ⟨gw, hlpm,
          .byDefault (natBytes 16 gw.val) hremote (fun _ h => by rw [hfound] at h; cases h)
            (by simp [k, defaultGateways, hostConfigWithStatic])
            (fun hrep => by have hm := hrep.2.1; rw [valid.failed] at hm; exact List.not_mem_nil hm) rfl⟩

/-- Unconditional operative IPv6 no-route witness from `ConfiguredHop6 ... none`
for arbitrary installed static routes `r6`: since `routeMatches6` excludes zero
gateways, no static route can have matched, forcing `c.gateway6 = 0#u128` and
no `FirstHop` on unmodified `st`. -/
theorem ipNative_no_firstHop6_of_configuredHop6_none
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    {now : U64} {src : List UInt8} {dst : U128} {tos : Nat}
    (valid : ConfiguredPaths c redir st)
    (hConf : ConfiguredHop6 c e6 r6 now dst none) :
    ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  obtain ⟨sg, hlpm, hhop⟩ := hConf
  have hnotdir : ¬ (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
      e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
        (dst.bv &&& mask6Of cidr.«prefix».val)) = true) := by
    intro hd
    unfold hop6Of at hhop
    simp only [hd, ↓reduceIte] at hhop
    cases hhop
  have hzero : sg.getD c.gateway6 = 0#u128 := by
    unfold hop6Of at hhop
    simp only [hnotdir, ↓reduceIte] at hhop
    by_cases hz : sg.getD c.gateway6 = 0#u128
    · exact hz
    · simp only [hz, ↓reduceIte] at hhop
      cases hhop
  have hsgNone : sg = none := by
    cases sg with
    | none => rfl
    | some gw =>
      simp only [Option.getD_some] at hzero
      obtain ⟨r, _, hmatch, hgw, _⟩ := hlpm
      exact False.elim (hmatch.2.2.1 (by rw [hgw, hzero]; rfl))
  subst hsgNone
  have hhopNone : hop6Of c.gateway6 e6 dst = none := by
    simpa only [Option.getD_none] using hhop.symm
  have hfh6 := ConfiguredPaths.firstHop6_of c e4 e6 g4 g6 redir st valid src dst tos
  rw [hhopNone] at hfh6
  exact hfh6

/-- Operative IPv4 `FirstHop` witness from `ConfiguredHop4 ... (some nh)` on
unmodified `st` when either `c.gateway4` is not broadcast or the cached entry is not the default router's. -/
theorem ipNative_firstHop4_of_configuredHop4_some_operative
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    {now : U64} {src dst nh : U32} {tos : U8}
    (valid : ConfiguredPaths c redir st)
    (hConf : ConfiguredHop4 c e4 r4 redir now src dst tos (some nh))
    (hClean : (c.gateway4 ≠ 0#u32 → bcastHop4 e4 c.gateway4 = false) ∨
      ∀ entry, st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ = some entry →
        entry.gateway ≠ natBytes 4 c.gateway4.val) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    (∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st k hop) ∨
      ∃ gw, LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv) ∧
        FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (some gw) none) st k
          (natBytes 4 gw.val) := by
  dsimp only
  set k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
  obtain ⟨sg, hlpm, hhop⟩ := hConf
  by_cases hdir : direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 src.val) (natBytes 4 dst.val) = true
  · exact Or.inl ⟨k.destination, .onLink hdir⟩
  · have hremote : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      Bool.eq_false_iff.mpr hdir
    have hremote4 : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      (direct4_indep c e4 e6 g4 g6 _ _).symm.trans hremote
    by_cases hhit : ∃ rs rd rt rg, redir = some (rs, rd, rt, rg) ∧ rs = src ∧ rd = dst ∧ rt = tos
    · obtain ⟨rs, rd, rt, rg, hred, rfl, rfl, rfl⟩ := hhit
      have hhopFor : hop4For c e4 redir rs rd rt = some nh := by
        unfold hop4WithStatic at hhop
        unfold hop4For
        simpa [hremote4, hred] using hhop.symm
      have hfh4 := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 redir st valid rs rd rt
      rw [hhopFor] at hfh4
      exact Or.inl ⟨natBytes 4 nh.val, hfh4.1⟩
    · have hmiss : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos) :=
        fun rs rd rt rg hr h => hhit ⟨rs, rd, rt, rg, hr, h.1, h.2.1, h.2.2⟩
      cases sg with
      | none =>
        have hhopFor : hop4For c e4 redir src dst tos = some nh := by
          have hEq : hop4WithStatic c e4 redir none src dst tos = hop4For c e4 redir src dst tos := by
            unfold hop4WithStatic hop4For
            cases redir <;> rfl
          exact hEq.symm.trans hhop.symm
        have hfh4 := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 redir st valid src dst tos
        rw [hhopFor] at hfh4
        exact Or.inl ⟨natBytes 4 nh.val, hfh4.1⟩
      | some gw =>
        rw [hop4WithStatic_of_remote_of_redirect_miss hremote4 hmiss] at hhop
        have hleg : bcastHop4 e4 gw = false := by
          have hgwHop : gatewayHop4 e4 gw = some nh := hhop.symm
          unfold gatewayHop4 at hgwHop
          cases hb : bcastHop4 e4 gw <;> simp [hb] at hgwHop ⊢
        cases hfound : st.route k with
        | none =>
          refine Or.inr ⟨gw, hlpm,
            .byDefault (natBytes 4 gw.val) hremote (fun _ h => by rw [hfound] at h; cases h)
              (by simp [defaultGateways, hostConfigWithStatic])
              (fun hrep => by have hm := hrep.2.1; rw [valid.failed] at hm; exact List.not_mem_nil hm)
              (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl gw hleg)⟩
        | some entry =>
          have hmem : entry ∈ st.routes := List.mem_of_find?_eq_some hfound
          have hkey : entry.key = k :=
            of_decide_eq_true (List.find?_some (p := fun row : RouteEntry => decide (row.key = k)) hfound)
          have hv4 : entry.key.ipv6 = false := by rw [hkey]
          rcases (valid.entries4 entry hmem) hv4 with ⟨rs, rd, rt, rg, hred, hke, _⟩ | ⟨hgnz, hgwEq⟩
          · exfalso
            have hkEq : k = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ := hkey.symm.trans hke
            exact hmiss rs rd rt rg hred
              ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.source hkEq).symm),
               UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.destination hkEq).symm),
               UScalar.eq_of_val_eq (congrArg PathKey.tos hkEq).symm⟩
          · rcases hClean with hgb | hnone
            · refine Or.inl ⟨entry.gateway, .cached entry hremote hfound
                (fun hrep => by have hm := hrep.2.1; rw [valid.failed] at hm; exact List.not_mem_nil hm) ?_⟩
              rw [hgwEq]
              exact legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl c.gateway4 (hgb hgnz)
            · exact absurd hgwEq (hnone entry hfound)

/-- Unconditional provisional IPv4 `FirstHop` witness on `staticRoutePathView`
from `ConfiguredHop4 ... (some nh)` across arbitrary `r4` and `st`. -/
theorem ipNative_firstHop4_of_configuredHop4_some_provisional
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    {now : U64} {src dst nh : U32} {tos : U8}
    (valid : ConfiguredPaths c redir st)
    (hConf : ConfiguredHop4 c e4 r4 redir now src dst tos (some nh)) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    ∃ sg4 : Option U32,
      (∀ gw, sg4 = some gw → LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv)) ∧
      FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
        (staticRoutePathView st redir false) k (natBytes 4 nh.val) := by
  dsimp only
  set k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
  have viewValid := staticRoutePathView_pathsInv (c := c) false valid
  obtain ⟨sg, hlpm, hhop⟩ := hConf
  by_cases hdir : direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 src.val) (natBytes 4 dst.val) = true
  · have hdir4 : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true :=
      (direct4_indep c e4 e6 g4 g6 _ _).symm.trans hdir
    unfold hop4WithStatic at hhop
    simp only [hdir4, ↓reduceIte, Option.some.injEq] at hhop
    subst hhop
    exact ⟨none, (fun _ h => by cases h), .onLink hdir⟩
  · have hremote : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      Bool.eq_false_iff.mpr hdir
    have hremote4 : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      (direct4_indep c e4 e6 g4 g6 _ _).symm.trans hremote
    by_cases hhit : ∃ rs rd rt rg, redir = some (rs, rd, rt, rg) ∧ rs = src ∧ rd = dst ∧ rt = tos
    · obtain ⟨rs, rd, rt, rg, hred, rfl, rfl, rfl⟩ := hhit
      have hhopFor : hop4For c e4 redir rs rd rt = some nh := by
        unfold hop4WithStatic at hhop
        unfold hop4For
        simpa [hremote4, hred] using hhop.symm
      have hfh4 := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 redir (staticRoutePathView st redir false)
        viewValid rs rd rt
      rw [hhopFor] at hfh4
      exact ⟨none, (fun _ h => by cases h), hfh4.1⟩
    · have hmiss : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos) :=
        fun rs rd rt rg hr h => hhit ⟨rs, rd, rt, rg, hr, h.1, h.2.1, h.2.2⟩
      have noRedir : ∀ entry, activeRedirect redir = some entry → entry.key ≠ k := by
        intro entry hact hsame
        cases hred : redir with
        | none => simp [activeRedirect, hred] at hact
        | some p =>
          obtain ⟨rs, rd, rt, rg⟩ := p
          simp only [activeRedirect, hred, Option.map_some, Option.some.injEq] at hact
          rw [← hact] at hsame
          exact hmiss rs rd rt rg hred
            ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.source hsame)),
             UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.destination hsame)),
             UScalar.eq_of_val_eq (congrArg PathKey.tos hsame)⟩
      cases sg with
      | none =>
        have hhopFor : hop4For c e4 redir src dst tos = some nh := by
          have hEq : hop4WithStatic c e4 redir none src dst tos = hop4For c e4 redir src dst tos := by
            unfold hop4WithStatic hop4For
            cases redir <;> rfl
          exact hEq.symm.trans hhop.symm
        have hfh4 := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 redir (staticRoutePathView st redir false)
          viewValid src dst tos
        rw [hhopFor] at hfh4
        exact ⟨none, (fun _ h => by cases h), hfh4.1⟩
      | some gw =>
        rw [hop4WithStatic_of_remote_of_redirect_miss hremote4 hmiss] at hhop
        have hgwHop : gatewayHop4 e4 gw = some nh := hhop.symm
        unfold gatewayHop4 at hgwHop
        have hleg : bcastHop4 e4 gw = false := by
          cases hb : bcastHop4 e4 gw <;> simp [hb] at hgwHop ⊢
        simp only [hleg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hgwHop
        subst hgwHop
        refine ⟨some gw, fun gw' h => by injection h with h; subst h; exact hlpm, ?_⟩
        exact (staticRoutePathView_firstHop_iff valid
          (cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) (some gw) none)
          (k := k) (router := natBytes 4 gw.val) noRedir hremote rfl).mpr
          ⟨rfl, legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl gw hleg⟩

/-- Operative IPv4 no-route witness from `ConfiguredHop4 ... none` on
unmodified `st`: unconditional whenever no static route matched (`sg = none`) or
an active Redirect matched; for a matching broadcast static route, requires only
the exclusion of a stale non-broadcast cached default route at `k`. -/
theorem ipNative_no_firstHop4_of_configuredHop4_none_operative
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    {now : U64} {src dst : U32} {tos : U8}
    (valid : ConfiguredPaths c redir st)
    (hConf : ConfiguredHop4 c e4 r4 redir now src dst tos none)
    (hNoStale :
      (∃ gw : U32, LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv)) →
      st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ = none ∨
        c.gateway4 = 0#u32 ∨ bcastHop4 e4 c.gateway4 = true) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    (¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st k hop) ∨
      ∃ gw, LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv) ∧
        ¬ ∃ hop, FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (some gw) none) st k hop := by
  dsimp only
  set k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
  obtain ⟨sg, hlpm, hhop⟩ := hConf
  have hremote4 : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
    cases hd : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
    | false => rfl
    | true => unfold hop4WithStatic at hhop; simp [hd] at hhop
  have hremote : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
    (direct4_indep c e4 e6 g4 g6 _ _).trans hremote4
  by_cases hhit : ∃ rs rd rt rg, redir = some (rs, rd, rt, rg) ∧ rs = src ∧ rd = dst ∧ rt = tos
  · obtain ⟨rs, rd, rt, rg, hred, rfl, rfl, rfl⟩ := hhit
    have hhopFor : hop4For c e4 redir rs rd rt = none := by
      unfold hop4WithStatic at hhop
      unfold hop4For
      simpa [hremote4, hred] using hhop.symm
    have hfh4 := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 redir st valid rs rd rt
    rw [hhopFor] at hfh4
    exact Or.inl hfh4
  · have hmiss : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos) :=
      fun rs rd rt rg hr h => hhit ⟨rs, rd, rt, rg, hr, h.1, h.2.1, h.2.2⟩
    cases sg with
    | none =>
      have hhopFor : hop4For c e4 redir src dst tos = none := by
        have hEq : hop4WithStatic c e4 redir none src dst tos = hop4For c e4 redir src dst tos := by
          unfold hop4WithStatic hop4For
          cases redir <;> rfl
        exact hEq.symm.trans hhop.symm
      have hfh4 := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 redir st valid src dst tos
      rw [hhopFor] at hfh4
      exact Or.inl hfh4
    | some gw =>
      rw [hop4WithStatic_of_remote_of_redirect_miss hremote4 hmiss] at hhop
      have hgwHop : gatewayHop4 e4 gw = none := hhop.symm
      have hbcast : bcastHop4 e4 gw = true := by
        unfold gatewayHop4 at hgwHop
        cases hb : bcastHop4 e4 gw <;> simp [hb] at hgwHop ⊢
      refine Or.inr ⟨gw, hlpm, ?_⟩
      rintro ⟨hop, hfh⟩
      cases hfh with
      | onLink hdir =>
        change direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = true at hdir
        rw [hremote] at hdir
        cases hdir
      | cached entry _ hfound _ hlegal =>
        have hmem : entry ∈ st.routes := List.mem_of_find?_eq_some hfound
        have hkey : entry.key = k :=
          of_decide_eq_true (List.find?_some (p := fun row : RouteEntry => decide (row.key = k)) hfound)
        have hv4 : entry.key.ipv6 = false := by rw [hkey]
        rcases (valid.entries4 entry hmem) hv4 with ⟨rs, rd, rt, rg, hred, hke, _⟩ | ⟨hgnz, hgwEq⟩
        · have hkEq : k = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ := hkey.symm.trans hke
          exact hmiss rs rd rt rg hred
            ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.source hkEq).symm),
             UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.destination hkEq).symm),
             UScalar.eq_of_val_eq (congrArg PathKey.tos hkEq).symm⟩
        · rcases hNoStale ⟨gw, hlpm⟩ with hnone | hg0 | hgb
          · rw [hnone] at hfound; cases hfound
          · exact hgnz hg0
          · rw [hgwEq] at hlegal
            exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hremote c.gateway4 hgb hlegal
      | byDefault g _ _ hlisted _ hlegal =>
        simp only [k, defaultGateways, hostConfigWithStatic, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton] at hlisted
        subst hlisted
        exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hremote gw hbcast hlegal

/-- Unconditional provisional IPv4 no-route witness on `staticRoutePathView`
from `ConfiguredHop4 ... none` across arbitrary `r4` and `st`. -/
theorem ipNative_no_firstHop4_of_configuredHop4_none_provisional
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    {now : U64} {src dst : U32} {tos : U8}
    (valid : ConfiguredPaths c redir st)
    (hConf : ConfiguredHop4 c e4 r4 redir now src dst tos none) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    ∃ sg4 : Option U32,
      (∀ gw, sg4 = some gw → LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv)) ∧
      ¬ ∃ hop, FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
        (staticRoutePathView st redir false) k hop := by
  dsimp only
  set k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
  have viewValid := staticRoutePathView_pathsInv (c := c) false valid
  by_cases hhit : ∃ rs rd rt rg, redir = some (rs, rd, rt, rg) ∧ rs = src ∧ rd = dst ∧ rt = tos
  · obtain ⟨rs, rd, rt, rg, hred, rfl, rfl, rfl⟩ := hhit
    obtain ⟨_, _, hhop⟩ := hConf
    have hremote4 : direct4 (hostOf c e4 [] [] []) (natBytes 4 rs.val) (natBytes 4 rd.val) = false := by
      cases hd : direct4 (hostOf c e4 [] [] []) (natBytes 4 rs.val) (natBytes 4 rd.val) with
      | false => rfl
      | true => unfold hop4WithStatic at hhop; simp [hd] at hhop
    have hhopFor : hop4For c e4 redir rs rd rt = none := by
      unfold hop4WithStatic at hhop
      unfold hop4For
      simpa [hremote4, hred] using hhop.symm
    have hfh4 := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 redir (staticRoutePathView st redir false)
      viewValid rs rd rt
    rw [hhopFor] at hfh4
    exact ⟨none, (fun _ h => by cases h), hfh4⟩
  · have hmiss : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos) :=
      fun rs rd rt rg hr h => hhit ⟨rs, rd, rt, rg, hr, h.1, h.2.1, h.2.2⟩
    have noRedir : ∀ entry, activeRedirect redir = some entry → entry.key ≠ k := by
      intro entry hact hsame
      cases hred : redir with
      | none => simp [activeRedirect, hred] at hact
      | some p =>
        obtain ⟨rs, rd, rt, rg⟩ := p
        simp only [activeRedirect, hred, Option.map_some, Option.some.injEq] at hact
        rw [← hact] at hsame
        exact hmiss rs rd rt rg hred
          ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.source hsame)),
           UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.destination hsame)),
           UScalar.eq_of_val_eq (congrArg PathKey.tos hsame)⟩
    have hviewMiss : (staticRoutePathView st redir false).route k = none :=
      staticRoutePathView_lookup_miss (k := k) noRedir
    rcases ipNative_no_firstHop4_of_configuredHop4_none_operative viewValid hConf
        (fun _ => Or.inl hviewMiss) with hno | ⟨gw, hlpm, hno⟩
    · exact ⟨none, (fun _ h => by cases h), hno⟩
    · exact ⟨some gw, (fun gw' h => by injection h with h; subst h; exact hlpm), hno⟩

end NativeHeaderRefusalsHops

#print axioms ipNative_firstHop6_of_configuredHop6_some
#print axioms ipNative_no_firstHop6_of_configuredHop6_none
#print axioms ipNative_firstHop4_of_configuredHop4_some_operative
#print axioms ipNative_firstHop4_of_configuredHop4_some_provisional
#print axioms ipNative_no_firstHop4_of_configuredHop4_none_operative
#print axioms ipNative_no_firstHop4_of_configuredHop4_none_provisional

end StackGlue.Poll
