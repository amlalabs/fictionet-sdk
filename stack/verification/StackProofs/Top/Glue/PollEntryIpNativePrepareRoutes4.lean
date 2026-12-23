import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop
import StackProofs.Top.Glue.PollEntryIpNativePrepareOwed
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Timeout
import StackProofs.Effect.ErrorCut
import StackProofs.Top.Glue.ZeroNoErrorAbout4Facts
import StackProofs.Effect.CutEnds

/-! IPv4 static-route alignment (`IpNativeStaticRoutes4Clean`, `ConfiguredHop4` ↔
`FirstHopWithStatic`) and `Expire4ReplyOk` bridge lemmas over the full `68..65535`
device MTU range (`IpNativeEvolvedInv`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrepareRoutes4

variable {R MB : Usize}

/-- Condition under which live IPv4 static routes `r4` align identically with
`FirstHopWithStatic`: when `r4` is nonempty, `paths.routes` carries no stale
default-gateway IPv4 entries (only active IPv4 Redirects), and no two routes
in `r4` with the same prefix length disagree on broadcast-gateway legality.
Holds vacuously whenever `r4 = []`, and holds automatically after any
`Stack.configure` commit whose static IPv4 gateways are non-broadcast. -/
structure IpNativeStaticRoutes4Clean
    (e4 : List Cidr4) (r4 : List routes.Route4)
    (s : StackDriven.IpState R MB) (paths : HostPaths) : Prop where
  noStaleDefault : r4 ≠ [] → ∀ e ∈ paths.routes, e.key.ipv6 = false →
    ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧
      e.gateway = natBytes 4 rg.val
  noBroadcastTie : ∀ r₁ ∈ r4, ∀ r₂ ∈ r4,
    r₁.prefix_len = r₂.prefix_len →
    bcastHop4 e4 r₁.gateway = true → bcastHop4 e4 r₂.gateway = true

theorem IpNativeStaticRoutes4Clean.of_empty
    (e4 : List Cidr4) (s : StackDriven.IpState R MB) (paths : HostPaths) :
    IpNativeStaticRoutes4Clean e4 [] s paths where
  noStaleDefault h := absurd rfl h
  noBroadcastTie _ hr := by cases hr

theorem IpNativeStaticRoutes4Clean.of_same_redir_routes
    {e4 : List Cidr4} {r4 : List routes.Route4}
    {s s' : StackDriven.IpState R MB} {paths paths' : HostPaths}
    (h : IpNativeStaticRoutes4Clean e4 r4 s paths)
    (hRedir : redirOf s'.host = redirOf s.host) (hRoutes : paths'.routes = paths.routes) :
    IpNativeStaticRoutes4Clean e4 r4 s' paths' where
  noStaleDefault hr4 e he hv4 := by
    rw [hRedir]; exact h.noStaleDefault hr4 e (hRoutes ▸ he) hv4
  noBroadcastTie := h.noBroadcastTie

/-- Installed routes exclude stale default-gateway entries. -/
theorem IpNativeStaticRoutes4Clean.noStaleRoute4
    {e4 : List Cidr4} {r4 : List routes.Route4}
    {s : StackDriven.IpState R MB} {paths : HostPaths}
    (clean : IpNativeStaticRoutes4Clean e4 r4 s paths) :
    r4 = [] ∨ NoStaleRoute4 (redirOf s.host) paths := by
  by_cases empty : r4 = []
  · exact Or.inl empty
  · exact Or.inr (clean.noStaleDefault empty)

/-- The prepare invariant implies agreement on broadcast classification
for longest-prefix matches to the same destination at the same clock. -/
theorem IpNativeStaticRoutes4Clean.toRoutes4NoBcastTie
    {e4 : List Cidr4} {r4 : List routes.Route4}
    {s : StackDriven.IpState R MB} {paths : HostPaths}
    (clean : IpNativeStaticRoutes4Clean e4 r4 s paths) : Routes4NoBcastTie e4 r4 := by
  intro dst now gw₁ gw₂ first second
  obtain ⟨route₁, member₁, matches₁, gateway₁, longest₁⟩ := first
  obtain ⟨route₂, member₂, matches₂, gateway₂, longest₂⟩ := second
  obtain ⟨row₁, rowMember₁, rfl⟩ := List.mem_map.mp member₁
  obtain ⟨row₂, rowMember₂, rfl⟩ := List.mem_map.mp member₂
  have sameLength : row₁.prefix_len = row₂.prefix_len := by
    apply UScalar.eq_of_val_eq
    exact Nat.le_antisymm (longest₂ _ (List.mem_map_of_mem rowMember₁) matches₁)
      (longest₁ _ (List.mem_map_of_mem rowMember₂) matches₂)
  have convert₁ : UScalar.ofNat gw₁.toNat (by have := gw₁.isLt; change gw₁.toNat ≤ 4294967295; omega) =
      row₁.gateway := by
    apply UScalar.eq_of_val_eq
    exact (congrArg BitVec.toNat gateway₁).symm
  have convert₂ : UScalar.ofNat gw₂.toNat (by have := gw₂.isLt; change gw₂.toNat ≤ 4294967295; omega) =
      row₂.gateway := by
    apply UScalar.eq_of_val_eq
    exact (congrArg BitVec.toNat gateway₂).symm
  rw [convert₁, convert₂, Bool.eq_iff_iff]
  exact ⟨clean.noBroadcastTie row₁ rowMember₁ row₂ rowMember₂ sameLength,
    clean.noBroadcastTie row₂ rowMember₂ row₁ rowMember₁ sameLength.symm⟩

private theorem addr4_natBytes4 (dst : U32) :
    addr4 (natBytes 4 dst.val) = dst.bv := by
  unfold addr4
  rw [beNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt (u32_lt dst)]
  exact BitVec.eq_of_toNat_eq (by simp)

private theorem toSpecRoute4_map_eq (r4 : List routes.Route4) :
    r4.map toSpecRoute4 = staticRoutes4Of r4 := rfl

private theorem firstHopWithStatic_v4_iff_of_nil
    (cfg : HostConfig) (r6 : List routes.Route6) (st : HostPaths) (now : Nat)
    (k : PathKey) (hk : k.ipv6 = false) (hop : List UInt8) :
    FirstHopWithStatic cfg [] r6 st now k hop ↔ FirstHop cfg st k hop := by
  constructor
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | static4 _ _ _ _ matched =>
      simp only [List.map_nil, LongestPrefixRoute4] at matched
      rcases matched with ⟨r, hr, _⟩; cases hr
    | static6 _ hv6 => rw [hk] at hv6; cases hv6
    | byDefault _ remote noEntry _ listed usable legal =>
      exact .byDefault hop remote noEntry listed usable legal
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | byDefault _ remote noEntry listed usable legal =>
      refine .byDefault hop remote noEntry ?_ listed usable legal
      simp [hk, LongestPrefixRoute4]

private def fallbackHop4 (c : Config) (e4 : List Cidr4) : Option U32 → Option U32
  | none => if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4
  | some gw => gatewayHop4 e4 gw

private theorem hop4WithStatic_eq_of_not_direct (c : Config) (e4 : List Cidr4)
    (redir : Option (U32 × U32 × U8 × U32)) (sg : Option U32) (src dst : U32) (tos : U8)
    (hd : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false) :
    hop4WithStatic c e4 redir sg src dst tos =
      match redir with
      | some (rs, rd, rt, rg) =>
        if rs = src ∧ rd = dst ∧ rt = tos then gatewayHop4 e4 rg else fallbackHop4 c e4 sg
      | none => fallbackHop4 c e4 sg := by
  unfold hop4WithStatic
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  cases redir <;> cases sg <;> rfl

/-- A native IPv4 hop supplies the matching RFC first hop with an aligned route cache. -/
theorem firstHopWithStatic_of_configuredHop4_some_of_noStaleRoute4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {paths : HostPaths}
    (hPaths : ConfiguredPaths c (redirOf s.host) paths)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) paths)
    {now : U64} {src dst nh : U32} {tos : U8}
    (hHop : ConfiguredHop4 c e4 r4 (redirOf s.host) now src dst tos (some nh)) :
    FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 nh.val) := by
  by_cases hr4 : r4 = []
  · subst hr4
    rw [firstHopWithStatic_v4_iff_of_nil _ _ _ _ _ rfl]
    have hEq := configuredHop4_empty.mp hHop
    have hfh := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 (redirOf s.host) paths hPaths src dst tos
    rw [← hEq] at hfh; exact hfh.1
  · obtain ⟨sg, hlpm, hEq⟩ := hHop
    have hf := hPaths.failed; have hred := hPaths.inForce
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    have hd_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
    have hrep : ∀ g, ¬ Replaceable (hostOf c e4 e6 g4 g6) paths false g := by
      intro g hr; unfold Replaceable at hr; rw [hf] at hr; exact List.not_mem_nil hr.2.1
    by_cases hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true
    · unfold hop4WithStatic at hEq
      simp only [hdir, ↓reduceIte, Option.some.injEq] at hEq
      subst hEq
      exact .onLink (hd_eq.trans hdir)
    · have hdf_b : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
        Bool.eq_false_iff.mpr hdir
      have hdf : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
        hd_eq.trans hdf_b
      rw [hop4WithStatic_eq_of_not_direct _ _ _ _ _ _ _ hdf_b] at hEq
      have hlegal_of_gw : ∀ g : U32, gatewayHop4 e4 g = some nh →
          nh = g ∧ LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k (natBytes 4 g.val) := by
        intro g hg
        unfold gatewayHop4 at hg
        by_cases hb : bcastHop4 e4 g = true
        · simp [hb] at hg
        · have hbf : bcastHop4 e4 g = false := Bool.eq_false_iff.mpr hb
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hg
          exact ⟨hg.symm, legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl g hbf⟩
      have hfallback : (∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) →
          fallbackHop4 c e4 sg = some nh →
          FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val k (natBytes 4 nh.val) := by
        intro hno_red hfb
        have hnoEntry : ∀ e, paths.route k = some e → Replaceable (hostOf c e4 e6 g4 g6) paths false e.gateway := by
          intro e hfound
          exfalso
          have hmem := List.mem_of_find?_eq_some hfound
          have hpred := List.find?_some hfound
          simp only [decide_eq_true_eq] at hpred
          obtain ⟨rs, rd, rt, rg, hr_eq, hkeq, _⟩ := (noStale.resolve_left hr4) e hmem (by rw [hpred])
          have hkey_eq : k = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ := hpred.symm.trans hkeq
          apply hno_red rs rd rt rg hr_eq
          have h1 := congrArg PathKey.source hkey_eq
          have h2 := congrArg PathKey.destination hkey_eq
          have h3 := congrArg PathKey.tos hkey_eq
          dsimp only [k] at h1 h2 h3
          exact ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1.symm),
                 UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h2.symm),
                 UScalar.eq_of_val_eq h3.symm⟩
        cases sg with
        | some gw =>
          dsimp only [fallbackHop4] at hfb
          obtain ⟨hnh_eq, hleg⟩ := hlegal_of_gw gw hfb
          rw [hnh_eq]
          exact .static4 gw.bv rfl hdf hnoEntry
            (by rw [toSpecRoute4_map_eq, show addr4 k.destination = dst.bv from addr4_natBytes4 dst]; exact hlpm)
            hleg
        | none =>
          dsimp only [fallbackHop4] at hfb
          by_cases hg0 : c.gateway4 = 0#u32
          · simp [hg0] at hfb
          · simp only [hg0, ↓reduceIte] at hfb
            obtain ⟨hnh_eq, hleg⟩ := hlegal_of_gw c.gateway4 hfb
            rw [hnh_eq]
            refine .byDefault (natBytes 4 c.gateway4.val) hdf hnoEntry ?_ ?_ (hrep _) hleg
            · show LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 k.destination) now.val none
              rw [toSpecRoute4_map_eq, show addr4 k.destination = dst.bv from addr4_natBytes4 dst]
              exact hlpm
            · simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg0]
      cases hred_eq : redirOf s.host with
      | none =>
        rw [hred_eq] at hEq
        exact hfallback (fun _ _ _ _ h => by rw [hred_eq] at h; cases h) hEq.symm
      | some q4 =>
        rcases q4 with ⟨rs, rd, rt, rg⟩
        rw [hred_eq] at hEq
        dsimp only at hEq
        by_cases hmatch : rs = src ∧ rd = dst ∧ rt = tos
        · obtain ⟨rfl, rfl, rfl⟩ := hmatch
          simp only [and_self, ↓reduceIte] at hEq
          obtain ⟨hnh_eq, hleg⟩ := hlegal_of_gw rg hEq.symm
          have hfound := hred rs rd rt rg hred_eq
          rw [hnh_eq]
          exact .cached ⟨k, natBytes 4 rg.val⟩ hdf hfound (hrep _) hleg
        · simp only [hmatch, ↓reduceIte] at hEq
          exact hfallback (fun rs' rd' rt' rg' h => by
            rw [hred_eq, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact hmatch) hEq.symm

/-- The prepare invariant supplies the route-cache condition for a positive first-hop result. -/
theorem firstHopWithStatic_of_configuredHop4_some
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {paths : HostPaths}
    (hPaths : ConfiguredPaths c (redirOf s.host) paths)
    (hClean : IpNativeStaticRoutes4Clean e4 r4 s paths)
    {now : U64} {src dst nh : U32} {tos : U8}
    (hHop : ConfiguredHop4 c e4 r4 (redirOf s.host) now src dst tos (some nh)) :
    FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 nh.val) :=
  firstHopWithStatic_of_configuredHop4_some_of_noStaleRoute4 hPaths hClean.noStaleRoute4 hHop

/-- An absent native IPv4 hop excludes an RFC first hop when active
longest-prefix matches agree on broadcast legality for the same lookup. -/
theorem no_firstHopWithStatic_of_configuredHop4_none_of_noBcastTie
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {paths : HostPaths}
    (hPaths : ConfiguredPaths c (redirOf s.host) paths)
    (hRedir : RedirUnicast e4 (redirOf s.host))
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) paths)
    (noTie : Routes4NoBcastTie e4 r4)
    {now : U64} {src dst : U32}
    (hNone : ConfiguredHop4 c e4 r4 (redirOf s.host) now src dst 0#u8 none) :
    ¬ ∃ hop, FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, 0⟩ hop := by
  by_cases hr4 : r4 = []
  · subst hr4
    rintro ⟨hop, hfh⟩
    rw [firstHopWithStatic_v4_iff_of_nil _ _ _ _ _ rfl] at hfh
    have none4 := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 (redirOf s.host) paths hPaths src dst 0#u8
    rw [← configuredHop4_empty.mp hNone] at none4
    exact none4 ⟨hop, hfh⟩
  · obtain ⟨sg, hlpm, hEq⟩ := hNone
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, 0⟩
    have hd_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
    have hdf_b : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
      cases h : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
      | false => rfl
      | true => unfold hop4WithStatic at hEq; simp [h] at hEq
    have hdf : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      hd_eq.trans hdf_b
    rw [hop4WithStatic_eq_of_not_direct _ _ _ _ _ _ _ hdf_b] at hEq
    have hno_red_match : ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) →
        ¬ (rs = src ∧ rd = dst ∧ rt = 0#u8) := by
      intro rs rd rt rg hr hmatch
      rw [hr] at hEq; dsimp only at hEq
      simp only [hmatch] at hEq
      have hrg := (hRedir rs rd rt rg hr)
      simp [gatewayHop4, hrg] at hEq
    have hfb_none : fallbackHop4 c e4 sg = none := by
      cases hr : redirOf s.host with
      | none => rw [hr] at hEq; exact hEq.symm
      | some q4 =>
        rcases q4 with ⟨rs, rd, rt, rg⟩
        rw [hr] at hEq; dsimp only at hEq
        simp only [hno_red_match rs rd rt rg hr, ↓reduceIte] at hEq
        exact hEq.symm
    rintro ⟨hop, hfh⟩
    cases hfh with
    | onLink here => rw [hdf] at here; exact Bool.noConfusion here
    | static6 _ hv6 => cases hv6
    | cached e _ found _ _ =>
      have hmem := List.mem_of_find?_eq_some found
      have hpred := List.find?_some found
      simp only [decide_eq_true_eq] at hpred
      obtain ⟨rs, rd, rt, rg, hr_eq, hkeq, _⟩ := (noStale.resolve_left hr4) e hmem (by rw [hpred])
      have hkey_eq : k = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ := hpred.symm.trans hkeq
      apply hno_red_match rs rd rt rg hr_eq
      have h1 := congrArg PathKey.source hkey_eq
      have h2 := congrArg PathKey.destination hkey_eq
      have h3 := congrArg PathKey.tos hkey_eq
      dsimp only [k] at h1 h2 h3
      exact ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1.symm),
             UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h2.symm),
             UScalar.eq_of_val_eq h3.symm⟩
    | static4 gw' _ _ _ matched legal =>
      rw [toSpecRoute4_map_eq, show addr4 k.destination = dst.bv from addr4_natBytes4 dst] at matched
      cases sg with
      | none =>
        obtain ⟨r', hr', hmat', _⟩ := matched
        exact hlpm r' hr' hmat'
      | some gw =>
        dsimp only [fallbackHop4] at hfb_none
        have hbc1 : bcastHop4 e4 gw = true := by
          unfold gatewayHop4 at hfb_none
          cases hb : bcastHop4 e4 gw with
          | true => rfl
          | false => simp [hb] at hfb_none
        have agrees := noTie dst.bv now.val gw.bv gw' hlpm matched
        have convert : (UScalar.ofNat gw.bv.toNat
            (by have bound := gw.bv.isLt; change gw.bv.toNat ≤ 4294967295; omega) : U32) = gw := by
          apply UScalar.eq_of_val_eq
          simp
        rw [convert, hbc1] at agrees
        let selected : U32 := UScalar.ofNat gw'.toNat
          (by have bound := gw'.isLt; change gw'.toNat ≤ 4294967295; omega)
        exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hdf selected agrees.symm legal
    | byDefault g _ _ noStatic listed _ legal =>
      have hnoS : LongestPrefixRoute4 (staticRoutes4Of r4) dst.bv now.val none := by
        simpa [k, toSpecRoute4_map_eq, addr4_natBytes4] using noStatic
      cases sg with
      | some gw =>
        obtain ⟨r1, hr1, hm1, _⟩ := hlpm
        exact hnoS r1 hr1 hm1
      | none =>
        dsimp only [fallbackHop4] at hfb_none
        by_cases hg0 : c.gateway4 = 0#u32
        · simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg0] at listed
        · simp only [hg0, ↓reduceIte] at hfb_none
          have hbc : bcastHop4 e4 c.gateway4 = true := by
            unfold gatewayHop4 at hfb_none
            cases hb : bcastHop4 e4 c.gateway4 with
            | true => rfl
            | false => simp [hb] at hfb_none
          have hgeq : hop = natBytes 4 c.gateway4.val := by
            simpa [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg0] using listed
          rw [hgeq] at legal
          exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hdf c.gateway4 hbc legal

/-- The prepare invariant supplies the cache and active-route agreement needed by the negative first-hop result. -/
theorem no_firstHopWithStatic_of_configuredHop4_none
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {paths : HostPaths}
    (hPaths : ConfiguredPaths c (redirOf s.host) paths)
    (hRedir : RedirUnicast e4 (redirOf s.host))
    (hClean : IpNativeStaticRoutes4Clean e4 r4 s paths)
    {now : U64} {src dst : U32}
    (hNone : ConfiguredHop4 c e4 r4 (redirOf s.host) now src dst 0#u8 none) :
    ¬ ∃ hop, FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, 0⟩ hop :=
  no_firstHopWithStatic_of_configuredHop4_none_of_noBcastTie hPaths hRedir
    hClean.noStaleRoute4 hClean.toRoutes4NoBcastTie hNone

/-- The IPv4 path key read from wire bytes carrying `d` equals `key4Datagram d`. -/
theorem key4_of_carries4 {d : Ipv4Datagram} {f : StackBoundary.Frame}
    (h : Whole.Carries4 d f) :
    Whole.key4 f.bytes = Whole.key4Datagram d := by
  have hm := h.1.2.2.2.2
  unfold ipv4Meaning at hm
  dsimp only at hm
  split at hm
  · rename_i hcond
    cases hopt : interpretAll (frameIpv4Options 20 (slice f.bytes 20 (v4HeaderLen f.bytes - 20))).items true true with
    | error _ => rw [hopt] at hm; cases hm
    | ok opts =>
      rw [hopt] at hm
      have hd := Option.some.inj hm
      subst hd
      have h20 : 20 ≤ f.bytes.length := hcond.1
      have hsrc : source4 f.bytes = natBytes 4 (BitVec.ofNat 32 (v4Src f.bytes)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold v4Src; exact beNat_lt f.bytes 12 4)]
        exact IpLayerWireFacts.slice_natBytes f.bytes 12 4 (by omega)
      have hdst : destination4 f.bytes = natBytes 4 (BitVec.ofNat 32 (v4Dst f.bytes)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold v4Dst; exact beNat_lt f.bytes 16 4)]
        exact IpLayerWireFacts.slice_natBytes f.bytes 16 4 (by omega)
      have htos : v4Tos f.bytes = (BitVec.ofNat 8 (v4Tos f.bytes)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold v4Tos byteAt; cases f.bytes[1]? <;> simp; exact UInt8.toNat_lt _)]
      unfold Whole.key4 Whole.key4Datagram
      dsimp only
      rw [hsrc, hdst]
      congr 1
  · cases hm

/-- The IPv4 path key of a frame that carries the error `full`, whole or cut, is that of `full`. -/
theorem key4_of_carriesCut {mtu : Nat} {quote : Slice U8} {full : Ipv4Datagram} {f : StackBoundary.Frame}
    (sent : StackEffect.CarriesCut mtu quote full f) : Whole.key4 f.bytes = Whole.key4Datagram full := by
  obtain ⟨_, carries, same⟩ := sent.key
  rw [key4_of_carries4 carries, same]

/-- A frame that carries the error `full` is the reply the rules allow within the host's limit. -/
theorem carries4Reply_of_carriesCut {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {quote : Slice U8} {full : Ipv4Datagram} {f : StackBoundary.Frame}
    {orig : List UInt8} (paths : HostPaths) (sent : StackEffect.CarriesCut c.mtu.val quote full f)
    (quoted : wire quote.val = orig.take (v4HeaderLen orig + 8)) (fits : f.bytes.length ≤ c.mtu.val) :
    let limit := min (hostOf c e4 e6 g4 g6).mtu4
      (paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram full))
    ∃ out, (out = full ∨ QuoteCut limit orig full out) ∧ Carries4Reply limit out [f] := by
  have limit : min (hostOf c e4 e6 g4 g6).mtu4
      (paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram full)) = c.mtu.val := by
    rw [sendLimit_hostOf]
    simp only [show (key4Datagram full).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hostOf, RfcFormIpReading.ipHostOf, min_self]
  dsimp only
  rw [limit]
  exact sent.reply quoted fits

/-- A legal IPv4 expiry response is impossible when each local source has
no native hop and the active longest-prefix route choices agree. -/
theorem no_expire4ReplyOk_of_all_none_of_noBcastTie
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (noTie : Routes4NoBcastTie e4 r4)
    {eff : U64} {srcU : U32} {z : Host.Zero}
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv)
    (hall_none : ∀ e ∈ e4, ConfiguredHop4 c e4 r4 (redirOf s.host) eff e.address srcU 0#u8 none) :
    ¬ ∃ fs, Expire4ReplyOk c₀ (st.hostConfig c₀) st.routes4 st.routes6 st.q.paths eff.val z fs := by
  rintro ⟨fs, hne, _, out, sent, x, herr, hcut, hcar, hfw⟩
  obtain ⟨f0, hf0_mem⟩ := List.exists_mem_of_ne_nil fs hne
  have hf0_fh := (hfw f0 hf0_mem).2.2
  have hf0_tos := (hfw f0 hf0_mem).2.1
  have hown : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 out.header.src.toNat) = true := by
    rw [hHost] at herr; exact (herr.fields).src_own
  let hsrc_u : U32 := UScalar.ofNat out.header.src.toNat (by have := out.header.src.isLt; change out.header.src.toNat ≤ 4294967295; omega)
  obtain ⟨e_src, he_mem, he_addr⟩ := (local4_hostOf_iff c e4 e6 g4 g6 hsrc_u).mp (by simpa [hsrc_u] using hown)
  have hdst_o : out.header.dst = BitVec.ofNat 32 (v4Src z.invoking) := (herr.fields).dst_eq
  have hkey_f0 : Whole.key4 f0.bytes = ⟨false, natBytes 4 e_src.address.val, natBytes 4 srcU.val, 0⟩ := by
    have hcar0 : ∃ d, Carries4 d f0 ∧ d.header.src = out.header.src ∧ d.header.dst = out.header.dst := by
      rcases hcar with ⟨f1, rfl, hc1, _⟩ | ⟨_, dgs, hfrag, hlen, hzip⟩
      · simp only [List.mem_singleton] at hf0_mem; subst hf0_mem; exact ⟨sent, hc1, StackEffect.ends_of_cut hcut⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf0_mem
        have hjl : j < dgs.length := by omega
        have hmem_zip : (dgs[j]'hjl, fs[j]'hj) ∈ dgs.zip fs := by
          have hzlen : j < (dgs.zip fs).length := by simp [List.length_zip, hlen]; omega
          have hget : (dgs.zip fs)[j]'hzlen = (dgs[j]'hjl, fs[j]'hj) := List.getElem_zip
          rw [← hget]; exact List.getElem_mem hzlen
        have hcf := (hzip _ hmem_zip).1
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsrc_f, hdst_f, _⟩ :=
          hfrag.2.2.2.2.2 j (dgs[j]'hjl) (List.getElem?_eq_getElem hjl)
        exact ⟨dgs[j]'hjl, hcf, hsrc_f.trans (StackEffect.ends_of_cut hcut).1, hdst_f.trans (StackEffect.ends_of_cut hcut).2⟩
    obtain ⟨d0, hd0_car, hd0_src, hd0_dst⟩ := hcar0
    have hkey_d := key4_of_carries4 hd0_car
    rw [hkey_d]; unfold Whole.key4Datagram
    have htos_d : d0.header.tos.toNat = 0 := by rw [← hd0_car.2, hf0_tos]
    rw [hd0_src, hd0_dst, htos_d, he_addr, hdst_o, hsrc_bv]; simp [hsrc_u]
  rw [hHost, hR4Eq, hR6Eq, hkey_f0] at hf0_fh
  have hRedirUsable := redirUnicast_of_host hinv.redirGateway
  exact no_firstHopWithStatic_of_configuredHop4_none_of_noBcastTie hinv.paths hRedirUsable noStale noTie
    (hall_none e_src he_mem) ⟨f0.nextHop, hf0_fh⟩

/-- The stronger prepare invariant excludes an expiry response when no local source has a hop. -/
theorem no_expire4ReplyOk_of_all_none
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hClean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    {eff : U64} {srcU : U32} {z : Host.Zero}
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv)
    (hall_none : ∀ e ∈ e4, ConfiguredHop4 c e4 r4 (redirOf s.host) eff e.address srcU 0#u8 none) :
    ¬ ∃ fs, Expire4ReplyOk c₀ (st.hostConfig c₀) st.routes4 st.routes6 st.q.paths eff.val z fs :=
  no_expire4ReplyOk_of_all_none_of_noBcastTie hHost hR4Eq hR6Eq hinv
    hClean.noStaleRoute4 hClean.toRoutes4NoBcastTie hsrc_bv hall_none

/-- Exact IPv4 expiry response for a queued native frame with an aligned route cache. -/
theorem expire4ReplyOk_of_queued_te_of_noStaleRoute4
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hMtu : c.mtu = c₀.mtu) (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    {eff : U64} {from_ dstU srcU nh : U32} {z : Host.Zero} {quote : Slice U8}
    {f : StackBoundary.Frame} {out : Ipv4Datagram}
    (hloc_f : IsLocal4 e4 from_) (hloc_d : IsLocal4 e4 dstU)
    (haddr_z : Addressed4 (hostOf { c with mtu := 1280#usize } e4 e6 g4 g6) z.invoking .unicast)
    (htrust : V4HeaderTrusted z.invoking)
    (hfo0 : v4FragmentOffset z.invoking = 0) (hmf1 : v4MF z.invoking = true)
    (hlg_f : z.linkGroup = false)
    (hdst_hdr : destination4 z.header = destination4 z.invoking)
    (hsrc_inv_u : source4 z.invoking = natBytes 4 srcU.val)
    (hdst_inv_u : destination4 z.invoking = natBytes 4 dstU.val)
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv)
    (hdst_bv : BitVec.ofNat 32 (v4Dst z.invoking) = dstU.bv)
    (hs24_nz : srcU.val / 2 ^ 24 ≠ 0) (hs28_n15 : srcU.val / 2 ^ 28 ≠ 15)
    (hno_icmp_err : ¬ zeroNoErrorAbout4 z)
    (hquote_w_8 : wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8))
    (hConf : ConfiguredHop4 c e4 r4 (redirOf s.host) eff from_ srcU 0#u8 (some nh))
    (hfnh : f.nextHop = natBytes 4 nh.val) (hftos : f.tos = 0) (hflen_le_mtu : f.bytes.length ≤ c.mtu.val)
    (hcar : StackEffect.CarriesCut c.mtu.val quote out f) (hwh : Ipv4Whole out)
    (htos_o : out.header.tos.toNat = 0) (httl_o : out.header.ttl.toNat = c.hop_limit.val)
    (hpr_o : out.header.protocol.toNat = 1) (hsrc_o : out.header.src = from_.bv)
    (hdst_o : out.header.dst = srcU.bv) (hx_o : Icmp4Encodes (.timeExceeded 1 (wire quote.val)) out.payload) :
    Expire4ReplyOk c₀ (st.hostConfig c₀) st.routes4 st.routes6 st.q.paths eff.val z [f] := by
  let c576 : Config := { c with mtu := 1280#usize }
  have hok576 : ConfigOk c576 e4 e6 g4 g6 := hinv.cfgOk.toConfigOkWithMtu1280
  obtain ⟨hnb_f, hlt14_f, hne0_f, hne127_f⟩ := local4_facts c576 e4 e6 g4 g6 hok576 from_ hloc_f
  obtain ⟨hnb_d, hlt14_d, hne0_d, _⟩ := local4_facts c576 e4 e6 g4 g6 hok576 dstU hloc_d
  have hvs_src : srcU.val / 2 ^ 28 ≠ 14 ∧ srcU.val / 2 ^ 24 ≠ 127 ∧
      srcU ≠ core.num.U32.MAX ∧ ¬ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = srcU.val := by
    have hv := Addressed4.valid_source haddr_z
    rw [hsrc_inv_u, validSource4_hostOf_iff] at hv
    refine ⟨by omega, by omega, fun e => ?_, fun h => hv (Or.inr (Or.inr h))⟩
    have hv2 := congrArg UScalar.val e
    have hmax32 : core.num.U32.MAX.val = 4294967295 := by simp [core.num.U32.MAX, U32.rMax]
    rw [hmax32] at hv2; exact hv (Or.inl (Or.inr (by omega)))
  have hnsupp : ¬ Icmp4ErrorSuppressed false
      (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
    intro hs
    rcases hs with hforb | ⟨hrot, _⟩
    · rcases hforb with ⟨hp1z, hlenz, herrz⟩ | hbc_d | hmc_d | hlim_d | h0_d | hlb | hfo_ne |
        h0_s | h127_s | hbc_s | hlim_s | hmc_s | hce_s
      · rw [notError_of_not_zeroNoErrorAbout4 hno_icmp_err hp1z hlenz] at herrz; cases herrz
      · rw [hdst_hdr, hdst_inv_u, broadcastTo4_hostOf_iff] at hbc_d; exact hnb_d hbc_d
      · unfold v4IsMulticast at hmc_d; rw [hdst_bv] at hmc_d; change dstU.val / 2 ^ 28 = 14 at hmc_d; omega
      · unfold v4IsLimitedBroadcast at hlim_d; rw [hdst_bv] at hlim_d; exact hnb_d (Or.inl (by simpa using hlim_d))
      · unfold v4IsThisNetwork at h0_d; rw [hdst_bv] at h0_d; change dstU.val / 2 ^ 24 = 0 at h0_d; omega
      · simp only [hlg_f, Bool.false_eq_true, ↓reduceIte] at hlb; cases hlb
      · exact hfo_ne hfo0
      · unfold v4IsThisNetwork at h0_s; rw [hsrc_bv] at h0_s; exact hs24_nz h0_s
      · unfold v4IsLoopback at h127_s; rw [hsrc_bv] at h127_s; exact hvs_src.2.1 h127_s
      · rw [hsrc_bv, show srcU.bv.toNat = srcU.val from rfl, broadcast4_hostOf_iff] at hbc_s; exact hvs_src.2.2.2 hbc_s
      · unfold v4IsLimitedBroadcast at hlim_s; rw [hsrc_bv] at hlim_s
        exact hvs_src.2.2.1 (UScalar.eq_of_val_eq (by simpa [core.num.U32.MAX, U32.rMax] using hlim_s))
      · unfold v4IsMulticast at hmc_s; rw [hsrc_bv] at hmc_s; change srcU.val / 2 ^ 28 = 14 at hmc_s; omega
      · unfold v4IsClassE at hce_s; rw [hsrc_bv] at hce_s; exact hs28_n15 hce_s.1
    · cases hrot
  have hndir_dst : ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast (BitVec.ofNat 32 (v4Dst z.invoking)) := by
    rw [hdst_bv]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 dstU.val) = true
    rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1))
  have hown_f : (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress out.header.src := by
    rw [hsrc_o]; show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 from_.val) = true
    rw [local4_hostOf_iff]; exact hloc_f
  have hown_src_f : MaySendOwnSourceFields (hostAddresses (hostOf c e4 e6 g4 g6)) out.header.src := {
    own := hown_f
    not_this_network := by unfold v4IsThisNetwork; rw [hsrc_o]; exact hne0_f
    not_limited_broadcast := by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_f (Or.inl (by simpa using e))
    not_directed_broadcast := by
      rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 from_.val) = true
      rw [broadcast4_hostOf_iff]; intro h1; exact hnb_f (Or.inr (Or.inr h1))
    not_multicast := by unfold v4IsMulticast; rw [hsrc_o]; change ¬ from_.val / 2 ^ 28 = 14; omega }
  have hmay_send : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out :=
    Ipv4HostMaySendFields.spec {
      ttl_ne := by rw [httl_o]; have := hinv.cfgOk.hop_limit_pos; omega
      source_ok := Or.inl hown_src_f.spec
      dest_not_this_network := by unfold v4IsThisNetwork; rw [hdst_o]; exact hs24_nz
      loopback_off_network := fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; exact hne127_f,
        by unfold v4IsLoopback; rw [hdst_o]; exact hvs_src.2.1⟩
      link_broadcast_ok := fun h => by cases h }
  have herr_resp : Icmp4ErrorResponse (errorContext4 (hostOf c e4 e6 g4 g6) (hostOf c e4 e6 g4 g6).upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩
      .reassemblyTimeout out (.timeExceeded 1 (wire quote.val)) := Icmp4ErrorResponseFields.spec {
    trusted := Or.inl htrust, router_short_total := fun h _ => by cases h
    not_suppressed := hnsupp, dst_not_directed_broadcast := hndir_dst
    src_own := hown_f, may_send := hmay_send, whole := hwh
    encodes := hcar.1, protocol_icmp := hpr_o
    dst_eq := by dsimp only; rw [hdst_o, hsrc_bv]
    payload_encodes := hx_o, error_for := ⟨hfo0, hmf1, wire quote.val, rfl⟩
    quote := by rw [hquote_w_8]; exact ⟨List.take_prefix _ _, by simp⟩ }
  obtain ⟨sent, hcut, hcar_rep⟩ := carries4Reply_of_carriesCut (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6)
    st.q.paths hcar hquote_w_8 hflen_le_mtu
  have hkey_f : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 srcU.val, 0⟩ := by
    rw [key4_of_carriesCut hcar]; unfold Whole.key4Datagram
    rw [hsrc_o, hdst_o, htos_o]; rfl
  have hfh_f : FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 st.q.paths eff.val
      (Whole.key4 f.bytes) f.nextHop := by
    rw [hkey_f, hfnh]
    exact firstHopWithStatic_of_configuredHop4_some_of_noStaleRoute4 hinv.paths noStale hConf
  refine ⟨by simp, hno_icmp_err, out, sent, .timeExceeded 1 (wire quote.val), by rw [hHost]; exact herr_resp,
    by rw [hHost]; exact hcut, by rw [hHost]; exact hcar_rep, fun g hg => ?_⟩
  simp only [List.mem_singleton] at hg; subst hg
  exact ⟨by rw [← hMtu]; exact hflen_le_mtu, hftos, by rw [hHost, hR4Eq, hR6Eq]; exact hfh_f⟩

/-- The prepare invariant supplies the route-cache condition for the queued IPv4 expiry response. -/
theorem expire4ReplyOk_of_queued_te
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hMtu : c.mtu = c₀.mtu) (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hClean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    {eff : U64} {from_ dstU srcU nh : U32} {z : Host.Zero} {quote : Slice U8}
    {f : StackBoundary.Frame} {out : Ipv4Datagram}
    (hloc_f : IsLocal4 e4 from_) (hloc_d : IsLocal4 e4 dstU)
    (haddr_z : Addressed4 (hostOf { c with mtu := 1280#usize } e4 e6 g4 g6) z.invoking .unicast)
    (htrust : V4HeaderTrusted z.invoking)
    (hfo0 : v4FragmentOffset z.invoking = 0) (hmf1 : v4MF z.invoking = true)
    (hlg_f : z.linkGroup = false)
    (hdst_hdr : destination4 z.header = destination4 z.invoking)
    (hsrc_inv_u : source4 z.invoking = natBytes 4 srcU.val)
    (hdst_inv_u : destination4 z.invoking = natBytes 4 dstU.val)
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv)
    (hdst_bv : BitVec.ofNat 32 (v4Dst z.invoking) = dstU.bv)
    (hs24_nz : srcU.val / 2 ^ 24 ≠ 0) (hs28_n15 : srcU.val / 2 ^ 28 ≠ 15)
    (hno_icmp_err : ¬ zeroNoErrorAbout4 z)
    (hquote_w_8 : wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8))
    (hConf : ConfiguredHop4 c e4 r4 (redirOf s.host) eff from_ srcU 0#u8 (some nh))
    (hfnh : f.nextHop = natBytes 4 nh.val) (hftos : f.tos = 0) (hflen_le_mtu : f.bytes.length ≤ c.mtu.val)
    (hcar : StackEffect.CarriesCut c.mtu.val quote out f) (hwh : Ipv4Whole out)
    (htos_o : out.header.tos.toNat = 0) (httl_o : out.header.ttl.toNat = c.hop_limit.val)
    (hpr_o : out.header.protocol.toNat = 1) (hsrc_o : out.header.src = from_.bv)
    (hdst_o : out.header.dst = srcU.bv) (hx_o : Icmp4Encodes (.timeExceeded 1 (wire quote.val)) out.payload) :
    Expire4ReplyOk c₀ (st.hostConfig c₀) st.routes4 st.routes6 st.q.paths eff.val z [f] :=
  expire4ReplyOk_of_queued_te_of_noStaleRoute4 hHost hMtu hR4Eq hR6Eq hinv hClean.noStaleRoute4
    hloc_f hloc_d haddr_z htrust hfo0 hmf1 hlg_f hdst_hdr hsrc_inv_u hdst_inv_u hsrc_bv hdst_bv hs24_nz hs28_n15
    hno_icmp_err hquote_w_8 hConf hfnh hftos hflen_le_mtu hcar hwh htos_o httl_o hpr_o hsrc_o hdst_o hx_o

end NativePrepareRoutes4

#print axioms IpNativeStaticRoutes4Clean.of_empty
#print axioms IpNativeStaticRoutes4Clean.of_same_redir_routes
#print axioms IpNativeStaticRoutes4Clean.noStaleRoute4
#print axioms firstHopWithStatic_of_configuredHop4_some_of_noStaleRoute4
#print axioms firstHopWithStatic_of_configuredHop4_some
#print axioms IpNativeStaticRoutes4Clean.toRoutes4NoBcastTie
#print axioms no_firstHopWithStatic_of_configuredHop4_none_of_noBcastTie
#print axioms no_firstHopWithStatic_of_configuredHop4_none
#print axioms key4_of_carries4
#print axioms no_expire4ReplyOk_of_all_none_of_noBcastTie
#print axioms no_expire4ReplyOk_of_all_none
#print axioms expire4ReplyOk_of_queued_te_of_noStaleRoute4
#print axioms expire4ReplyOk_of_queued_te

end StackGlue.Poll
