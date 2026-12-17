import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Refused
import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop
import IpLayer.Lemmas.Host.BroadcastHop4

/-! Evolved IPv4 static-route first-hop bridge (`NoStaleRoute4`,
`Routes4NoBcastTie`, `firstHopWithStatic_of_firstHop4Static`,
`not_firstHopWithStatic_of_noHop4Static`, and
`firstHop_hostConfigWithStatic_iff_hop4WithStatic`) connecting native
`hop4WithStatic` to both `FirstHopWithStatic` (used in `configuredExpire4`)
and `FirstHop (hostConfigWithStatic ... sg none)` (used in `.routed` ICMPv4
Echo and Redirect steps). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedV4HopBridge

variable {R MB : Usize}

/-- Every cached IPv4 route entry in `st.routes` corresponds to the host's
active single-entry IPv4 Redirect (`redir`), with no stale non-redirect IPv4
entries. Holds initially (`routes = []`), after every `.commit`, and is
preserved by every arrival, refusal, expiry, and IPv6 reconfiguration step. -/
def NoStaleRoute4 (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) : Prop :=
  ∀ e ∈ st.routes, e.key.ipv6 = false →
    ∃ rs rd rt rg, redir = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧
      e.gateway = natBytes 4 rg.val

theorem noStaleRoute4_nil (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (h : st.routes = []) : NoStaleRoute4 redir st := by
  intro e he; rw [h] at he; cases he

/-- Two longest-prefix static IPv4 route matches for the same destination and
time agree on whether their gateway is a broadcast address of `e4`. Trivially
true when `r4 = []`, when all static routes have non-broadcast gateways, or
when no two active matching routes share the same prefix length with mixed
broadcast/unicast gateways. -/
def Routes4NoBcastTie (e4 : List Cidr4) (r4 : List routes.Route4) : Prop :=
  ∀ dst now (gw1 gw2 : BitVec 32),
    LongestPrefixRoute4 (r4.map toSpecRoute4) dst now (some gw1) →
    LongestPrefixRoute4 (r4.map toSpecRoute4) dst now (some gw2) →
    bcastHop4 e4 (UScalar.ofNat gw1.toNat (by have := gw1.isLt; change gw1.toNat ≤ 4294967295; omega)) =
      bcastHop4 e4 (UScalar.ofNat gw2.toNat (by have := gw2.isLt; change gw2.toNat ≤ 4294967295; omega))

theorem routes4NoBcastTie_nil (e4 : List Cidr4) : Routes4NoBcastTie e4 [] := by
  intro _ _ _ _ h1; simp only [List.map_nil, LongestPrefixRoute4] at h1
  obtain ⟨_, hm, _⟩ := h1; cases hm

theorem lpm4_toSpecRoute4_eq (r4 : List routes.Route4) :
    (r4.map fun r => (
      { netPrefix := r.«prefix».bv, prefixLen := r.prefix_len.val,
        gateway := r.gateway.bv, expiresAt := r.expires_at.val } : StaticRoute4)) =
    r4.map toSpecRoute4 := rfl

theorem lpm4_some_ne_zero {r4 : List routes.Route4} {dst : BitVec 32} {now : Nat} {gw : U32}
    (h : LongestPrefixRoute4 (r4.map toSpecRoute4) dst now (some gw.bv)) : gw ≠ 0#u32 := by
  obtain ⟨r, _, hrm, hrg, _⟩ := h
  intro hz; apply hrm.2.2.1; rw [hrg, hz]; rfl

theorem lpm4_some_not_none {r4 : List routes.Route4} {dst : BitVec 32} {now : Nat} {gw : BitVec 32}
    (hs : LongestPrefixRoute4 (r4.map toSpecRoute4) dst now (some gw))
    (hn : LongestPrefixRoute4 (r4.map toSpecRoute4) dst now none) : False := by
  obtain ⟨r, hmem, hrm, _⟩ := hs; exact hn r hmem hrm

private def fallbackHop4 (c : Config) (e4 : List Cidr4) (sg : Option U32) : Option U32 :=
  match sg with
  | none => if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4
  | some gw => gatewayHop4 e4 gw

private theorem hop4WithStatic_eq_fallback (c : Config) (e4 : List Cidr4)
    (redir : Option (U32 × U32 × U8 × U32)) (sg : Option U32) (src dst : U32) (tos : U8) :
    hop4WithStatic c e4 redir sg src dst tos =
      if direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then some dst
      else
        match redir with
        | some (rs, rd, rt, rg) => if rs = src ∧ rd = dst ∧ rt = tos then gatewayHop4 e4 rg else fallbackHop4 c e4 sg
        | none => fallbackHop4 c e4 sg := rfl

private theorem redirOf_bcast_false
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {rs rd : U32} {rt : U8} {rg : U32}
    (hred : redirOf s.host = some (rs, rd, rt, rg)) :
    s.host.redirect4_set = true ∧ bcastHop4 e4 rg = false := by
  unfold redirOf at hred
  split_ifs at hred with hs
  injection hred with hp
  have hrg : s.host.redirect4_gw = rg := congrArg (fun x => x.2.2.2) hp
  exact ⟨hs, hrg ▸ hinv.redirGateway hs⟩

private theorem hop4WithStatic_split_some
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {sg : Option U32} {src dst y : U32} {tos : U8}
    (hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false)
    (hhop : hop4WithStatic c e4 (redirOf s.host) sg src dst tos = some y) :
    (∃ rg, redirOf s.host = some (src, dst, tos, rg) ∧ y = rg) ∨
    ((∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) ∧
      fallbackHop4 c e4 sg = some y) := by
  rw [hop4WithStatic_eq_fallback, hdir] at hhop
  simp only [Bool.false_eq_true, ↓reduceIte] at hhop
  cases hred : redirOf s.host with
  | none =>
    rw [hred] at hhop
    exact Or.inr ⟨(fun _ _ _ _ h => by cases h), hhop⟩
  | some qr =>
    rcases qr with ⟨rs, rd, rt, rg⟩
    rw [hred] at hhop
    by_cases hm : rs = src ∧ rd = dst ∧ rt = tos
    · obtain ⟨rfl, rfl, rfl⟩ := hm
      have hnb := (redirOf_bcast_false hinv hred).2
      simp only [and_self, ↓reduceIte, gatewayHop4, hnb, Bool.false_eq_true, Option.some.injEq] at hhop
      exact Or.inl ⟨rg, rfl, hhop.symm⟩
    · simp only [hm, ↓reduceIte] at hhop
      refine Or.inr ⟨fun rs' rd' rt' rg' h' => ?_, hhop⟩
      injection h' with hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ : rs = rs' ∧ rd = rd' ∧ rt = rt' ∧ rg = rg' :=
        ⟨congrArg Prod.fst hp, congrArg (fun x => x.2.1) hp,
         congrArg (fun x => x.2.2.1) hp, congrArg (fun x => x.2.2.2) hp⟩
      exact hm

theorem route_none_of_noStaleRoute4 {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hns : NoStaleRoute4 redir st) (src dst : U32) (tos : U8)
    (hmiss : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) :
    st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ = none := by
  cases hr : st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ with
  | none => rfl
  | some e =>
    exfalso
    have hmem : e ∈ st.routes := by
      unfold HostPaths.route at hr; exact List.mem_of_find?_eq_some hr
    have hkey : e.key = ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ := by
      unfold HostPaths.route at hr
      simpa using List.find?_some hr
    obtain ⟨rs, rd, rt, rg, hred, hk, _⟩ := hns e hmem (by rw [hkey])
    rw [hkey] at hk
    have h1 : natBytes 4 src.val = natBytes 4 rs.val := by injection hk
    have h2 : natBytes 4 dst.val = natBytes 4 rd.val := by injection hk
    have h3 : tos.val = rt.val := by injection hk
    exact hmiss rs rd rt rg hred
      ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1).symm,
       UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h2).symm,
       UScalar.eq_of_val_eq h3.symm⟩

private theorem firstHopWithStatic_v4_nil_iff (cfg : HostConfig) (r6 : List routes.Route6)
    (st : HostPaths) (now : Nat) (k : PathKey) (hk : k.ipv6 = false) (hop : List UInt8) :
    FirstHopWithStatic cfg [] r6 st now k hop ↔ FirstHop cfg st k hop := by
  constructor
  · intro h; cases h with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | static4 _ _ _ _ matched =>
      simp only [List.map_nil, LongestPrefixRoute4] at matched; obtain ⟨_, hm, _⟩ := matched; cases hm
    | static6 _ hv6 => rw [hk] at hv6; cases hv6
    | byDefault _ remote noEntry _ listed usable legal => exact .byDefault hop remote noEntry listed usable legal
  · intro h; cases h with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | byDefault _ remote noEntry listed usable legal =>
      refine .byDefault hop remote noEntry ?_ listed usable legal
      rw [hk]; simp [LongestPrefixRoute4]

/-- Any next hop selected by native `FirstHop4Static` satisfies RFC
`FirstHopWithStatic` (unconditionally when `r4 = []`, and under `NoStaleRoute4`
for arbitrary nonempty `r4`). -/
theorem firstHopWithStatic_of_firstHop4Static
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {now : U64} {src dst nh : U32} {tos : U8}
    (hfh : FirstHop4Static c e4 r4 (redirOf s.host) now src dst tos nh) :
    FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths now.val
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 nh.val) := by
  rcases hns with rfl | hns_ok
  · rw [firstHopWithStatic_v4_nil_iff _ _ _ _ _ rfl]
    exact (ConfiguredPaths.firstHop4_iff c e4 e6 g4 g6 _ _ hinv.paths src dst tos (natBytes 4 nh.val)).mpr
      ⟨nh, firstHop4Static_nil_iff.mp hfh, rfl⟩
  · obtain ⟨sg, hlpm, hhop⟩ := hfh
    rw [lpm4_toSpecRoute4_eq] at hlpm
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    have hdir_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      unfold direct; simp only [Bool.false_eq_true, ↓reduceIte]; exact direct4_indep c e4 e6 g4 g6 _ _
    have hnot_rep : ∀ g, ¬ Replaceable (hostOf c e4 e6 g4 g6) q.paths false g := by
      intro g hr; unfold Replaceable at hr; rw [hinv.paths.failed] at hr; simp at hr
    cases hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
    | true =>
      rw [hop4WithStatic_eq_fallback, hdir] at hhop
      simp only [↓reduceIte, Option.some.injEq] at hhop; subst hhop
      exact .onLink (by rw [hdir_eq, hdir])
    | false =>
      have hrem : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
        rw [hdir_eq, hdir]
      rcases hop4WithStatic_split_some hinv hdir hhop with ⟨rg, hred, hrg_eq⟩ | ⟨hmiss, hfb⟩
      · subst nh
        have hnb := (redirOf_bcast_false hinv hred).2
        have hfound := hinv.paths.inForce src dst tos rg hred
        have hleg := legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl rg hnb
        exact .cached ⟨k, natBytes 4 rg.val⟩ hrem hfound (hnot_rep _) hleg
      · have hno_ent : ∀ e, q.paths.route k = some e → Replaceable (hostOf c e4 e6 g4 g6) q.paths false e.gateway := by
          intro e he; rw [route_none_of_noStaleRoute4 hns_ok src dst tos hmiss] at he; cases he
        cases sg with
        | some gw =>
          simp only [fallbackHop4, gatewayHop4] at hfb
          by_cases hbc : bcastHop4 e4 gw = true
          · simp [hbc] at hfb
          · have hnb : bcastHop4 e4 gw = false := Bool.eq_false_iff.mpr hbc
            simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
            have hdst_a4 : addr4 k.destination = dst.bv := by dsimp only [k]; rw [addr4_natBytes dst]
            exact .static4 gw.bv rfl hrem hno_ent (by rw [hdst_a4]; exact hlpm)
              (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl gw hnb)
        | none =>
          simp only [fallbackHop4, gatewayHop4] at hfb
          by_cases h0 : c.gateway4 = 0#u32
          · simp [h0] at hfb
          · simp only [h0, ↓reduceIte] at hfb
            by_cases hbc : bcastHop4 e4 c.gateway4 = true
            · simp [hbc] at hfb
            · have hnb : bcastHop4 e4 c.gateway4 = false := Bool.eq_false_iff.mpr hbc
              simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
              have hdst_a4 : addr4 k.destination = dst.bv := by dsimp only [k]; rw [addr4_natBytes dst]
              have hlisted : natBytes 4 c.gateway4.val ∈ defaultGateways (hostOf c e4 e6 g4 g6) false := by
                simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, h0]
              exact .byDefault (natBytes 4 c.gateway4.val) hrem hno_ent
                (by dsimp only [k]; rw [hdst_a4]; exact hlpm) hlisted (hnot_rep _)
                (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl c.gateway4 hnb)

/-- When native `NoHop4Static` reports no next hop, no RFC `FirstHopWithStatic`
exists (unconditionally when `r4 = []`, and under `NoStaleRoute4` +
`Routes4NoBcastTie` for arbitrary nonempty `r4`). -/
theorem not_firstHopWithStatic_of_noHop4Static
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (htie : Routes4NoBcastTie e4 r4)
    {now : U64} {src dst : U32} {tos : U8}
    (hno : NoHop4Static c e4 r4 (redirOf s.host) now src dst tos) :
    ¬ ∃ hop, FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths now.val
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop := by
  rintro ⟨hop, hfh⟩
  rcases hns with rfl | hns_ok
  · rw [firstHopWithStatic_v4_nil_iff _ _ _ _ _ rfl] at hfh
    obtain ⟨y, hy, _⟩ := (ConfiguredPaths.firstHop4_iff c e4 e6 g4 g6 _ _ hinv.paths src dst tos hop).mp hfh
    have hnone := noHop4Static_nil_iff.mp hno
    rw [hnone] at hy; cases hy
  · obtain ⟨sg, hlpm, hhop⟩ := hno
    rw [lpm4_toSpecRoute4_eq] at hlpm
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    have hdir_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      unfold direct; simp only [Bool.false_eq_true, ↓reduceIte]; exact direct4_indep c e4 e6 g4 g6 _ _
    have hdir_f : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
      cases hd : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
      | false => rfl
      | true => rw [hop4WithStatic_eq_fallback, hd] at hhop; simp at hhop
    have hrem : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
      rw [hdir_eq, hdir_f]
    have hmiss : ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos) := by
      intro rs rd rt rg hred ⟨rfl, rfl, rfl⟩
      have hnb := (redirOf_bcast_false hinv hred).2
      rw [hop4WithStatic_eq_fallback, hdir_f, hred] at hhop
      simp [gatewayHop4, hnb] at hhop
    have hfb_none : fallbackHop4 c e4 sg = none := by
      rw [hop4WithStatic_eq_fallback, hdir_f] at hhop; simp only [Bool.false_eq_true, ↓reduceIte] at hhop
      cases hred : redirOf s.host with
      | none => rw [hred] at hhop; exact hhop
      | some qr =>
        rcases qr with ⟨rs, rd, rt, rg⟩; rw [hred] at hhop
        have hnm : ¬ (rs = src ∧ rd = dst ∧ rt = tos) := hmiss rs rd rt rg hred
        simp only [hnm, ↓reduceIte] at hhop; exact hhop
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
          simp only [fallbackHop4, gatewayHop4] at hfb_none
          by_contra hnb; have hf : bcastHop4 e4 gw = false := Bool.eq_false_iff.mpr hnb
          simp [hf] at hfb_none
        let gw'U : U32 := UScalar.ofNat gw'.toNat (by have := gw'.isLt; change gw'.toNat ≤ 4294967295; omega)
        have hbc_gw' : bcastHop4 e4 gw'U = true := by
          have hte := htie dst.bv now.val gw.bv gw' hlpm matched
          have hgw_eq : UScalar.ofNat gw.bv.toNat (by have := gw.bv.isLt; change gw.bv.toNat ≤ 4294967295; omega) = gw :=
            UScalar.eq_of_val_eq (by simp)
          rw [hgw_eq, hbc_gw] at hte; exact hte.symm
        exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hrem gw'U hbc_gw' (by simpa [gw'U] using legal)
    | byDefault _ _ _ noStatic listed _ legal =>
      simp only [Bool.false_eq_true, ↓reduceIte] at noStatic
      rw [addr4_natBytes dst] at noStatic
      cases sg with
      | some gw => exact lpm4_some_not_none hlpm noStatic
      | none =>
        by_cases hgw0 : c.gateway4 = 0#u32
        · simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw0] at listed
        · have hbc : bcastHop4 e4 c.gateway4 = true := by
            simp only [fallbackHop4, hgw0, ↓reduceIte, gatewayHop4] at hfb_none
            by_contra hnb; have hf : bcastHop4 e4 c.gateway4 = false := Bool.eq_false_iff.mpr hnb
            simp [hf] at hfb_none
          have hg_eq : hop = natBytes 4 c.gateway4.val := by
            simpa [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw0] using listed
          subst hg_eq
          exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hrem c.gateway4 hbc legal

/-- An RFC hop under the selected static gateway must match the IPv4 host lookup. -/
theorem hop4WithStatic_of_firstHop_hostConfigWithStatic
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {paths : HostPaths}
    (consistent : ConfiguredPaths c (redirOf s.host) paths)
    (sg : Option U32) (hns : sg = none ∨ NoStaleRoute4 (redirOf s.host) paths)
    (src dst : U32) (tos : U8) (hop : List UInt8) :
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) paths
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop →
    ∃ y, hop4WithStatic c e4 (redirOf s.host) sg src dst tos = some y ∧ hop = natBytes 4 y.val := by
  rcases hns with rfl | hns_ok
  · have hcfg0 : hostConfigWithStatic (hostOf c e4 e6 g4 g6) none none = hostOf c e4 e6 g4 g6 := rfl
    have hhop0 : hop4WithStatic c e4 (redirOf s.host) none src dst tos =
        hop4For c e4 (redirOf s.host) src dst tos := by
      unfold hop4WithStatic hop4For; rfl
    rw [hcfg0, hhop0]
    exact (ConfiguredPaths.firstHop4_iff c e4 e6 g4 g6 _ _ consistent src dst tos hop).mp
  · let cfg' := hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    have hdir_cfg' : direct cfg' false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      unfold direct cfg' hostConfigWithStatic; simp only [Bool.false_eq_true, ↓reduceIte]
      exact direct4_indep c e4 e6 g4 g6 _ _
    have hnot_rep : ∀ g, ¬ Replaceable cfg' paths false g := by
      intro g hr; unfold Replaceable at hr; rw [consistent.failed] at hr; simp at hr
    have hleg_eq : ∀ g, LinkBroadcastLegal cfg' k g ↔ LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k g := by
      intro g; rfl
    intro hfh
    cases hfh with
    | onLink here =>
      rw [hdir_cfg'] at here
      exact ⟨dst, by rw [hop4WithStatic_eq_fallback, here]; simp, rfl⟩
    | cached e remote found _ legal =>
      rw [hdir_cfg'] at remote
      have hrem_h : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
        unfold direct; simp only [Bool.false_eq_true, ↓reduceIte]; rw [direct4_indep]; exact remote
      have hmem : e ∈ paths.routes := by unfold HostPaths.route at found; exact List.mem_of_find?_eq_some found
      have hkey : e.key = k := by unfold HostPaths.route at found; simpa using List.find?_some found
      obtain ⟨rs, rd, rt, rg, hred, hk, hgw⟩ := hns_ok e hmem (by rw [hkey])
      rw [hkey] at hk
      have h1 : natBytes 4 src.val = natBytes 4 rs.val := by injection hk
      have h2 : natBytes 4 dst.val = natBytes 4 rd.val := by injection hk
      have h3 : tos.val = rt.val := by injection hk
      have hrs : rs = src := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1).symm
      have hrd : rd = dst := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h2).symm
      have hrt : rt = tos := UScalar.eq_of_val_eq h3.symm
      subst hrs hrd hrt
      have hnb := not_bcastHop4_of_legal c e4 e6 g4 g6 k rfl hrem_h rg (hgw ▸ (hleg_eq _).mp legal)
      exact ⟨rg, by rw [hop4WithStatic_eq_fallback, remote, hred]; simp [gatewayHop4, hnb], hgw⟩
    | byDefault _ remote noEntry listed _ legal =>
      rw [hdir_cfg'] at remote
      have hrem_h : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
        unfold direct; simp only [Bool.false_eq_true, ↓reduceIte]; rw [direct4_indep]; exact remote
      have hmiss : ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos) := by
        intro rs rd rt rg hred ⟨rfl, rfl, rfl⟩
        exact hnot_rep _ (noEntry _ (consistent.inForce rs rd rt rg hred))
      have hred_fall : ∀ y, fallbackHop4 c e4 sg = some y →
          hop4WithStatic c e4 (redirOf s.host) sg src dst tos = some y := by
        intro y hy; rw [hop4WithStatic_eq_fallback, remote]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hred : redirOf s.host with
        | none => exact hy
        | some qr =>
          rcases qr with ⟨rs, rd, rt, rg⟩
          have hnm : ¬ (rs = src ∧ rd = dst ∧ rt = tos) := hmiss rs rd rt rg hred
          simp only [hnm, ↓reduceIte]; exact hy
      cases sg with
      | some gw =>
        have hgw_eq : hop = natBytes 4 gw.val := by simpa [cfg', hostConfigWithStatic, defaultGateways] using listed
        subst hgw_eq
        have hnb := not_bcastHop4_of_legal c e4 e6 g4 g6 k rfl hrem_h gw ((hleg_eq _).mp legal)
        exact ⟨gw, hred_fall gw (by simp [fallbackHop4, gatewayHop4, hnb]), rfl⟩
      | none =>
        by_cases hgw0 : c.gateway4 = 0#u32
        · simp [hostConfigWithStatic, defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw0] at listed
        · have hgw_eq : hop = natBytes 4 c.gateway4.val := by
            simpa [hostConfigWithStatic, defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw0] using listed
          subst hgw_eq
          have hnb := not_bcastHop4_of_legal c e4 e6 g4 g6 k rfl hrem_h c.gateway4 ((hleg_eq _).mp legal)
          exact ⟨c.gateway4, hred_fall c.gateway4 (by simp [fallbackHop4, hgw0, gatewayHop4, hnb]), rfl⟩

/-- Exact equivalence between `FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none)`
and `hop4WithStatic` for a chosen static-route result `sg` (either `sg = none`
or `NoStaleRoute4`). -/
theorem firstHop_hostConfigWithStatic_iff_hop4WithStatic
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (sg : Option U32)
    (hns : sg = none ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (src dst : U32) (tos : U8) (hop : List UInt8) :
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) q.paths
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
    ∃ y, hop4WithStatic c e4 (redirOf s.host) sg src dst tos = some y ∧ hop = natBytes 4 y.val := by
  rcases hns with rfl | hns_ok
  · have hcfg0 : hostConfigWithStatic (hostOf c e4 e6 g4 g6) none none = hostOf c e4 e6 g4 g6 := rfl
    have hhop0 : hop4WithStatic c e4 (redirOf s.host) none src dst tos =
        hop4For c e4 (redirOf s.host) src dst tos := by
      unfold hop4WithStatic hop4For; rfl
    rw [hcfg0, hhop0]
    exact ConfiguredPaths.firstHop4_iff c e4 e6 g4 g6 _ _ hinv.paths src dst tos hop
  · let cfg' := hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    have hdir_cfg' : direct cfg' false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      unfold direct cfg' hostConfigWithStatic; simp only [Bool.false_eq_true, ↓reduceIte]
      exact direct4_indep c e4 e6 g4 g6 _ _
    have hnot_rep : ∀ g, ¬ Replaceable cfg' q.paths false g := by
      intro g hr; unfold Replaceable at hr; rw [hinv.paths.failed] at hr; simp at hr
    have hleg_eq : ∀ g, LinkBroadcastLegal cfg' k g ↔ LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k g := by
      intro g; rfl
    constructor
    · exact hop4WithStatic_of_firstHop_hostConfigWithStatic hinv.paths
        sg (Or.inr hns_ok) src dst tos hop
    · rintro ⟨y, hhop, rfl⟩
      cases hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
      | true =>
        rw [hop4WithStatic_eq_fallback, hdir] at hhop
        simp only [↓reduceIte, Option.some.injEq] at hhop; subst hhop
        exact .onLink (by rw [hdir_cfg', hdir])
      | false =>
        have hrem : direct cfg' false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by rw [hdir_cfg', hdir]
        rcases hop4WithStatic_split_some hinv hdir hhop with ⟨rg, hred, hrg_eq⟩ | ⟨hmiss, hfb⟩
        · subst y
          have hnb := (redirOf_bcast_false hinv hred).2
          exact .cached ⟨k, natBytes 4 rg.val⟩ hrem (hinv.paths.inForce src dst tos rg hred) (hnot_rep _)
            ((hleg_eq _).mpr (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl rg hnb))
        · have hno_ent : ∀ e, q.paths.route k = some e → Replaceable cfg' q.paths false e.gateway := by
            intro e he; rw [route_none_of_noStaleRoute4 hns_ok src dst tos hmiss] at he; cases he
          cases sg with
          | some gw =>
            simp only [fallbackHop4, gatewayHop4] at hfb
            by_cases hbc : bcastHop4 e4 gw = true
            · simp [hbc] at hfb
            · have hnb : bcastHop4 e4 gw = false := Bool.eq_false_iff.mpr hbc
              simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
              exact .byDefault (natBytes 4 gw.val) hrem hno_ent (by simp [hostConfigWithStatic, defaultGateways])
                (hnot_rep _) ((hleg_eq _).mpr (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl gw hnb))
          | none =>
            simp only [fallbackHop4, gatewayHop4] at hfb
            by_cases h0 : c.gateway4 = 0#u32
            · simp [h0] at hfb
            · simp only [h0, ↓reduceIte] at hfb
              by_cases hbc : bcastHop4 e4 c.gateway4 = true
              · simp [hbc] at hfb
              · have hnb : bcastHop4 e4 c.gateway4 = false := Bool.eq_false_iff.mpr hbc
                simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
                exact .byDefault (natBytes 4 c.gateway4.val) hrem hno_ent
                  (by simp [hostConfigWithStatic, defaultGateways, hostOf, RfcFormIpReading.ipHostOf, h0])
                  (hnot_rep _) ((hleg_eq _).mpr (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl c.gateway4 hnb))

end EvolvedV4HopBridge

#print axioms firstHopWithStatic_of_firstHop4Static
#print axioms not_firstHopWithStatic_of_noHop4Static
#print axioms firstHop_hostConfigWithStatic_iff_hop4WithStatic

end StackGlue.Poll
