import IpLayer.Lemmas.Host.BroadcastHop4
import IpLayer.Top.Form.Taken
import IpLayer.Top.Routed.PathsHop

/-! # The IPv4 first hop with a chosen static route

The RFC first hop of the host whose router is the chosen static route is the native
`hop4WithStatic`, with a Redirect in force or not. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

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

variable {R MB : Usize}

private def fallbackHop4Routed (c : Config) (e4 : List Cidr4) (sg : Option U32) : Option U32 :=
  match sg with
  | none => if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4
  | some gw => gatewayHop4 e4 gw

private theorem hop4WithStatic_eq_fallback_routed (c : Config) (e4 : List Cidr4)
    (redir : Option (U32 × U32 × U8 × U32)) (sg : Option U32) (src dst : U32) (tos : U8) :
    hop4WithStatic c e4 redir sg src dst tos =
      if direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then some dst
      else match redir with
        | some (rs, rd, rt, rg) =>
          if rs = src ∧ rd = dst ∧ rt = tos then gatewayHop4 e4 rg else fallbackHop4Routed c e4 sg
        | none => fallbackHop4Routed c e4 sg := rfl

private theorem hop4WithStatic_split_some_routed
    {c : Config} {e4 : List Cidr4}
    {redir : Option (U32 × U32 × U8 × U32)} (usable : RedirUnicast e4 redir)
    {sg : Option U32} {src dst y : U32} {tos : U8}
    (hdir : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false)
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
and native `hop4WithStatic`, directly on `RoutedPaths` + `RedirUnicast`. -/
theorem firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {paths : HostPaths}
    (consistent : RoutedPaths c redir paths) (usable : RedirUnicast e4 redir)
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
        direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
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
      cases hdir : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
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

end IpLayerTop
