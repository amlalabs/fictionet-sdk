import IpLayer.Top.Routed.StaticHop4
import IpLayer.Top.Routes.Ordered4

/-! Exact correspondence between the native ordered IPv4 optional next hop
and the ordered route model, including active Redirects. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- With no gateway marked as failed, the rule that reads the IPv4 routes in their order gives the first hops of the
host whose default router is the one the routes select. -/
theorem orderedFirstHop4_iff {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6} {paths : HostPaths}
    (live : paths.failed = []) {now : Nat} {sel : Option U32} {source destination : List UInt8} {tos : Nat}
    (hord : OrderedRoute4Match r4 (addr4 destination) now sel) {hop : List UInt8} :
    OrderedFirstHopWithStatic cfg r4 r6 paths now ⟨false, source, destination, tos⟩ hop ↔
      FirstHop (hostConfigWithStatic cfg sel none) paths ⟨false, source, destination, tos⟩ hop := by
  let k : PathKey := ⟨false, source, destination, tos⟩
  have hnot_rep : ∀ (c' : HostConfig) g, ¬ Replaceable c' paths false g := fun c' g hr => by
    unfold Replaceable at hr; rw [live] at hr; simp at hr
  have hdir_eq : direct (hostConfigWithStatic cfg sel none) false k.source k.destination =
      direct cfg false k.source k.destination := rfl
  have hlegal_eq : ∀ g, LinkBroadcastLegal (hostConfigWithStatic cfg sel none) k g ↔
      LinkBroadcastLegal cfg k g := fun _ => Iff.rfl
  constructor
  · intro h
    cases h with
    | onLink here => exact .onLink (by rw [hdir_eq]; exact here)
    | cached e remote found _ legal =>
      exact .cached e (by rw [hdir_eq]; exact remote) found (hnot_rep _ _) ((hlegal_eq _).mpr legal)
    | static6 _ hv6 => cases hv6
    | static4 nh _ remote noEntry matched legal =>
      have hsel : sel = some nh := hord.unique matched
      subst hsel
      exact .byDefault (natBytes 4 nh.val) (by rw [hdir_eq]; exact remote)
        (fun e he => (hnot_rep cfg e.gateway (noEntry e he)).elim)
        (by simp [defaultGateways, hostConfigWithStatic]) (hnot_rep _ _) ((hlegal_eq _).mpr legal)
    | byDefault _ remote noEntry noStatic listed _ legal =>
      have hsel : sel = none := by
        cases sel with
        | none => rfl
        | some nh =>
          obtain ⟨idx, row, hw, _⟩ := hord
          exact absurd hw.matches_at (noStatic row (by rw [← hw.row_eq]; exact List.getElem_mem hw.idx_lt))
      subst hsel
      exact .byDefault hop (by rw [hdir_eq]; exact remote)
        (fun e he => (hnot_rep cfg e.gateway (noEntry e he)).elim)
        (by simp [defaultGateways, hostConfigWithStatic]; exact listed) (hnot_rep _ _) ((hlegal_eq _).mpr legal)
  · intro h
    cases h with
    | onLink here => exact .onLink (by rw [← hdir_eq]; exact here)
    | cached e remote found _ legal =>
      exact .cached e (by rw [← hdir_eq]; exact remote) found (hnot_rep _ _) ((hlegal_eq _).mp legal)
    | byDefault _ remote noEntry listed _ legal =>
      cases sel with
      | none =>
        exact .byDefault hop (by rw [← hdir_eq]; exact remote)
          (fun e he => (hnot_rep _ e.gateway (noEntry e he)).elim)
          (fun r member matched => hord r member matched) (by simpa [hostConfigWithStatic] using listed)
          (hnot_rep _ _) ((hlegal_eq _).mp legal)
      | some nh =>
        have hg : hop = natBytes 4 nh.val := by
          simpa [defaultGateways, hostConfigWithStatic, k] using listed
        subst hg
        exact .static4 nh rfl (by rw [← hdir_eq]; exact remote)
          (fun e he => (hnot_rep _ e.gateway (noEntry e he)).elim)
          hord ((hlegal_eq _).mp legal)

/-- Exact `↔` between `OrderedFirstHopWithStatic` and native `hop4WithStatic`
on `RoutedPaths` + `RedirUnicast` (ZERO `Routes4NoBcastTie`, ZERO
`redirGw4`, ZERO `noRedir4`, admitting broadcast-winning ties and `c.gateway4 = 0#u32`). -/
theorem routed_orderedFirstHopWithStatic_iff_orderedHop4
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {paths : HostPaths}
    {now : U64} {sel : Option U32} {src dst : U32} {tos : U8} {hop : List UInt8}
    (valid : RoutedPaths c redir paths) (usable : RedirUnicast e4 redir)
    (hns : r4 = [] ∨ NoStaleRoute4 redir paths)
    (hord : OrderedRoute4Match r4 dst.bv now.val sel) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val k hop ↔
      ∃ y, hop4WithStatic c e4 redir sel src dst tos = some y ∧ hop = natBytes 4 y.val := by
  have none_ : r4 = [] → sel = none := by
    rintro rfl
    cases sel with
    | none => rfl
    | some _ => obtain ⟨_, _, winner, _⟩ := hord; exact absurd winner.idx_lt (Nat.not_lt_zero _)
  exact (orderedFirstHop4_iff valid.failed (by rw [addr4_natBytes]; exact hord)).trans
    (firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed valid usable hns sel none_ src dst tos hop)

end IpLayerTop
