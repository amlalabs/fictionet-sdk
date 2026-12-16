import StackProofs.Top.Glue.PollNativeRoutedLiftPreparedOps

/-! Exact correspondence between the native ordered IPv4 optional next hop
and the ordered route model, including active Redirects. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- Exact `↔` between `OrderedFirstHopWithStatic` and native `hop4WithStatic`
on `RoutedPathsInv` + `RoutedRedirUsable` (ZERO `Routes4NoBcastTie`, ZERO
`redirGw4`, ZERO `noRedir4`, admitting broadcast-winning ties and `c.gateway4 = 0#u32`). -/
theorem routed_orderedFirstHopWithStatic_iff_orderedHop4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {paths : HostPaths}
    {now : U64} {sel : Option U32} {src dst : U32} {tos : U8} {hop : List UInt8}
    (valid : RoutedPathsInv c r4 redir paths) (usable : RoutedRedirUsable e4 c r4 redir)
    (hns : r4 = [] ∨ NoStaleRoute4 redir paths)
    (hord : OrderedRoute4Match r4 dst.bv now.val sel) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val k hop ↔
      ∃ y, hop4WithStatic c e4 redir sel src dst tos = some y ∧ hop = natBytes 4 y.val := by
  dsimp only
  let cfg := hostOf c e4 e6 g4 g6
  let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
  have hsg_nil : r4 = [] → sel = none := fun hr4 => by
    cases sel with
    | none => rfl
    | some s =>
      have hlpm := hord.toLongestPrefixRoute4; rw [hr4] at hlpm; obtain ⟨_, hm, _⟩ := hlpm; cases hm
  rw [← firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed valid usable hns sel hsg_nil src dst tos hop]
  have haddr_dst : addr4 k.destination = dst.bv := addr4_natBytes dst
  have hnot_rep : ∀ (c' : HostConfig) g, ¬ Replaceable c' paths false g := fun c' g hr => by
    unfold Replaceable at hr; rw [valid.1] at hr; simp at hr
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
      rw [haddr_dst] at matched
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
          change OrderedRoute4Match r4 (addr4 k.destination) now.val none at noStatic
          rw [haddr_dst] at noStatic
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
        have hnoS : ∀ r ∈ r4, ¬ routeMatches4 now.val (addr4 k.destination) (toSpecRoute4 r) := by
          rw [haddr_dst]; exact fun r hr hm => hord r hr hm
        exact .byDefault hop (by rw [← hdir_eq]; exact remote)
          (fun e he => (hnot_rep _ e.gateway (noEntry e he)).elim)
          (by exact hnoS) (by simpa [hostConfigWithStatic] using listed)
          (hnot_rep _ _) ((hlegal_eq _).mp legal)
      | some nh =>
        have hg : hop = natBytes 4 nh.val := by
          simpa [defaultGateways, hostConfigWithStatic, k] using listed
        subst hg
        exact .static4 nh rfl (by rw [← hdir_eq]; exact remote)
          (fun e he => (hnot_rep _ e.gateway (noEntry e he)).elim)
          (by rw [haddr_dst]; exact hord) ((hlegal_eq _).mp legal)

end StackGlue.Poll
