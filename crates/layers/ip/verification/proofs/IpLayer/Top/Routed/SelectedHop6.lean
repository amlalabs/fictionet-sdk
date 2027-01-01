import IpLayer.Top.Routed.FirstHop6

/-! # The IPv6 first hop under a router of the static routes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c : Config} {r6 : List routes.Route6}

/-- The IPv6 first hop under the router of the static routes is the one that IP picks. -/
theorem RoutedPaths.selected_hop6 {redirect : Option (U32 × U32 × U8 × U32)} {own : U32}
    {paths : HostPaths} (kept : RoutedPaths c redirect own paths)
    (entries : r6 ≠ [] → ∀ e ∈ paths.routes, e.key.ipv6 = false) (dst : U128) (now : U64) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (src : List UInt8) (tos : Nat) :
    match hop6Of (router6 c r6 dst now) e6 dst with
    | some hop => FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (selectRoute6 r6 dst now)) paths
        ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 hop.val)
    | none => ¬ ∃ hop, FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (selectRoute6 r6 dst now)) paths
        ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  cases chosen : selectRoute6 r6 dst now with
  | none => rw [router6, chosen]; exact kept.firstHop6 e4 e6 g4 g6 src dst tos
  | some router =>
    have rows : r6 ≠ [] := by rintro rfl; cases chosen
    have reads : direct (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some router)) true src (natBytes 16 dst.val) = true ↔
        _ := direct6_iff c e4 e6 g4 g6 dst
    have entry (e : RouteEntry) (found : paths.route ⟨true, src, natBytes 16 dst.val, tos⟩ = some e) : False := by
      obtain ⟨_, rfl⟩ := kept.entry6 rfl found
      exact nomatch entries rows _ (List.mem_of_find?_eq_some found)
    rw [router6, chosen, Option.getD_some]
    unfold hop6Of
    split_ifs with here zero
    · exact .onLink (reads.mpr here)
    · exact absurd zero (selectRoute6_nonzero r6 dst now chosen)
    · exact .byDefault _ (Bool.eq_false_iff.mpr fun on => here (reads.mp on))
        (fun e found _ => (entry e found).elim)
        (by simp [defaultGateways, hostConfigWithStatic]) (fun is => Bool.noConfusion is.1) (legal6 rfl _)

end IpLayerTop
