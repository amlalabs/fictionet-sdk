import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import IpLayer.Effect.Host.Route6For
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Top.NotOwnAnswer6
import StackProofs.Top.Glue.PollStaticRouteSendReplay
import IpLayer.Top.Routed.PathsHop

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_interface_datagrams
open IpLayerHost Machines FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Native IPv6 hop selection gives the RFC first hop on the provisional
path key, including on-link priority and configured default fallback. -/
theorem ipv6_provisionalFirstHop_of_hop6Of
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {paths : HostPaths}
    {redir : Option (U32 × U32 × U8 × U32)} {router : U32} {selected : Option U128}
    {src : List UInt8} {dst hop : U128} {tos : Nat}
    (valid : RoutedPaths c redir router paths)
    (native : hop6Of (selected.getD c.gateway6) e6 dst = some hop) :
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected)
      (staticRoutePathView paths redir true) ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 hop.val) := by
  cases selected with
  | none =>
      have first := RoutedPaths.firstHop6_of c e4 e6 g4 g6 redir
        (staticRoutePathView paths redir true) (staticRoutePathView_pathsInv true valid) src dst tos
      change hop6Of c.gateway6 e6 dst = some hop at native
      rw [native] at first
      simpa only [hostConfigWithStatic] using first.1
  | some gateway =>
      let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some gateway)
      let key : PathKey := ⟨true, src, natBytes 16 dst.val, tos⟩
      change hop6Of gateway e6 dst = some hop at native
      have directMeaning := direct6_iff c e4 e6 g4 g6 dst
      cases directResult : direct6 (hostOf c e4 e6 g4 g6) key.destination with
      | true =>
          have same : dst = hop := by
            simpa only [hop6Of, directMeaning.mp directResult, ↓reduceIte, Option.some.injEq] using native
          exact same ▸ FirstHop.onLink (cfg := cfg) (k := key) directResult
      | false =>
          have off : ¬ (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
              e6.networks.any (fun row => (row.address.bv &&& mask6Of row.«prefix».val) ==
                (dst.bv &&& mask6Of row.«prefix».val)) = true) := by
            intro directNative
            have same := directMeaning.mpr directNative
            rw [show natBytes 16 dst.val = key.destination from rfl, directResult] at same
            cases same
          unfold hop6Of at native
          simp only [off, ↓reduceIte] at native
          have present : gateway ≠ 0#u128 := by
            intro absent
            simp [absent] at native
          have same : gateway = hop := by simpa [present] using native
          have noRedirect : ∀ row, activeRedirect redir = some row → row.1 ≠ key := by
            intro row active addr
            cases redir with
            | none => simp [activeRedirect] at active
            | some fields =>
                obtain ⟨rs, rd, rt, rg⟩ := fields
                simp only [activeRedirect, Option.map_some, Option.some.injEq] at active
                have family : row.1.ipv6 = false := (congrArg (·.1.ipv6) active).symm
                rw [addr] at family
                cases family
          exact (staticRoutePathView_firstHop_iff valid (cfg := cfg) (k := key)
            (gateway := natBytes 16 gateway.val) noRedirect directResult rfl).mpr
            ⟨congrArg (fun addr : U128 => natBytes 16 addr.val) same.symm, rfl⟩

#print axioms ipv6_provisionalFirstHop_of_hop6Of
end StackGlue.Poll
