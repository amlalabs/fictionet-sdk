import IpLayer.Lemmas.Reconfig.Ipv4
import IpLayer.Top.Routed.Inv

/-! What the kept path clause `RoutedPaths` says about IPv6: dropping the cached IPv6
routes keeps it, and an IPv6 first hop is the one of `hop6Of`, whatever the IPv4 Redirect. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerSend IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- Dropping the cached IPv6 routes keeps the clause, for any IPv6 router. -/
theorem RoutedPaths.strip6 {c c' : Config} (router : c'.gateway4 = c.gateway4)
    (mtu : c'.mtu = c.mtu) {redirect : Option (U32 × U32 × U8 × U32)} {own : U32} {paths : HostPaths}
    (h : RoutedPaths c redirect own paths) :
    RoutedPaths c' redirect own (IpLayerReconfig.strip6 paths) where
  failed := h.failed
  learned := by rw [mtu]; exact h.learned
  entries6 e he six := by
    have kept := (List.mem_filter.mp he).2
    rw [six] at kept
    cases kept
  entries4 e he four := by
    rw [router]
    exact h.entries4 e (List.mem_filter.mp he).1 four
  inForce rs rd rt rg hr := by
    rw [strip6_route _ _ rfl]
    exact h.inForce rs rd rt rg hr

/-- An IPv6 path has the default router for its entry, by no Redirect. -/
theorem RoutedPaths.entry6 {c : Config} {redirect : Option (U32 × U32 × U8 × U32)} {own : U32} {paths : HostPaths}
    (h : RoutedPaths c redirect own paths) {k : PathKey} {e : RouteEntry} (six : k.ipv6 = true)
    (found : paths.route k = some e) : c.gateway6 ≠ 0#u128 ∧ e = ⟨k, natBytes 16 c.gateway6.val, none⟩ := by
  have key : e.key = k := by simpa using List.find?_some found
  obtain ⟨some_, goes, plain⟩ := h.entries6 e (List.mem_of_find?_eq_some found) (key ▸ six)
  exact ⟨some_, by cases e; simp_all⟩

/-- The path table without its IPv4 entries. -/
def only6 (paths : HostPaths) : HostPaths :=
  { paths with routes := paths.routes.filter (fun e => e.key.ipv6) }

/-- An IPv6 path has the same cached entry without the IPv4 ones. -/
theorem only6_route (paths : HostPaths) (k : PathKey) (six : k.ipv6 = true) :
    (only6 paths).route k = paths.route k := by
  unfold only6 HostPaths.route
  rw [List.find?_filter]
  congr 1
  funext e
  by_cases h : e.key = k
  · subst h; simp [six]
  · simp [h]

private theorem firstHop_only6 {cfg : HostConfig} {paths : HostPaths} {k : PathKey}
    (six : k.ipv6 = true) {hop : List UInt8} :
    FirstHop cfg (only6 paths) k hop ↔ FirstHop cfg paths k hop := by
  have route := only6_route paths k six
  constructor
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found stands usable legal => exact .cached e remote (route ▸ found) stands usable legal
    | byDefault _ remote noEntry listed usable legal =>
      exact .byDefault _ remote (fun e he => noEntry e (route.trans he)) listed usable legal
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found stands usable legal => exact .cached e remote (route.trans found) stands usable legal
    | byDefault _ remote noEntry listed usable legal =>
      exact .byDefault _ remote (fun e he => noEntry e (route ▸ he)) listed usable legal

/-- `firstHop6_of_hop6` from `RoutedPaths`: an IPv6 first hop reads no IPv4 entry. -/
theorem RoutedPaths.firstHop6 {c : Config} {redirect : Option (U32 × U32 × U8 × U32)} {own : U32}
    {paths : HostPaths} (h : RoutedPaths c redirect own paths)
    (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (src : List UInt8) (dst : U128) (tos : Nat) :
    match hop6Of c.gateway6 e6 dst with
    | some y =>
      FirstHop (hostOf c e4 e6 g4 g6) paths ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 y.val)
    | none => ¬ ∃ hop,
      FirstHop (hostOf c e4 e6 g4 g6) paths ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  have old : PathsInv c none (only6 paths) :=
    ⟨h.failed, h.learned, fun e he =>
      ⟨h.entries6 e (List.mem_filter.mp he).1, fun four => by
        have kept := (List.mem_filter.mp he).2
        rw [four] at kept
        cases kept⟩, fun _ _ _ _ none => nomatch none⟩
  have hop := firstHop6_of_hop6 c e4 e6 g4 g6 none (only6 paths) old src dst tos
  cases route : hop6Of c.gateway6 e6 dst with
  | some y =>
    rw [route] at hop
    exact (firstHop_only6 rfl).mp hop.1
  | none =>
    rw [route] at hop
    exact fun ⟨y, at_⟩ => hop ⟨y, (firstHop_only6 rfl).mpr at_⟩

end IpLayerTop
