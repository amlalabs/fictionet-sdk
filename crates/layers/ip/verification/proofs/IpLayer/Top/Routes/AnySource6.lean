import IpLayer.Top.Form.FirstHop
import IpLayer.Top.Routed.Inv

/-! # An IPv6 path has the same first hops from every source

The rules may keep an entry for one source and none for another. With static routes they keep no IPv6 entry, and without
one every entry names the default router. -/

open Aeneas.Std fictionet_layer_ip FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State}

theorem RoutedInv.any_source6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q)
    (entries : r6 ≠ [] → ∀ e ∈ q.paths.routes, e.key.ipv6 = false) {now tos : Nat}
    {source other destination hop : List UInt8}
    (first : OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths now ⟨true, source, destination, tos⟩ hop) :
    OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths now ⟨true, other, destination, tos⟩ hop := by
  have entry {from_ e} (found : q.paths.route ⟨true, from_, destination, tos⟩ = some e) :
      r6 = [] ∧ defaultGateways (hostOf c e4 e6 g4 g6) true = [e.gateway] := by
    have member := List.mem_of_find?_eq_some found
    have six : e.key.ipv6 = true := by
      have same := List.find?_some found
      simp only [decide_eq_true_eq] at same
      rw [same]
    obtain ⟨nonzero, is_, _⟩ := inv.paths.entries6 e member six
    refine ⟨not_not.mp fun routes => ?_, ?_⟩
    · cases six.symm.trans (entries routes e member)
    · simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, nonzero, is_]
  have default_ {g} (remote : direct6 (hostOf c e4 e6 g4 g6) destination = false)
      (noStatic : LongestPrefixRoute6 (r6.map toSpecRoute6) (Host.addr6 destination) now none)
      (listed : g ∈ defaultGateways (hostOf c e4 e6 g4 g6) true)
      (usable : ¬ Replaceable (hostOf c e4 e6 g4 g6) q.paths true g)
      (legal : LinkBroadcastLegal (hostOf c e4 e6 g4 g6) ⟨true, other, destination, tos⟩ g) :
      OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths now ⟨true, other, destination, tos⟩ g := by
    by_cases stood : ∃ e, q.paths.route ⟨true, other, destination, tos⟩ = some e ∧
        OrderedStandsAt (hostOf c e4 e6 g4 g6) r4 r6 now e
    · obtain ⟨e, found, stands⟩ := stood
      obtain rfl := List.mem_singleton.mp ((entry found).2 ▸ listed)
      exact .cached e remote found stands usable legal
    · exact .byDefault g remote (fun e found stands => absurd ⟨e, found, stands⟩ stood) noStatic listed usable legal
  cases first with
  | onLink here => exact .onLink here
  | cached e remote found _ usable legal =>
    obtain ⟨rfl, listed⟩ := entry found
    exact default_ remote (by simp [LongestPrefixRoute6]) (by simp [listed]) usable legal
  | static4 _ v4 => cases v4
  | static6 router _ remote _ matched legal =>
    refine .static6 router rfl remote (fun _ found _ => ?_) matched legal
    obtain ⟨_, member, _⟩ := matched
    simp [(entry found).1] at member
  | byDefault g remote _ noStatic listed usable legal => exact default_ remote noStatic listed usable legal

end IpLayerTop
