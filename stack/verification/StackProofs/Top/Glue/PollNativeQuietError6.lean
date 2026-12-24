import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Wire
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static
import IpLayer.Top.Routed.FirstHop6
import IpLayer.Top.Routed.Reasons6

/-! # Why the host sends no ICMPv6 error about a packet

Each way in which the native report stays silent is one of the five reasons of `QuietError6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- An IPv6 first hop depends on the cached routes only through the entry of its own path. -/
theorem noFirstHop6_of_route {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {paths paths_ : HostPaths} {now : Nat} {k : PathKey} (six : k.ipv6 = true)
    (route : paths_.route k = paths.route k)
    (none : ¬ ∃ hop, OrderedFirstHopWithStatic cfg r4 r6 paths now k hop) :
    ¬ ∃ hop, OrderedFirstHopWithStatic cfg r4 r6 paths_ now k hop := by
  have never (st : HostPaths) (g : List UInt8) : ¬ Replaceable cfg st k.ipv6 g := by
    rw [six]; exact fun h => nomatch h.1
  rintro ⟨hop, found⟩
  apply none
  cases found with
  | onLink here => exact ⟨_, .onLink here⟩
  | cached e remote found _ legal => exact ⟨_, .cached e remote (route ▸ found) (never _ _) legal⟩
  | static4 _ v4 => rw [six] at v4; cases v4
  | static6 nh v6 remote noEntry matched legal =>
    exact ⟨_, .static6 nh v6 remote
      (fun e he => absurd (noEntry e (route.trans he)) (six ▸ never _ _)) matched legal⟩
  | byDefault _ remote noEntry noStatic listed _ legal =>
    exact ⟨_, .byDefault _ remote (fun e he => absurd (noEntry e (route.trans he)) (never _ _))
      noStatic listed (never _ _) legal⟩

/-- IPv6 paths with the same cached entries give the same reasons. -/
theorem _root_.IpLayerTop.QuietError6.of_route {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {q : Whole.State} {paths : HostPaths} {now : Nat} {p : List UInt8} {group : Bool}
    (route : ∀ k, k.ipv6 = true → paths.route k = q.paths.route k) (quiet : QuietError6 cfg r4 r6 q now p group) :
    QuietError6 cfg r4 r6 { q with paths } now p group :=
  quiet.imp_right (.imp_right (.imp_right (.imp_left (noFirstHop6_of_route rfl (route _ rfl)))))

/-- What the native report says when it owes nothing, read as one of the five reasons. -/
theorem _root_.IpLayerTop.QuietError6.of_report {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {now : U64} (clock : now.val = s.host.now.val) {cast : fictionet_interface_packets.LinkCast}
    {p : List UInt8} (long : 40 ≤ p.length)
    (silent :
      let srcU : U128 := ⟨BitVec.ofNat 128 (v6Src p)⟩
      v6Src p = 0 ∨ v6Src p = 1 ∨ v6IsMulticast (v6Src p) = true ∨
      (v6IsMulticast (v6Dst p) = true ∨ cast ≠ .Unicast) ∨ e6 = [] ∨
      hop6Of ((selectRoute6 r6 srcU s.host.now).getD c.gateway6) e6 srcU = none ∨
      s.host.icmp.len.val = s.host.icmp.count.val ∨
      ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))) :
    QuietError6 (hostOf c e4 e6 g4 g6) r4 r6 q now.val p (IpLayerV4.castOf cast != .unicast) := by
  rcases silent with zero | one | group | group | none | noHop | full | limit
  · exact .inl (.inr (.inr (.inr (.inl zero))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, one⟩))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl group)))))
  · refine .inl (.inr (.inr (.inl ⟨rfl, group.imp_right fun other => ?_⟩)))
    cases cast <;> first | exact absurd rfl other | rfl
  · subst none; exact .inr (.inr (.inr (.inr (no_own_unicast6 c e4 g4 g6))))
  · refine .inr (.inr (.inr (.inl ?_)))
    have never := inv.toNative.routed.paths.no_ordered_hop6 (inv.toNative.routed.longest6 _ s.host.now) noHop e4 r4 g4 g6
      (destination6 p) 0
    rw [clock, source6_eq p long]
    have value : (⟨BitVec.ofNat 128 (v6Src p)⟩ : U128).val = v6Src p := Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 8 16)
    rwa [value] at never
  · refine .inr (.inr (.inl ?_))
    rw [inv.ringFrozen, inv.owed.frames_len, full]
  · exact .inr (.inl limit)

#print axioms IpLayerTop.QuietError6.of_route
#print axioms IpLayerTop.QuietError6.of_report

end StackGlue.Poll
