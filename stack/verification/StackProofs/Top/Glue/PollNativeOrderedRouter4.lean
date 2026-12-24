import StackProofs.Top.Glue.PollNativeRouter4Hop
import StackProofs.Top.Glue.PollAnyIpNextHopWithin4
import StackProofs.Top.Glue.PollAnyIpV4Expire
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec

/-! # The first hop of a frame about an IPv4 datagram, by the rules of the ordered table

The native host finds the router of a destination in its table and then the next hop. The rules of
the ordered table give the same first hop, from an address the host holds or only takes in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB}
  {q : Whole.State}

/-- A first hop the ordered table gives is one of a host with the router the table gives as its only
default router. -/
theorem router4_of_orderedFirstHop {cfg : HostConfig} {router : Option U32} {address : TakenAddress}
    {paths : HostPaths} {r4 : List routes.Route4} {r6 : List routes.Route6} {now : Nat} {k : PathKey}
    {hop : List UInt8} (four : k.ipv6 = false) (sound : paths.failed = [])
    (chosen : OrderedRoute4Match r4 (addr4 k.destination) now router)
    (first : OrderedFirstHopWithStatic (hostConfigTaking cfg address) r4 r6 paths now k hop) :
    FirstHop (hostConfigTaking (hostConfigWithStatic cfg router none) address) paths k hop := by
  obtain ⟨ipv6, source, destination, tos⟩ := k
  cases four
  have usable (some_ : HostConfig) (g : List UInt8) : ¬ Replaceable some_ paths false g := by
    rintro ⟨-, failed, -⟩
    rw [sound] at failed
    cases failed
  cases first with
  | onLink here => exact .onLink here
  | cached e remote found _ legal => exact .cached e remote found (usable _ _) legal
  | static4 gw _ remote noEntry matched legal =>
    obtain rfl : router = some gw := OrderedRoute4Match.unique chosen matched
    exact .byDefault _ remote (fun e found => (usable _ _ (noEntry e found)).elim)
      (List.mem_singleton.mpr rfl) (usable _ _) legal
  | static6 _ six => cases six
  | byDefault _ remote noEntry noStatic listed _ legal =>
    obtain rfl : router = none := OrderedRoute4Match.unique chosen noStatic
    exact .byDefault _ remote (fun e found => (usable _ _ (noEntry e found)).elim) listed (usable _ _) legal

/-- The native next hop to the source of the IPv4 datagram `p`, from an address the host holds or
takes in for `p`, is the first hop with the router the table gives. -/
theorem hostTaking4_firstHop (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) {p : List UInt8} {from_ to_ : U32} {tos : U8}
    {hop : List UInt8} (asked : to_ = wireSource4 p)
    (own : (hostTaking4 c e4 e6 g4 g6 s.host p).local4 (natBytes 4 from_.val) = true) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 to_ s.host.now) none)
        (takenFor4 s.host p)) q.paths
      ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, tos.val⟩ hop ↔
    ∃ next, (ipAdmissionView s.host).nextHop4 s.host.now from_ to_ tos = some next ∧ hop = natBytes 4 next.val := by
  replace own : ((hostOf c e4 e6 g4 g6).local4 (natBytes 4 from_.val) ||
      (takenFor4 s.host p).names4 (natBytes 4 from_.val)) = true := own
  cases named : (takenFor4 s.host p).v4 with
  | some d =>
    refine takenFor4_firstHop inv noStale named asked ?_
    rcases Bool.or_eq_true_iff.mp own with held | taken
    · exact .inr ((local4_hostOf_iff c e4 e6 g4 g6 from_).mp held)
    · rw [TakenAddress.names4, named] at taken
      simp only [Option.any_some, beq_iff_eq] at taken
      exact .inl (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) taken))
  | none =>
    have nothing := takenFor4_named.2.1 named
    obtain ⟨_, config, held, listed⟩ := inv.reading
    rw [nothing, show TakenAddress.names4 {} (natBytes 4 from_.val) = false from rfl, Bool.or_false,
      local4_hostOf_iff] at own
    have holds : (ipAdmissionView s.host).holds4 from_ = true := by
      obtain ⟨cidr, inside, value⟩ := own
      unfold IpAdmissionView.holds4
      rw [held, List.any_eq_true]
      exact ⟨cidr, inside, decide_eq_true (UScalar.eq_of_val_eq value)⟩
    have untaken : (ipAdmissionView s.host).takenFrom4 from_ to_ = {} := by
      unfold IpAdmissionView.takenFrom4; rw [holds]; simp
    have first := nextHop4_firstHop_within (view := ipAdmissionView s.host) (c := c)
      (stored := c.reassembly_timeout_ms) (e6 := e6) (g4 := g4) (g6 := g6) (source := from_) (destination := to_)
      (tos := tos) (clock := s.host.now) (paths := q.paths) (hop := hop) config held listed
      (firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed (e6 := e6) (g4 := g4) (g6 := g6) inv.paths
        inv.redirUsable noStale (selectRoute4 r4 to_ s.host.now) (fun none_ => by rw [none_]; rfl) from_ to_ tos hop)
    rw [untaken] at first
    rw [nothing]
    exact first

/-- So it is the first hop the rules of the ordered table give. -/
theorem hostTaking4_orderedFirstHop (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) {p : List UInt8} {from_ to_ : U32} {tos : U8}
    {hop : List UInt8} (asked : to_ = wireSource4 p)
    (own : (hostTaking4 c e4 e6 g4 g6 s.host p).local4 (natBytes 4 from_.val) = true) :
    OrderedFirstHopWithStatic (hostTaking4 c e4 e6 g4 g6 s.host p) r4 r6 q.paths s.host.now.val
      ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, tos.val⟩ hop ↔
    ∃ next, (ipAdmissionView s.host).nextHop4 s.host.now from_ to_ tos = some next ∧ hop = natBytes 4 next.val := by
  have chosen := selectRoute4_ordered s.host.routes4.to_slice s.host.routes4_len to_ s.host.now
  rw [Array.val_to_slice, show s.host.routes4.val.take s.host.routes4_len.val = r4 from inv.routes4Take,
    ← addr4_natBytes] at chosen
  exact Iff.trans ⟨router4_of_orderedFirstHop rfl inv.paths.failed chosen,
    orderedFirstHop_of_router4 rfl inv.paths.failed chosen⟩ (hostTaking4_firstHop inv noStale asked own)

#print axioms hostTaking4_orderedFirstHop

end StackGlue.Poll
