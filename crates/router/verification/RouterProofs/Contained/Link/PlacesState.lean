import RouterAcceptance.Contained
import RouterProofs.Contained.Link.Contract
import RouterProofs.Contained.Ways.Find
import RouterProofs.Top.BridgePlaces
import RouterProofs.Top.GluePlaces
import LinkLayer.Effect.HeaderFrame
import LinkLayer.Effect.Pull
import LinkLayer.Effect.Wrap
import LinkLayer.Inv.State.Unheld

/-! # Core `Places` link state relation, cache coherence, and framing

Shared base module for the router `Places` link containment proofs. Defines
`PlacesBareIpQuiet`, `PlacesCacheCoherent`, `PlacesLinkStateRel`,
`PortViewEq` / `View.at` / `View.went` preservation,
and the operational bridge lemmas imported by `PlacesLinkProofs`,
`PlacesLinkHeader`, `PlacesBareIpProofs`, and `PlacesBridge`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv PlacesArenas)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

theorem places_addrOctets_eq (a : fictionet_core.addresses.Address) :
    Ways.addrOctets a = octetsOf a := by
  cases a <;> rfl

theorem places_note_ns_evicted_eq {s s' : PLink} {row : nd.Neighbour6}
    (h : discovery.Link.note_ns_evicted Effect.Places.placesMem s row = ok s') :
    ∃ u, s' = { s with nd := { s.nd with ns_unheld := u } } := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨u, _, h⟩ := Library.bind_ok_inv h; obtain rfl := Library.ok_inj h; exact ⟨u, rfl⟩

theorem places_broadcast_hop4_of_fields {s s' : PLink} {addr : U32}
    (h1 : s'.ipv4_broadcasts = s.ipv4_broadcasts) (h2 : s'.broadcasts_len = s.broadcasts_len) :
    Link.broadcast_hop4 Effect.Places.placesMem s' addr =
      Link.broadcast_hop4 Effect.Places.placesMem s addr := by
  unfold Link.broadcast_hop4 Link.broadcast4; rw [h1, h2]

/-! ## 1. Cache coherence, open link blockers, and `PlacesLinkStateRel` -/

/-- Non-broadcast `View.Reaches` witness on port `p` (invariant under changing port `p`'s CIDRs). -/
def BroadcastFreeReaches {R : Type} (p : Nat) (v : View R) (a mac : Octets) : Prop :=
  (Group a ∧ a.length = 4 ∧ byte a 0 / 16 = 14 ∧ mac = [1#u8, 0#u8, 0x5e#u8, Wire.byte (byte a 1 % 128)] ++ a.drop 2) ∨
    (Group a ∧ a.length = 16 ∧ mac = [0x33#u8, 0x33#u8] ++ a.drop 12) ∨
    (((a.length = 4 ∧ Group a ∧ byte a 0 = 255) ∨ a = [169#u8, 254#u8, 255#u8, 255#u8]) ∧ mac = broadcast) ∨
    ∃ f, (p, f) ∈ v.heard ∧ Claims f a mac

theorem broadcastFreeReaches_to_reaches {R : Type} {p : Nat} {v v' : View R} {a mac : Octets}
    (hheard : v'.heard = v.heard) (h : BroadcastFreeReaches p v a mac) : v'.Reaches p a mac := by
  rcases h with h1 | h2 | ⟨h3, hmac⟩ | ⟨f, hf, hc⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr h3, hmac⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨f, hheard ▸ hf, hc⟩))

abbrev HintCoherent (l : PLink) : Prop :=
  l.neighbour_hint.until ≠ 0#u64 →
    ∃ n, l.neighbours.val[l.neighbour_hint.at.val]? = some n ∧
      n.kept = .Resolved ∧ n.address = l.neighbour_hint.address ∧
      n.link = l.neighbour_hint.link ∧ n.until = l.neighbour_hint.until

abbrev NeighboursReaches {R : Type} (p : Nat) (v : View R) (l : PLink) : Prop :=
  ∀ n ∈ l.neighbours.val, n.kept = .Resolved → l.now.val < n.until.val →
    BroadcastFreeReaches p v (core.num.U32.to_be_bytes n.address).val n.link.val

/-- Local coherence invariant for a concrete `Places` link at port `p`:
- any active `neighbour_hint` mirrors a live `Resolved` row in `neighbours`,
- every live `Resolved` IPv4 neighbour row is backed by `View.Reaches`,
- every configured directed IPv4 broadcast is backed by `View.Broadcast`,
- no failed IPv6 neighbour row sits in the `Stale` state. -/
structure PlacesCacheCoherent {R : Type} (p : Nat) (v : View R) (l : PLink) : Prop where
  hint_coherent : HintCoherent l
  neighbours_reaches : NeighboursReaches p v l
  broadcasts_valid :
    ∀ a ∈ l.ipv4_broadcasts.val.take l.broadcasts_len.val, (a &&& 3#u32) = 3#u32 →
      v.Broadcast p (core.num.U32.to_be_bytes a).val
  nd_failed_not_stale :
    ∀ n ∈ l.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale

/-- Own-address sync invariant for an Ethernet router `Places` link at port `p`. -/
structure PlacesOwnInv {R : Type} (p : Nat) (v : View R) (l : PLink) : Prop where
  v4_own :
    ∀ a ∈ l.addresses.val.take l.addresses_len.val,
      (core.num.U32.to_be_bytes a).val ∈ v.own p
  v4_nodup : (l.addresses.val.take l.addresses_len.val).Nodup
  v4_mem :
    ∀ a : Std.Array U8 4#usize, a.val ∈ v.own p →
      core.num.U32.from_be_bytes a ∈ l.addresses.val.take l.addresses_len.val
  v6_own :
    ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o →
      o.anycast = false →
      (core.num.U128.to_be_bytes o.address).val ∈ v.own p
  v6_mem :
    ∀ a : Std.Array U8 16#usize, a.val ∈ v.own p →
      ∃ j < l.nd.own_len.val, ∃ o,
        l.nd.own.val[j]? = some o ∧
        o.address = core.num.U128.from_be_bytes a ∧ o.anycast = false
  v6_anycast_mem :
    ∀ set, v.At p set → ∀ cidr ∈ set.addrs,
      (octetsOf cidr.address).length = 16 → cidr.length.val < 127 →
      let anyc := subnetAnycast (octetsOf cidr.address) cidr.length.val
      anyc ∉ v.own p → anyc ≠ Wire.beBytes 16 0 → anyc ≠ Wire.beBytes 16 1 → byte anyc 0 ≠ 0xff →
      ∃ j < l.nd.own_len.val, ∃ o,
        l.nd.own.val[j]? = some o ∧ (core.num.U128.to_be_bytes o.address).val = anyc ∧ o.state = .Assigned
  v6_answers :
    ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o →
      v.AnswersFor p (core.num.U128.to_be_bytes o.address).val
  v6_valid :
    ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o →
      o.address ≠ 0#u128 ∧ o.address ≠ 1#u128 ∧
      (core.num.U128.to_be_bytes o.address).val.getD 0 0#u8 ≠ 255#u8
  tentative_non_anycast :
    ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o →
      o.state = .Tentative →
      o.anycast = false
  own_nodup :
    ∀ j1 j2, j1 < l.nd.own_len.val → j2 < l.nd.own_len.val → j1 ≠ j2 →
      ∀ o1 o2, l.nd.own.val[j1]? = some o1 → l.nd.own.val[j2]? = some o2 →
      o1.address ≠ o2.address
  retrans_ms_eq : l.nd.retrans_ms = 1000#u64
  unreachable_ms_eq : l.unreachable_ms = 1#u64
  receive_limit_eq : l.receive_limit = core.num.Usize.MAX

/-- Wire representation of a 48-bit DAD nonce stored in `nd.Own.nonce`. -/
def nonceOpt (n : U64) : Option Octets :=
  if n = 0#u64 then none else some (Wire.beBytes 6 n.val)

/-- Untested-, tested-, and failed-address sync invariant for an Ethernet router `Places` link at port `p`. -/
structure PlacesUntestedInv {R : Type} (p : Nat) (v : View R) (l : PLink) : Prop where
  tentative_untested :
    ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o →
      o.state = .Tentative → o.dad.sent = 0#u32 →
      (p, (core.num.U128.to_be_bytes o.address).val) ∈ v.untested
  tentative_tested :
    ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o →
      o.state = .Tentative → o.dad.sent ≠ 0#u32 →
      (p, (core.num.U128.to_be_bytes o.address).val, o.last.val, nonceOpt o.nonce) ∈ v.tested
  tested_in_own :
    ∀ x ∈ v.tested, x.1 = p → x.2.1 ∈ v.own p
  tested_nonce_eq :
    ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o →
      o.state = .Tentative →
      ∀ t optN, (p, (core.num.U128.to_be_bytes o.address).val, t, optN) ∈ v.tested →
      o.dad.sent ≠ 0#u32 ∧ optN = nonceOpt o.nonce ∧ t = o.last.val
  tentative_nonce_lt :
    ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o →
      o.state = .Tentative →
      o.nonce.val < 2 ^ 48
  duplicate_failed :
    ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o →
      o.state = .Duplicate →
      o.anycast = false ∧ (p, (core.num.U128.to_be_bytes o.address).val) ∈ v.failed
  failed_in_own : ∀ x ∈ v.failed, x.1 = p → x.2 ∈ v.own p
  non_duplicate_not_failed :
    ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o → o.state ≠ .Duplicate →
      (p, (core.num.U128.to_be_bytes o.address).val) ∉ v.failed
  assigned_tested :
    ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o → o.state = .Assigned → o.anycast = false →
      (∃ t optN, (p, (core.num.U128.to_be_bytes o.address).val, t, optN) ∈ v.tested) ∧
      ∀ t optN, (p, (core.num.U128.to_be_bytes o.address).val, t, optN) ∈ v.tested → t + 1000 ≤ v.ms

/-- Active queued items in the `owed` ring buffer, in FIFO order. -/
def owedList (l : PLink) : List Owed :=
  (List.range l.owed_len.val).filterMap fun k => l.owed.val[(l.owed_start.val + k) % 8]?

/-- A queued `Owed` reply matches an incoming question frame `q` recorded in `v.owed`. -/
def OwedItemMatches {R : Type} (p : Nat) (v : View R) (item : Owed) (q : Octets) : Prop :=
  match item with
  | .Arp a =>
      a.operation = 2#u16 ∧
      (core.num.U32.to_be_bytes a.sender).val ∈ v.own p ∧
      ∃ rest pad : Octets, rest.length = 6 ∧
        EthCarries q 0x0806
          (arp 1 a.target_link.val (core.num.U32.to_be_bytes a.target).val rest
            (core.num.U32.to_be_bytes a.sender).val ++ pad)
  | .Nd m =>
      ∃ (router solicited overrides : Bool) (target : U128) (before icmp : Octets),
        m.header = .NeighborAdvertisement router solicited overrides target ∧
        m.source = target ∧
        m.option = .Target ∧
        target ≠ 0#u128 ∧ target ≠ 1#u128 ∧
        (core.num.U128.to_be_bytes target).val.getD 0 0#u8 ≠ 255#u8 ∧
        m.destination ≠ 0#u128 ∧ m.destination ≠ 1#u128 ∧
        (solicited = true → (core.num.U128.to_be_bytes m.destination).val.getD 0 0#u8 ≠ 255#u8) ∧
        v.AnswersFor p (core.num.U128.to_be_bytes target).val ∧
        Carries6 q before icmp ∧
        byte icmp 0 = 135 ∧
        part icmp 8 16 = (core.num.U128.to_be_bytes target).val ∧
        (core.num.U128.to_be_bytes m.destination).val =
          (if part before 8 16 = Wire.beBytes 16 0
            then [0xff#u8, 2#u8] ++ List.replicate 13 0#u8 ++ [1#u8]
            else part before 8 16) ∧
        BroadcastFreeReaches p v (core.num.U128.to_be_bytes m.destination).val m.to.val

/-- Owed-frame sync invariant for an Ethernet router `Places` link at port `p`:
the live `owed` ring corresponds in order to a sublist of `v.owed` on port `p`. -/
def PlacesOwedInv {R : Type} (p : Nat) (v : View R) (l : PLink) : Prop :=
  ∃ qs : List Octets,
    (qs.map (p, ·)).Sublist (v.owed.filter (fun x => decide (x.1 = p))) ∧
    List.Forall₂ (OwedItemMatches p v) (owedList l) qs

/-- NUD probe budget sync invariant for an Ethernet router `Places` link at port `p`. -/
structure PlacesWantedInv {R : Type} (p : Nat) (v : View R) (l : PLink) : Prop where
  delay_wanted :
    ∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.entry.reach = .Delay →
      3 ≤ v.wanted.count (p, (core.num.U128.to_be_bytes n.address).val)
  probe_wanted :
    ∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.entry.reach = .Probe →
      n.sent.val ≤ 3 ∧
      (n.want_ns ≠ .Nothing → n.sent.val < 3) ∧
      3 - n.sent.val ≤ v.wanted.count (p, (core.num.U128.to_be_bytes n.address).val)
  unicast_ns_probe :
    ∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 → n.want_ns = .Unicast →
      n.failed = false ∧ n.entry.reach = .Probe
  cache_valid :
    ∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 →
      n.address ≠ 1#u128 ∧ (core.num.U128.to_be_bytes n.address).val.getD 0 0#u8 ≠ 255#u8

/-- Request-spacing sync invariant for an Ethernet router `Places` link at port `p`. -/
structure PlacesAskedInv {R : Type} (p : Nat) (v : View R) (l : PLink) : Prop where
  spacing :
    ∀ (a : Octets) (times : List Nat),
      (times.map (p, a, ·)).Sublist v.asked → _root_.Link.Arp.RequestSpacing times
  v4_backed :
    ∀ (a : Octets) (t : Nat), (p, a, t) ∈ v.asked → a.length = 4 →
      t + 1000 ≤ l.now.val ∨
      ∃ n ∈ l.neighbours.val, n.kept ≠ .Empty ∧
        (core.num.U32.to_be_bytes n.address).val = a ∧ ∃ ta, n.asked = .At ta ∧ min t (U64.max - 1) ≤ ta.val
  v6_backed :
    ∀ (a : Octets) (t : Nat), (p, a, t) ∈ v.asked → a.length = 16 →
      t + 1000 ≤ l.now.val ∨
      ∃ addr : U128, addr ≠ 0#u128 ∧ (core.num.U128.to_be_bytes addr).val = a ∧
        ((∃ n ∈ l.nd.cache.val, n.address = addr ∧ n.address ≠ 0#u128 ∧
            ∃ ta, n.ns_spaced_from = .At ta ∧ min t (U64.max - 1) ≤ ta.val) ∨
          ((∀ n ∈ l.nd.cache.val, n.address ≠ addr) ∧
            ∃ ta, LinkLayerState.lastAsked l.nd.ns_unheld (LinkLayerState.ip6Of addr) = .At ta ∧
              min t (U64.max - 1) ≤ ta.val))
  v4_asked_le_now :
    ∀ n ∈ l.neighbours.val, ∀ t, n.asked = .At t → t.val ≤ l.now.val
  v6_asked_le_now :
    (∀ n ∈ l.nd.cache.val, ∀ t, n.ns_spaced_from = .At t → t.val ≤ l.now.val) ∧
    LinkLayerState.NotAfter l.nd.ns_unheld l.now.val
  now_le_ms : l.now.val ≤ v.ms

/-- Pending-lookup sync invariant for an Ethernet router `Places` link at port `p`. -/
structure PlacesLookupInv {R : Type} (p : Nat) (v : View R) (l : PLink) : Prop where
  v4_used_tail :
    ∀ j, l.neighbours_used.val ≤ j → j < 8 → ∀ n, l.neighbours.val[j]? = some n → n.kept = .Empty
  v4_nb_nodup :
    ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, l.neighbours.val[i]? = some n1 → l.neighbours.val[j]? = some n2 →
      n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address
  v4_empty_asked :
    ∀ n ∈ l.neighbours.val, n.kept = .Empty → n.asked = .Never
  v4_failed_le :
    ∀ n ∈ l.neighbours.val,
      n.failed.until.val ≤ l.now.val + 1 ∧
      (∀ t, n.asked = .At t → n.failed.until.val ≤ t.val + 1)
  v4_lookups :
    ∀ n ∈ l.neighbours.val, (n.kept = .Wanted ∨ n.kept = .Unresolved) →
      n.want = .Yes ∧ n.sent.val ≤ 3 ∧
      (n.asked = .Never → n.sent = 0#u8) ∧
      Link.broadcast_hop4 Effect.Places.placesMem l n.address = ok false ∧
      ((core.num.U32.to_be_bytes n.address).val.getD 0 0#u8).val / 16 ≠ 14 ∧
      ∃ lk ∈ v.lookups, lk.hop = (p, (core.num.U32.to_be_bytes n.address).val) ∧
        lk.left = 3 - n.sent.val ∧
        (∀ t, n.asked = .At t → t.val ≤ lk.last ∧ (0 < n.sent.val → lk.last ≤ t.val))
  v6_lookups :
    ∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.entry.reach = .Incomplete →
      n.sent.val ≤ 3 ∧
      (n.want_ns = .Nothing → 0 < n.sent.val) ∧
      (n.want_ns ≠ .Nothing → n.sent.val < 3) ∧
      (core.num.U128.to_be_bytes n.address).val.getD 0 0#u8 ≠ 255#u8 ∧
      ∃ lk ∈ v.lookups, lk.hop = (p, (core.num.U128.to_be_bytes n.address).val) ∧
        lk.left = 3 - n.sent.val ∧
        (n.want_ns = .Nothing → n.since.val = lk.last ∧ n.deadline.val = n.since.val + 1000) ∧
        (∀ t, n.ns_spaced_from = .At t → t.val ≤ lk.last) ∧
        n.address ≠ 1#u128 ∧ 1280 ≤ l.device_mtu.val ∧
        (n.sent = 0#u8 → n.since.val ≤ lk.last) ∧
        (0 < n.sent.val → ∃ t, n.ns_spaced_from = .At t)

/-- An upward link notice is not an address-unreachable report. -/
def OwedUpNotUnreachable : OwedUp → Prop
  | .Unreachable _ | .NoSource _ | .GivenUp _ | .Unreachable4 _ => False
  | .Address _ | .Parameters _ => True

/-- Inductive quietness invariant for a bare-IP (`Medium.Ip`) router `Places` link. -/
structure PlacesBareIpQuiet (l : PLink) : Prop where
  medium_ip : l.medium = .Ip
  neighbours_empty : ∀ n ∈ l.neighbours.val, n.kept = .Empty
  neighbours_failed_zero : ∀ n ∈ l.neighbours.val, n.failed.until = 0#u64
  neighbours_used_zero : l.neighbours_used = 0#usize
  own_assigned : ∀ j < l.nd.own_len.val, ∀ o, l.nd.own.val[j]? = some o → o.state = .Assigned
  owed_len_zero : l.owed_len = 0#usize
  owed_up_no_unreach :
    ∀ k < l.owed_up_len.val, ∀ x,
      l.owed_up.val[(l.owed_up_start.val + k) % 32]? = some x → OwedUpNotUnreachable x

theorem PlacesBareIpQuiet.advance {l : PLink} (hq : PlacesBareIpQuiet l) (now : U64) :
    PlacesBareIpQuiet (LinkEffect.advancedLink l now) :=
  ⟨hq.medium_ip, hq.neighbours_empty, hq.neighbours_failed_zero, hq.neighbours_used_zero,
   hq.own_assigned, hq.owed_len_zero, hq.owed_up_no_unreach⟩

/-- Per-port structural and semantic correspondence for a concrete `Places`
link at port `p` against `RouterAccept.View` (matches `LinkViewRel`). -/
structure PlacesLinkStateRel {R : Type} (p : Nat) (set : PortSet) (v : View R) (l : PLink) : Prop where
  at_port : v.At p set
  inv : PlacesLinkInv l
  extra : Top.ExtraSettleInv l
  bare_quiet : l.medium = .Ip → PlacesBareIpQuiet l
  bare_no_lookups : l.medium = .Ip → ∀ lk ∈ v.lookups, lk.hop.1 ≠ p
  coh : l.medium = .Ethernet → PlacesCacheCoherent p v l
  medium_eq :
    (l.medium = .Ip ∧ set.device.medium = .Ip) ∨
      (l.medium = .Ethernet ∧ set.device.medium = .Ethernet ∧
        ∃ own : Std.Array U8 6#usize, set.hardware = .Ethernet own ∧ l.address = own)
  mtu_eq : ∃ dm, set.device.ip_mtu = ok dm ∧ dm.val = l.device_mtu.val
  nd_mtu_eq : l.nd.link_mtu = l.device_mtu
  v6_resolved_reaches :
    l.medium = .Ethernet →
    ∀ (a : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize),
      nd.Nd.resolved Effect.Places.placesMem l.nd (core.num.U128.from_be_bytes a) =
        ok (some mac) →
      BroadcastFreeReaches p v a.val mac.val
  dest_reaches :
    l.medium = .Ethernet →
    ∀ (hop : fictionet_core.addresses.Address) (mac : Std.Array U8 6#usize),
      fictionet_layer_link.Link.destination Effect.Places.placesMem l hop = ok (some mac) →
      v.Reaches p (Ways.addrOctets hop) mac.val
  own_inv : l.medium = .Ethernet → PlacesOwnInv p v l
  untested_inv : l.medium = .Ethernet → PlacesUntestedInv p v l
  owed_inv : l.medium = .Ethernet → PlacesOwedInv p v l
  wanted_inv : l.medium = .Ethernet → PlacesWantedInv p v l
  asked_inv : l.medium = .Ethernet → PlacesAskedInv p v l
  lookup_inv : l.medium = .Ethernet → PlacesLookupInv p v l

/-! ## 2. Framing and clock/view preservation for `PlacesLinkStateRel` -/

private theorem own_of_portViewEq {R : Type} {p : Nat} {v1 v2 : View R}
    (heq : PortViewEq p v1 v2) : v1.own p = v2.own p := by
  unfold View.own; rw [heq.port_eq]

private theorem broadcast_of_portViewEq {R : Type} {p : Nat} {v1 v2 : View R} {a : Octets}
    (heq : PortViewEq p v1 v2) (hb : v1.Broadcast p a) : v2.Broadcast p a := by
  unfold View.Broadcast View.Has View.At at hb ⊢
  rw [← heq.port_eq]
  exact hb

private theorem mem_heard_of_portViewEq {R : Type} {p : Nat} {v1 v2 : View R} {f : Octets}
    (heq : PortViewEq p v1 v2) (hf : (p, f) ∈ v1.heard) : (p, f) ∈ v2.heard := by
  have h1 : (p, f) ∈ v1.heard.filter (fun x => decide (x.1 = p)) :=
    List.mem_filter.mpr ⟨hf, by simp⟩
  rw [heq.heard_eq] at h1
  exact (List.mem_filter.mp h1).1

private theorem reaches_of_portViewEq {R : Type} {p : Nat} {v1 v2 : View R} {a mac : Octets}
    (heq : PortViewEq p v1 v2) (hr : v1.Reaches p a mac) : v2.Reaches p a mac := by
  rcases hr with h | h | ⟨hb | hb, hm⟩ | ⟨f, hf, hc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl (broadcast_of_portViewEq heq hb), hm⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr hb, hm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨f, mem_heard_of_portViewEq heq hf, hc⟩))

private theorem broadcastFreeReaches_of_portViewEq {R : Type} {p : Nat} {v1 v2 : View R} {a mac : Octets}
    (heq : PortViewEq p v1 v2) (hr : BroadcastFreeReaches p v1 a mac) : BroadcastFreeReaches p v2 a mac := by
  rcases hr with h | h | h | ⟨f, hf, hc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨f, mem_heard_of_portViewEq heq hf, hc⟩))

/-- `PlacesCacheCoherent` depends only on port `p`'s slice of `v`. -/
theorem placesCacheCoherent_frame {R : Type} {p : Nat} {v1 v2 : View R} {l : PLink}
    (h : PlacesCacheCoherent p v1 l) (heq : PortViewEq p v1 v2) :
    PlacesCacheCoherent p v2 l where
  hint_coherent := h.hint_coherent
  neighbours_reaches := fun n hn hres hlt =>
    broadcastFreeReaches_of_portViewEq heq (h.neighbours_reaches n hn hres hlt)
  broadcasts_valid := fun a ha hlow =>
    broadcast_of_portViewEq heq (h.broadcasts_valid a ha hlow)
  nd_failed_not_stale := h.nd_failed_not_stale

private theorem answersFor_of_portViewEq {R : Type} {p : Nat} {v1 v2 : View R} {a : Octets}
    (heq : PortViewEq p v1 v2) (h : v1.AnswersFor p a) : v2.AnswersFor p a := by
  unfold View.AnswersFor View.Has View.At at h ⊢
  rw [← heq.port_eq]
  exact h

private theorem mem_untested_of_portViewEq {R : Type} {p : Nat} {v1 v2 : View R} {a : Octets}
    (heq : PortViewEq p v1 v2) (h : (p, a) ∈ v1.untested) : (p, a) ∈ v2.untested := by
  have h1 : (p, a) ∈ v1.untested.filter (fun x => decide (x.1 = p)) := List.mem_filter.mpr ⟨h, by simp⟩
  rw [heq.untested_eq] at h1
  exact (List.mem_filter.mp h1).1

private theorem mem_tested_iff_of_portViewEq {R : Type} {p : Nat} {v1 v2 : View R}
    {x : Nat × Octets × Nat × Option Octets} (heq : PortViewEq p v1 v2) (hp : x.1 = p) :
    x ∈ v1.tested ↔ x ∈ v2.tested := by
  constructor <;> intro h
  · have h1 : x ∈ v1.tested.filter (fun y => decide (y.1 = p)) := List.mem_filter.mpr ⟨h, decide_eq_true hp⟩
    rw [heq.tested_eq] at h1; exact (List.mem_filter.mp h1).1
  · have h1 : x ∈ v2.tested.filter (fun y => decide (y.1 = p)) := List.mem_filter.mpr ⟨h, decide_eq_true hp⟩
    rw [← heq.tested_eq] at h1; exact (List.mem_filter.mp h1).1

private theorem mem_failed_of_portViewEq {R : Type} {p : Nat} {v1 v2 : View R} {a : Octets}
    (heq : PortViewEq p v1 v2) (h : (p, a) ∈ v1.failed) : (p, a) ∈ v2.failed := by
  have h1 : (p, a) ∈ v1.failed.filter (fun x => decide (x.1 = p)) := List.mem_filter.mpr ⟨h, by simp⟩
  rw [heq.failed_eq] at h1
  exact (List.mem_filter.mp h1).1

private theorem mem_lookups_of_portViewEq {R : Type} {p : Nat} {v1 v2 : View R} {lk : Lookup}
    (heq : PortViewEq p v1 v2) (h : lk ∈ v1.lookups) (hp : lk.hop.1 = p) : lk ∈ v2.lookups := by
  have h1 : lk ∈ v1.lookups.filter (fun x => decide (x.hop.1 = p)) := List.mem_filter.mpr ⟨h, decide_eq_true hp⟩
  rw [heq.lookups_eq] at h1
  exact (List.mem_filter.mp h1).1

private theorem count_wanted_of_portViewEq {R : Type} {p : Nat} {v1 v2 : View R} (a : Octets)
    (heq : PortViewEq p v1 v2) : v1.wanted.count (p, a) = v2.wanted.count (p, a) := by
  have hfilt : ∀ (xs : List (Nat × Octets)), (xs.filter (fun x => decide (x.1 = p))).count (p, a) = xs.count (p, a) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x t ih =>
      simp only [List.filter_cons]
      by_cases hxp : x.1 = p
      · rw [decide_eq_true hxp, ite_eq_left rfl, List.count_cons, List.count_cons, ih]
      · rw [decide_eq_false hxp, ite_eq_right Bool.false_ne_true, ih, List.count_cons]
        have hne : x ≠ (p, a) := fun h => hxp (congrArg Prod.fst h)
        simp [beq_eq_false_iff_ne.mpr hne]
  rw [← hfilt v1.wanted, heq.wanted_eq, hfilt v2.wanted]

private theorem sublist_map_filter {α : Type} {f : α → Nat} {p : Nat} {xs : List α} {ys : List α}
    (hsub : xs.Sublist ys) (hall : ∀ x ∈ xs, f x = p) :
    xs.Sublist (ys.filter (fun y => decide (f y = p))) := by
  induction hsub with
  | slnil => exact .slnil
  | cons a _ ih =>
    simp only [List.filter_cons]
    split
    · exact .cons _ (ih hall)
    · exact ih hall
  | cons_cons a _ ih =>
    have ha : f a = p := hall a (List.mem_cons_self ..)
    simp only [List.filter_cons, decide_eq_true ha, ↓reduceIte]
    exact .cons_cons _ (ih fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem sublist_filter_cons_split {α : Type} {P : α → Bool} {a : α} {xs ys : List α}
    (hsub : (a :: xs).Sublist (ys.filter P)) :
    ∃ before others, ys = before ++ a :: others ∧ xs.Sublist ((before ++ others).filter P) := by
  induction ys generalizing xs with
  | nil => cases hsub
  | cons y ys ih =>
    simp only [List.filter_cons] at hsub
    cases hp : P y with
    | false =>
      rw [hp, ite_eq_right Bool.false_ne_true] at hsub
      obtain ⟨b, o, rfl, hrest⟩ := ih hsub
      exact ⟨y :: b, o, rfl, by simp only [List.cons_append, List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]; exact hrest⟩
    | true =>
      rw [hp, ite_eq_left rfl] at hsub
      cases hsub with
      | cons _ htail =>
        obtain ⟨b, o, rfl, hrest⟩ := ih htail
        exact ⟨y :: b, o, rfl, by simp only [List.cons_append, List.filter_cons, hp, ↓reduceIte]; exact .cons _ hrest⟩
      | cons_cons _ htail =>
        exact ⟨[], ys, rfl, htail⟩

theorem forall₂_sublist_left {α β : Type} {R : α → β → Prop} {xs xs' : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (hsub : xs'.Sublist xs) :
    ∃ ys', ys'.Sublist ys ∧ List.Forall₂ R xs' ys' := by
  induction hsub generalizing ys with
  | slnil => cases h; exact ⟨[], .slnil, .nil⟩
  | cons a _ ih =>
    cases h with
    | cons _ hrest =>
      obtain ⟨ys', hsub', hf'⟩ := ih hrest
      exact ⟨ys', .cons _ hsub', hf'⟩
  | cons_cons a _ ih =>
    cases h with
    | cons hrel hrest =>
      obtain ⟨ys', hsub', hf'⟩ := ih hrest
      exact ⟨_ :: ys', .cons_cons _ hsub', .cons hrel hf'⟩

/-- `PlacesOwnInv` depends only on port `p`'s slice of `v`. -/
theorem placesOwnInv_frame {R : Type} {p : Nat} {v1 v2 : View R} {l : PLink}
    (h : PlacesOwnInv p v1 l) (heq : PortViewEq p v1 v2) :
    PlacesOwnInv p v2 l where
  v4_own := fun a ha => by rw [← own_of_portViewEq heq]; exact h.v4_own a ha
  v4_nodup := h.v4_nodup
  v4_mem := fun a ha => h.v4_mem a (by rw [own_of_portViewEq heq]; exact ha)
  v6_own := fun j hj o hg hna => by rw [← own_of_portViewEq heq]; exact h.v6_own j hj o hg hna
  v6_mem := fun a ha => h.v6_mem a (by rw [own_of_portViewEq heq]; exact ha)
  v6_anycast_mem := fun s hs c hc h16 hlt hno =>
    h.v6_anycast_mem s (by change v1.ports[p]? = some (some s); rw [heq.port_eq]; exact hs) c hc h16 hlt
      (by rw [own_of_portViewEq heq]; exact hno)
  v6_answers := fun j hj o hg => answersFor_of_portViewEq heq (h.v6_answers j hj o hg)
  v6_valid := h.v6_valid
  tentative_non_anycast := h.tentative_non_anycast
  own_nodup := h.own_nodup
  retrans_ms_eq := h.retrans_ms_eq
  unreachable_ms_eq := h.unreachable_ms_eq
  receive_limit_eq := h.receive_limit_eq

/-- `PlacesUntestedInv` depends only on port `p`'s slice of `v`. -/
theorem placesUntestedInv_frame {R : Type} {p : Nat} {v1 v2 : View R} {l : PLink}
    (h : PlacesUntestedInv p v1 l) (heq : PortViewEq p v1 v2) :
    PlacesUntestedInv p v2 l where
  tentative_untested := fun j hj o hg hs h0 => mem_untested_of_portViewEq heq (h.tentative_untested j hj o hg hs h0)
  tentative_tested := fun j hj o hg hs hnz => (mem_tested_iff_of_portViewEq heq rfl).mp (h.tentative_tested j hj o hg hs hnz)
  tested_in_own := fun x hx hp => by rw [← own_of_portViewEq heq]; exact h.tested_in_own x ((mem_tested_iff_of_portViewEq heq hp).mpr hx) hp
  tested_nonce_eq := fun j hj o hg hs t optN ht => h.tested_nonce_eq j hj o hg hs t optN ((mem_tested_iff_of_portViewEq heq rfl).mpr ht)
  tentative_nonce_lt := h.tentative_nonce_lt
  duplicate_failed := fun j hj o hg hdup => ⟨(h.duplicate_failed j hj o hg hdup).1, mem_failed_of_portViewEq heq (h.duplicate_failed j hj o hg hdup).2⟩
  failed_in_own := fun x hx hp => by
    rw [← own_of_portViewEq heq]
    have h1 : x ∈ v2.failed.filter (fun y => decide (y.1 = p)) := List.mem_filter.mpr ⟨hx, decide_eq_true hp⟩
    rw [← heq.failed_eq] at h1; exact h.failed_in_own x (List.mem_filter.mp h1).1 hp
  non_duplicate_not_failed := fun j hj o hg hnd hf =>
    h.non_duplicate_not_failed j hj o hg hnd (by
      have h1 : (p, (core.num.U128.to_be_bytes o.address).val) ∈ v2.failed.filter (fun y => decide (y.1 = p)) := List.mem_filter.mpr ⟨hf, by simp⟩
      rw [← heq.failed_eq] at h1; exact (List.mem_filter.mp h1).1)
  assigned_tested := fun j hj o hg has hna =>
    let ⟨⟨t, on_, hm⟩, hle⟩ := h.assigned_tested j hj o hg has hna
    ⟨⟨t, on_, (mem_tested_iff_of_portViewEq heq rfl).mp hm⟩, fun t' on' hm' =>
      heq.ms_eq ▸ hle t' on' ((mem_tested_iff_of_portViewEq heq rfl).mpr hm')⟩

theorem placesOwnInv_of_eq {R : Type} {p : Nat} {v : View R} {l1 l2 : PLink}
    (h : PlacesOwnInv p v l1)
    (ha : l2.addresses = l1.addresses) (hal : l2.addresses_len = l1.addresses_len)
    (ho : l2.nd.own = l1.nd.own) (hol : l2.nd.own_len = l1.nd.own_len)
    (hr : l2.nd.retrans_ms = l1.nd.retrans_ms) (hu : l2.unreachable_ms = l1.unreachable_ms)
    (hlim : l2.receive_limit = l1.receive_limit) :
    PlacesOwnInv p v l2 where
  v4_own := ha ▸ hal ▸ h.v4_own; v4_nodup := ha ▸ hal ▸ h.v4_nodup; v4_mem := ha ▸ hal ▸ h.v4_mem
  v6_own := ho ▸ hol ▸ h.v6_own; v6_mem := ho ▸ hol ▸ h.v6_mem; v6_anycast_mem := ho ▸ hol ▸ h.v6_anycast_mem
  v6_answers := ho ▸ hol ▸ h.v6_answers; v6_valid := ho ▸ hol ▸ h.v6_valid
  tentative_non_anycast := ho ▸ hol ▸ h.tentative_non_anycast; own_nodup := ho ▸ hol ▸ h.own_nodup
  retrans_ms_eq := hr.trans h.retrans_ms_eq; unreachable_ms_eq := hu.trans h.unreachable_ms_eq
  receive_limit_eq := hlim.trans h.receive_limit_eq

theorem placesUntestedInv_of_own_eq {R : Type} {p : Nat} {v : View R} {l1 l2 : PLink}
    (h : PlacesUntestedInv p v l1)
    (hown : l2.nd.own = l1.nd.own) (hlen : l2.nd.own_len = l1.nd.own_len) :
    PlacesUntestedInv p v l2 where
  tentative_untested := fun j hj o hg => h.tentative_untested j (hlen ▸ hj) o (hown ▸ hg)
  tentative_tested := fun j hj o hg => h.tentative_tested j (hlen ▸ hj) o (hown ▸ hg)
  tested_in_own := h.tested_in_own
  tested_nonce_eq := fun j hj o hg => h.tested_nonce_eq j (hlen ▸ hj) o (hown ▸ hg)
  tentative_nonce_lt := fun j hj o hg => h.tentative_nonce_lt j (hlen ▸ hj) o (hown ▸ hg)
  duplicate_failed := fun j hj o hg => h.duplicate_failed j (hlen ▸ hj) o (hown ▸ hg)
  failed_in_own := h.failed_in_own
  non_duplicate_not_failed := fun j hj o hg => h.non_duplicate_not_failed j (hlen ▸ hj) o (hown ▸ hg)
  assigned_tested := fun j hj o hg => h.assigned_tested j (hlen ▸ hj) o (hown ▸ hg)

theorem placesOwnInv_of_ports_eq {R : Type} {p : Nat} {v1 v2 : View R} {l : PLink}
    (h : PlacesOwnInv p v1 l) (hp : v1.ports = v2.ports) :
    PlacesOwnInv p v2 l where
  v4_own := fun a ha => by unfold View.own; rw [← hp]; exact h.v4_own a ha
  v4_nodup := h.v4_nodup
  v4_mem := fun a ha => h.v4_mem a (by unfold View.own at ha ⊢; rw [hp]; exact ha)
  v6_own := fun j hj o hg hna => by unfold View.own; rw [← hp]; exact h.v6_own j hj o hg hna
  v6_mem := fun a ha => h.v6_mem a (by unfold View.own at ha ⊢; rw [hp]; exact ha)
  v6_anycast_mem := fun s hs c hc h16 hlt hno =>
    h.v6_anycast_mem s (by unfold View.At at hs ⊢; rw [hp]; exact hs) c hc h16 hlt (by unfold View.own at hno ⊢; rw [hp]; exact hno)
  v6_answers := fun j hj o hg => by unfold View.AnswersFor View.Has View.At; rw [← hp]; exact h.v6_answers j hj o hg
  v6_valid := h.v6_valid; tentative_non_anycast := h.tentative_non_anycast; own_nodup := h.own_nodup
  retrans_ms_eq := h.retrans_ms_eq; unreachable_ms_eq := h.unreachable_ms_eq; receive_limit_eq := h.receive_limit_eq

theorem placesUntestedInv_of_view_eq {R : Type} {p : Nat} {v1 v2 : View R} {l : PLink}
    (h : PlacesUntestedInv p v1 l) (hp : v1.ports = v2.ports)
    (hu : v1.untested = v2.untested) (ht : v1.tested = v2.tested) (hf : v1.failed = v2.failed)
    (hms : v1.ms = v2.ms) :
    PlacesUntestedInv p v2 l where
  tentative_untested := fun j hj o hg hs h0 => hu ▸ h.tentative_untested j hj o hg hs h0
  tentative_tested := fun j hj o hg hs hnz => ht ▸ h.tentative_tested j hj o hg hs hnz
  tested_in_own := fun x hx hq => by unfold View.own; rw [← hp]; exact h.tested_in_own x (ht ▸ hx) hq
  tested_nonce_eq := fun j hj o hg hs t optN hmem => h.tested_nonce_eq j hj o hg hs t optN (ht ▸ hmem)
  tentative_nonce_lt := h.tentative_nonce_lt
  duplicate_failed := fun j hj o hg hdup => ⟨(h.duplicate_failed j hj o hg hdup).1, hf ▸ (h.duplicate_failed j hj o hg hdup).2⟩
  failed_in_own := fun x hx hq => by unfold View.own; rw [← hp]; exact h.failed_in_own x (hf ▸ hx) hq
  non_duplicate_not_failed := fun j hj o hg hnd => hf ▸ h.non_duplicate_not_failed j hj o hg hnd
  assigned_tested := fun j hj o hg has hna => ht ▸ hms ▸ h.assigned_tested j hj o hg has hna

theorem placesLinkStateRel_failed_append {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (extra : List (Nat × Octets)) (h : PlacesLinkStateRel p set v l)
    (hextra_own : ∀ x ∈ extra, x.1 = p → x.2 ∈ v.own p)
    (hextra_nd : l.medium = .Ethernet → ∀ j < l.nd.own_len.val, ∀ o,
      l.nd.own.val[j]? = some o → o.state ≠ .Duplicate → (p, (core.num.U128.to_be_bytes o.address).val) ∉ extra) :
    PlacesLinkStateRel p set { v with failed := v.failed ++ extra } l :=
  { at_port := h.at_port, inv := h.inv, extra := h.extra, bare_quiet := h.bare_quiet,
    bare_no_lookups := h.bare_no_lookups,
    coh := fun heth => let hc := h.coh heth; ⟨hc.hint_coherent, hc.neighbours_reaches, hc.broadcasts_valid, hc.nd_failed_not_stale⟩,
    medium_eq := h.medium_eq, mtu_eq := h.mtu_eq, nd_mtu_eq := h.nd_mtu_eq,
    v6_resolved_reaches := h.v6_resolved_reaches, dest_reaches := h.dest_reaches,
    own_inv := fun heth => placesOwnInv_of_ports_eq (h.own_inv heth) rfl,
    untested_inv := fun heth =>
      let hu := h.untested_inv heth
      { hu with
        duplicate_failed := fun j hj o hg hdup =>
          ⟨(hu.duplicate_failed j hj o hg hdup).1, List.mem_append_left _ (hu.duplicate_failed j hj o hg hdup).2⟩
        failed_in_own := fun x hx hxp => (List.mem_append.mp hx).elim (fun h1 => hu.failed_in_own x h1 hxp) (fun h2 => hextra_own x h2 hxp)
        non_duplicate_not_failed := fun j hj o hg hnd hf =>
          (List.mem_append.mp hf).elim (hu.non_duplicate_not_failed j hj o hg hnd) (hextra_nd heth j hj o hg hnd) },
    owed_inv := h.owed_inv,
    wanted_inv := fun heth => let hw := h.wanted_inv heth; ⟨hw.delay_wanted, hw.probe_wanted, hw.unicast_ns_probe, hw.cache_valid⟩,
    asked_inv := fun heth => let ha := h.asked_inv heth; ⟨ha.spacing, ha.v4_backed, ha.v6_backed, ha.v4_asked_le_now, ha.v6_asked_le_now, ha.now_le_ms⟩,
    lookup_inv := fun heth => let hl := h.lookup_inv heth; ⟨hl.v4_used_tail, hl.v4_nb_nodup, hl.v4_empty_asked, hl.v4_failed_le, hl.v4_lookups, hl.v6_lookups⟩ }

/-- `OwedItemMatches` depends only on port `p`'s slice of `v`. -/
theorem owedItemMatches_frame {R : Type} {p : Nat} {v1 v2 : View R} {item : Owed} {q : Octets}
    (h : OwedItemMatches p v1 item q) (heq : PortViewEq p v1 v2) :
    OwedItemMatches p v2 item q := by
  cases item with
  | Arp a =>
    obtain ⟨hop, hsnd, hcar⟩ := h
    exact ⟨hop, by rw [← own_of_portViewEq heq]; exact hsnd, hcar⟩
  | Nd m =>
    obtain ⟨r, s, ov, tgt, bef, icmp, hh, hsrc, hopt, ht0, ht1, htm, hd0, hd1, hdm, hans, hcar, hty, hpt, hdst, hreach⟩ := h
    exact ⟨r, s, ov, tgt, bef, icmp, hh, hsrc, hopt, ht0, ht1, htm, hd0, hd1, hdm, answersFor_of_portViewEq heq hans,
      hcar, hty, hpt, hdst, broadcastFreeReaches_of_portViewEq heq hreach⟩

/-- `PlacesOwedInv` depends only on port `p`'s slice of `v`. -/
theorem placesOwedInv_frame {R : Type} {p : Nat} {v1 v2 : View R} {l : PLink}
    (h : PlacesOwedInv p v1 l) (heq : PortViewEq p v1 v2) :
    PlacesOwedInv p v2 l := by
  obtain ⟨qs, hsub, hf2⟩ := h
  exact ⟨qs, heq.owed_eq ▸ hsub, hf2.imp fun _ _ hm => owedItemMatches_frame hm heq⟩

/-- `PlacesWantedInv` depends only on port `p`'s slice of `v`. -/
theorem placesWantedInv_frame {R : Type} {p : Nat} {v1 v2 : View R} {l : PLink}
    (h : PlacesWantedInv p v1 l) (heq : PortViewEq p v1 v2) :
    PlacesWantedInv p v2 l where
  delay_wanted := fun n hn ha hf hr => by
    rw [← count_wanted_of_portViewEq _ heq]; exact h.delay_wanted n hn ha hf hr
  probe_wanted := fun n hn ha hf hr => by
    obtain ⟨h1, h2, h3⟩ := h.probe_wanted n hn ha hf hr
    exact ⟨h1, h2, by rw [← count_wanted_of_portViewEq _ heq]; exact h3⟩
  unicast_ns_probe := h.unicast_ns_probe
  cache_valid := h.cache_valid

/-- `PlacesAskedInv` depends only on port `p`'s slice of `v`. -/
theorem placesAskedInv_frame {R : Type} {p : Nat} {v1 v2 : View R} {l : PLink}
    (h : PlacesAskedInv p v1 l) (heq : PortViewEq p v1 v2) :
    PlacesAskedInv p v2 l where
  spacing := fun a times hsub => by
    have hf : (times.map (p, a, ·)).Sublist (v2.asked.filter (fun x => decide (x.1 = p))) :=
      sublist_map_filter hsub (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl)
    rw [← heq.asked_eq] at hf
    exact h.spacing a times (hf.trans (List.filter_sublist))
  v4_backed := fun a t hmem h4 => by
    have h1 : (p, a, t) ∈ v2.asked.filter (fun x => decide (x.1 = p)) := List.mem_filter.mpr ⟨hmem, by simp⟩
    rw [← heq.asked_eq] at h1
    exact h.v4_backed a t (List.mem_filter.mp h1).1 h4
  v6_backed := fun a t hmem h16 => by
    have h1 : (p, a, t) ∈ v2.asked.filter (fun x => decide (x.1 = p)) := List.mem_filter.mpr ⟨hmem, by simp⟩
    rw [← heq.asked_eq] at h1
    exact h.v6_backed a t (List.mem_filter.mp h1).1 h16
  v4_asked_le_now := h.v4_asked_le_now
  v6_asked_le_now := h.v6_asked_le_now
  now_le_ms := by rw [← heq.ms_eq]; exact h.now_le_ms

/-- `PlacesLookupInv` depends only on port `p`'s slice of `v`. -/
theorem placesLookupInv_frame {R : Type} {p : Nat} {v1 v2 : View R} {l : PLink}
    (h : PlacesLookupInv p v1 l) (heq : PortViewEq p v1 v2) :
    PlacesLookupInv p v2 l where
  v4_used_tail := h.v4_used_tail
  v4_nb_nodup := h.v4_nb_nodup
  v4_empty_asked := h.v4_empty_asked
  v4_failed_le := h.v4_failed_le
  v4_lookups := fun n hn hp =>
    let ⟨hw, hs, ha, hbh, hmc, lk, hlk, hhop, hleft, hlast⟩ := h.v4_lookups n hn hp
    ⟨hw, hs, ha, hbh, hmc, lk, mem_lookups_of_portViewEq heq hlk (congrArg Prod.fst hhop), hhop, hleft, hlast⟩
  v6_lookups := fun n hn ha hf hr =>
    let ⟨hs, hn1, hn2, hmc, lk, hlk, hhop, hleft, hsince, hsp⟩ := h.v6_lookups n hn ha hf hr
    ⟨hs, hn1, hn2, hmc, lk, mem_lookups_of_portViewEq heq hlk (congrArg Prod.fst hhop), hhop, hleft, hsince, hsp⟩

/-- `PlacesLinkStateRel` depends only on port `p`'s slice of `v`. -/
theorem placesLinkStateRel_frame {R : Type} {p : Nat} {set : PortSet} {v1 v2 : View R} {l : PLink}
    (h : PlacesLinkStateRel p set v1 l) (heq : PortViewEq p v1 v2) :
    PlacesLinkStateRel p set v2 l :=
  { at_port := by change v2.ports[p]? = some (some set); rw [← heq.port_eq]; exact h.at_port
    inv := h.inv
    extra := h.extra
    bare_quiet := h.bare_quiet
    bare_no_lookups := fun hip lk hlk heq_p =>
      have h1 : lk ∈ v2.lookups.filter (fun l => decide (l.hop.1 = p)) := List.mem_filter.mpr ⟨hlk, decide_eq_true heq_p⟩
      have h2 := List.mem_filter.mp (heq.lookups_eq ▸ h1)
      h.bare_no_lookups hip lk h2.1 (of_decide_eq_true h2.2)
    coh := fun heth => placesCacheCoherent_frame (h.coh heth) heq
    medium_eq := h.medium_eq
    mtu_eq := h.mtu_eq
    nd_mtu_eq := h.nd_mtu_eq
    v6_resolved_reaches := fun heth a mac hr =>
      broadcastFreeReaches_of_portViewEq heq (h.v6_resolved_reaches heth a mac hr)
    dest_reaches := fun heth hop mac hd =>
      reaches_of_portViewEq heq (h.dest_reaches heth hop mac hd)
    own_inv := fun heth => placesOwnInv_frame (h.own_inv heth) heq
    untested_inv := fun heth => placesUntestedInv_frame (h.untested_inv heth) heq
    owed_inv := fun heth => placesOwedInv_frame (h.owed_inv heth) heq
    wanted_inv := fun heth => placesWantedInv_frame (h.wanted_inv heth) heq
    asked_inv := fun heth => placesAskedInv_frame (h.asked_inv heth) heq
    lookup_inv := fun heth => placesLookupInv_frame (h.lookup_inv heth) heq }

/-- `PlacesLinkStateRel` is invariant under advancing `v` to `v.at now`. -/
theorem placesLinkStateRel_at {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l : PLink} (now : Instant) (h : PlacesLinkStateRel p set v l) :
    PlacesLinkStateRel p set (v.at now) l := by
  unfold View.at
  split
  · rename_i hms_le
    exact
      { at_port := h.at_port
        inv := h.inv
        extra := h.extra
        bare_quiet := h.bare_quiet
        bare_no_lookups := h.bare_no_lookups
        coh := fun heth =>
          { hint_coherent := (h.coh heth).hint_coherent
            neighbours_reaches := (h.coh heth).neighbours_reaches
            broadcasts_valid := (h.coh heth).broadcasts_valid
            nd_failed_not_stale := (h.coh heth).nd_failed_not_stale }
        medium_eq := h.medium_eq
        mtu_eq := h.mtu_eq
        nd_mtu_eq := h.nd_mtu_eq
        v6_resolved_reaches := h.v6_resolved_reaches
        dest_reaches := h.dest_reaches
        own_inv := fun heth => placesOwnInv_of_ports_eq (h.own_inv heth) rfl
        untested_inv := fun heth =>
          let hu := h.untested_inv heth
          { hu with
            assigned_tested := fun j hj o hg has hna =>
              let ⟨hex, hle⟩ := hu.assigned_tested j hj o hg has hna
              ⟨hex, fun t on_ hm => Nat.le_trans (hle t on_ hm) (by
                unfold View.ms msOf; dsimp only; have : v.now.micros.val < now.micros.val := hms_le; omega)⟩ }
        owed_inv := h.owed_inv
        wanted_inv := fun heth =>
          let hw := h.wanted_inv heth
          ⟨hw.delay_wanted, hw.probe_wanted, hw.unicast_ns_probe, hw.cache_valid⟩
        asked_inv := fun heth =>
          let ha := h.asked_inv heth
          ⟨ha.spacing, ha.v4_backed, ha.v6_backed, ha.v4_asked_le_now, ha.v6_asked_le_now,
           Nat.le_trans ha.now_le_ms (by
             unfold View.ms msOf; dsimp only; have : v.now.micros.val < now.micros.val := hms_le; omega)⟩
        lookup_inv := fun heth =>
          let hl := h.lookup_inv heth
          ⟨hl.v4_used_tail, hl.v4_nb_nodup, hl.v4_empty_asked, hl.v4_failed_le, hl.v4_lookups, hl.v6_lookups⟩ }
  · exact h

theorem count_wanted_went_ge {R : Type} (v : View R) (p : Nat) (hop a : Octets) :
    (a = hop → (v.went (p, hop)).wanted.count (p, a) = 3) ∧
    (a ≠ hop → (v.went (p, hop)).wanted.count (p, a) = v.wanted.count (p, a)) := by
  constructor
  · rintro rfl; unfold View.went; dsimp only
    rw [List.count_append]
    have h0 : (v.wanted.filter (fun x => decide (x ≠ (p, a)))).count (p, a) = 0 :=
      List.count_eq_zero.mpr (fun hm => absurd rfl (of_decide_eq_true (List.mem_filter.mp hm).2))
    rw [h0, Nat.zero_add]; simp
  · intro hne; unfold View.went; dsimp only
    rw [List.count_append]
    have hne' : (p, a) ≠ (p, hop) := fun h => hne (congrArg Prod.snd h)
    have h0 : (List.replicate 3 (p, hop)).count (p, a) = 0 :=
      List.count_eq_zero.mpr (fun hm => hne' (List.eq_of_mem_replicate hm))
    rw [h0, Nat.add_zero]
    induction v.wanted with
    | nil => rfl
    | cons x t ih =>
      simp only [List.filter_cons]
      by_cases hx : x ≠ (p, hop)
      · rw [decide_eq_true hx, ite_eq_left rfl, List.count_cons, List.count_cons, ih]
      · rw [decide_eq_false hx, ite_eq_right Bool.false_ne_true, ih, List.count_cons]
        have hx' : x = (p, hop) := Classical.not_not.mp hx
        simp [hx', beq_eq_false_iff_ne.mpr (Ne.symm hne')]

/-- `PlacesLinkStateRel` is invariant under `View.went (p, hop)` whenever
`hop` is not currently pending in `l` on Ethernet (or the port is bare IP). -/
theorem placesLinkStateRel_went {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l : PLink} {hop : Octets} (h : PlacesLinkStateRel p set v l)
    (hnp : l.medium = .Ethernet →
      (∀ n ∈ l.neighbours.val, (n.kept = .Wanted ∨ n.kept = .Unresolved) →
        (core.num.U32.to_be_bytes n.address).val ≠ hop) ∧
      (∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.entry.reach = .Incomplete →
        (core.num.U128.to_be_bytes n.address).val ≠ hop)) :
    PlacesLinkStateRel p set (v.went (p, hop)) l :=
  { at_port := h.at_port
    inv := h.inv
    extra := h.extra
    bare_quiet := h.bare_quiet
    bare_no_lookups := fun hip lk hlk => h.bare_no_lookups hip lk (List.mem_filter.mp hlk).1
    coh := fun heth =>
      { hint_coherent := (h.coh heth).hint_coherent
        neighbours_reaches := (h.coh heth).neighbours_reaches
        broadcasts_valid := (h.coh heth).broadcasts_valid
        nd_failed_not_stale := (h.coh heth).nd_failed_not_stale }
    medium_eq := h.medium_eq
    mtu_eq := h.mtu_eq
    nd_mtu_eq := h.nd_mtu_eq
    v6_resolved_reaches := h.v6_resolved_reaches
    dest_reaches := h.dest_reaches
    own_inv := fun heth => placesOwnInv_of_ports_eq (h.own_inv heth) rfl
    untested_inv := fun heth => placesUntestedInv_of_view_eq (h.untested_inv heth) rfl rfl rfl rfl rfl
    owed_inv := h.owed_inv
    wanted_inv := fun heth =>
      let hw := h.wanted_inv heth
      { delay_wanted := fun n hn ha hf hr => by
          by_cases heq : (core.num.U128.to_be_bytes n.address).val = hop
          · rw [(count_wanted_went_ge v p hop _).1 heq]
          · rw [(count_wanted_went_ge v p hop _).2 heq]; exact hw.delay_wanted n hn ha hf hr
        probe_wanted := fun n hn ha hf hr => by
          obtain ⟨h1, h2, h3⟩ := hw.probe_wanted n hn ha hf hr
          refine ⟨h1, h2, ?_⟩
          by_cases heq : (core.num.U128.to_be_bytes n.address).val = hop
          · rw [(count_wanted_went_ge v p hop _).1 heq]; omega
          · rw [(count_wanted_went_ge v p hop _).2 heq]; exact h3
        unicast_ns_probe := hw.unicast_ns_probe
        cache_valid := hw.cache_valid }
    asked_inv := fun heth =>
      let ha := h.asked_inv heth
      ⟨ha.spacing, ha.v4_backed, ha.v6_backed, ha.v4_asked_le_now, ha.v6_asked_le_now, ha.now_le_ms⟩
    lookup_inv := fun heth =>
      let hl := h.lookup_inv heth
      let ⟨hnp4, hnp6⟩ := hnp heth
      { v4_used_tail := hl.v4_used_tail
        v4_nb_nodup := hl.v4_nb_nodup
        v4_empty_asked := hl.v4_empty_asked
        v4_failed_le := hl.v4_failed_le
        v4_lookups := fun n hn hp => by
          obtain ⟨hw, hs, ha, hbh, hmc, lk, hlk, hhop, hleft, hlast⟩ := hl.v4_lookups n hn hp
          refine ⟨hw, hs, ha, hbh, hmc, lk, List.mem_filter.mpr ⟨hlk, decide_eq_true ?_⟩, hhop, hleft, hlast⟩
          intro heq; rw [hhop] at heq; exact hnp4 n hn hp (congrArg Prod.snd heq)
        v6_lookups := fun n hn ha hf hr => by
          obtain ⟨hs, hn1, hn2, hmc, lk, hlk, hhop, hleft, hsince, hsp⟩ := hl.v6_lookups n hn ha hf hr
          refine ⟨hs, hn1, hn2, hmc, lk, List.mem_filter.mpr ⟨hlk, decide_eq_true ?_⟩, hhop, hleft, hsince, hsp⟩
          intro heq; rw [hhop] at heq; exact hnp6 n hn ha hf hr (congrArg Prod.snd heq) } }

/-! ## 3. Station and header/wrap framing helpers -/

/-- An Ethernet `Places` link satisfying `PlacesLinkStateRel` satisfies
`PortSet.Station` for `l.address`. -/
theorem places_port_station_of_ethernet {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l : PLink} (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet) :
    set.Station l.address.val := by
  rcases h.medium_eq with ⟨hip, _⟩ | ⟨_, hdev, own, hhw, haddr⟩
  · rw [heth] at hip; cases hip
  · exact ⟨hdev, own, hhw, congrArg (fun x : Std.Array U8 6#usize => x.val) haddr⟩

/-- Lifted to `View.Station` when `v.At p set` holds. -/
theorem places_view_station_of_ethernet {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l : PLink} (hat : v.At p set) (h : PlacesLinkStateRel p set v l)
    (heth : l.medium = .Ethernet) :
    v.Station p l.address.val :=
  ⟨set, hat, places_port_station_of_ethernet h heth⟩

/-- `Link::header` on router `Places` is total, preserves `PlacesLinkInv` and
`ExtraSettleInv`, changes only `neighbour_hint`, and guarantees `Link::wrap`
totality on any `.Now` answer. -/
theorem places_header_bridge (l : PLink) (req : fictionet_interface_packets.Frame U32)
    (hinv : PlacesLinkInv l) (hextra : Top.ExtraSettleInv l) :
    ∃ ans l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        Effect.Places.placesMem l req = ok (ans, l') ∧
      PlacesLinkInv l' ∧ Top.ExtraSettleInv l' ∧
      l' = { l with neighbour_hint := l'.neighbour_hint } ∧
      ∀ hd, ans = .Now hd →
        hd.len.val ≤ 14 ∧ hd.least.val ≤ 64 ∧
        ∀ (ms : U64) (out : Slice U8),
          hd.len.val + req.bytes.val ≤ out.length → hd.least.val ≤ out.length →
          ∃ l2 out',
            fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
              Effect.Places.placesMem l' ms req out = ok (l2, out') ∧
            PlacesLinkInv l2 ∧ Top.ExtraSettleInv l2 ∧
            out'.length = out.length ∧ l2.now.val ≤ max l'.now.val ms.val := by
  obtain ⟨ans, l', hhdr, hl'inv, _, hnowWrap⟩ := Top.places_header_wrap_ok l req hinv
  have hl'extra := Top.places_header_extra_inv hextra hhdr
  have hfr := LinkEffect.header_frame Effect.Places.placesMem hhdr
  refine ⟨ans, l', hhdr, hl'inv, hl'extra, hfr, fun hd hhd => ?_⟩
  obtain ⟨h14, h64, hwrapFn⟩ := hnowWrap hd hhd
  refine ⟨h14, h64, fun ms out h1 h2 => ?_⟩
  obtain ⟨l2, out', hwrap, hl2inv, houtLen, hl2now⟩ := hwrapFn ms out h1 h2
  exact ⟨l2, out', hwrap, hl2inv, Top.places_wrap_extra_inv hl'extra hwrap, houtLen, hl2now⟩

/-- On an Ethernet `Places` link, any resolved destination MAC with the
standard Ethernet header and zero padding directly witnesses `View.Frames`. -/
theorem places_wrap_eth_frames {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (hat : v.At p set) (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet)
    {hop : fictionet_core.addresses.Address} {mac : Std.Array U8 6#usize}
    (hdest : fictionet_layer_link.Link.destination Effect.Places.placesMem l hop = ok (some mac))
    (payload frame : Octets)
    (hframe : frame = ether mac.val l.address.val (if IsV4 payload then 0x0800 else 0x86dd) ++
      payload ++ padding (14 + payload.length)) :
    v.Frames p (octetsOf hop) payload frame := by
  have hst := places_port_station_of_ethernet h heth
  have hreach : v.Reaches p (octetsOf hop) mac.val := by
    rw [← places_addrOctets_eq]
    exact h.dest_reaches heth hop mac hdest
  exact ⟨set, hat, Or.inr ⟨l.address.val, mac.val, hst, hreach, hframe⟩⟩

/-! ## 4. Operational bridges for `new`, `pull`, and `prepare`/`emit` -/

/-- `Link::new` on router `Places` arenas establishes `PlacesLinkInv`,
`ExtraSettleInv`, and exact initial medium, station, MTU, and queue fields. -/
theorem places_link_new_bridge (arenas : PlacesArenas) (medium : Medium)
    (address : Std.Array U8 6#usize) (sources : Sources) (mtu : U32) {link : PLink}
    (h : fictionet_layer_link.Link.new Effect.Places.placesMem Effect.Places.routerConfig
      arenas medium address sources mtu = ok (some link)) :
    PlacesLinkInv link ∧ Top.ExtraSettleInv link ∧
      link.medium = medium ∧ link.address = address ∧
      link.device_mtu = mtu ∧ link.nd.link_mtu = mtu ∧
      link.now = 0#u64 ∧ link.owed_len = 0#usize ∧ link.owed_up_len = 0#usize := by
  obtain ⟨hinv, hmed, hmtu, hnow, howed, hup⟩ :=
    Effect.Interface.places_link_new_inv arenas medium address sources mtu h
  have hextra := Top.places_link_new_extra_inv arenas medium address sources mtu h
  have hrun := LinkEffect.link_new_to_run Effect.Places.placesMem Effect.Places.routerConfig
    arenas medium address sources mtu (some link) h
  cases hrun with
  | created _ _ _ _ _ _ hnd _ _ _ _ hfields =>
    obtain ⟨_, hw⟩ := LinkEffect.nd_new_to_run Effect.Places.placesMem sources.nd sources.dad
      arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 mtu _ hnd
    exact ⟨hinv, hextra, hmed, hfields.addressEq, hmtu, by rw [hfields.ndEq, hw.linkMtuEq],
      hnow, howed, hup⟩

/-- `Link::pull` on router `Places` is total, preserves `PlacesLinkInv` and
`ExtraSettleInv`, emits only notices on `.Up` (never `.Packet`), drains
`owed_up_len` to `0` on `.Nothing`, and respects the clock bound. -/
theorem places_pull_bridge (l : PLink) (now : U64)
    (hinv : PlacesLinkInv l) (hextra : Top.ExtraSettleInv l) :
    ∃ out l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Effect.Places.placesMem l now = ok (out, l') ∧
      PlacesLinkInv l' ∧ Top.ExtraSettleInv l' ∧ l'.now.val ≤ max l.now.val now.val ∧
      (∀ x, out = .Up x → LinkEffect.UpNotice x) ∧
      (out = .Nothing → l'.owed_up_len.val = 0) := by
  obtain ⟨out, l', hpull, hl'inv, hl'now⟩ := Top.places_pull_ok_inv_now l now hinv
  refine ⟨out, l', hpull, hl'inv, Top.places_pull_extra_inv hinv hextra hpull, hl'now,
    fun x hx => ?_, fun hn => ?_⟩
  · subst hx; exact Effect.Interface.places_pull_up_notice l l' now hpull
  · subst hn; exact Effect.Interface.places_pull_nothing_owed_up_zero hpull

/-- `Link::prepare` followed by `Link::emit` on router `Places` is total,
preserves `PlacesLinkInv` and `ExtraSettleInv`, and respects the clock bound. -/
theorem places_prepare_emit_bridge (l : PLink) (ms : U64)
    (hinv : PlacesLinkInv l) (hextra : Top.ExtraSettleInv l) :
    ∃ o l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        Effect.Places.placesMem l ms = ok (o, l') ∧
      PlacesLinkInv l' ∧ Top.ExtraSettleInv l' ∧ l'.now.val ≤ max l.now.val ms.val ∧
      ∀ own, o = some own → ∀ (buf : Slice U8), buf.length = own.len.val →
        ∃ l2 buf',
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
            Effect.Places.placesMem l' ms buf = ok (l2, buf') ∧
          PlacesLinkInv l2 ∧ Top.ExtraSettleInv l2 ∧ l2.now.val ≤ max l'.now.val ms.val := by
  obtain ⟨o, l', hprep, hl'inv, hl'now, hemitFn⟩ :=
    Top.places_prepare_emit_ok_inv_now l ms hinv (fun x t ⟨_, hp0⟩ hxinv hge hlt =>
      Top.places_due_sound_of_le_now hxinv (Top.places_prepare_extra_inv hinv hextra hp0) hge hlt)
  have hl'extra := Top.places_prepare_extra_inv hinv hextra hprep
  refine ⟨o, l', hprep, hl'inv, hl'extra, hl'now, fun own hown buf hlen => ?_⟩
  obtain ⟨l2, buf', hemit, hl2inv, hl2now⟩ := hemitFn own hown buf hlen
  exact ⟨l2, buf', hemit, hl2inv, Top.places_emit_extra_inv hl'inv hl'extra hemit, hl2now⟩

end RouterProofs.Contained.Link
