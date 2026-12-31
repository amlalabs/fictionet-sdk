module

public import AddressesRoutes

section

@[expose] public section

/-! # IP Static CIDR Routing (LPM + Expiry), AnyIP, and RFC 6724 Source Selection

Formal RFC specifications for:
* Static CIDR longest-prefix match and route expiry (RFC 1812 §5.2.4.3, RFC 4632 §5.1).
* Non-local routed unicast acceptance (`any_ip`, preserving RFC 1122 §3.2.1.3 / §3.3.6
  and RFC 4291 §2.5.3 / §2.7 unicast/source/link-broadcast guards).
* IPv6 Default Source Address Selection Rules 1, 2, 3, 6 and 8 (RFC 6724 §§2.1, 2.2, 3.1, 4, 5)
  and multi-homed IPv4 source selection (RFC 1122 §3.3.4.2).
-/

namespace FictionetSpec.Ip

/-! ## Prefix masks and CIDR matching (RFC 4632 §3.1, §5.1; RFC 1812 §5.2.4.3) -/

/- RFC text (verbatim):
RFC 4632 5.1:
  1. Forwarding in the Internet is done on a longest-match basis.
     This implies that destinations that are multi-homed relative to a
     routing domain must always be explicitly announced into that
     routing domain (i.e., they cannot be summarized).
-/
/-- The 32-bit network mask for a CIDR prefix length `k` (0..32). -/
def cidrMask4 (k : Nat) : BitVec 32 :=
  if k = 0 then 0#32
  else if k ≥ 32 then BitVec.allOnes 32
  else BitVec.allOnes 32 <<< (32 - k)

/-- The 128-bit network mask for a CIDR prefix length `k` (0..128). -/
def cidrMask6 (k : Nat) : BitVec 128 :=
  if k = 0 then 0#128
  else if k ≥ 128 then BitVec.allOnes 128
  else BitVec.allOnes 128 <<< (128 - k)

/-- An IPv4 static CIDR route entry: network prefix, prefix length, gateway,
and expiry timestamp in milliseconds (`expiresAt ≤ now` means expired). -/
structure StaticRoute4 where
  netPrefix : BitVec 32
  prefixLen : Nat
  gateway : BitVec 32
  expiresAt : Nat
  deriving DecidableEq, Repr

/-- An IPv6 static CIDR route entry: network prefix, prefix length, gateway,
and expiry timestamp in milliseconds (`expiresAt ≤ now` means expired). -/
structure StaticRoute6 where
  netPrefix : BitVec 128
  prefixLen : Nat
  gateway : BitVec 128
  expiresAt : Nat
  deriving DecidableEq, Repr

/-- Whether IPv4 route `r` is active (unexpired, valid prefix length, nonzero
gateway) at time `now` and matches `dst`. -/
def routeMatches4 (now : Nat) (dst : BitVec 32) (r : StaticRoute4) : Prop :=
  now < r.expiresAt ∧ r.prefixLen ≤ 32 ∧ r.gateway ≠ 0#32 ∧
  (r.netPrefix &&& cidrMask4 r.prefixLen) = (dst &&& cidrMask4 r.prefixLen)

/-- Whether IPv6 route `r` is active (unexpired, valid prefix length, nonzero
gateway) at time `now` and matches `dst`. -/
def routeMatches6 (now : Nat) (dst : BitVec 128) (r : StaticRoute6) : Prop :=
  now < r.expiresAt ∧ r.prefixLen ≤ 128 ∧ r.gateway ≠ 0#128 ∧
  (r.netPrefix &&& cidrMask6 r.prefixLen) = (dst &&& cidrMask6 r.prefixLen)

/- RFC text (verbatim):
RFC 1812 5.2.4.3:
  (2) Longest Match
       Longest Match is a refinement of Basic Match, described
       above.  After performing Basic Match pruning, the algorithm
       examines the remaining routes to determine which among them
       have the largest route.length values.  All except these are
       discarded.

       For example, if a packet's IP Destination Address is
       10.144.2.5 and there are network prefixes 10.144.2.0/24,
       10.144.0.0/16, and 10.0.0.0/8, then this rule would keep only
       the first (10.144.2.0/24) because its prefix length is
       longest.
-/
/-- RFC 1812 §5.2.4.3 & RFC 4632 §5.1 Longest-Prefix Match for IPv4 routes,
ignoring expired entries (`expiresAt ≤ now`):
* `none` iff no active route in `routes` matches `dst`;
* `some gw` iff some active matching route `r ∈ routes` has `r.gateway = gw` and
  no active matching route in `routes` has a strictly longer `prefixLen`. -/
def LongestPrefixRoute4 (routes : List StaticRoute4) (dst : BitVec 32) (now : Nat)
    (res : Option (BitVec 32)) : Prop :=
  match res with
  | none => ∀ r ∈ routes, ¬ routeMatches4 now dst r
  | some gw =>
    ∃ r ∈ routes, routeMatches4 now dst r ∧ r.gateway = gw ∧
      ∀ r' ∈ routes, routeMatches4 now dst r' → r'.prefixLen ≤ r.prefixLen

/-- RFC 4632 §5.1 Longest-Prefix Match for IPv6 routes, ignoring expired entries
(`expiresAt ≤ now`). -/
def LongestPrefixRoute6 (routes : List StaticRoute6) (dst : BitVec 128) (now : Nat)
    (res : Option (BitVec 128)) : Prop :=
  match res with
  | none => ∀ r ∈ routes, ¬ routeMatches6 now dst r
  | some gw =>
    ∃ r ∈ routes, routeMatches6 now dst r ∧ r.gateway = gw ∧
      ∀ r' ∈ routes, routeMatches6 now dst r' → r'.prefixLen ≤ r.prefixLen

/-! ## Non-local routed unicast acceptance (`any_ip`) -/

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram that is not
  destined for the host.

RFC 1122 3.3.6:
  A host SHOULD silently discard a datagram that is received via a
  link-layer broadcast (see Section 2.4) but does not specify an IP
  multicast or broadcast destination address.
-/
/-- Whether `dst` is a valid IPv4 unicast address: not 0/8, not 127/8, not
multicast (224/4), not class E / limited broadcast (240/4), and not 169.254.255.255, "the broadcast
address for the Link-Local prefix" (RFC 3927 2.6.2). -/
def validUnicast4 (dst : BitVec 32) : Prop :=
  dst.toNat / 2 ^ 24 ≠ 0 ∧ dst.toNat / 2 ^ 24 ≠ 127 ∧ dst.toNat / 2 ^ 28 < 14 ∧ dst ≠ 0xA9FEFFFF#32

/-- Whether `dst` is a valid IPv6 unicast address: not unspecified (`::`), not
loopback (`::1`), and not multicast (`ff00::/8`). -/
def validUnicast6 (dst : BitVec 128) : Prop :=
  dst ≠ 0#128 ∧ dst ≠ 1#128 ∧ dst.toNat / 2 ^ 120 ≠ 255

/-- Non-local routed unicast acceptance (`any_ip`) for IPv4: when `anyIp = true`,
a valid IPv4 unicast destination not delivered via link-layer broadcast is
accepted as local if its longest-prefix unexpired static route points to one of
the host's own IPv4 addresses. -/
def AnyIpAccepts4 (anyIp : Bool) (ownAddrs : List (BitVec 32))
    (routes : List StaticRoute4) (dst : BitVec 32) (now : Nat)
    (linkBroadcast : Bool) (accepted : Bool) : Prop :=
  (accepted = true →
    anyIp = true ∧ linkBroadcast = false ∧ validUnicast4 dst ∧
    ∃ gw, LongestPrefixRoute4 routes dst now (some gw) ∧ gw ∈ ownAddrs) ∧
  (anyIp = true ∧ linkBroadcast = false ∧ validUnicast4 dst ∧
    (∃ gw, LongestPrefixRoute4 routes dst now (some gw)) ∧
    (∀ gw, LongestPrefixRoute4 routes dst now (some gw) → gw ∈ ownAddrs) →
    accepted = true)

/- RFC text (verbatim):
RFC 4862 5.4.5:
  A tentative address that is determined to be a duplicate as described
  above MUST NOT be assigned to an interface, and the node SHOULD log a
  system management error.
-/
/-- Non-local routed unicast acceptance (`any_ip`) for IPv6: when `anyIp = true`,
a valid IPv6 unicast destination that the link has not reported to be a
duplicate (RFC 4862 §5.4.5) is accepted as local if its longest-prefix
unexpired static route points to one of the node's own IPv6 addresses. -/
def AnyIpAccepts6 (anyIp : Bool) (ownAddrs duplicates : List (BitVec 128))
    (routes : List StaticRoute6) (dst : BitVec 128) (now : Nat)
    (accepted : Bool) : Prop :=
  (accepted = true →
    anyIp = true ∧ validUnicast6 dst ∧ dst ∉ duplicates ∧
    ∃ gw, LongestPrefixRoute6 routes dst now (some gw) ∧ gw ∈ ownAddrs) ∧
  (anyIp = true ∧ validUnicast6 dst ∧ dst ∉ duplicates ∧
    (∃ gw, LongestPrefixRoute6 routes dst now (some gw)) ∧
    (∀ gw, LongestPrefixRoute6 routes dst now (some gw) → gw ∈ ownAddrs) →
    accepted = true)

/-! ## RFC 6724 IPv6 Default Source Address Selection (Rules 1, 2, 3, 6, 8) -/

/- RFC text (verbatim):
RFC 6724 3.1:
  Multicast destination addresses have a 4-bit scope field that
  controls the propagation of the multicast packet.  The IPv6 addressing
  architecture defines scope field values for interface-local (0x1),
  link-local (0x2), admin-local (0x4), site-local (0x5),
  organization-local (0x8), and global (0xE) scopes (Section 2.7 of
  [RFC4291]).

  Use of the source address selection algorithm in the presence of
  multicast destination addresses requires the comparison of a unicast
  address scope with a multicast address scope.  We map unicast
  link-local to multicast link-local, unicast site-local to multicast
  site-local, and unicast global scope to multicast global scope.
-/
/-- RFC 6724 §3.1 address scope mapped onto the 4-bit multicast scope scale:
* multicast (`ff00::/8`): its 4-bit `scop` field;
* loopback (`::1`) and link-local unicast (`fe80::/10`): link-local (2);
* site-local unicast (`fec0::/10`): site-local (5);
* all other unicast (global and ULA `fc00::/7`): global (14). -/
def rfc6724Scope6 (addr : BitVec 128) : Nat :=
  if addr.toNat / 2 ^ 120 = 0xff then
    (addr.toNat / 2 ^ 112) % 16
  else if addr = 1#128 ∨ addr.toNat / 2 ^ 118 = 0x3fa then
    2
  else if addr.toNat / 2 ^ 118 = 0x3fb then
    5
  else
    14

/- RFC text (verbatim):
RFC 6724 2.2:
  We define the common prefix length CommonPrefixLen(S, D) of a source
  address S and a destination address D as the length of the longest
  prefix (looking at the most significant, or leftmost, bits) that the
  two addresses have in common, up to the length of S's prefix (i.e.,
  the portion of the address not including the interface ID).  For
  example, CommonPrefixLen(fe80::1, fe80::2) is 64.
-/
/-- Count of leading matching bits of `src` and `dst`, starting from MSB index
`bit` (0 = bit 127) up to `limit`. -/
def commonPrefixFrom6 (src dst : BitVec 128) (limit : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    let n := limit - (fuel + 1)
    if (src ^^^ dst).getLsbD (127 - n) then n
    else if fuel = 0 then limit
    else commonPrefixFrom6 src dst limit fuel

/-- RFC 6724 §2.2 `CommonPrefixLen(S, D)` capped at `min prefixLen 128`. -/
def rfc6724CommonPrefixLen6 (src : BitVec 128) (prefixLen : Nat) (dst : BitVec 128) : Nat :=
  let lim := min prefixLen 128
  commonPrefixFrom6 src dst lim lim

/- RFC text (verbatim):
RFC 4862 5.5.4:
  A preferred address becomes deprecated when its preferred lifetime
  expires.  A deprecated address SHOULD continue to be used as a source
  address in existing communications, but SHOULD NOT be used to
  initiate new communications if an alternate (non-deprecated) address
  of sufficient scope can easily be used instead.
-/
/-- A candidate IPv6 interface address with its prefix length, and whether it
is deprecated (RFC 4862 5.5.4: its preferred lifetime expired). -/
structure Ip6Candidate where
  address : BitVec 128
  prefixLen : Nat
  deprecated : Bool
  deriving DecidableEq, Repr

/-- Whether an IPv6 address belongs to the RFC 6724 §4 candidate source set
(neither unspecified `::` nor multicast `ff00::/8`). -/
def rfc6724CandidateValid6 (c : Ip6Candidate) : Prop :=
  c.address ≠ 0#128 ∧ c.address.toNat / 2 ^ 120 ≠ 0xff

/- RFC text (verbatim):
RFC 6724 2.1:
  The policy table is a longest-matching-prefix lookup table, much like
  a routing table.  Given an address A, a lookup in the policy table
  produces two values: a precedence value denoted Precedence(A) and a
  classification or label denoted Label(A).

  If an implementation is not configurable or has not been configured,
  then it SHOULD operate according to the algorithms specified here in
  conjunction with the following default policy table:

     Prefix        Precedence Label
     ::1/128               50     0
     ::/0                  40     1
     ::ffff:0:0/96         35     4
     2002::/16             30     2
     2001::/32              5     5
     fc00::/7               3    13
     ::/96                  1     3
     fec0::/10              1    11
     3ffe::/16              1    12
-/
/-- `Label(A)` of RFC 6724 §2.1 in the default policy table, the longest prefix
first. A program cannot change the table (DEVIATIONS.md, "The IPv6 address
policy table is fixed"). -/
def rfc6724Label6 (addr : BitVec 128) : Nat :=
  if addr = 1#128 then 0
  else if addr.toNat / 2 ^ 32 = 0xffff then 4
  else if addr.toNat / 2 ^ 32 = 0 then 3
  else if addr.toNat / 2 ^ 96 = 0x20010000 then 5
  else if addr.toNat / 2 ^ 112 = 0x2002 then 2
  else if addr.toNat / 2 ^ 112 = 0x3ffe then 12
  else if addr.toNat / 2 ^ 118 = 0x3fb then 11
  else if addr.toNat / 2 ^ 121 = 0x7e then 13
  else 1

/- RFC text (verbatim):
RFC 6724 5:
  Rule 1: Prefer same address.
  If SA = D, then prefer SA.  Similarly, if SB = D, then prefer SB.

  Rule 2: Prefer appropriate scope.
  If Scope(SA) < Scope(SB): If Scope(SA) < Scope(D), then prefer SB and
  otherwise prefer SA.  Similarly, if Scope(SB) < Scope(SA): If
  Scope(SB) < Scope(D), then prefer SA and otherwise prefer SB.

  Rule 3: Avoid deprecated addresses.
  If one of the two source addresses is "preferred" and one of them is
  "deprecated" (in the RFC 4862 sense), then prefer the one that is
  "preferred".

  Rule 6: Prefer matching label.
  If Label(SA) = Label(D) and Label(SB) <> Label(D), then prefer SA.
  Similarly, if Label(SB) = Label(D) and Label(SA) <> Label(D), then
  prefer SB.

  Rule 8: Use longest matching prefix.
  If CommonPrefixLen(SA, D) > CommonPrefixLen(SB, D), then prefer SA.
  Similarly, if CommonPrefixLen(SB, D) > CommonPrefixLen(SA, D), then
  prefer SB.
-/
/-- RFC 6724 §5 Rules 1, 2, 3, 6 and 8 strict pairwise preference: `sa` is
strictly preferred over `sb` for destination `dst`. The other rules never
decide here: the host has no home addresses (Rule 4), one interface (Rule 5),
no record of which router advertised a prefix (Rule 5.5, which then does not
apply) and no temporary addresses (Rule 7). -/
def Rfc6724Prefer6 (sa sb : Ip6Candidate) (dst : BitVec 128) : Prop :=
  if sa.address = dst then sb.address ≠ dst
  else if sb.address = dst then False
  else
    let scA := rfc6724Scope6 sa.address
    let scB := rfc6724Scope6 sb.address
    let scD := rfc6724Scope6 dst
    let labelA := rfc6724Label6 sa.address
    let labelB := rfc6724Label6 sb.address
    let labelD := rfc6724Label6 dst
    if scA < scB then scD ≤ scA
    else if scB < scA then scB < scD
    else if sa.deprecated = true ∧ sb.deprecated = false then False
    else if sb.deprecated = true ∧ sa.deprecated = false then True
    else if labelA = labelD ∧ labelB ≠ labelD then True
    else if labelB = labelD ∧ labelA ≠ labelD then False
    else rfc6724CommonPrefixLen6 sa.address sa.prefixLen dst >
         rfc6724CommonPrefixLen6 sb.address sb.prefixLen dst

/-- RFC 6724 §5 (Rules 1, 2, 3, 6, 8) IPv6 Source Address Selection over candidate
list `cands`:
* `none` iff no candidate in `cands` is valid (RFC 6724 §4);
* `some addr` iff some valid candidate `s ∈ cands` has `s.address = addr` and
  no valid candidate `c ∈ cands` is strictly preferred over `s` under Rules 1,
  2, 3, 6 and 8. -/
def Rfc6724SourceSelect6 (cands : List Ip6Candidate) (dst : BitVec 128)
    (res : Option (BitVec 128)) : Prop :=
  match res with
  | none => ∀ c ∈ cands, ¬ rfc6724CandidateValid6 c
  | some addr =>
    ∃ s ∈ cands, rfc6724CandidateValid6 s ∧ s.address = addr ∧
      ∀ c ∈ cands, rfc6724CandidateValid6 c → ¬ Rfc6724Prefer6 c s dst

/-! ## Multi-homed IPv4 Source Address Selection (RFC 1122 §3.3.4.2) -/

/-- A candidate IPv4 interface address with its prefix length. -/
structure Ip4Candidate where
  address : BitVec 32
  prefixLen : Nat
  deriving DecidableEq, Repr

/-- Whether IPv4 candidate `c` is a valid unicast address matching `dst`'s
subnet prefix. -/
def ip4PrefixMatches (dst : BitVec 32) (c : Ip4Candidate) : Prop :=
  validUnicast4 c.address ∧ c.prefixLen ≤ 32 ∧
  (c.address &&& cidrMask4 c.prefixLen) = (dst &&& cidrMask4 c.prefixLen)

/- RFC text (verbatim):
RFC 1122 3.3.4.2:
  (3)  In the absence of such a specification, the networking
       software MUST choose a source address.  Rules for this
       choice are described below.
-/
/-- Multi-homed IPv4 source selection (RFC 1122 §3.3.4.2):
* `none` iff no candidate in `cands` is a valid unicast IPv4 address;
* `some addr` iff `addr` is a valid unicast candidate in `cands`, and:
  - if `dst` itself is among the valid candidates, `addr = dst`;
  - else if any valid candidate matches `dst`'s connected prefix, `addr` is one
    with maximal `prefixLen`;
  - else `addr` is a valid unicast candidate in `cands`. -/
def SourceSelect4 (cands : List Ip4Candidate) (dst : BitVec 32)
    (res : Option (BitVec 32)) : Prop :=
  match res with
  | none => ∀ c ∈ cands, ¬ validUnicast4 c.address
  | some addr =>
    (∃ s ∈ cands, validUnicast4 s.address ∧ s.address = addr) ∧
    ((∃ c ∈ cands, validUnicast4 c.address ∧ c.address = dst) → addr = dst) ∧
    ((¬ ∃ c ∈ cands, validUnicast4 c.address ∧ c.address = dst) →
      (∃ c ∈ cands, ip4PrefixMatches dst c) →
      ∃ s ∈ cands, ip4PrefixMatches dst s ∧ s.address = addr ∧
        ∀ c ∈ cands, ip4PrefixMatches dst c → c.prefixLen ≤ s.prefixLen)

/-- Active (unexpired, valid prefix length, nonzero gateway) IPv4 static routes
at time `now` converted into `AddressesRoutes.Route (BitVec 32)` rows. -/
def activeRoutes4 (routes : List StaticRoute4) (now : Nat) :
    List (AddressesRoutes.Route (BitVec 32)) :=
  routes.filterMap fun r =>
    if h : now < r.expiresAt ∧ r.prefixLen ≤ 32 ∧ r.gateway ≠ 0#32 then
      some ⟨⟨.v4 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le h.2.1⟩⟩, .forward r.gateway⟩
    else
      none

/-- Active (unexpired, valid prefix length, nonzero gateway) IPv6 static routes
at time `now` converted into `AddressesRoutes.Route (BitVec 128)` rows. -/
def activeRoutes6 (routes : List StaticRoute6) (now : Nat) :
    List (AddressesRoutes.Route (BitVec 128)) :=
  routes.filterMap fun r =>
    if h : now < r.expiresAt ∧ r.prefixLen ≤ 128 ∧ r.gateway ≠ 0#128 then
      some ⟨⟨.v6 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le h.2.1⟩⟩, .forward r.gateway⟩
    else
      none

/-! ## Positive and Negative Machine-Checked Spec Witnesses -/

namespace Witnesses

/-! ### Shared concrete witness constants -/

def gw4A : BitVec 32 := 0x0a000001#32 -- 10.0.0.1
def gw4B : BitVec 32 := 0x0a000002#32 -- 10.0.0.2
def gw4C : BitVec 32 := 0x0a000003#32 -- 10.0.0.3
def dst4Rfc1812 : BitVec 32 := 0x0a900205#32 -- 10.144.2.5
def dst4Other : BitVec 32 := 0x0a900305#32 -- 10.144.3.5

def route4Slash24 : StaticRoute4 :=
  { netPrefix := 0x0a900200#32, prefixLen := 24, gateway := gw4A, expiresAt := 1000 }
def route4Slash16 : StaticRoute4 :=
  { netPrefix := 0x0a900000#32, prefixLen := 16, gateway := gw4B, expiresAt := 1000 }
def route4Slash8 : StaticRoute4 :=
  { netPrefix := 0x0a000000#32, prefixLen := 8, gateway := gw4C, expiresAt := 1000 }
def route4ZeroGw : StaticRoute4 :=
  { netPrefix := 0x0a900200#32, prefixLen := 24, gateway := 0#32, expiresAt := 1000 }

def gw6A : BitVec 128 := 0xfe800000000000000000000000000001#128 -- fe80::1
def gw6B : BitVec 128 := 0xfe800000000000000000000000000002#128 -- fe80::2
def dst6Doc : BitVec 128 := 0x20010db8abcd00010000000000000005#128 -- 2001:db8:abcd:1::5
def dst6Other : BitVec 128 := 0x20010db8abce00010000000000000005#128 -- 2001:db8:abce:1::5

def route6Slash48 : StaticRoute6 :=
  { netPrefix := 0x20010db8abcd00000000000000000000#128, prefixLen := 48,
    gateway := gw6A, expiresAt := 1000 }
def route6Slash32 : StaticRoute6 :=
  { netPrefix := 0x20010db8000000000000000000000000#128, prefixLen := 32,
    gateway := gw6B, expiresAt := 1000 }

/-! ### 11. `rfc6724CandidateValid6` witnesses -/

def cand6GlobalA : Ip6Candidate :=
  { address := 0x20010db8000100000000000000000001#128, prefixLen := 64, deprecated := false }
def cand6GlobalB : Ip6Candidate :=
  { address := 0x20010db8000200000000000000000001#128, prefixLen := 64, deprecated := false }
/-- `cand6GlobalA` once deprecated (RFC 4862 5.5.4). -/
def cand6GlobalADeprecated : Ip6Candidate :=
  { address := 0x20010db8000100000000000000000001#128, prefixLen := 64, deprecated := true }
def cand6LinkLocal : Ip6Candidate :=
  { address := 0xfe800000000000000000000000000001#128, prefixLen := 64, deprecated := false }
def cand6Unspec : Ip6Candidate :=
  { address := 0#128, prefixLen := 128, deprecated := false }
def cand6Multicast : Ip6Candidate :=
  { address := 0xff020000000000000000000000000001#128, prefixLen := 8, deprecated := false }

/-! ### 12. `Rfc6724Prefer6` witnesses -/

def dst6GlobalPeer : BitVec 128 := 0x20010db8000100000000000000000009#128
def dst6LinkLocalPeer : BitVec 128 := 0xfe800000000000000000000000000009#128
/-- 2001:db8::1/64, label 1. -/
def cand6Native : Ip6Candidate :=
  { address := 0x20010db8000000000000000000000001#128, prefixLen := 64, deprecated := false }
/-- 2002::1/64 (6to4), label 2. -/
def cand6SixToFour : Ip6Candidate :=
  { address := 0x20020000000000000000000000000001#128, prefixLen := 64, deprecated := false }
/-- 2003::1, label 1, with more leading bits in common with 2002::1. -/
def dst6Label1 : BitVec 128 := 0x20030000000000000000000000000001#128

/-! ### 14. `ip4PrefixMatches` witnesses -/

def cand4Net24 : Ip4Candidate :=
  { address := 0xc000020a#32, prefixLen := 24 } -- 192.0.2.10/24
def cand4Net16 : Ip4Candidate :=
  { address := 0xc000090a#32, prefixLen := 16 } -- 192.0.9.10/16
def cand4OtherNet : Ip4Candidate :=
  { address := 0xc633640a#32, prefixLen := 24 } -- 198.51.100.10/24
def dst4Same24 : BitVec 32 := 0xc0000263#32 -- 192.0.2.99
def dst4OffLink : BitVec 32 := 0xcb007101#32 -- 203.0.113.1

end Witnesses

end FictionetSpec.Ip

end
