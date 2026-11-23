module
public import AddressesRoutes
@[expose] public section

/-! # IP Static CIDR Routing (LPM + Expiry), AnyIP, and RFC 6724 Source Selection

Formal RFC specifications for:
* Static CIDR longest-prefix match and route expiry (RFC 1812 §5.2.4.3, RFC 4632 §5.1).
* Non-local routed unicast acceptance (`any_ip`, preserving RFC 1122 §3.2.1.3 / §3.3.6
  and RFC 4291 §2.5.3 / §2.7 unicast/source/link-broadcast guards).
* IPv6 Default Source Address Selection Rules 1, 2, and 8 (RFC 6724 §§2.2, 3.1, 4, 5)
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
multicast (224/4), and not class E / limited broadcast (240/4). -/
def validUnicast4 (dst : BitVec 32) : Prop :=
  dst.toNat / 2 ^ 24 ≠ 0 ∧ dst.toNat / 2 ^ 24 ≠ 127 ∧ dst.toNat / 2 ^ 28 < 14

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

/-- Non-local routed unicast acceptance (`any_ip`) for IPv6: when `anyIp = true`,
a valid IPv6 unicast destination is accepted as local if its longest-prefix
unexpired static route points to one of the node's own IPv6 addresses. -/
def AnyIpAccepts6 (anyIp : Bool) (ownAddrs : List (BitVec 128))
    (routes : List StaticRoute6) (dst : BitVec 128) (now : Nat)
    (accepted : Bool) : Prop :=
  (accepted = true →
    anyIp = true ∧ validUnicast6 dst ∧
    ∃ gw, LongestPrefixRoute6 routes dst now (some gw) ∧ gw ∈ ownAddrs) ∧
  (anyIp = true ∧ validUnicast6 dst ∧
    (∃ gw, LongestPrefixRoute6 routes dst now (some gw)) ∧
    (∀ gw, LongestPrefixRoute6 routes dst now (some gw) → gw ∈ ownAddrs) →
    accepted = true)

/-! ## RFC 6724 IPv6 Default Source Address Selection (Rules 1, 2, 8) -/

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

/-- A candidate IPv6 interface address with its prefix length. -/
structure Ip6Candidate where
  address : BitVec 128
  prefixLen : Nat
  deriving DecidableEq, Repr

/-- Whether an IPv6 address belongs to the RFC 6724 §4 candidate source set
(neither unspecified `::` nor multicast `ff00::/8`). -/
def rfc6724CandidateValid6 (c : Ip6Candidate) : Prop :=
  c.address ≠ 0#128 ∧ c.address.toNat / 2 ^ 120 ≠ 0xff

/- RFC text (verbatim):
RFC 6724 5:
  Rule 1: Prefer same address.
  If SA = D, then prefer SA.  Similarly, if SB = D, then prefer SB.

  Rule 2: Prefer appropriate scope.
  If Scope(SA) < Scope(SB): If Scope(SA) < Scope(D), then prefer SB and
  otherwise prefer SA.  Similarly, if Scope(SB) < Scope(SA): If
  Scope(SB) < Scope(D), then prefer SA and otherwise prefer SB.

  Rule 8: Use longest matching prefix.
  If CommonPrefixLen(SA, D) > CommonPrefixLen(SB, D), then prefer SA.
  Similarly, if CommonPrefixLen(SB, D) > CommonPrefixLen(SA, D), then
  prefer SB.
-/
/-- RFC 6724 §5 Rules 1, 2, and 8 strict pairwise preference: `sa` is strictly
preferred over `sb` for destination `dst`. -/
def Rfc6724Prefer6 (sa sb : Ip6Candidate) (dst : BitVec 128) : Prop :=
  if sa.address = dst then sb.address ≠ dst
  else if sb.address = dst then False
  else
    let scA := rfc6724Scope6 sa.address
    let scB := rfc6724Scope6 sb.address
    let scD := rfc6724Scope6 dst
    if scA < scB then scD ≤ scA
    else if scB < scA then scB < scD
    else rfc6724CommonPrefixLen6 sa.address sa.prefixLen dst >
         rfc6724CommonPrefixLen6 sb.address sb.prefixLen dst

/-- RFC 6724 §5 (Rules 1, 2, 8) IPv6 Source Address Selection over candidate
list `cands`:
* `none` iff no candidate in `cands` is valid (RFC 6724 §4);
* `some addr` iff some valid candidate `s ∈ cands` has `s.address = addr` and
  no valid candidate `c ∈ cands` is strictly preferred over `s` under Rules 1,
  2, and 8. -/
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

/-! ## Equivalence with `AddressesRoutes` -/

private theorem bitvec_and_cidrMask_iff_div {w : Nat} (net dst : BitVec w) (k : Nat) (hk : k ≤ w) :
    (net &&& (if k = 0 then 0#w else if k ≥ w then BitVec.allOnes w else BitVec.allOnes w <<< (w - k)) =
     dst &&& (if k = 0 then 0#w else if k ≥ w then BitVec.allOnes w else BitVec.allOnes w <<< (w - k))) ↔
      net.toNat / 2 ^ (w - k) = dst.toNat / 2 ^ (w - k) := by
  have hmask : ∀ i, i < w →
      (if k = 0 then 0#w else if k ≥ w then BitVec.allOnes w else BitVec.allOnes w <<< (w - k)).getLsbD i =
        decide (w - k ≤ i) := by
    intro i hi
    by_cases h0 : k = 0
    · subst h0
      simp only [↓reduceIte, BitVec.getLsbD_zero, Nat.sub_zero]
      exact (decide_eq_false (by omega)).symm
    · simp only [h0, ↓reduceIte]
      by_cases hw : k ≥ w
      · have hwk : w - k = 0 := by omega
        simp only [hw, ↓reduceIte, BitVec.getLsbD_allOnes, hi, hwk, Nat.zero_le, decide_true]
      · simp only [hw, ↓reduceIte, BitVec.getLsbD_shiftLeft, hi, BitVec.getLsbD_allOnes]
        by_cases hlt : i < w - k
        · have hnge : ¬ (w - k ≤ i) := by omega
          simp [hlt, hnge]
        · have hge : w - k ≤ i := by omega
          have hsub : i - (w - k) < w := by omega
          simp [hlt, hge, hsub]
  constructor
  · intro heq
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hj : j + (w - k) < w
    · have hbit := congrArg (fun bv => bv.getLsbD (j + (w - k))) heq
      simp only [BitVec.getLsbD_and, hmask (j + (w - k)) hj, Nat.le_add_left, decide_true,
        Bool.and_true] at hbit
      simpa only [BitVec.getLsbD] using hbit
    · have hge : w ≤ j + (w - k) := by omega
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le net.isLt (Nat.pow_le_pow_right (by omega) hge)),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le dst.isLt (Nat.pow_le_pow_right (by omega) hge))]
  · intro hdiv
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, hmask i hi]
    by_cases hge : w - k ≤ i
    · simp only [hge, decide_true, Bool.and_true, BitVec.getLsbD]
      have htb := congrArg (fun n => n.testBit (i - (w - k))) hdiv
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at htb
      have hadd : i - (w - k) + (w - k) = i := by omega
      rw [hadd] at htb
      exact htb
    · simp only [hge, decide_false, Bool.and_false]

/-- `cidrMask4` prefix matching agrees with `AddressesRoutes.contains`. -/
theorem cidrMask4_iff_contains (net dst : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    (net &&& cidrMask4 k = dst &&& cidrMask4 k) ↔
      AddressesRoutes.contains ⟨.v4 net, ⟨k, Nat.lt_succ_of_le hk⟩⟩ (.v4 dst) = true := by
  rw [cidrMask4, bitvec_and_cidrMask_iff_div net dst k hk]
  simp [AddressesRoutes.contains, AddressesRoutes.Address.width, AddressesRoutes.Address.value]

/-- `cidrMask6` prefix matching agrees with `AddressesRoutes.contains`. -/
theorem cidrMask6_iff_contains (net dst : BitVec 128) (k : Nat) (hk : k ≤ 128) :
    (net &&& cidrMask6 k = dst &&& cidrMask6 k) ↔
      AddressesRoutes.contains ⟨.v6 net, ⟨k, Nat.lt_succ_of_le hk⟩⟩ (.v6 dst) = true := by
  rw [cidrMask6, bitvec_and_cidrMask_iff_div net dst k hk]
  simp [AddressesRoutes.contains, AddressesRoutes.Address.width, AddressesRoutes.Address.value]

/-- `validUnicast4` agrees with `AddressesRoutes.thisNetwork4` and
`AddressesRoutes.classify`: excludes `0/8` (`thisNetwork4`), `127/8`
(`.loopback`), `224/4` (`.multicast`, `dst.toNat / 2^28 = 14`), and Class E /
limited broadcast `240/4` (`dst.toNat ≥ 15 * 2^28`, i.e. `dst.toNat / 2^28 ≥ 15`). -/
theorem validUnicast4_iff_classify (dst : BitVec 32) :
    validUnicast4 dst ↔
      AddressesRoutes.thisNetwork4 dst = false ∧
      AddressesRoutes.classify (.v4 dst) ≠ .loopback ∧
      AddressesRoutes.classify (.v4 dst) ≠ .multicast ∧
      dst.toNat / 2 ^ 28 < 14 := by
  unfold validUnicast4 AddressesRoutes.thisNetwork4 AddressesRoutes.classify
  simp only [beq_eq_false_iff_ne]
  constructor
  · rintro ⟨h0, h127, h14⟩
    have hnz : dst.toNat ≠ 0 := by omega
    have hne14 : dst.toNat / 2 ^ 28 ≠ 14 := by omega
    refine ⟨h0, ?_, ?_, h14⟩
    · simp only [hnz, h127, hne14, ↓reduceIte]
      split <;> [decide; (split <;> decide)]
    · simp only [hnz, h127, hne14, ↓reduceIte]
      split <;> [decide; (split <;> decide)]
  · rintro ⟨h0, hlb, _, h14⟩
    have hnz : dst.toNat ≠ 0 := by omega
    refine ⟨h0, ?_, h14⟩
    intro h127
    simp only [hnz, h127, ↓reduceIte] at hlb
    exact hlb rfl

/-- `validUnicast6` agrees with `AddressesRoutes.classify`: excludes `::`
(`.unspecified`), `::1` (`.loopback`), and `ff00::/8` (`.multicast`). -/
theorem validUnicast6_iff_classify (dst : BitVec 128) :
    validUnicast6 dst ↔
      AddressesRoutes.classify (.v6 dst) ≠ .unspecified ∧
      AddressesRoutes.classify (.v6 dst) ≠ .loopback ∧
      AddressesRoutes.classify (.v6 dst) ≠ .multicast := by
  unfold validUnicast6 AddressesRoutes.classify
  have h0_iff : dst ≠ 0#128 ↔ dst.toNat ≠ 0 := by
    constructor
    · intro h heq; exact h (BitVec.eq_of_toNat_eq heq)
    · intro h heq; exact h (by rw [heq]; rfl)
  have h1_iff : dst ≠ 1#128 ↔ dst.toNat ≠ 1 := by
    constructor
    · intro h heq; exact h (BitVec.eq_of_toNat_eq heq)
    · intro h heq; exact h (by rw [heq]; rfl)
  rw [h0_iff, h1_iff]
  constructor
  · rintro ⟨h0, h1, h255⟩
    simp only [h0, h1, h255, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩ <;> (split <;> decide)
  · rintro ⟨hu, hlb, hm⟩
    have h0 : dst.toNat ≠ 0 := by
      intro h; simp only [h, ↓reduceIte] at hu; exact hu rfl
    have h1 : dst.toNat ≠ 1 := by
      intro h; simp only [h, ↓reduceIte] at hlb; exact hlb rfl
    have h255 : dst.toNat / 2 ^ 120 ≠ 255 := by
      intro h; simp only [h0, h1, h, ↓reduceIte] at hm; exact hm rfl
    exact ⟨h0, h1, h255⟩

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

/-- `LongestPrefixRoute4` on static routes with expiry agrees with
`AddressesRoutes.LongestMatch` on the active route table `activeRoutes4`. -/
theorem longestPrefixRoute4_iff_longestMatch
    (routes : List StaticRoute4) (dst : BitVec 32) (now : Nat)
    (res : Option (BitVec 32)) :
    LongestPrefixRoute4 routes dst now res ↔
      match res with
      | none =>
        AddressesRoutes.LongestMatch (activeRoutes4 routes now) (.v4 dst) none
      | some gw =>
        ∃ row, AddressesRoutes.LongestMatch (activeRoutes4 routes now) (.v4 dst) (some row) ∧
          row.action = .forward gw := by
  cases res with
  | none =>
    simp only [LongestPrefixRoute4, AddressesRoutes.LongestMatch, activeRoutes4,
      List.mem_filterMap]
    constructor
    · intro hnone row hmem
      rcases hmem with ⟨r, hr, hsome⟩
      split at hsome
      · rename_i hact
        cases hsome
        cases hcont : AddressesRoutes.contains ⟨.v4 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le hact.2.1⟩⟩ (.v4 dst)
        · rfl
        · exfalso
          exact hnone r hr ⟨hact.1, hact.2.1, hact.2.2,
            (cidrMask4_iff_contains r.netPrefix dst r.prefixLen hact.2.1).mpr hcont⟩
      · cases hsome
    · intro hnone r hr hm
      have hact : now < r.expiresAt ∧ r.prefixLen ≤ 32 ∧ r.gateway ≠ 0#32 :=
        ⟨hm.1, hm.2.1, hm.2.2.1⟩
      have hrow : AddressesRoutes.Route.mk
          (AddressesRoutes.Prefix.mk (.v4 r.netPrefix) ⟨r.prefixLen, Nat.lt_succ_of_le hm.2.1⟩)
          (.forward r.gateway) ∈
          routes.filterMap (fun r =>
            if h : now < r.expiresAt ∧ r.prefixLen ≤ 32 ∧ r.gateway ≠ 0#32 then
              some ⟨⟨.v4 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le h.2.1⟩⟩, .forward r.gateway⟩
            else none) := by
        rw [List.mem_filterMap]
        exact ⟨r, hr, by simp [hact]⟩
      have hfalse := hnone _ (List.mem_filterMap.mp hrow)
      have htrue := (cidrMask4_iff_contains r.netPrefix dst r.prefixLen hm.2.1).mp hm.2.2.2
      rw [htrue] at hfalse
      cases hfalse
  | some gw =>
    simp only [LongestPrefixRoute4, AddressesRoutes.LongestMatch, activeRoutes4]
    constructor
    · rintro ⟨r, hr, hm, hgw, hmax⟩
      have hact : now < r.expiresAt ∧ r.prefixLen ≤ 32 ∧ r.gateway ≠ 0#32 :=
        ⟨hm.1, hm.2.1, hm.2.2.1⟩
      refine ⟨⟨⟨.v4 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le hm.2.1⟩⟩, .forward r.gateway⟩,
        ⟨?_, ?_, ?_⟩, by simp [hgw]⟩
      · rw [List.mem_filterMap]
        exact ⟨r, hr, by simp [hact]⟩
      · exact (cidrMask4_iff_contains r.netPrefix dst r.prefixLen hm.2.1).mp hm.2.2.2
      · intro other hmem hcont
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨r', hr', hsome⟩
        split at hsome
        · rename_i hact'
          cases hsome
          exact hmax r' hr' ⟨hact'.1, hact'.2.1, hact'.2.2,
            (cidrMask4_iff_contains r'.netPrefix dst r'.prefixLen hact'.2.1).mpr hcont⟩
        · cases hsome
    · rintro ⟨row, ⟨hmem, hcont, hmax⟩, hact_eq⟩
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨r, hr, hsome⟩
      split at hsome
      · rename_i hact
        cases hsome
        simp only [AddressesRoutes.Action.forward.injEq] at hact_eq
        refine ⟨r, hr, ⟨hact.1, hact.2.1, hact.2.2,
          (cidrMask4_iff_contains r.netPrefix dst r.prefixLen hact.2.1).mpr hcont⟩, hact_eq, ?_⟩
        intro r' hr' hm'
        have hact' : now < r'.expiresAt ∧ r'.prefixLen ≤ 32 ∧ r'.gateway ≠ 0#32 :=
          ⟨hm'.1, hm'.2.1, hm'.2.2.1⟩
        have hmem' : AddressesRoutes.Route.mk
            (AddressesRoutes.Prefix.mk (.v4 r'.netPrefix) ⟨r'.prefixLen, Nat.lt_succ_of_le hm'.2.1⟩)
            (.forward r'.gateway) ∈
            routes.filterMap (fun r =>
              if h : now < r.expiresAt ∧ r.prefixLen ≤ 32 ∧ r.gateway ≠ 0#32 then
                some ⟨⟨.v4 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le h.2.1⟩⟩, .forward r.gateway⟩
              else none) := by
          rw [List.mem_filterMap]
          exact ⟨r', hr', by simp [hact']⟩
        exact hmax _ hmem' ((cidrMask4_iff_contains r'.netPrefix dst r'.prefixLen hm'.2.1).mp hm'.2.2.2)
      · cases hsome

/-- `LongestPrefixRoute6` on static routes with expiry agrees with
`AddressesRoutes.LongestMatch` on the active route table `activeRoutes6`. -/
theorem longestPrefixRoute6_iff_longestMatch
    (routes : List StaticRoute6) (dst : BitVec 128) (now : Nat)
    (res : Option (BitVec 128)) :
    LongestPrefixRoute6 routes dst now res ↔
      match res with
      | none =>
        AddressesRoutes.LongestMatch (activeRoutes6 routes now) (.v6 dst) none
      | some gw =>
        ∃ row, AddressesRoutes.LongestMatch (activeRoutes6 routes now) (.v6 dst) (some row) ∧
          row.action = .forward gw := by
  cases res with
  | none =>
    simp only [LongestPrefixRoute6, AddressesRoutes.LongestMatch, activeRoutes6,
      List.mem_filterMap]
    constructor
    · intro hnone row hmem
      rcases hmem with ⟨r, hr, hsome⟩
      split at hsome
      · rename_i hact
        cases hsome
        cases hcont : AddressesRoutes.contains ⟨.v6 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le hact.2.1⟩⟩ (.v6 dst)
        · rfl
        · exfalso
          exact hnone r hr ⟨hact.1, hact.2.1, hact.2.2,
            (cidrMask6_iff_contains r.netPrefix dst r.prefixLen hact.2.1).mpr hcont⟩
      · cases hsome
    · intro hnone r hr hm
      have hact : now < r.expiresAt ∧ r.prefixLen ≤ 128 ∧ r.gateway ≠ 0#128 :=
        ⟨hm.1, hm.2.1, hm.2.2.1⟩
      have hrow : AddressesRoutes.Route.mk
          (AddressesRoutes.Prefix.mk (.v6 r.netPrefix) ⟨r.prefixLen, Nat.lt_succ_of_le hm.2.1⟩)
          (.forward r.gateway) ∈
          routes.filterMap (fun r =>
            if h : now < r.expiresAt ∧ r.prefixLen ≤ 128 ∧ r.gateway ≠ 0#128 then
              some ⟨⟨.v6 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le h.2.1⟩⟩, .forward r.gateway⟩
            else none) := by
        rw [List.mem_filterMap]
        exact ⟨r, hr, by simp [hact]⟩
      have hfalse := hnone _ (List.mem_filterMap.mp hrow)
      have htrue := (cidrMask6_iff_contains r.netPrefix dst r.prefixLen hm.2.1).mp hm.2.2.2
      rw [htrue] at hfalse
      cases hfalse
  | some gw =>
    simp only [LongestPrefixRoute6, AddressesRoutes.LongestMatch, activeRoutes6]
    constructor
    · rintro ⟨r, hr, hm, hgw, hmax⟩
      have hact : now < r.expiresAt ∧ r.prefixLen ≤ 128 ∧ r.gateway ≠ 0#128 :=
        ⟨hm.1, hm.2.1, hm.2.2.1⟩
      refine ⟨⟨⟨.v6 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le hm.2.1⟩⟩, .forward r.gateway⟩,
        ⟨?_, ?_, ?_⟩, by simp [hgw]⟩
      · rw [List.mem_filterMap]
        exact ⟨r, hr, by simp [hact]⟩
      · exact (cidrMask6_iff_contains r.netPrefix dst r.prefixLen hm.2.1).mp hm.2.2.2
      · intro other hmem hcont
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨r', hr', hsome⟩
        split at hsome
        · rename_i hact'
          cases hsome
          exact hmax r' hr' ⟨hact'.1, hact'.2.1, hact'.2.2,
            (cidrMask6_iff_contains r'.netPrefix dst r'.prefixLen hact'.2.1).mpr hcont⟩
        · cases hsome
    · rintro ⟨row, ⟨hmem, hcont, hmax⟩, hact_eq⟩
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨r, hr, hsome⟩
      split at hsome
      · rename_i hact
        cases hsome
        simp only [AddressesRoutes.Action.forward.injEq] at hact_eq
        refine ⟨r, hr, ⟨hact.1, hact.2.1, hact.2.2,
          (cidrMask6_iff_contains r.netPrefix dst r.prefixLen hact.2.1).mpr hcont⟩, hact_eq, ?_⟩
        intro r' hr' hm'
        have hact' : now < r'.expiresAt ∧ r'.prefixLen ≤ 128 ∧ r'.gateway ≠ 0#128 :=
          ⟨hm'.1, hm'.2.1, hm'.2.2.1⟩
        have hmem' : AddressesRoutes.Route.mk
            (AddressesRoutes.Prefix.mk (.v6 r'.netPrefix) ⟨r'.prefixLen, Nat.lt_succ_of_le hm'.2.1⟩)
            (.forward r'.gateway) ∈
            routes.filterMap (fun r =>
              if h : now < r.expiresAt ∧ r.prefixLen ≤ 128 ∧ r.gateway ≠ 0#128 then
                some ⟨⟨.v6 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le h.2.1⟩⟩, .forward r.gateway⟩
              else none) := by
          rw [List.mem_filterMap]
          exact ⟨r', hr', by simp [hact']⟩
        exact hmax _ hmem' ((cidrMask6_iff_contains r'.netPrefix dst r'.prefixLen hm'.2.1).mp hm'.2.2.2)
      · cases hsome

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

/-! ### 1. `routeMatches4` witnesses -/

/-- Positive witness: active `/24` IPv4 route matches destination inside prefix. -/
theorem routeMatches4_pos_active :
    routeMatches4 500 dst4Rfc1812 route4Slash24 := by
  unfold routeMatches4 route4Slash24 dst4Rfc1812 gw4A cidrMask4
  decide

/-- Negative witness: IPv4 route at exact expiry boundary (`now = expiresAt`) does not match. -/
theorem routeMatches4_neg_expired :
    ¬ routeMatches4 1000 dst4Rfc1812 route4Slash24 := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: IPv4 route with non-matching prefix does not match. -/
theorem routeMatches4_neg_nonmatching_prefix :
    ¬ routeMatches4 500 dst4Other route4Slash24 := by
  unfold routeMatches4 route4Slash24 dst4Other gw4A cidrMask4
  decide

/-- Negative witness: IPv4 route with zero gateway (`0.0.0.0`) does not match. -/
theorem routeMatches4_neg_zero_gateway :
    ¬ routeMatches4 500 dst4Rfc1812 route4ZeroGw := by
  unfold routeMatches4 route4ZeroGw
  decide

/-! ### 2. `routeMatches6` witnesses -/

/-- Positive witness: active `/48` IPv6 route matches destination inside prefix. -/
theorem routeMatches6_pos_active :
    routeMatches6 500 dst6Doc route6Slash48 := by
  unfold routeMatches6 route6Slash48 dst6Doc gw6A cidrMask6
  decide

/-- Negative witness: IPv6 route at exact expiry boundary (`now = expiresAt`) does not match. -/
theorem routeMatches6_neg_expired :
    ¬ routeMatches6 1000 dst6Doc route6Slash48 := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: IPv6 route with non-matching `/48` prefix does not match. -/
theorem routeMatches6_neg_nonmatching_prefix :
    ¬ routeMatches6 500 dst6Other route6Slash48 := by
  unfold routeMatches6 route6Slash48 dst6Other gw6A cidrMask6
  decide

/-! ### 3. `LongestPrefixRoute4` witnesses -/

/-- Positive witness (RFC 1812 §5.2.4.3): `/24` beats `/16` and `/8` for `10.144.2.5`. -/
theorem longestPrefixRoute4_pos_slash24_beats_16_and_8 :
    LongestPrefixRoute4 [route4Slash8, route4Slash16, route4Slash24] dst4Rfc1812 500 (some gw4A) := by
  refine ⟨route4Slash24, by simp, routeMatches4_pos_active, rfl, ?_⟩
  intro r' hr' _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl <;> decide

/-- Negative witness: `/16` gateway is rejected when `/24` also matches `10.144.2.5`. -/
theorem longestPrefixRoute4_neg_slash16_rejected :
    ¬ LongestPrefixRoute4 [route4Slash8, route4Slash16, route4Slash24] dst4Rfc1812 500 (some gw4B) := by
  rintro ⟨r, hr, _, hgw, hmax⟩
  have hle : route4Slash24.prefixLen ≤ r.prefixLen :=
    hmax route4Slash24 (by simp) routeMatches4_pos_active
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hgw (by decide)

/-- Positive witness: returns `none` when all matching IPv4 routes have expired. -/
theorem longestPrefixRoute4_pos_none_when_expired :
    LongestPrefixRoute4 [route4Slash8, route4Slash16, route4Slash24] dst4Rfc1812 1000 none := by
  intro r hr hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> exact absurd hm.1 (by decide)

/-! ### 4. `LongestPrefixRoute6` witnesses -/

/-- Positive witness: `/48` beats `/32` for `2001:db8:abcd:1::5`. -/
theorem longestPrefixRoute6_pos_slash48_beats_32 :
    LongestPrefixRoute6 [route6Slash32, route6Slash48] dst6Doc 500 (some gw6A) := by
  refine ⟨route6Slash48, by simp, routeMatches6_pos_active, rfl, ?_⟩
  intro r' hr' _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl <;> decide

/-- Negative witness: `/32` gateway is rejected when `/48` also matches. -/
theorem longestPrefixRoute6_neg_slash32_rejected :
    ¬ LongestPrefixRoute6 [route6Slash32, route6Slash48] dst6Doc 500 (some gw6B) := by
  rintro ⟨r, hr, _, hgw, hmax⟩
  have hle : route6Slash48.prefixLen ≤ r.prefixLen :=
    hmax route6Slash48 (by simp) routeMatches6_pos_active
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact absurd hle (by decide)
  · exact absurd hgw (by decide)

/-- Positive witness: returns `none` when all matching IPv6 routes have expired. -/
theorem longestPrefixRoute6_pos_none_when_expired :
    LongestPrefixRoute6 [route6Slash32, route6Slash48] dst6Doc 1000 none := by
  intro r hr hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact absurd hm.1 (by decide)

/-! ### 5. `validUnicast4` witnesses -/

/-- Positive witness: `192.0.2.1` is a valid IPv4 unicast address. -/
theorem validUnicast4_pos_doc : validUnicast4 0xc0000201#32 := by
  unfold validUnicast4; decide

/-- Negative witness: `0.0.0.1` (`0/8`) is not a valid IPv4 unicast address. -/
theorem validUnicast4_neg_this_network : ¬ validUnicast4 0x00000001#32 := by
  unfold validUnicast4; decide

/-- Negative witness: `127.0.0.1` (`127/8` loopback) is not a valid IPv4 unicast address. -/
theorem validUnicast4_neg_loopback : ¬ validUnicast4 0x7f000001#32 := by
  unfold validUnicast4; decide

/-- Negative witness: `224.0.0.1` (`224/4` multicast) is not a valid IPv4 unicast address. -/
theorem validUnicast4_neg_multicast : ¬ validUnicast4 0xe0000001#32 := by
  unfold validUnicast4; decide

/-- Negative witness: `255.255.255.255` (limited broadcast / `240/4`) is not valid IPv4 unicast. -/
theorem validUnicast4_neg_limited_broadcast : ¬ validUnicast4 0xffffffff#32 := by
  unfold validUnicast4; decide

/-! ### 6. `validUnicast6` witnesses -/

/-- Positive witness: `2001:db8::1` is a valid IPv6 unicast address. -/
theorem validUnicast6_pos_doc : validUnicast6 0x20010db8000000000000000000000001#128 := by
  unfold validUnicast6; decide

/-- Negative witness: `::` (unspecified) is not a valid IPv6 unicast address. -/
theorem validUnicast6_neg_unspecified : ¬ validUnicast6 0#128 := by
  unfold validUnicast6; decide

/-- Negative witness: `::1` (loopback) is not a valid IPv6 unicast address. -/
theorem validUnicast6_neg_loopback : ¬ validUnicast6 1#128 := by
  unfold validUnicast6; decide

/-- Negative witness: `ff02::1` (multicast) is not a valid IPv6 unicast address. -/
theorem validUnicast6_neg_multicast : ¬ validUnicast6 0xff020000000000000000000000000001#128 := by
  unfold validUnicast6; decide

/-! ### 7. `AnyIpAccepts4` witnesses -/

/-- Positive witness: `AnyIpAccepts4` accepts when `anyIp = true`, unicast,
`linkBroadcast = false`, and LPM gateway is an own address. -/
theorem anyIpAccepts4_pos_accepted :
    AnyIpAccepts4 true [gw4A] [route4Slash24] dst4Rfc1812 500 false true := by
  refine ⟨fun _ => ⟨rfl, rfl, by unfold validUnicast4 dst4Rfc1812; decide,
    ⟨gw4A, ⟨route4Slash24, by simp, routeMatches4_pos_active, rfl, by
      intro r' hr' _; simp at hr'; subst hr'; exact Nat.le_refl _⟩, by simp⟩⟩,
    fun _ => rfl⟩

/-- Negative witness: `AnyIpAccepts4` rejects acceptance when `anyIp = false`. -/
theorem anyIpAccepts4_neg_disabled :
    ¬ AnyIpAccepts4 false [gw4A] [route4Slash24] dst4Rfc1812 500 false true := by
  rintro ⟨h, _⟩
  exact Bool.false_ne_true (h rfl).1

/-- Negative witness: `AnyIpAccepts4` rejects acceptance on link-layer broadcast. -/
theorem anyIpAccepts4_neg_link_broadcast :
    ¬ AnyIpAccepts4 true [gw4A] [route4Slash24] dst4Rfc1812 500 true true := by
  rintro ⟨h, _⟩
  exact Bool.noConfusion (h rfl).2.1

/-- Negative witness: `AnyIpAccepts4` rejects acceptance when LPM gateway is foreign. -/
theorem anyIpAccepts4_neg_foreign_gateway :
    ¬ AnyIpAccepts4 true [gw4B] [route4Slash24] dst4Rfc1812 500 false true := by
  rintro ⟨h, _⟩
  rcases (h rfl).2.2.2 with ⟨gw, ⟨r, hr, _, hgw, _⟩, hown⟩
  simp only [List.mem_singleton] at hr hown
  subst hr
  rw [hown] at hgw
  exact absurd hgw (by decide)

/-! ### 8. `AnyIpAccepts6` witnesses -/

/-- Positive witness: `AnyIpAccepts6` accepts when `anyIp = true`, unicast,
and LPM gateway is an own address. -/
theorem anyIpAccepts6_pos_accepted :
    AnyIpAccepts6 true [gw6A] [route6Slash48] dst6Doc 500 true := by
  refine ⟨fun _ => ⟨rfl, by unfold validUnicast6 dst6Doc; decide,
    ⟨gw6A, ⟨route6Slash48, by simp, routeMatches6_pos_active, rfl, by
      intro r' hr' _; simp at hr'; subst hr'; exact Nat.le_refl _⟩, by simp⟩⟩,
    fun _ => rfl⟩

/-- Negative witness: `AnyIpAccepts6` rejects acceptance when `anyIp = false`. -/
theorem anyIpAccepts6_neg_disabled :
    ¬ AnyIpAccepts6 false [gw6A] [route6Slash48] dst6Doc 500 true := by
  rintro ⟨h, _⟩
  exact Bool.false_ne_true (h rfl).1

/-- Negative witness: `AnyIpAccepts6` rejects acceptance when LPM gateway is foreign. -/
theorem anyIpAccepts6_neg_foreign_gateway :
    ¬ AnyIpAccepts6 true [gw6B] [route6Slash48] dst6Doc 500 true := by
  rintro ⟨h, _⟩
  rcases (h rfl).2.2 with ⟨gw, ⟨r, hr, _, hgw, _⟩, hown⟩
  simp only [List.mem_singleton] at hr hown
  subst hr
  rw [hown] at hgw
  exact absurd hgw (by decide)

/-! ### 9. `rfc6724Scope6` witnesses -/

/-- Positive witness: loopback `::1` has RFC 6724 link-local scope (2). -/
theorem rfc6724Scope6_pos_loopback : rfc6724Scope6 1#128 = 2 := by
  unfold rfc6724Scope6; decide

/-- Positive witness: link-local unicast `fe80::1` has scope 2. -/
theorem rfc6724Scope6_pos_link_local :
    rfc6724Scope6 0xfe800000000000000000000000000001#128 = 2 := by
  unfold rfc6724Scope6; decide

/-- Positive witness: multicast `ff05::1` extracts its 4-bit scope nibble (5). -/
theorem rfc6724Scope6_pos_multicast_nibble :
    rfc6724Scope6 0xff050000000000000000000000000001#128 = 5 := by
  unfold rfc6724Scope6; decide

/-- Positive witness: global unicast `2001:db8::1` has scope 14. -/
theorem rfc6724Scope6_pos_global :
    rfc6724Scope6 0x20010db8000000000000000000000001#128 = 14 := by
  unfold rfc6724Scope6; decide

/-- Negative witness: global unicast `2001:db8::1` does not have link-local scope. -/
theorem rfc6724Scope6_neg_global_not_link_local :
    rfc6724Scope6 0x20010db8000000000000000000000001#128 ≠ 2 := by
  unfold rfc6724Scope6; decide

/-! ### 10. `rfc6724CommonPrefixLen6` witnesses -/

/-- Positive witness (RFC 6724 §2.2): `CommonPrefixLen(fe80::1, fe80::2)` is capped at `/64`. -/
theorem rfc6724CommonPrefixLen6_pos_capped_64 :
    rfc6724CommonPrefixLen6
      0xfe800000000000000000000000000001#128 64
      0xfe800000000000000000000000000002#128 = 64 := by
  decide

/-- Negative witness: addresses differing in bit 0 (`2001:...` vs `fe80:...`) have common prefix 0. -/
theorem rfc6724CommonPrefixLen6_neg_first_bit_differs :
    rfc6724CommonPrefixLen6
      0x20010db8000000000000000000000001#128 64
      0xfe800000000000000000000000000001#128 = 0 := by
  decide

/-! ### 11. `rfc6724CandidateValid6` witnesses -/

def cand6GlobalA : Ip6Candidate :=
  { address := 0x20010db8000100000000000000000001#128, prefixLen := 64 }
def cand6GlobalB : Ip6Candidate :=
  { address := 0x20010db8000200000000000000000001#128, prefixLen := 64 }
def cand6LinkLocal : Ip6Candidate :=
  { address := 0xfe800000000000000000000000000001#128, prefixLen := 64 }
def cand6Unspec : Ip6Candidate :=
  { address := 0#128, prefixLen := 128 }
def cand6Multicast : Ip6Candidate :=
  { address := 0xff020000000000000000000000000001#128, prefixLen := 8 }

/-- Positive witness: global unicast candidate is valid under RFC 6724 §4. -/
theorem rfc6724CandidateValid6_pos_global : rfc6724CandidateValid6 cand6GlobalA := by
  unfold rfc6724CandidateValid6 cand6GlobalA; decide

/-- Negative witness: unspecified `::` is not a valid RFC 6724 §4 candidate. -/
theorem rfc6724CandidateValid6_neg_unspecified : ¬ rfc6724CandidateValid6 cand6Unspec := by
  unfold rfc6724CandidateValid6 cand6Unspec; decide

/-- Negative witness: multicast `ff02::1` is not a valid RFC 6724 §4 candidate. -/
theorem rfc6724CandidateValid6_neg_multicast : ¬ rfc6724CandidateValid6 cand6Multicast := by
  unfold rfc6724CandidateValid6 cand6Multicast; decide

/-! ### 12. `Rfc6724Prefer6` witnesses -/

def dst6GlobalPeer : BitVec 128 := 0x20010db8000100000000000000000009#128
def dst6LinkLocalPeer : BitVec 128 := 0xfe800000000000000000000000000009#128

/-- Positive witness (Rule 1): same address beats a different address. -/
theorem rfc6724Prefer6_pos_rule1_same_addr :
    Rfc6724Prefer6 cand6GlobalA cand6GlobalB cand6GlobalA.address := by
  unfold Rfc6724Prefer6 cand6GlobalA cand6GlobalB
  decide

/-- Positive witness (Rule 2): matching link-local scope beats larger global scope for link-local dst. -/
theorem rfc6724Prefer6_pos_rule2_matching_scope :
    Rfc6724Prefer6 cand6LinkLocal cand6GlobalA dst6LinkLocalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6LinkLocal cand6GlobalA dst6LinkLocalPeer
  decide

/-- Positive witness (Rule 2): global scope beats too-small link-local scope for global dst. -/
theorem rfc6724Prefer6_pos_rule2_sufficient_scope :
    Rfc6724Prefer6 cand6GlobalA cand6LinkLocal dst6GlobalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6GlobalA cand6LinkLocal dst6GlobalPeer
  decide

/-- Positive witness (Rule 8): longer common prefix beats shorter common prefix within same scope. -/
theorem rfc6724Prefer6_pos_rule8_longer_prefix :
    Rfc6724Prefer6 cand6GlobalA cand6GlobalB dst6GlobalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6GlobalA cand6GlobalB dst6GlobalPeer
  decide

/-- Negative witness: `Rfc6724Prefer6` is irreflexive (`¬ Prefer sa sa dst`). -/
theorem rfc6724Prefer6_neg_irreflexive :
    ¬ Rfc6724Prefer6 cand6GlobalA cand6GlobalA dst6GlobalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6GlobalA dst6GlobalPeer
  decide

/-- Negative witness: reverse of Rule 8 preference is false. -/
theorem rfc6724Prefer6_neg_reverse_false :
    ¬ Rfc6724Prefer6 cand6GlobalB cand6GlobalA dst6GlobalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6GlobalA cand6GlobalB dst6GlobalPeer
  decide

/-! ### 13. `Rfc6724SourceSelect6` witnesses -/

/-- Positive witness: selects global candidate over link-local for global destination. -/
theorem rfc6724SourceSelect6_pos_global_over_link_local :
    Rfc6724SourceSelect6 [cand6LinkLocal, cand6GlobalA] dst6GlobalPeer (some cand6GlobalA.address) := by
  refine ⟨cand6GlobalA, by simp, rfc6724CandidateValid6_pos_global, rfl, ?_⟩
  intro c hc _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · unfold Rfc6724Prefer6 rfc6724Scope6 cand6LinkLocal cand6GlobalA dst6GlobalPeer; decide
  · exact rfc6724Prefer6_neg_irreflexive

/-- Negative witness: rejects link-local candidate when global candidate is available for global dst. -/
theorem rfc6724SourceSelect6_neg_link_local_rejected :
    ¬ Rfc6724SourceSelect6 [cand6LinkLocal, cand6GlobalA] dst6GlobalPeer (some cand6LinkLocal.address) := by
  rintro ⟨s, hs, _, haddr, hmax⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hmax cand6GlobalA (by simp) rfc6724CandidateValid6_pos_global
      rfc6724Prefer6_pos_rule2_sufficient_scope
  · exact absurd haddr (by decide)

/-- Positive witness: returns `none` when no candidate is valid under RFC 6724 §4. -/
theorem rfc6724SourceSelect6_pos_none_when_no_valid :
    Rfc6724SourceSelect6 [cand6Unspec, cand6Multicast] dst6GlobalPeer none := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact rfc6724CandidateValid6_neg_unspecified
  · exact rfc6724CandidateValid6_neg_multicast

/-! ### 14. `ip4PrefixMatches` witnesses -/

def cand4Net24 : Ip4Candidate :=
  { address := 0xc000020a#32, prefixLen := 24 } -- 192.0.2.10/24
def cand4Net16 : Ip4Candidate :=
  { address := 0xc000090a#32, prefixLen := 16 } -- 192.0.9.10/16
def cand4OtherNet : Ip4Candidate :=
  { address := 0xc633640a#32, prefixLen := 24 } -- 198.51.100.10/24
def dst4Same24 : BitVec 32 := 0xc0000263#32 -- 192.0.2.99
def dst4OffLink : BitVec 32 := 0xcb007101#32 -- 203.0.113.1

/-- Positive witness: `192.0.2.10/24` matches destination `192.0.2.99`. -/
theorem ip4PrefixMatches_pos_matching_24 :
    ip4PrefixMatches dst4Same24 cand4Net24 := by
  unfold ip4PrefixMatches validUnicast4 cand4Net24 dst4Same24 cidrMask4
  decide

/-- Negative witness: `192.0.2.10/24` does not match destination `203.0.113.1`. -/
theorem ip4PrefixMatches_neg_different_subnet :
    ¬ ip4PrefixMatches dst4OffLink cand4Net24 := by
  unfold ip4PrefixMatches validUnicast4 cand4Net24 dst4OffLink cidrMask4
  decide

/-! ### 15. `SourceSelect4` witnesses -/

/-- Positive witness: exact address match wins in `SourceSelect4`. -/
theorem sourceSelect4_pos_exact_match :
    SourceSelect4 [cand4OtherNet, cand4Net24] cand4Net24.address (some cand4Net24.address) := by
  refine ⟨⟨cand4Net24, by simp, by unfold validUnicast4 cand4Net24; decide, rfl⟩,
    fun _ => rfl,
    fun hno _ => False.elim (hno ⟨cand4Net24, by simp, by unfold validUnicast4 cand4Net24; decide, rfl⟩)⟩

/-- Positive witness: longest connected prefix (`/24`) beats `/16` and unrelated subnet. -/
theorem sourceSelect4_pos_longest_prefix_wins :
    SourceSelect4 [cand4OtherNet, cand4Net16, cand4Net24] dst4Same24 (some cand4Net24.address) := by
  refine ⟨⟨cand4Net24, by simp, by unfold validUnicast4 cand4Net24; decide, rfl⟩,
    ?_, ?_⟩
  · rintro ⟨c, hc, _, heq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact absurd heq (by decide)
  · intro _ _
    refine ⟨cand4Net24, by simp, ip4PrefixMatches_pos_matching_24, rfl, ?_⟩
    intro c hc _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide

/-- Negative witness: non-matching subnet candidate is rejected when a matching prefix exists. -/
theorem sourceSelect4_neg_other_subnet_rejected :
    ¬ SourceSelect4 [cand4OtherNet, cand4Net24] dst4Same24 (some cand4OtherNet.address) := by
  rintro ⟨_, _, hpref⟩
  have hnoExact : ¬ ∃ c ∈ [cand4OtherNet, cand4Net24], validUnicast4 c.address ∧ c.address = dst4Same24 := by
    rintro ⟨c, hc, _, heq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact absurd heq (by decide)
  have hex : ∃ c ∈ [cand4OtherNet, cand4Net24], ip4PrefixMatches dst4Same24 c :=
    ⟨cand4Net24, by simp, ip4PrefixMatches_pos_matching_24⟩
  rcases hpref hnoExact hex with ⟨s, hs, hsm, hsaddr, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact absurd hsm (by unfold ip4PrefixMatches validUnicast4 cand4OtherNet dst4Same24 cidrMask4; decide)
  · exact absurd hsaddr (by decide)

/-- Positive witness: falls back to first valid unicast candidate when no prefix matches. -/
theorem sourceSelect4_pos_fallback_first_valid :
    SourceSelect4 [cand4OtherNet, cand4Net24] dst4OffLink (some cand4OtherNet.address) := by
  refine ⟨⟨cand4OtherNet, by simp, by unfold validUnicast4 cand4OtherNet; decide, rfl⟩,
    ?_, ?_⟩
  · rintro ⟨c, hc, _, heq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact absurd heq (by decide)
  · intro _ ⟨c, hc, hcm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd hcm (by unfold ip4PrefixMatches validUnicast4 cand4OtherNet dst4OffLink cidrMask4; decide)
    · exact absurd hcm ip4PrefixMatches_neg_different_subnet

end Witnesses

end FictionetSpec.Ip
