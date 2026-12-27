import RfcRefines
import Ip.Facts.Transport
import Ip.Facts.HostPaths

/-! # The IPv4 path MTU cache of a whole host

The estimates a host keeps for its IPv4 destinations (`Pmtu4Cache`), what an ICMP message changes in them, and the
size limit of a send they give. The state is in `RfcFormIpHost/State.lean`. -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- The IPv4 path cache's configured buckets, their destination tags, and
when each bucket's estimate last got a Datagram Too Big (RFC 1191 3: no
increase "less than 5 minutes after a Datagram Too Big message has been
received for the given destination"). -/
structure Pmtu4Cache where
  count : Nat
  entry : Nat → Option (BitVec 32 × Nat)
  tooBigAt : Nat → Option Nat := fun _ => none
  floorHeldAt : Nat → Bool := fun _ => false

/-- A cache that has no learned path MTUs yet. -/
def Pmtu4Cache.empty (count : Nat) : Pmtu4Cache := { count, entry := fun _ => none }

/-- The bucket selected by an IPv4 destination. -/
def Pmtu4Cache.slot (cache : Pmtu4Cache) (destination : BitVec 32) : Nat :=
  destination.toNat % cache.count

/-- Use a cached MTU only for the destination that occupies the bucket. -/
def Pmtu4Cache.limit (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32) : Nat :=
  if cache.count = 0 then link else
    match cache.entry (cache.slot destination) with
    | some (tag, mtu) => if tag = destination then min link mtu else link
    | none => link

/-- The floor lock belongs to the destination currently occupying the selected bucket. -/
def Pmtu4Cache.floorHeld (cache : Pmtu4Cache) (destination : BitVec 32) : Bool :=
  let i := cache.slot destination
  decide (cache.count ≠ 0) && (cache.entry i).any (fun e => e.1 == destination) && cache.floorHeldAt i

/-- The value installed by a low report is capped by the current estimate. -/
def Pmtu4Cache.candidate (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32)
    (mtu : Nat) : Nat :=
  if mtu < 552 then min (cache.limit link destination) 552 else mtu

/-- Install an estimate or lock the current estimate. An equal report does not clear a lock. -/
def Pmtu4Cache.lower (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32)
    (mtu : Nat) : Pmtu4Cache :=
  let current := cache.limit link destination
  let candidate := cache.candidate link destination mtu
  if cache.count ≠ 0 ∧ (candidate < current ∨ (candidate = current ∧ mtu < 552)) then
    { cache with
      entry := fun i => if i = cache.slot destination then some (destination, candidate) else cache.entry i
      floorHeldAt := fun i => if i = cache.slot destination then decide (mtu < 552) else cache.floorHeldAt i }
  else cache

/-- The abstract key for an IPv6 PMTU bucket. -/
def pmtuSlotKey6 (slot : Nat) : PathKey :=
  ⟨true, [], if slot < 256 then [UInt8.ofNat slot] else natBytes 16 slot, 0⟩

/-- The IPv6 path key selected by the cache's configured bucket count. -/
def pmtuPath6For (count : Nat) (k : PathKey) : PathKey :=
  pmtuSlotKey6 (beNat k.destination 0 16 % count)

/-- Learn from the parsed fields of a validated Fragmentation Needed quote
(RFC 1191 sections 3 and 5). A zero report uses the first plateau below the
corrected quoted length and replaces the slot only when that estimate is lower. -/
def Pmtu4Cache.learn (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32)
    (reported total header : Nat) : Pmtu4Cache :=
  if total ≤ 68 ∨ total ≤ header then cache
  else if reported = 0 then
    let corrected := if cache.limit link destination ≤ total then total - header else total
    let mtu := ([32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296].find?
      (fun p => p < corrected)).getD 68
    cache.lower link destination mtu
  else if reported < total then cache.lower link destination (max 68 reported) else cache

/-- The MTU a validated Fragmentation Needed quote names for its destination
(RFC 1191 5, 7), as `learn` reads it: the Next-Hop MTU, at least 68, when
below the quoted Total Length; from a router that reports none, the first
plateau below the corrected quoted length; nothing from a quote with no
data or a report not below the quoted length. -/
def Pmtu4Cache.named (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32)
    (reported total header : Nat) : Option Nat :=
  if total ≤ 68 ∨ total ≤ header then none
  else if reported = 0 then
    let corrected := if cache.limit link destination ≤ total then total - header else total
    some (([32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296].find?
      (fun p => p < corrected)).getD 68)
  else if reported < total then some (max 68 reported) else none

/-- A report reaches the current estimate unless it would clear a held floor at the same value. -/
def Pmtu4Cache.reaches (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32) (mtu : Nat) : Bool :=
  let candidate := cache.candidate link destination mtu
  let current := cache.limit link destination
  decide (candidate ≤ current) && !(decide (552 ≤ mtu ∧ candidate = current) && cache.floorHeld destination)

/-- `learn` at `now`, keeping when the destination's estimate was last affected by a
Datagram Too Big, including an equal report consistent with the current floor lock. -/
def Pmtu4Cache.learnAt (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32)
    (reported total header now : Nat) : Pmtu4Cache :=
  let learned := cache.learn link destination reported total header
  let named := cache.named link destination reported total header
  let at_ := fun i =>
    if cache.count ≠ 0 ∧ i = cache.slot destination ∧
        (learned.entry i).any (fun e => e.1 == destination) = true ∧
          named.any (cache.reaches link destination) = true
    then some now else cache.tooBigAt i
  { learned with tooBigAt := at_ }

/-- The cache with the buckets `keep` rejects emptied: those estimates are
forgotten, and their destinations are back at the link's MTU (RFC 1191 6.3). -/
def Pmtu4Cache.keep (cache : Pmtu4Cache) (keep : Nat → Bool) : Pmtu4Cache :=
  { cache with
    entry := fun i => if keep i then cache.entry i else none
    floorHeldAt := fun i => keep i && cache.floorHeldAt i }

/-- Apply the IPv4 maximum-size rule with the learned ceiling for this query.
The configuration used by other steps is unchanged. -/
def MaxSizesWithPmtu4 (cfg : HostConfig) (paths : HostPaths) (cache : Pmtu4Cache)
    (k : PathKey) (mmsR mmsS : Nat) : Prop :=
  MaxSizes4 { cfg with mtu4 := cache.limit (paths.sendLimit cfg k) (addr4 k.destination),
                       discover4 := false } paths k false mmsR mmsS

/-- Send admission uses the observed IPv4 PMTU when the host does not probe. -/
def sendLimit4 (cfg : HostConfig) (paths : HostPaths) (cache : Pmtu4Cache) (req : Send) : Nat :=
  let limit := paths.sendLimit cfg (sendKey req)
  if cfg.discover4 then limit else cache.limit limit (addr4 req.destination)

/-- Admission uses the size at the header check. At emission, an expired
IPv4 estimate may be forgotten under the same timer rule as `Aged`.
A refusal emits no header and uses the ordinary refusal rule. -/
def SendAtCachedLimit4 (cfg : HostConfig) (paths : HostPaths) (cache : Pmtu4Cache)
    (now clockMs : Nat) (req : Send) (r : Ipv4SendResult) (paths' : HostPaths) : Prop :=
  let mtu := sendLimit4 cfg paths cache req
  match r with
  | .sent hop wire =>
    ∃ keep4, (∀ i, keep4 i = false → (cache.entry i).isSome = true →
        Ipv4PmtuIncreaseAllowed now (cache.tooBigAt i) none) ∧
      Ipv4SendAtLimit cfg paths now clockMs req mtu
        ((cache.keep keep4).floorHeld (addr4 req.destination)) (.sent hop wire) paths'
  | other => Ipv4SendAtLimit cfg paths now clockMs req mtu
      (paths.floorHeld (sendKey req)) other paths'

/-- A verified Fragmentation Needed quote can update the path to the
quoted destination. Other ICMP messages leave the transport size cache alone. -/
def Pmtu4Cache.observeIcmp (cache : Pmtu4Cache) (cfg : HostConfig) (now : Nat)
    (packet : List UInt8) (link : StackBoundary.LinkCast) : Pmtu4Cache :=
  let recipient := destination4 packet
  let message := payload4 packet
  let quote := message.drop 8
  let remote := addr4 (destination4 quote)
  if cfg.local4 recipient = true ∧ link ≠ .broadcast ∧
      Wire.onesSum (FictionetSpec.Ip.toWire message) = 65535 ∧
      FictionetSpec.Ip.icmpType message = 3 ∧ FictionetSpec.Ip.icmpCode message = 4 ∧
      (quotedProtocol4 quote).isSome = true ∧ source4 quote = recipient ∧
      remote.toNat / 2 ^ 24 ≠ 0 ∧ remote.toNat / 2 ^ 24 ≠ 127 ∧ remote.toNat / 2 ^ 28 < 14 then
    cache.learnAt cfg.mtu4 remote (FictionetSpec.Ip.be16 message 6)
      (FictionetSpec.Ip.v4TotalLength quote) (FictionetSpec.Ip.v4HeaderLen quote) now
  else cache

end FictionetSpec.Ip.Host.Whole
