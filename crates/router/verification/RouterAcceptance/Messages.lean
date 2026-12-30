import RouterAcceptance.Neighbors
import Ip.Spec
import Link.Spec.Wire.NoVlan

/-! # The router's own messages about a packet

Every octet of such a message is fixed by the packet it is about, a fact of its type, and an own address the
router sends it from. There is no room for the octets of another packet. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept

variable {R : Type} (v : View R)

/-! ## When one may go -/

/-- An error may go about the packet `p`, by the rule of hosts: not about an ICMP error or a later fragment, and only
from one machine to one machine (RFC 1812 section 4.3.2.7, RFC 1122 section 3.2.2, RFC 4443 section 2.4 (e)). None goes
to an IPv4 link-local address (RFC 3927 section 7). The broadcast addresses are those of the router's networks, and
an anycast address counts as one machine's. -/
def View.MayReport (p : Octets) : Prop :=
  ¬ (IsV4 p ∧ LinkLocal (source p)) ∧ ∀ host : FictionetSpec.Ip.Host.HostConfig,
    (∀ a : Octets, host.broadcast4 (spec a) = true → v.BroadcastAnywhere a) → (∀ a, host.anycast6 a = false) →
    if IsV4 p then FictionetSpec.Ip.Host.mayReport4 host (spec p) .unicast = true
    else FictionetSpec.Ip.Host.mayReport6 host (spec p) p.length false false = true

/-- An error or a Redirect may go about `k` now: `k` is no message of the router's, and it allows one, as did all it was
before. At most ten go about the packets of one port, or of the `Net`, at once, and then ten a second (RFC 4443 section
2.4 (f), RFC 1812 section 4.3.2.8): the rate of hosts, in tenths of a second. -/
structure View.MayTell (k : Kept) : Prop where
  first : k.made = false
  before : ¬ k.silent
  now : v.MayReport k.octets
  rate : ∀ times : List Nat, (times.map (k.source, ·)).Sublist (v.told ++ [(k.source, v.ms)]) →
    FictionetSpec.Ip.Icmp6RateLimited 9 1 (times.map (· / 100))

/-! ## The errors -/

/-- No hop is found for `k`. -/
def View.Lost (k : Kept) : Prop := k.stage = .seen ∧ ∀ a hop, v.Next k a → ¬ v.Way k.source k.made a hop

/-- `k` may leave by the port `p`, whose link takes packets of `mtu` octets. -/
def View.GoesBy (k : Kept) (p : Nat) (mtu : Nat) : Prop :=
  ∃ stop found hop a set m, k.stage = .goes stop found hop ∧ Out hop p a ∧ v.At p set ∧ set.device.ip_mtu = ok m ∧
    m.val = mtu

/-- The next hop of a packet that waits: the port and the address its link asks for. -/
def neighbor : Hop → List (Nat × Octets)
  | .Host => []
  | .Port p ip => [(p.val, octetsOf ip)]

/-- `k` waits for a lookup of the next hop `a`. -/
def Kept.Asked (k : Kept) (a : Nat × Octets) : Prop :=
  ∃ stop found hop gone, k.stage = .waits stop found hop gone true ∧ a ∈ neighbor hop

/-- The lookup that `k` waits for has no question left, and the last one went at least a second ago (RFC 1122 section
2.3.2.1, RFC 4861 section 7.2.2). -/
def View.Unanswered (k : Kept) : Prop := ∃ l ∈ v.lookups, k.Asked l.hop ∧ l.left = 0 ∧ l.last + 1000 ≤ v.ms

/-- The IPv6 lookup that `k` waits for cannot send a solicitation because its port has no usable IPv6 address:
either no IPv6 address is set on the port or every IPv6 address set on it failed Duplicate Address Detection while
under test (ending the lookup at once), or every remaining non-failed IPv6 address on the port is still under test
(`v.underTest`) and three `RetransTimer`s (3000 ms) have passed since the last solicitation or the start of the
lookup. -/
def View.NoSource6 (k : Kept) : Prop :=
  ∃ l ∈ v.lookups, k.Asked l.hop ∧ l.hop.2.length = 16 ∧
    ((∀ own ∈ v.own l.hop.1, own.length = 16 → (l.hop.1, own) ∈ v.failed) ∨
     (l.last + 3000 ≤ v.ms ∧
      ∀ own ∈ v.own l.hop.1, own.length = 16 → (l.hop.1, own) ∈ v.failed ∨ v.underTest l.hop.1 own = true))

/-- The type, the code and the four octets after the checksum of an ICMP error about `k`, with the fact that
lets the router send it (RFC 792, RFC 1191 section 4, RFC 1812 section 5.2.7). -/
inductive View.Error4 (k : Kept) : Nat → Nat → Octets → Prop where
  | noRoute (lost : v.Lost k) : View.Error4 k 3 0 (Wire.beBytes 4 0)
  | noAnswer (asked : v.Unanswered k) : View.Error4 k 3 1 (Wire.beBytes 4 0)
  | tooBig {p mtu : Nat} (goes : v.GoesBy k p mtu) (big : mtu < k.octets.length)
      (whole : pair k.octets 6 / 0x4000 % 2 = 1) : View.Error4 k 3 4 (Wire.beBytes 4 (min mtu 0xffff))
  /-- Its source route goes on to `a`, where no hop leads; or it is a strict one, and `a` is no neighbor. -/
  | routeFailed {a : Octets} (seen : k.stage = .seen) (next : v.Next k a) (goesOn : a ≠ destination k.octets)
      (fails : (∀ hop, ¬ v.Way k.source k.made a hop) ∨
        (HasRoute k.octets 137 ∧ ∃ p hop b, v.Way k.source k.made a hop ∧ Out hop p b ∧ b ≠ a)) :
      View.Error4 k 3 5 (Wire.beBytes 4 0)
  | rejected (refused : k.stage = .rejected) : View.Error4 k 3 13 (Wire.beBytes 4 0)
  | outOfHops {p mtu : Nat} (goes : v.GoesBy k p mtu) (last : byte k.octets 8 ≤ 1) :
      View.Error4 k 11 0 (Wire.beBytes 4 0)
  /-- It has a strict source route, but its destination is another machine than this router. -/
  | offRoute (seen : k.stage = .seen) (passes : k.Passes) (strict : HasRoute k.octets 137)
      (other : ¬ v.Mine k.source (destination k.octets)) : View.Error4 k 12 0 [16#u8, 0#u8, 0#u8, 0#u8]
  /-- Its options are wrong at the octet `i`. -/
  | wrongOption {i : Nat} (seen : k.stage = .seen) (wrong : WrongAt k.octets i) :
      View.Error4 k 12 0 [Wire.byte i, 0#u8, 0#u8, 0#u8]

/-- The same of an ICMPv6 error (RFC 4443 section 3). A link of less than 1280 octets has no IPv6 (RFC 8200
section 5). -/
inductive View.Error6 (k : Kept) : Nat → Nat → Octets → Prop where
  | noRoute (lost : v.Lost k) : View.Error6 k 1 0 (Wire.beBytes 4 0)
  | noLink {p mtu : Nat} (goes : v.GoesBy k p mtu) (small : mtu < 1280) : View.Error6 k 1 0 (Wire.beBytes 4 0)
  | rejected (refused : k.stage = .rejected) : View.Error6 k 1 1 (Wire.beBytes 4 0)
  | staysOnLink {p mtu : Nat} (goes : v.GoesBy k p mtu) (link : LinkLocal (source k.octets)) :
      View.Error6 k 1 2 (Wire.beBytes 4 0)
  | noAnswer (asked : v.Unanswered k) : View.Error6 k 1 3 (Wire.beBytes 4 0)
  | noSource (asked : v.NoSource6 k) : View.Error6 k 1 3 (Wire.beBytes 4 0)
  | tooBig {p mtu : Nat} (goes : v.GoesBy k p mtu) (big : mtu < k.octets.length) :
      View.Error6 k 2 0 (Wire.beBytes 4 mtu)
  | outOfHops {p mtu : Nat} (goes : v.GoesBy k p mtu) (last : byte k.octets 7 ≤ 1) :
      View.Error6 k 3 0 (Wire.beBytes 4 0)

/-- An IPv4 packet that the router writes, with the ICMP message `message`: of twenty octets of header, whose checksum
holds, and with the next Identification. -/
def View.Packet4 (tos : Nat) (me dest message out : Octets) : Prop :=
  ∃ sum header, sum.length = 2 ∧ Holds header ∧ out = header ++ message ∧
    header = [0x45#u8, Wire.byte tos] ++ Wire.beBytes 2 (20 + message.length) ++ Wire.beBytes 2 (v.numbered + 1) ++
      [0#u8, 0#u8, 64#u8, 1#u8] ++ sum ++ me ++ dest

/-- The header of an IPv6 packet that the router writes, over an ICMPv6 message of `size` octets, with the traffic class
`tos`. -/
def header6 (tos size hops : Nat) (me dest : Octets) : Octets :=
  Wire.beBytes 2 (0x6000 + tos * 16) ++ [0#u8, 0#u8] ++ Wire.beBytes 2 size ++ [58#u8, Wire.byte hops] ++ me ++ dest

/-- What the checksum of an ICMPv6 message covers before the message (RFC 8200 section 8.1). -/
def pseudo (size : Nat) (me dest : Octets) : Octets := me ++ dest ++ Wire.beBytes 4 size ++ Wire.beBytes 4 58

/-- Scans Neighbor Discovery options after the 24-octet NS/NA header (RFC 4861 sections 7.1.1 and 7.1.2): returns
`none` if any option has length 0 or is cut short, and otherwise `some (nonce, hasSlla)` where `nonce` is the
six-octet nonzero body of the first Nonce option (type 14, length 1; RFC 7527 section 4.1) and `hasSlla` records
whether a Source Link-Layer Address option (type 1) appeared. -/
def ndOptions (opts : Octets) (seenNonce : Bool := false) (found : Option Octets := none)
    (hasSlla : Bool := false) : Option (Option Octets × Bool) :=
  match opts with
  | [] => some (found, hasSlla)
  | [_] => none
  | kind :: len :: rest =>
    if h0 : len.val == 0 then none
    else
      let total := len.val * 8
      if total ≤ rest.length + 2 then
        let optBody := rest.take (total - 2)
        let next := rest.drop (total - 2)
        let slla := hasSlla || kind.val == 1
        if !seenNonce && kind.val == 14 then
          let nonce := if len.val == 1 && optBody != List.replicate 6 0#u8 then some optBody else none
          ndOptions next true nonce slla
        else
          ndOptions next seenNonce found slla
      else none
termination_by opts.length
decreasing_by
  all_goals
    simp only [List.length_drop, List.length_cons]
    have : len.val ≠ 0 := by simpa using h0
    omega

/-- Decodes the ICMPv6 Neighbor Discovery message in Ethernet frame `f` when its IPv6 header, Hop Limit 255,
payload length, extension header chain, ICMPv6 code 0, ICMPv6 checksum (RFC 4861 sections 7.1.1 and 7.1.2), and
option framing are all valid. Returns `(type, flags, src, dst, target, nonce, hasSlla)`. -/
def ndMessage (f : Octets) : Option (Nat × Nat × Octets × Octets × Octets × Option Octets × Bool) :=
  match Link.Eth.carried (spec f) with
  | some (0x86dd, raw) =>
    if 40 ≤ raw.length && (raw.getD 0 0).toNat / 16 == 6 && raw.getD 7 0 == 255 then
      let size := (raw.getD 4 0).toNat * 256 + (raw.getD 5 0).toNat
      if 40 + size ≤ raw.length then
        let pktSpec := raw.take (40 + size)
        match FictionetSpec.Ip.chainUpperBy true (pktSpec.getD 6 0).toNat 40 (pktSpec.drop 40) with
        | some (58, start) =>
          let pkt := pktSpec.map fun b => Wire.byte b.toNat
          let icmp := pkt.drop start
          let src := part pkt 8 16
          let dst := part pkt 24 16
          if 24 ≤ icmp.length && byte icmp 1 == 0 &&
              Wire.onesSum (pseudo icmp.length src dst ++ icmp) == 65535 then
            match ndOptions (icmp.drop 24) with
            | some (nonce, hasSlla) => some (byte icmp 0, byte icmp 4, src, dst, part icmp 8 16, nonce, hasSlla)
            | none => none
          else none
        | _ => none
      else none
    else none
  | _ => none

/-- The six-octet nonzero Nonce option carried by a valid Neighbor Discovery frame, if any (RFC 7527 section 4.1). -/
def probeNonce (f : Octets) : Option Octets :=
  match ndMessage f with
  | some (_, _, _, _, _, nonce, _) => nonce
  | none => none

/-- Whether the Ethernet frame `f` received on port `p` carries a valid Duplicate Address Detection conflict for
the IPv6 address `a`: either a valid Neighbor Solicitation from the unspecified address to a solicited-node
multicast address without a Source Link-Layer Address option (RFC 4861 section 7.1.1, RFC 4862 section 5.4.3)
that does not echo a nonzero nonce sent by this port's own probe for `a` (RFC 7527 section 4.2), or a valid
Neighbor Advertisement targeting `a` with the Solicited flag clear if sent to a multicast destination (RFC 4861
section 7.1.2, RFC 4862 section 5.4.4). -/
def View.conflicts (p : Nat) (f a : Octets) : Bool :=
  if a.length != 16 then false else
  match ndMessage f with
  | some (kind, flags, src, dst, target, nonce, hasSlla) =>
    target == a &&
      ((kind == 135 && src == Wire.beBytes 16 0 && !hasSlla &&
         part dst 0 13 == [0xff#u8, 2#u8] ++ List.replicate 9 0#u8 ++ [1#u8, 0xff#u8] &&
         !(match nonce with
           | some n => v.tested.any fun t => t.1 == p && t.2.1 == a && t.2.2.2 == some n
           | none => false)) ||
       (kind == 136 && (byte dst 0 != 0xff || flags / 64 % 2 == 0)))
  | none => false

/-- The ICMP message of these fields, with its checksum. -/
def Icmp (six : Bool) (type code : Nat) (rest data me dest message : Octets) : Prop :=
  ∃ sum, sum.length = 2 ∧ message = [Wire.byte type, Wire.byte code] ++ sum ++ rest ++ data ∧
    Holds (if six then pseudo message.length me dest ++ message else message)

/-- The router may send an address of its own, of `to`'s family. -/
def View.Own (me dest : Octets) : Prop := me.length = dest.length ∧ ∃ p n, v.Has p me n

/-- The type of service of an IPv4 error about `k`: its own, at the precedence of network control (RFC 1812 section
4.3.2.5). -/
def tos (k : Kept) : Nat := byte k.octets 1 % 32 / 2 * 2 + 192

/-- `out` is an error about `k`, to its source: it quotes the first octets of `k`, up to 576 octets of IPv4 or
1280 of IPv6 (RFC 1812 section 4.3.2.3, RFC 4443 section 2.4 (c)). -/
def View.TellsError (k : Kept) (out : Octets) : Prop :=
  let dest := source k.octets
  ∃ me type code rest quote message, v.Own me dest ∧ quote <+: k.octets ∧
    if IsV4 k.octets then
      v.Error4 k type code rest ∧ Icmp false type code rest quote me dest message ∧ out.length ≤ 576 ∧
        v.Packet4 (tos k) me dest message out
    else
      v.Error6 k type code rest ∧ Icmp true type code rest quote me dest message ∧ out.length ≤ 1280 ∧
        out = header6 0 message.length 64 me dest ++ message

/-- `out` is a Redirect about `k`, to its source: `k` goes by the port it came in at, and its next hop there is the
better first hop (RFC 792, RFC 4861 section 4.5). For IPv6 it may say the hardware address of that hop. -/
def View.TellsRedirect (k : Kept) (hop : Hop) (out : Octets) : Prop :=
  let dest := source k.octets
  ∃ me port better link quote message, v.Own me dest ∧ quote <+: k.octets ∧
    k.source = .Port port ∧ Out hop port.val better ∧ better.length = dest.length ∧
    if IsV4 k.octets then
      Icmp false 5 1 better quote me dest message ∧ out.length ≤ 576 ∧ v.Packet4 (tos k) me dest message out
    else
      LinkLocal me ∧ (link = [] ∨ ∃ mac, v.Reaches port.val better mac ∧ link = [2#u8, 1#u8] ++ mac) ∧
        Icmp true 137 0 (Wire.beBytes 4 0) (better ++ destination k.octets ++ link ++
          [4#u8, Wire.byte (quote.length / 8 + 1)] ++ Wire.beBytes 6 0 ++ quote) me dest message ∧
        out.length ≤ 1280 ∧ out = header6 0 message.length 255 me dest ++ message

/-- `me` answers the echo request `k`: the own address it was for, or an own one of the port it came in at when it was
for an anycast address of the router or a group of all routers (RFC 4443 section 4.2). -/
inductive View.AnswersEcho (k : Kept) : Octets → Prop where
  | itself {p n : Nat} (own : v.Has p (destination k.octets) n) : View.AnswersEcho k (destination k.octets)
  | ofMany {p : Nat} {me : Octets} (other : ∀ p n, ¬ v.Has p (destination k.octets) n)
      (many : v.Mine k.source (destination k.octets) ∨ GroupOfRouters (destination k.octets)) (mine : me ∈ v.own p)
      (came : ∀ port, k.source = .Port port → port.val = p) : View.AnswersEcho k me

/-- `out` is the echo reply to `k`, an echo request: the identifier, the number and the data stay (RFC 792, RFC 4443
section 4.2), and the type of service. -/
def View.Replies (k : Kept) (out : Octets) : Prop :=
  let dest := source k.octets
  ∃ me message, v.AnswersEcho k me ∧ me.length = dest.length ∧
    if IsV4 k.octets then
      headerLength k.octets = 20 ∧ byte k.octets 9 = 1 ∧ byte k.octets 20 = 8 ∧
        Icmp false 0 0 (part k.octets 24 4) (k.octets.drop 28) me dest message ∧
        v.Packet4 (byte k.octets 1) me dest message out
    else
      byte k.octets 6 = 58 ∧ byte k.octets 40 = 128 ∧
        Icmp true 129 0 (part k.octets 44 4) (k.octets.drop 48) me dest message ∧
        out = header6 (pair k.octets 0 / 16 % 256) message.length 64 me dest ++ message

end RouterAccept
