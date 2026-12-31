import RouterAcceptance.Ways
import Link.Spec.Wire.NoVlan

/-! # The hardware address of a next hop

It is fixed by the address, or a frame that came in at the port said it (`View.Reaches`). -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterAccept

variable {R : Type} (v : View R)

def broadcast : Octets := List.replicate 6 0xff#u8

/-- An ARP packet for IPv4 on Ethernet: the operation, and the hardware and IP addresses of both ends. -/
def arp (op : Nat) (sha spa tha tpa : Octets) : Octets :=
  Wire.beBytes 2 1 ++ Wire.beBytes 2 0x0800 ++ [6#u8, 4#u8] ++ Wire.beBytes 2 op ++ sha ++ spa ++ tha ++ tpa

/-- The Ethernet frame `f` carries `data` with EtherType `type`, with no VLAN tag or a priority tag of VLAN number 0
(`Link.Eth.carried`). -/
def EthCarries (f : Octets) (type : Nat) (data : Octets) : Prop :=
  Link.Eth.carried (spec f) = some (type, spec data)

/-- The Ethernet frame `f` carries the ICMPv6 message `icmp`, after the headers `before`. -/
def Carries6 (f before icmp : Octets) : Prop := EthCarries f 0x86dd (before ++ icmp) ∧ 40 ≤ before.length

/-- The frame `f` says that `mac` is the hardware address of `a`: ARP of its sender, or Neighbor Discovery with
the address option of its sender or its target (RFC 826, RFC 4861 section 4.6.1). -/
def Claims (f a mac : Octets) : Prop :=
  (∃ op tha tpa rest, EthCarries f 0x0806 (arp op mac a tha tpa ++ rest)) ∨
    ∃ before icmp, Carries6 f before icmp ∧ 133 ≤ byte icmp 0 ∧ byte icmp 0 ≤ 137 ∧
      (a = part before 8 16 ∨ a = part icmp 8 16) ∧
      ∃ kind opts rest, (kind = 1#u8 ∨ kind = 2#u8) ∧ icmp.drop 8 = opts ++ [kind, 1#u8] ++ mac ++ rest

/-- The hardware address for the next hop `a` on the port `p`: of its group (RFC 1112 section 6.4, RFC 2464
section 7), of all for a broadcast (including the link-local broadcast 169.254.255.255, RFC 3927 section 2.6.2), or
the one a frame that came in there said is its. -/
def View.Reaches (p : Nat) (a mac : Octets) : Prop :=
  (Group a ∧ a.length = 4 ∧ byte a 0 / 16 = 14 ∧ mac = [1#u8, 0#u8, 0x5e#u8, Wire.byte (byte a 1 % 128)] ++ a.drop 2) ∨
    (Group a ∧ a.length = 16 ∧ mac = [0x33#u8, 0x33#u8] ++ a.drop 12) ∨
    ((v.Broadcast p a ∨ (a.length = 4 ∧ Group a ∧ byte a 0 = 255) ∨ a = [169#u8, 254#u8, 255#u8, 255#u8]) ∧
      mac = broadcast) ∨
    ∃ f, (p, f) ∈ v.heard ∧ Claims f a mac

end RouterAccept
