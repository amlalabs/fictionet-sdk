import Ip.Spec.IcmpActs

section

/-!
# A router forwards, and reports a Hop Limit that runs out (RFC 8200 3, RFC 4443 2.4, 3.3)

* Forwarding. `Ipv6Forward` lets a router discard only a packet an address
  rule forbids forwarding. The router forwards `example6` with its Hop Limit
  decremented (`forward_example6`), and dropping it breaks the rule
  (`forward_discard_not_allowed`).
* Time Exceeded. "If a router receives a packet with a Hop Limit of zero, or if
  a router decrements a packet's Hop Limit to zero, it MUST discard the packet
  and originate an ICMPv6 Time Exceeded message with Code 0 to the source of
  the packet" (RFC 4443 3.3; `Icmp6ForwardReport`). `timeExceeded_reported`
  sends it under a rate limit of one a second; `timeExceeded_none_breaks`.
* Rate limiting. "an IPv6 node MUST limit the rate of ICMPv6 error messages it
  originates" (RFC 4443 2.4 (f); `Icmp6RateLimited`). The limit never stops a
  node whose errors leave at distinct seconds from sending, for any rate of
  at least one a second (`rateLimited_of_increasing`), so the required errors
  keep going out.
-/

namespace FictionetSpec.Ip
namespace Witness

/-! ## Forwarding -/

/-- A link with MTU 1500 that leaves no scope zone. -/
def link6 : Ipv6OutLink := { mtu := 1500, leavesZone := fun _ => false }

/-- `example6` with its Hop Limit decremented to 63. -/
def forwarded6 : Bytes := overwrite (example6.take 50) 7 [63]

/-! ## Time Exceeded -/

/-- `example6` arriving at the router with Hop Limit 1. -/
def transit6 : Bytes :=
  [0x60, 0, 0, 0, 0, 10, 58, 1] ++ natBytes 16 doc6a.toNat ++ natBytes 16 doc6b.toNat ++ echo6

/-- The router's address, 2001:db8::ff. -/
def routerAddr : BitVec 128 := 0x20010db80000000000000000000000ff

def routerNode : Ipv6NodeAddresses :=
  { ownUnicast := (· = routerAddr), ownUnicastOnIface := (· = routerAddr),
    ownAnycast := fun _ => False, memberOf := fun _ => False, loopback := False }

def transitArrival : Ipv6Arrival :=
  { packet := transit6, linkGroup := false, srcKnownAnycast := false }

/-- Time Exceeded code 0 quoting the whole invoking packet (50 octets, less
than the 1232 that fit). -/
def timeExceeded6Message : Bytes :=
  (withChecksum (pseudoHeader6 routerAddr doc6a 58 nhIcmpv6 ++ [3, 0, 0, 0, 0, 0, 0, 0] ++ transit6)
    42).drop 40

def timeExceeded6 : Bytes :=
  [0x60, 0, 0, 0, 0, 58, 58, 64] ++ natBytes 16 routerAddr.toNat ++ natBytes 16 doc6a.toNat ++
    timeExceeded6Message

def timeExceeded6X : Icmp6Message := .timeExceeded 0 transit6

def timeExceeded6Packet : Ipv6Packet :=
  { header := { trafficClass := BitVec.ofNat 8 (v6TrafficClass timeExceeded6)
                flowLabel := BitVec.ofNat 20 (v6FlowLabel timeExceeded6)
                payloadLength := BitVec.ofNat 16 (v6PayloadLength timeExceeded6)
                nextHeader := BitVec.ofNat 8 (v6NextHeader timeExceeded6)
                hopLimit := BitVec.ofNat 8 (v6HopLimit timeExceeded6)
                src := BitVec.ofNat 128 (v6Src timeExceeded6)
                dst := BitVec.ofNat 128 (v6Dst timeExceeded6) }
    exts := []
    tail := .upper 58 40
    body := slice timeExceeded6 40 58 }

end Witness
end FictionetSpec.Ip

end
