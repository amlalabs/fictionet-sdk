import StackProofs.Acceptance.Sent

/-! # An ARP lookup asks again, and ends

RFC 826 has no timer, and RFC 1122 2.3.2.1 only says how often a host may ask at most. So no RFC refuses a host that asks once
for the link address of a next hop and then waits for ever, with the packet for it. The rule here is that of Linux: three
requests a second apart, and a second after the third the failure is told (`neigh_timer_handler`, net/core/neighbour.c;
`NEIGH_VAR_MCAST_PROBES` and `NEIGH_VAR_RETRANS_TIME`, net/ipv4/arp.c, v6.12). It is also the rule of IPv6: MAX_MULTICAST_SOLICIT
solicitations, RetransTimer apart (RFC 4861 7.2.2 and 10), which `NdLate` has. -/

set_option autoImplicit false

namespace StackAccept

/-- The lookup of an IPv4 next hop is open at `now` (`requests4`), and its last request is a second old, or it has made more than three.
A request makes the last one new, and the failure, once told, ends the lookup. So does an answer. A host without an IPv4 address
can ask for nothing. -/
def ArpLate (q : _root_.Link.Calls.State) (now : Nat) : Prop :=
  q.addrs4 ≠ [] ∧ ∃ hop, hop.length = 4 ∧ requests4 q hop ≠ [] ∧
    (3 < tries q hop ∨ ∀ x ∈ requests4 q hop, x.2 + 1000 ≤ now)

end StackAccept
