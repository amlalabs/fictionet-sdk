module
public import AddressesRoutes
@[expose] public section

/-!
# Address withdrawal across layers

| Source | Requirement | Definition |
|---|---|---|
| RFC 2131 4.4.5 | At lease expiry the client MUST immediately stop any other network processing | the view rule below |
| RFC 2131 4.4.5 | A client given a new address MUST NOT continue using the previous one | the view rule below |
| RFC 2131 4.4.6 | The client sends DHCPRELEASE when it no longer needs the address | the drain rule below |
| RFC 1122 3.2.1.3, 4.1.3.6 | The source of every sent datagram MUST be one of the host's own addresses | `withdrawn_source_refused4` |

## INTERFACE

An address owner (a DHCP client, or static configuration) has a current
view: the list of addresses it lets the host use now. The view is a
projection of the owner's state, so it changes in the call that changes the
state. It is not an entry in the owner's output queue; notices in that
queue are reports for users, and a delayed reader of them delays nothing.

After each owner call the host and IP composition sets every consumer's
address list to the owner's view, before any later send is admitted or
transmitted, including sends already queued under the host's control.
The consumers are IP's own addresses (`Host4.own`) and each transport's
host view (one trusted configuration step per change). An address the new
view no longer lists then fails RFC 1122's own-source rule
(`withdrawn_source_refused4`): a queued datagram from it is refused at the
transmission boundary, and a later lookup sees only the listed addresses.

A call that drains one owner output takes effect after that output has
reached the transmission boundary. This is how DHCPRELEASE leaves from
the address it releases: the owner keeps the address in its view while the
RELEASE waits in its queue, and drops it in the drain that hands the
RELEASE on.

What each consumer does with its other state (bindings, per-datagram
state) when an address it uses is withdrawn is that consumer's own rule.
-/

namespace AddressesRoutes

/-- RFC 1122 3.2.1.3, 4.1.3.6: an address outside the host's own list can
be a source only while initializing, and only in the this-network block.
So once withdrawn, an ordinary address is refused for every send. -/
theorem withdrawn_source_refused4 {host : Host4} {a : BitVec 32}
    (gone : a ∉ host.own) (ordinary : thisNetwork4 a = false)
    (initializing outside linkBroadcast : Bool) (destination : BitVec 32) :
    ¬ MaySend4 host initializing outside linkBroadcast a destination := by
  rintro ⟨(⟨own, _⟩ | ⟨_, net⟩), _⟩
  · exact gone (List.contains_iff_mem.mp own)
  · rw [ordinary] at net
    cases net

end AddressesRoutes
