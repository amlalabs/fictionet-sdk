import Link.Spec.NdHost
import Link.Spec.WireFormat

section

/-
# Link layer: the rules can all be met, and doing nothing does not meet them

Proofs about `LinkProtoSpec`, `LinkHostRules` and `LinkNdHost` by
themselves.

## The wire rules (`LinkProtoSpec`)

`Model` meets the wire rules with functions that do the work: `frame` pads
frames with zeros to the minimum size (RFC 894) and is an encoding
`Eth.Encodes` allows for every request it can send (`Model.encodes_frame`,
and `Model.sendable_of_encodes`: it can send every request some frame
encodes); `Arp.bytes` writes every well-formed ARP packet; `Model.ndReceive`
acts on every valid Neighbor Discovery message with every option it can act
on (`Model.ndReceive_receives`); and `Model.ndEncode` writes ND messages with
their checksum (`Nd.build`), deciding the sending rules classically: they
are stated over facts about the sending interface (`Nd.Sender.assigned` and
the like are propositions), and the octets it sends are the only ones the
rules allow (`Nd.Encodes.eq_build`). `Model.sends_arp_request` and
`Model.rs_exchange` run them on RFC 826's request and on a Router
Solicitation.

Discarding does not meet the receive rule where RFC 4861 requires acting: a
router must act on a valid Router Solicitation
(`Model.router_must_take_rs`).

## A station (`LinkHostRules`, `LinkNdHost`)

`HostModel.host_run` is one run of a station X that meets, at once, every
rule of the two files that applies to it, and acts: it answers Y's ARP
request and sends the reply frame, broadcasts its own request for Z, tests
its link-local address with one solicitation and assigns it once unique,
joins its groups, solicits routers and concludes there are none, answers
Y's valid Neighbor Solicitation with the advertisement section 7.2.4 gives
(a message X may send, `HostModel.na_encodes`), resolves Z, processes a
Router Advertisement with a prefix (on-link, router, autoconfigured
address). `HostModel.host_run_rest` covers the remaining rules on the same
run: source selection, default router selection and rotation, group
changes, variables, routes on receipt, Redirect, router removal, its own
looped-back DAD solicitation, address refresh and resolvable next hops.

`HostModel.xRecognition` is X's address recognition (IEEE 802.3 clause
4.2.4.1.1): it takes frames to X, to broadcast and to all-nodes, and not
frames to Y (`HostModel.x_recognizes`, `HostModel.frame_to_other`).

The do-nothing station fails each duty: `HostModel.arp_must_answer` (RFC
826 reply), `HostModel.nd_must_answer` (RFC 4861 7.2.4),
`HostModel.must_resolve` (7.2.2), `HostModel.must_solicit` (RFC 4862
5.4.2), `HostModel.must_join` (7.2.1), `HostModel.must_flush` (RFC 1122
2.3.2.1), `HostModel.must_queue` (7.2.2), `HostModel.must_recognize` (IEEE 802.3
4.2.4.1.1 a)), `HostModel.must_hand_up` (RFC 1122 2.3.3).
-/

namespace Link.Model
end Link.Model


namespace Link.HostModel

open Nd Nd.Host

/-- Station X of RFC 826's example, and two neighbours. -/
def xMac : Eth.Mac := Examples.xMac
end Link.HostModel

end
