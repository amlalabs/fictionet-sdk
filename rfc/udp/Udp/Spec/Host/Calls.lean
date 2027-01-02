import StackBoundary
import Udp.Spec.Host.Send

namespace Udp.Host

/-! ## The IP/transport interface calls (RFC 1122 4.1.4, 3.4) -/

/-- IP's calls of RFC 1122 3.4 that UDP gives the application.
* "GET_SRCADDR(remote, TOS) -> local".
* "GET_MAXSIZES(local, remote, TOS) -> MMS_R, MMS_S ... MMS_R = maximum
  receive transport-message size. MMS_S = maximum send transport-message
  size." -/
structure IpCalls where
  getSrcAddr : Address → UInt8 → Option Address
  getMaxSizes : Address → Address → UInt8 → Nat × Nat

/-- The host's current addresses and the IP calls that answer for them: the
shared boundary record `StackBoundary.HostView`, over this file's addresses. -/
abbrev HostView := StackBoundary.HostView Address IpCalls

/-- RFC 1122 3.2.1.3 and 4.1.3.6, and RFC 4291 2.5.2, of IP: the host's
assigned addresses are unicast and nonzero, and GET_SRCADDR answers one of
them, of the remote's family (so every GET_SRCADDR answer satisfies `SourceOk`).

"When a host sends any datagram, the IP source address MUST be one of its own
IP addresses (but not a broadcast or multicast address)." (RFC 1122 3.2.1.3).
RFC 4291 2.5.2: "The address 0:0:0:0:0:0:0:0 is called the unspecified address.
It must never be assigned to any node." -/
def HostView.SourceSound (host : HostView) : Prop :=
  (∀ a ∈ host.addresses, a.groupAddress = false ∧ a.zero = false) ∧
  ∀ remote tos a, host.services.getSrcAddr remote tos = some a →
    SourceAnswerOk Address.sameFamily host.addresses remote a

/-- An application's call. RFC 1122 4.1.4: "The application interface to UDP
MUST provide the full services of the IP/transport interface described in
Section 3.4 of this document. Thus, an application using UDP needs the
functions of the GET_SRCADDR(), GET_MAXSIZES(), ADVISE_DELIVPROB(), and
RECV_ICMP() calls described in Section 3.4." RECV_ICMP is `IcmpAllowed`.
RFC 1122 3.4: "ADVISE_DELIVPROB(sense, local, remote, TOS) Here the parameter
sense is a 1-bit flag indicating whether positive or negative advice is
being given". -/
abbrev Query := StackBoundary.Query Address

/-- UDP's answer: GET_SRCADDR's result, GET_MAXSIZES's MMS_R and MMS_S, and
the advice as UDP passes it to IP: the shared boundary record
`StackBoundary.Reply`. -/
abbrev Reply := StackBoundary.Reply Address

/-- Each call gives IP's answer, and advice goes to IP as the application
gave it: the application has "the full services of the IP/transport
interface" (RFC 1122 4.1.4), so UDP hands on what IP answers. IP's
`GET_MAXSIZES` answers the MMS_S of the path to `remote`, which follows its
PMTU (RFC 1122 3.4; RFC 1191 6.1; RFC 8201 5.2), so the answer UDP gives
follows a reduced PMTU.
RFC 1122 4.1.4: "For example, GET_MAXSIZES() can be used to learn the effective
maximum UDP maximum datagram size for a particular {interface,remote host,TOS}
triplet." -/
def QueryAllowed (host : HostView) : Query → Reply → Prop
  | .srcAddr remote tos, .srcAddr l => l = host.services.getSrcAddr remote tos
  | .maxSizes l remote tos, .maxSizes r s =>
      let (r0, s0) := host.services.getMaxSizes l remote tos
      r = r0 ∧ s = s0
  | .advise p l r t, .advise p' l' r' t' => p' = p ∧ l' = l ∧ r' = r ∧ t' = t
  | _, _ => False

end Udp.Host
