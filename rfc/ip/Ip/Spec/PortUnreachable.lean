import Ip.Spec.HostRules

section

/-! # Port Unreachable for a datagram a transport hands back (RFC 1122 4.1.3.1)

RFC 1122 4.1.3.1, verbatim:

            If a datagram arrives addressed to a UDP port for which
            there is no pending LISTEN call, UDP SHOULD send an ICMP
            Port Unreachable message.

RFC 792, Destination Unreachable Message, verbatim:

        3 = port unreachable;

RFC 4443 3.1, verbatim:

      Code           0 - No route to destination
                     1 - Communication with destination
                         administratively prohibited
                     2 - Beyond scope of source address
                     3 - Address unreachable
                     4 - Port unreachable
-/

namespace FictionetSpec.Ip.Host

/-- The report IP makes when a transport hands back
(`StackBoundary.PortUnreachable`) the datagram IP passed up from the received
packet `p`, `reportable` saying whether IP may answer that packet with an ICMP
error at all (RFC 1122 3.2.2; RFC 4443 2.4 (e)): a Destination Unreachable with
code Port Unreachable, 3 for IPv4 (RFC 792) and 4 for IPv6 (RFC 4443 3.1),
quoting `p`. IP builds the message from it (`errorMessage`). A packet IP may
not answer gets no report. -/
def portUnreachableReport (ipv6 : Bool) (p : List UInt8) (reportable : Bool) : Option Report :=
  if reportable then
    some ⟨ipv6, if ipv6 then 1 else 3, if ipv6 then 4 else 3, 0, p⟩
  else none

end FictionetSpec.Ip.Host

end
