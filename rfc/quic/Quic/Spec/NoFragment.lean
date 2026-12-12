import StackBoundary

section

/-!
# No fragmentation at the IP layer (RFC 9000 14)

RFC 9000 14 puts a rule on the IP layer under QUIC: the UDP datagrams that
carry QUIC packets are not fragmented, and over IPv4 the Don't Fragment bit
is set. QUIC reaches the IP layer only through the request to send a
datagram, so the rule is stated on that request, in the shared record every
transport hands IP (`StackBoundary.IpSend`, the SEND call of RFC 1122 3.4,
which carries a DF policy).
-/

namespace QuicSpec

/- RFC 9000 §14, verbatim:

   UDP datagrams MUST NOT be fragmented at the IP layer.  In IPv4
   [IPv4], the Don't Fragment (DF) bit MUST be set if possible, to
   prevent fragmentation on the path.
-/
/- RFC 1122 §3.4, verbatim (the SEND call of the IP interface carries DF):

            SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt
                 => result )
-/
/- RFC 8200 §4.5, verbatim:

   The Fragment header is used by an IPv6 source to send a packet larger
   than would fit in the path MTU to its destination.  (Note: unlike
   IPv4, fragmentation in IPv6 is performed only by source nodes, not by
   routers along a packet's delivery path -- see Section 5.)  The
   Fragment header is identified by a Next Header value of 44 in the
   immediately preceding header and has the following format:
-/
/-- An ordinary QUIC send uses the UDP default. An explicit request supplies its mode. -/
def sendDfMode (mode : Option StackBoundary.DfMode) : StackBoundary.DfMode :=
  mode.getD .Want

/-- The SEND policy for RFC 9000 14. IPv4 requires a policy that sets DF for the
current path. IPv6 requires that the sending IP layer avoid source fragmentation;
the policy must request that behavior and the datagram must fit the path. The
packet size and the absence of emitted IPv6 Fragment headers are separate obligations. -/
def IpSendOk (r : StackBoundary.IpSend) (floorHeld : Bool) : Prop :=
  match r.dfMode with
  | .Dont => False
  | .Want => r.ipv6 = true ∨ floorHeld = false
  | .Do => True

end QuicSpec

end
