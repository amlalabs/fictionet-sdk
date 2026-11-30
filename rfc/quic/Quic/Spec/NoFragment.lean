import StackBoundary

section

/-!
# No fragmentation at the IP layer (RFC 9000 14)

RFC 9000 14 puts a rule on the IP layer under QUIC: the UDP datagrams that
carry QUIC packets are not fragmented, and over IPv4 the Don't Fragment bit
is set. QUIC reaches the IP layer only through the request to send a
datagram, so the rule is stated on that request, in the shared record every
transport hands IP (`StackBoundary.IpSend`, the SEND call of RFC 1122 3.4,
which carries DF).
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
/-- RFC 9000 14: the request to send a UDP datagram carrying QUIC packets
asks the IP layer not to fragment it (`dontFragment`).

* Over IPv4 this is the DF bit: "the Don't Fragment (DF) bit MUST be set if
  possible". It is always possible, since the IP interface takes DF with
  every SEND (RFC 1122 3.4), and with DF set no router fragments the
  datagram either (RFC 791 3.2).
* Over IPv6 only the source fragments (RFC 8200 4.5), so the "MUST NOT be
  fragmented at the IP layer" of RFC 9000 14 is a request to the sending IP
  layer itself, and the same flag of the SEND request carries it. -/
def IpSendOk (r : StackBoundary.IpSend) : Prop := r.dontFragment = true

end QuicSpec

end
