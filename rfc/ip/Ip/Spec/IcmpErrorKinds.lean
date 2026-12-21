/-! # The ICMPv4 types no ICMP error goes about

RFC 1122 3.2.2's ICMP error messages, and the wider set Linux sends no error
about. `mayReport4` (`Ip.Spec.HostRules`) reads them. -/

namespace FictionetSpec.Ip.Host

/- RFC text (verbatim):
RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:

RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:
-/
/-- RFC 1122 3.2.2: the ICMP error messages. -/
def icmpError4 (kind : Nat) : Bool :=
  kind == 3 || kind == 4 || kind == 5 || kind == 11 || kind == 12

/- RFC text (verbatim):
RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:

RFC 1122 3.2.2:
  *    an ICMP error message, or
-/
/-- The ICMPv4 types no ICMP error goes about: RFC 1122 3.2.2's ICMP error
messages (`icmpError4`: types 3, 4, 5, 11 and 12), and, as in Linux, types 1,
2, 6, 7, 9 and 10 and every type above 18. RFC 1122 says nothing of those
others; DEVIATIONS, No Time Exceeded goes about an ICMP message Linux counts
as an error.

Linux's `__icmp_send` sends no error about a type its `icmp_pointers[].error`
marks (1, 2, 6, 7, 9 and 10 besides the five above), about any type above 18
("Assume any unknown ICMP type is an error"), or about a message too short to
hold its type. -/
def linuxIcmpError4 (kind : Nat) : Bool :=
  icmpError4 kind || kind == 1 || kind == 2 || kind == 6 || kind == 7 || kind == 9 || kind == 10 ||
    kind > 18

end FictionetSpec.Ip.Host
