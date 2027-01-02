/-! # How many octets IP options take, and what they leave for UDP

Written from RFC 791 and RFC 8200. `Udp.Spec.Host.Send` counts a send's options by these. -/

namespace Udp.Host

/-- The largest UDP Length IP can carry with `optionOctets` octets of IP
options or IPv6 extension headers. RFC 791 3.1: "Total Length is the length
of the datagram, measured in octets, including internet header and data.
This field allows the length of a datagram to be up to 65,535 octets"; the
header is 20 octets plus options. RFC 8200 3: "Payload Length 16-bit unsigned
integer. Length of the IPv6 payload, i.e., the rest of the packet following
this IPv6 header, in octets. (Note that any extension headers ... present
are considered part of the payload, i.e., included in the length count.)" -/
def lengthLimit (v4 : Bool) (optionOctets : Nat) : Nat :=
  (if v4 then 65535 - 20 else 65535) - optionOctets

/-- Option octet length rounded up to a 32-bit boundary for IPv4 (RFC 791 3.1),
or raw extension-header octet length for IPv6.

RFC 791 3.1:
"Internet Header Length is the length of the internet header in 32 bit words,
and thus points to the beginning of the data."
"The internet header padding is used to ensure that the internet header ends
on a 32 bit boundary.  The padding is zero." -/
def paddedOptionLen (v4 : Bool) (optionOctets : Nat) : Nat :=
  if v4 then ((optionOctets + 3) / 4) * 4 else optionOctets

end Udp.Host
