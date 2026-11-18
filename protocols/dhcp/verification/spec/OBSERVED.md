# Observed deviations: candidates for an Observed relation

Real DHCPv4 traffic, trace checked against the DHCP protocol spec on
2026-11-18, shows this implementation departing from an RFC requirement.
Each entry is a candidate for an Observed relation: what a real peer does,
stated next to the RFC rule it breaks, so that a model of the peer can allow
it. The relation itself is not written yet, and the protocol spec keeps the
RFC rule as written.

The captures are embedded byte for byte in `specs/tracecheck/DhcpTrace`, whose
`OBSERVED.md` holds the capture details (identifier values, capture hash).

## BusyBox udhcpd 1.37.0.git omits the client identifier in OFFER and ACK

- Implementation: BusyBox udhcpd 1.37.0.git (built locally), serving
  BusyBox udhcpc 1.36.1 over a veth pair.
- Behavior: the DISCOVER, the selecting REQUEST and the renewing REQUEST
  carry option 61 (client identifier). The OFFER, the ACK and the renewal
  ACK that answer them do not carry it. The checked theorem
  `captured_lease_rejected` shows the captured exchange fails the spec;
  `lease_with_echo_conforms` shows the same exchange passes once only those
  three replies carry the option unchanged. The NAK answers a request
  without option 61, so its absence there is what the RFC requires.
- RFC: RFC 6842 section 3: "If the 'client identifier' option is present in
  a message received from a client, the server MUST return the 'client
  identifier' option, unaltered, in its response message."
