# Observed deviations

The captures, trace checks and capture tools this file names under
`specs/` and `tools/` are not in this repository.

Real DHCPv4 traffic, checked against the DHCP protocol spec, shows deployed
implementations departing from RFC requirements. Each entry below states what
a real peer does next to the RFC rule it breaks. The protocol spec keeps the
RFC rule as written. `DhcpObserved.lean` names each departure as a
`Dhcp.Observed.Relaxation` and states the sender rules with exactly that
clause weakened; the protocol spec never imports it.

The sessions are in `specs/tracecheck/DhcpTrace/Real/<Server>.lean`,
captured on a veth pair by `specs/tracecheck/tools/dhcp_capture.py` (servers
dnsmasq 2.91, Kea 2.4.1, BusyBox udhcpd 1.36.1, ISC dhcpd 4.4.3-P1; clients
BusyBox udhcpc 1.36.1, ISC dhclient 4.4.3-P1, dhcpcd 10.0.6). Every rejected
session carries four kernel-checked theorems: `_rejected` (the RFC relation
`SessionConforms` refuses it), `_observed` (`SessionObserved` accepts it with
the relaxations named for it in `specs/tracecheck/tools/dhcp_verdicts.txt`),
`_needs` (it is refused with all other relaxations but any one of those) and
`_least` (every list of relaxations that accepts it holds all of those).

## clientIdNotEchoed: the server leaves out the client identifier

- Implementations: dnsmasq 2.91, ISC dhcpd 4.4.3-P1, BusyBox udhcpd 1.36.1,
  BusyBox udhcpd 1.37.0.git.
- Behavior: the client's DISCOVER and REQUEST carry option 61 (client
  identifier, for example `01:02:00:00:00:0a:02`). The OFFER, ACK and NAK
  that answer them do not carry it. Kea echoes it.
- RFC: RFC 6842 section 3: "If the 'client identifier' option is present in
  a message received from a client, the server MUST return the 'client
  identifier' option, unaltered, in its response message."
- Relaxation: the reply may leave option 61 out. A reply that carries it
  still carries it unaltered.
- Traces: Dnsmasq `dhclientLease`, `dhclientNakPhase1`, `dhclientNakPhase2`,
  `udhcpcLease`; IscDhcpd `dhclientLease`, `dhclientNakPhase1`,
  `dhclientNakPhase2`, `udhcpcDecline`, `udhcpcLease`; Udhcpd
  `dhclientLease`, `dhclientNakPhase1`, `dhclientNakPhase2`,
  `udhcpcDecline`, `udhcpcLease`. BusyBox udhcpd 1.37.0.git: the fixed
  lease capture in `specs/tracecheck/DhcpTrace/BusyBox` (its own entry
  below).

## secsCopied: the server copies 'secs' into its reply

- Implementations: dnsmasq 2.91, ISC dhcpd 4.4.3-P1.
- Behavior: a reply carries the request's 'secs' (for example 60 in the
  ACK to a renewing REQUEST).
- RFC: RFC 2131 section 4.3.1, Table 3: 'secs' is 0 in DHCPOFFER, DHCPACK
  and DHCPNAK.
- Relaxation: the reply's 'secs' may equal the request's.
- Traces: Dnsmasq `dhcpcdLease`; IscDhcpd `dhcpcdLease`, `dhcpcdDecline`,
  `udhcpcDecline`.

## nakBroadcastFlag: the server sets BROADCAST in a DHCPNAK

- Implementations: dnsmasq 2.91, ISC dhcpd 4.4.3-P1.
- Behavior: the NAK to an INIT-REBOOT REQUEST with 'flags' 0 and 'giaddr' 0
  has 'flags' 0x8000.
- RFC: RFC 2131 Table 3: the DHCPNAK's 'flags' come from the client
  DHCPREQUEST. Section 4.3.2 sets the bit only for a relayed NAK: "If
  'giaddr' is set in the DHCPREQUEST message, the client is on a different
  subnet. The server MUST set the broadcast bit in the DHCPNAK".
- Relaxation: a DHCPNAK may set the BROADCAST bit.
- Traces: Dnsmasq `dhclientNakPhase2`, `dhcpcdNakPhase2`; IscDhcpd
  `dhclientNakPhase2`, `dhcpcdNakPhase2`.

## broadcastWhenUnicastPossible: the server broadcasts OFFER and ACK

- Implementation: BusyBox udhcpd 1.36.1.
- Behavior: with 'flags' 0, 'ciaddr' 0 and 'giaddr' 0 in the request, the
  OFFER and the ACK to the selecting REQUEST go to 255.255.255.255 at
  ff:ff:ff:ff:ff:ff, although the client takes unicast to its hardware
  address (the other servers on the same link unicast to it).
- RFC: RFC 2131 section 4.1: "If the broadcast bit is not set and 'giaddr'
  is zero and 'ciaddr' is zero, then the server unicasts DHCPOFFER and
  DHCPACK messages to the client's hardware address and 'yiaddr' address."
  and "If unicasting is not possible, the message MAY be sent as an IP
  broadcast".
- Relaxation: the broadcast fallback is taken although unicast is possible.
- Traces: Udhcpd `dhclientLease`, `dhclientNakPhase1`, `dhclientNakPhase2`,
  `dhcpcdLease`, `dhcpcdDecline`, `dhcpcdNakPhase1`, `dhcpcdNakPhase2`,
  `udhcpcLease`, `udhcpcDecline`.

## requestSecsDiffers: the client changes 'secs' between DISCOVER and REQUEST

- Implementations: dhcpcd 10.0.6, BusyBox udhcpc 1.36.1.
- Behavior: the selecting REQUEST carries the seconds since the client
  began, not the DISCOVER's 'secs': dhcpcd sends 0 then 2 (udhcpd waits 2 s
  before it offers), udhcpc 0 then 1.
- RFC: RFC 2131 section 3.1 step 3: the DHCPREQUEST "MUST use the same value
  in the DHCP message header's 'secs' field and be sent to the same IP
  broadcast address as the original DHCPDISCOVER message".
- Relaxation: the selecting REQUEST's 'secs' may differ from the DISCOVER's.
- Traces: Udhcpd `dhcpcdLease`, `dhcpcdDecline`, `dhcpcdNakPhase1`,
  `dhcpcdNakPhase2`; IscDhcpd `udhcpcDecline`.

## releaseDeclineSecs: the client sends nonzero 'secs' in RELEASE and DECLINE

- Implementation: BusyBox udhcpc 1.36.1.
- Behavior: DHCPRELEASE carries 'secs' 3, DHCPDECLINE 1 or 2.
- RFC: RFC 2131 section 4.4.1, Table 5: 'secs' is 0 in DHCPDECLINE and
  DHCPRELEASE.
- Relaxation: 'secs' in DHCPDECLINE and DHCPRELEASE may be any value.
- Traces: Kea `udhcpcLease`, `udhcpcRebind`; Dnsmasq `udhcpcLease`;
  IscDhcpd `udhcpcLease`, `udhcpcDecline`; Udhcpd `udhcpcLease`,
  `udhcpcDecline`.

## ISC dhcpd offers a declined address again (no relaxation)

- Implementation: ISC dhcpd 4.4.3-P1.
- Behavior: with a one-address pool, after the client declines the
  address the server offers the same address again, 24 times in 25 s to
  dhcpcd and 9 times to udhcpc: one exchange a second. Kea stops offering
  it.
- RFC: RFC 2131 section 4.3.3: "The server MUST mark the network address as
  not available".
- No relaxation: the session relation checks each datagram against the
  messages it answers, not the server's state across exchanges, so it
  accepts these sessions once their other departures are relaxed. A
  session rule that forbids an OFFER of an address the same server saw
  declined would catch it.
- Traces: IscDhcpd `dhcpcdDecline`, `udhcpcDecline`.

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
- Relaxation: `clientIdNotEchoed`. This capture uses the fixed seven-datagram
  `LeaseConforms`, which has no Observed form; the sessions above carry the
  Observed theorems.
