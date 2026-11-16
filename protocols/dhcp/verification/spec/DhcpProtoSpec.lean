import HostDefaults
import Batteries.Data.Except

/-!
# DHCP for IPv4: the specification

## MUST and MUST NOT coverage

The table covers the RFCs named below, including the behavior predicates
already present in this file. Repeated requirements share a row only when
the same definition states them. The RFC 6842 reply rule replaces the old
client-identifier row of RFC 2131 Table 3. RFC 3396 replaces the old ban on
repeated options. Sender deviations remain distinct from unreadable input.

| RFC section | Mandatory requirement | Definition |
| --- | --- | --- |
| 2131 §2 | Identifier unique within the subnet | `ClientIdentifiersMust` |
| 2131 §2, §3.1 step 6, §3.2 step 1, §4.2, §4.3.2 | Keep the same client identifier in subsequent messages, including REQUEST and RELEASE | `ClientSessionMust` |
| 2131 §2, Figure 2 | Clients zero reserved flag bits; servers ignore them | `ClientSendMust`, `ServerConfig.effectiveRequest`, `ServerImplOk` |
| 2131 §3, Table 1 | Cookie and message type distinguish DHCP; direction agrees with op | `cookie`, `decode`, `Deviation.opMismatch` |
| 2131 §3.1 step 3 | Selecting REQUEST carries selected server and offered address, same secs and broadcast destination as DISCOVER | `ClientSendMust`, `ClientDestOk` |
| 2131 §3.1 step 5, §3.2 step 3, §4.4.1 | Address conflict sends DECLINE and restarts configuration | `ClientStep.ackDecline` |
| 2131 §3.2 step 1 | Reboot REQUEST leaves ciaddr zero | `ClientSend.ciaddr`, `ClientSendMust` |
| 2131 §3.2 step 3, §4.3.2 | Direct NAK broadcasts; relayed NAK goes to giaddr | `ReplyDestOk` |
| 2131 §3.4 | INFORM processing does not consult an existing lease | `ServerConfig.later`, `ServerImplOk` |
| 2131 §3.5, §4.3.2, §4.4.1 | Retain the DISCOVER parameter request list in subsequent permitted messages | `ClientSessionMust` |
| 2131 §4.1 | Accept every own server address as identifying this server | `ServerStep`, `ServerSendMust` |
| 2131 §4.1 | Select a server identifier known reachable from the client | `ServerStepOk` |
| 2131 §4.1 | Client unicasts use the server identifier | `ClientDestOk` |
| 2131 §4.1 | Overload indicator is in options and has value 1, 2 or 3 | `overloadOf`, `decode`, `Reject.overloadOutsideOptions` |
| 2131 §4.1 | Terminate options with end; overloaded fields start at their first octet, end, then pad | `scan`, `scanOverloaded`, `Deviation.unterminated`, `Deviation.trailing` |
| 2131 §4.1 | Each option portion stays within its field | `scan`, `Reject.optionsOverrun`, `Reject.fileOverrun`, `Reject.snameOverrun` |
| 2131 §4.1 | Interpret options, then overloaded file, then overloaded sname | `decode` |
| 2131 §4.1 | Randomized exponential retransmission backoff | `BackoffMust`, `ClientRetryDeadlineMust`, `ClientRunOk` |
| 2131 §4.1 | Choose transaction identifiers to minimize collisions | `XidMapMust`, `XidMust`, `ClientRunOk` |
| 2131 §4.2 | Server identifies by client identifier when supplied, otherwise hardware address | `Message.key`, `ServerConfig.key` |
| 2131 §4.3.1 Table 3 | No requested-address option in OFFER, ACK or NAK | `serverOptionRule`, `ServerSendMust` |
| 2131 §4.3.1 Table 3 | Lease time in OFFER and request ACK; absent in INFORM ACK and NAK | `serverOptionRule`, `ServerSendMust` |
| 2131 §4.3.1 Table 3 | NAK cannot overload file or sname | `serverOptionRule`, `ServerSendMust` |
| 2131 §4.3.1 Table 3 | No parameter request list or maximum message size in replies | `serverOptionRule`, `ServerSendMust` |
| 2131 §4.3.1 Table 3 | Server identifier in every reply; NAK excludes all other configuration options | `serverOptionRule`, `ServerSendMust` |
| 2131 §4.3.1 | Apply parameter selection in the stated order | `ServerConfig.choices`, `ServerConfig.SelectOk` |
| 2131 §4.3.1 | Return address and lease expiration according to selection rules | `OfferLeaseMust`, `AckCommits`, `ServerSendMust` |
| 2131 §4.3.1 | Requested parameters use explicit default, else recognized Host Requirements default | `ServerConfig.choices`, `ServerConfig.hostReq` |
| 2131 §4.3.1 | Omit requested parameters with neither default; later rules cannot supply them | `ServerConfig.choices`, `ServerParamsMust` |
| 2131 §4.3.1 | Supply as many requested parameters as fit; omit unavailable parameters | `ServerParamsMust` |
| 2131 §4.3.1 | Include each requested parameter once, subject to split-option update | `collect`, `ServerParamsMust` |
| 2131 §4.3.1 | Return existing-binding, client, class and subnet parameters under ordered selection | `ServerConfig.later`, `ServerConfig.SelectOk`, `ServerParamsMust` |
| 2131 §4.3.1 | Vendor class selection uses exact identifier matching | `ServerConfig.later` |
| 2131 §4.3.2, Table 4 | SELECTING: zero ciaddr, selected server and offered requested address | `ClientSendMust`, `clientOptionRule` |
| 2131 §4.3.2, Table 4, §4.4.2 | INIT-REBOOT: zero ciaddr, remembered requested address, no server identifier | `ClientSendMust`, `clientOptionRule` |
| 2131 §4.3.2 | Unknown INIT-REBOOT client on correct network receives silence | `ServerStep` |
| 2131 §4.3.2 | Set broadcast bit on relayed INIT-REBOOT NAK | `ServerSendMust` |
| 2131 §4.3.2, Table 4, §4.4.5 | RENEWING and REBINDING: current ciaddr, no requested address or server identifier | `ClientSendMust`, `clientOptionRule` |
| 2131 §4.3.2 | REBINDING REQUEST uses limited broadcast | `ClientDestOk` |
| 2131 §4.3.3 | DECLINE marks the address unavailable | `ServerStep` |
| 2131 §4.3.5 | INFORM ACK excludes lease expiration | `serverOptionRule`, `ServerSendMust` |
| 2131 §4.4.1, Table 5 | Client supplies its hardware address for reply delivery | `ClientSendMust` |
| 2131 Table 5 | INFORM excludes requested address and lease time | `clientOptionRule`, `ClientSendMust` |
| 2131 Table 5 | DECLINE includes requested address; RELEASE excludes it; both include server identifier | `clientOptionRule`, `ClientSendMust` |
| 2131 Table 5 | DISCOVER and INFORM exclude server identifier | `clientOptionRule`, `ClientSendMust` |
| 2131 Table 5 | DECLINE and RELEASE exclude lease time, vendor class, request list, maximum size, site-specific and other options | `clientOptionRule`, `ClientSendMust` |
| 2131 §4.4.3 | INFORM targets server UDP port | `ClientDestOk`, `serverPort` |
| 2131 §4.4.5 | T1 precedes T2, which precedes expiry | `LeaseTimesOk`, `ServerTimesMust` |
| 2131 §4.4.5 | Expiry immediately stops address use; a new address cannot retain use of the old one | `ClientExpiryMust`, `ClientStep.expire` |
| 2132 §2 | Strip trailing NULs; accept text without a trailing NUL | `stripTrailingNul`, `Kind.decode` |
| 2132 §2 | Variable options carry a length octet | `scan` |
| 2132 §3.3 | Subnet mask precedes router when both are returned | `ServerBytesMust` |
| 2132 §3.5–§3.13 | Router, time, name, DNS, log, cookie, LPR, impress and resource-location address lists have lengths divisible by four | `kindOf`, `Kind.lengthOk` |
| 2132 §4.3 | Policy filter length divisible by eight | `Kind.lengthOk` |
| 2132 §4.7 | MTU plateau length divisible by two | `Kind.lengthOk` |
| 2132 §5.8 | Static route length divisible by eight | `Kind.lengthOk` |
| 2132 §8.2–§8.3 | NIS and NTP server-list lengths divisible by four | `Kind.lengthOk` |
| 2132 §8.4 | Server ignores unrecognized vendor data | `ServerConfig.effectiveRequest`, `ServerImplOk` |
| 2132 §8.9, §8.10, §8.12, §8.13 | X font, X display-manager, NIS+ and mobile-home-agent list lengths divisible by four | `kindOf`, `Kind.lengthOk` |
| 2132 §8.14–§8.21 | SMTP, POP3, NNTP, WWW, finger, IRC, StreetTalk and directory-assistance list lengths divisible by four | `Kind.lengthOk` |
| 2132 §9.8 | Try to preserve requested option order | `InRequestedOrder`, `ServerOrderMust` |
| 2132 §9.13 | Server ignores unrecognized vendor class information | `ServerConfig.effectiveRequest`, `ServerImplOk` |
| 2132 §9.14 | Client identifier unique among identifiers on its subnet | `ClientIdentifiersMust` |
| 3396 §1, §4 | Use ordered splitting for long options and any shorter option split for space; reassemble repeated codes | `scan`, `collect`, `EncoderCorrect`, `DecoderCorrect` |
| 3396 §4 | A concatenation-capable decoder also handles split ordinary options | `collect`, `DecoderCorrect` |
| 3396 §5 | Fields retain their wire locations; portions do not cross field boundaries | `optionsOffset`, `fileOffset`, `snameOffset`, `scan`, `decode` |
| 3396 §5 | Unused file and sname are excluded from the aggregate buffer | `usesFile`, `usesSname`, `decode` |
| 3396 §6 | Portions occur in sequence, with no semantics attached to split positions | `collect`, `Conforms`, `EncoderCorrect` |
| 3396 §6 | Each portion has normal TLV syntax, same code and lengths summing to the value length | `scan`, `collect`, `EncoderCorrect` |
| 3396 §7 | Same-code portions form one object in aggregate order, never separate objects | `collect`, `decode`, `DecoderCorrect` |
| 6842 §3 | Replies echo a supplied client identifier unchanged; otherwise omit it, including NAK | `serverOptionRule`, `ServerSendMust` |
| 6842 §3 | Client compares reply identifier to its configured identifier and silently discards mismatches | `ClientState.matches`, `ClientStep` |

Written from RFC 2131 (Dynamic Host Configuration Protocol) and RFC 2132
(DHCP Options and BOOTP Vendor Extensions), with the two Standards Track
documents that update RFC 2131 on the format and messages: RFC 3396
(Encoding Long Options in DHCPv4, "Updates: 2131") and RFC 6842 (Client
Identifier Option in DHCP Server Replies, "Updates: 2131"). It is
independent of any implementation. Each definition cites the section it
comes from. Where an update changes RFC 2131, the update wins.

## What the spec states

* Part 1, the wire format (RFC 2131 §2, §3, §4.1; RFC 2132 §2 to §9).
  `decode` is the reading the RFCs give a datagram: the fixed header, the
  magic cookie, the option scan of the 'options' field, the 'option
  overload' extension into 'file' and then 'sname', the concatenation of
  repeated options as split portions of one option (RFC 3396 §5 to §7),
  and the meaning of every header field. Each input
  falls in exactly one of three classes:
  - `Conforms b m`: `b` obeys every format MUST, and it means `m`. A
    decoder MUST accept it as `m`; an encoder of `m` MUST produce such a
    `b`.
  - readable with deviations: `b` breaks a rule the RFCs put on the sender
    (missing 'end', an option's joined value against its length or value
    rule, ...), but the RFCs still give
    it one meaning. A decoder MAY reject it, naming one of the broken
    rules, or accept it, and then only with that meaning.
  - unreadable: the RFCs give it no meaning (too short, bad cookie, an
    option running past its field, no valid 'DHCP message type', ...).
    A decoder MUST reject it, naming a rule it actually breaks.
  `DecoderCorrect` and `EncoderCorrect` state these contracts.
  Every option of RFC 2132 has its length rule and its value rule
  (`Kind`), and a typed value (`Value`).
* Part 2, what each message type must carry: RFC 2131 Table 3 (server)
  with its 'client identifier' row as RFC 6842 §3 replaces it, Table 4 and
  Table 5 (client), and the MUSTs of §3, §4.1, §4.3 and §4.4 on header
  fields, as allowed sets (`ClientSendMust`, `ServerSendMust`), with the
  SHOULDs kept apart (`ClientSendShould`, `ServerSendShould`). The order
  of requested options (RFC 2132 §9.8 "MUST try") is `ServerOrderMust`.
  Rules across a client's messages ('client identifier' and 'parameter
  request list' kept the same) are `ClientSessionMust`, part of
  `ClientRunOk`.
* Part 3, where messages go: IP and UDP destinations of client and server
  messages (§4.1, §4.3.2, §4.3.5, §4.4.4), actual IP header sizes, and
  the conditional broadcast fallback when direct unicast is impossible.
* Part 4, behavior: the server's response and binding updates per request
  (§3.1, §3.2, §4.3), with leases that expire, the §4.3.1 selection of
  parameters from the server's configuration (`ServerConfig.SelectOk`), the
  lease expiration rules (`OfferLeaseMust`, `AckCommits`), the whole
  reply checked by `ServerStepOk` and the SHOULDs by `ServerStepShould`;
  `ServerImplOk` adds the requirements that ignored fields and, for
  DHCPINFORM, existing leases cannot affect the server's reply;
  and the client state machine of Figure 5 (§3.1,
  §3.2, §4.4), with T1, T2 and lease rules (§3.3, §4.4.5), the stop at
  lease expiry (`ClientExpiryMust`), the RFC 6842 §3 discard of replies
  with another 'client identifier' (`ClientState.matches`), the §3.2 step 3
  ban on reusing an address NAKed in INIT-REBOOT, and over a whole run the
  order of event times, the 'xid' choice of §4.1 and §4.4.1 and the
  randomized exponential backoff MUST of §4.1 (`ClientRunOk`), both stated
  over the random source the client draws from (`ClientImplOk`), with the
  retransmission recommendations (§4.1). `ClientImplOk` is a total
  event-driven implementation contract; `ClientRunsOk` is the separate
  finite-trace safety contract. Unanswered initialization unicasts must
  fall back to broadcast after some finite number of retries (§4.4.4).

## Readings where the RFC text is loose or self-contradictory

* Repeated options: RFC 2131 §4.1 says "Options may appear only once,
  unless otherwise specified" and "The client concatenates the values of
  multiple instances". RFC 3396, which updates RFC 2131, settles it: a
  decoding agent that "finds two or more options with the same option code
  ... MUST consider them to be split portions of an option" (§7), joined
  in the order of the aggregate option buffer, "the optional parameters
  field, the file field, and the sname field, in that order" (§5); the
  split method "also MUST be used for splitting options that are shorter
  than 255 bytes, if for some reason the encoding agent needs to do so"
  (§1), and "Options can be split on any octet boundary" (§6). So a repeat
  is not a deviation, the RFC 2132 length rules apply to the joined value
  and not to each portion, and the one rule left on splitting a short
  option is the RFC 3396 §4 SHOULD NOT (`EncodingShould`).
* 'op' (§3): "The 'op' field of each DHCP message sent from a client to a
  server contains BOOTREQUEST. BOOTREPLY is used in the 'op' field of each
  DHCP message sent from a server to a client." An 'op' that does not
  match the message type's direction is the deviation `opMismatch`.
* Client identifier in replies: RFC 2131 Table 3 says "MUST NOT" in
  DHCPOFFER and DHCPACK and "MAY" in DHCPNAK. RFC 6842 §3 replaces that
  row: "If the 'client identifier' option is present in a message received
  from a client, the server MUST return the 'client identifier' option,
  unaltered, in its response message", MUST in all three when sent by the
  client and MUST NOT in all three when not.
* RFC 6842 §3: the client compares a received 'client identifier' with
  "the one it is configured to send". A client configured with none has
  none to match, so a reply carrying one is discarded; the identifier a
  client sends, when it sends one, is the configured one.
* Table 5 marks 'options' "(unused)" for DHCPDECLINE and DHCPRELEASE but
  then lists options those messages MUST carry; the option table wins.
  Likewise 'sname'/'file' "(unused)" there versus "Use 'file'/'sname'
  fields: MAY": the option table wins.
* §3.5 and §4.4.1 say a 'parameter request list' sent in DHCPDISCOVER
  MUST be in "all subsequent messages", while Table 5 forbids it in
  DHCPDECLINE and DHCPRELEASE. The rule is applied to the messages that
  may carry it (DHCPDISCOVER, DHCPREQUEST, DHCPINFORM).
* §4.3.2 says a server MUST set the broadcast bit in a DHCPNAK to an
  INIT-REBOOT request that came through a relay; Table 3 says 'flags' is
  copied. The §4.3.2 rule overrides the copy for that case only.
* DHCPACK to DHCPINFORM: the message-specific rule in §4.3.5, reinforced
  by §3.4, takes precedence over the general relay rule in §4.1. Send
  directly to the request's 'ciaddr' on client port 68, even when 'giaddr'
  is nonzero. The relay address is still copied into the reply (Table 3).
* Table 3 gives server 'htype' and 'hlen' as "(From 'Assigned Numbers'
  RFC)" and "(Hardware address length in octets)" and copies 'chaddr'
  from the client: they describe the client's hardware address, so they
  equal the request's 'htype' and 'hlen'. DHCPNAK 'sname'/'file' are
  "(unused)", with no value: they are left free (the NAK may not
  overload them, Table 3 options row).
* 'parameter request list' (RFC 2132 §9.8): "each octet is a valid DHCP
  option code as defined in this document". Read as a code RFC 2132
  defines a meaning for: 0 to 61, 64 to 76, 255, and the site-specific
  range 128 to 254 (§2). Pad and end are defined codes even though they
  request no configuration value. Any other octet (62, 63, 77 to 127) is the
  deviation `badValue 55`; the requested codes are still the octets of
  the option, so a receiver that accepts the message knows what was
  asked.
* Maximum DHCP message size (RFC 2132 §9.10, "The minimum legal value is
  576 octets") counts the whole IP datagram, as RFC 2131 §2 does: an
  'options' field of 312 octets "implies that a DHCP client must be
  prepared to receive a message of up to 576 octets, the minimum IP
  datagram size", and 236 + 312 + 28 octets of IP and UDP headers = 576.
  So a server's DHCP message is at most the client's value less 28
  octets, and without option 57 at most 548 octets.
* An infinite lease (0xffffffff, §3.3) may come with no T1 and T2 at all;
  otherwise T1 < T2 < expiry (§4.4.5). The same rule binds the times a
  server sends: the T1 and T2 the client will use (option 58 and 59, or
  the defaults 0.5 and 0.875 of the lease, §4.4.5) are each earlier than
  the next. Infinity is never earlier than itself; the all-infinite case
  is an explicit exception for permanent assignments.
* RFC 2131 §4.3.1 lists what a server returns "in the order given below"
  and says the parameters "MUST be selected by applying the following
  rules in the order given". For a requested parameter, the requested-
  parameter rule (explicit default, ELSE Host Requirements default, ELSE
  "MUST NOT return a value") is applied before the later rules (existing
  binding, the client, the client's class, the subnet). A later value
  cannot override the earlier MUST or MUST NOT. Among the later rules
  for unrequested parameters, the first that supplies a value is used.
* "The server MUST supply as many of the requested parameters as
  possible" with the size limit: a selected parameter may be left out
  only when no reply with more requested parameters would fit,
  where the replies compared may drop any content the server is only
  allowed to send (so optional options never push out requested ones).
  Subject to that priority, maximize the other selected parameters that
  §4.3.1 says the server must return.
* Lease expiration (§4.3.1) is stated for DHCPDISCOVER, so it binds the
  DHCPOFFER; with §3.3 ("the server may return a shorter lease duration
  to the client than the server commits to its local database") the
  duration sent is at most the one the rule gives. A DHCPACK sends at
  most the time the server committed in the new binding.
* §4.3.2 limits extending a lease to a server with "local administrative
  authority" for REBINDING. A RENEWING and a REBINDING request carry the
  same fields (Table 4), so the limit applies to both; the server that
  issued a lease has that authority.
* §4.3.2 INIT-REBOOT: "If the DHCP server has no record of this client,
  then it MUST remain silent" sits under "If the network is correct", so
  it binds when the requested address is on the client's network.
* §3.4 says the DHCPACK to a DHCPINFORM is built "without ... including
  lease time parameters", with no requirement word; Table 3 and §4.3.5
  forbid only the lease time (option 51). Options 58 and 59 there are
  SHOULD NOT.
* Host name (RFC 2132 §3.14): "See RFC 1035 for character set
  restrictions": the characters of the RFC 1035 §2.3.1 preferred syntax
  (letters, digits, hyphen and '.'), after trailing NULs are removed
  (RFC 2132 §2). The label shape of RFC 1035 §2.3.1 is advice there ("the
  prudent user will select a name which satisfies ...") and RFC 2132
  cites it for the character set only, so it is not a rule: "3com-printer"
  and a trailing dot are legal.
* Broadcast address (RFC 2132 §5.3): "Legal values for broadcast
  addresses are specified in section 3.2.1.3 of [4]" (RFC 1122): the
  limited broadcast {-1, -1}, the directed broadcasts {net, -1} and
  {net, -1, -1}, and {net, subnet, -1} on the subnet given by the
  message's subnet mask option, or, when the message has no subnet mask
  option, on the subnet of any subnet mask (the client may know its mask
  by other means), where no network or subnet number is 0 or -1 and the
  network is not 127 (loopback). Classes are those of
  RFC 1122 §3.2.1.3; class D and E addresses other than {-1, -1} are not
  legal.
* 'hlen' greater than 16 cannot describe an address held in the 16-octet
  'chaddr' (Figure 1), so such a datagram has no reading.
* 'sname' and 'file' not used for options are "null terminated" strings
  (Table 1); a field with no NUL is read as all its octets, with the
  deviation `textUnterminated`.
* Randomness (§4.1, §4.4.1): "The client MUST adopt a retransmission
  strategy that incorporates a randomized exponential backoff algorithm",
  and "A DHCP client MUST choose 'xid's in such a way as to minimize the
  chance of using an 'xid' identical to one used by another client", with
  the example "a different, random initial 'xid' each time the client is
  rebooted, and subsequently use sequential 'xid's", and §4.4.1 to §4.4.3
  "The client generates and records a random transaction identifier". A
  client is given a random source of uniform 32-bit words
  (`RandomSource`). Each delay is a function of its retransmission number
  and a word drawn for it. Expected delays follow an exponential target,
  allowing one second of rounding, and genuinely grow while that target
  grows (`BackoffMust`). Each 'xid' the client
  picks is a one-to-one image of a word drawn for it (a uniform word gives
  a uniform 'xid', the least chance of matching another client's), or,
  after the first since the client started, one more than the previous
  'xid' (sequential), or, on a retransmission, the same 'xid' ("A client
  may choose to reuse the same 'xid' or select a new 'xid' for each
  retransmitted message"), including a retransmitted selecting request.
  Uniformity and independence describe the external random source;
  the trace obligations describe how its draws are used.
* "Exponential" (§4.1) names no factor: the target delay grows by a fixed
  ratio greater than 1 per retransmission, optionally capped; the 2 of the
  example is a SHOULD (`BackoffShould`).
* §3.4 "The server SHOULD check the network address in a DHCPINFORM
  message for consistency": the observable part is that a DHCPACK goes
  only to a DHCPINFORM whose 'ciaddr' is on the request's subnet.
* §4.3.1 and §4.3.2 on offered addresses: "servers SHOULD NOT reuse
  offered addresses and may use an implementation-specific timeout
  mechanism to decide when to reuse an offered address". The server's
  record of offers (`ServerDb.offered`) is its own bookkeeping, which the
  MUSTs leave free; the SHOULDs are that an offer is recorded and that an
  address on record as offered to one client is not offered or
  acknowledged to another.

## Left out, and why

* BOOTP clients and servers (RFC 951, RFC 1542, RFC 1534): a datagram
  without the magic cookie or without a 'DHCP message type' option is not
  a DHCP message (RFC 2131 §3); serving BOOTP is the subject of RFC 1534.
* BOOTP relay agent behavior ('hops', 'giaddr' handling inside the relay):
  specified in RFC 1542, not in RFC 2131 or RFC 2132. The server-side
  handling of 'giaddr' is in scope and stated.
* The inside of option 43 (encapsulated vendor-specific options, RFC 2132
  §8.4): only SHOULD-level syntax, and its codes are vendor-defined; the
  option is carried as opaque octets.
* NetBIOS service behavior, beyond the scope-name value carried in option
  47. Its character set and domain-name limits are checked using the
  references in RFC 2132 §8.8, including RFC 1001 §14.1.
* Options defined after RFC 2132 (codes 62, 63, 77 to 127 are not
  assigned there): carried as raw octets without length or value rules.
* ICMP and ARP wire formats and notification user interfaces. DHCP's
  requirements at those boundaries remain stated: identifier uniqueness
  is `ClientIdentifiersMust`, server-identifier reachability is checked
  against `ServerConfig.reachable` in `ServerStepOk`, and DHCP's ARP probe
  sender fields are `ClientArpProbeMust`. The parts of address and lease choice §4.3.1 leaves to
  the server ("a server MAY, for administrative reasons, assign an address
  other than the one requested"; "the server may choose either to return
  the requested lease ... or select another lease") are free choices; the
  rest of §4.3.1 is stated (`OfferLeaseMust`, `OfferAddrShould`).
* RFC 3396 "concatenation-requiring options": RFC 3396 §4 defines them as
  options whose own specification requires RFC 3396; RFC 2132 defines
  none, so no option in scope is one. Whether the peer handles split
  options is an input to `EncodingShould`.
-/

namespace Dhcp

/-! ## Part 0: octets and numbers -/

abbrev Bytes := List UInt8

/-- An IPv4 address, as the 32-bit big-endian number on the wire. -/
abbrev IPv4 := UInt32

/-- RFC 2132 §2: "All multi-octet quantities are in network byte-order." -/
def be16 (a b : UInt8) : UInt16 := UInt16.ofNat (a.toNat * 256 + b.toNat)

def be32 (a b c d : UInt8) : UInt32 :=
  UInt32.ofNat (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat)

/-- Octets `off .. off+len-1` of `b`. -/
def slice (b : Bytes) (off len : Nat) : Bytes := (b.drop off).take len

def byteAt (b : Bytes) (i : Nat) : UInt8 := b.getD i 0

def word32 (b : Bytes) (off : Nat) : UInt32 :=
  be32 (byteAt b off) (byteAt b (off + 1)) (byteAt b (off + 2)) (byteAt b (off + 3))

/-- Consecutive 4-octet addresses; used only on lengths that are multiples of 4. -/
def addrsOf : Bytes → List IPv4
  | a :: b :: c :: d :: rest => be32 a b c d :: addrsOf rest
  | _ => []

def pairsOf : List IPv4 → List (IPv4 × IPv4)
  | x :: y :: rest => (x, y) :: pairsOf rest
  | _ => []

def u16sOf : Bytes → List UInt16
  | a :: b :: rest => be16 a b :: u16sOf rest
  | _ => []

/-- RFC 2132 §2: NVT ASCII receivers "MUST be prepared to delete trailing
nulls if they exist" and "MUST NOT require that a trailing null be
included". -/
def stripTrailingNul (s : Bytes) : Bytes := ((s.reverse).dropWhile (· == 0)).reverse

def sortedNondecreasing : List UInt16 → Bool
  | x :: y :: rest => x.toNat ≤ y.toNat && sortedNondecreasing (y :: rest)
  | _ => true

/-! ## Part 1: the wire format -/

/-- RFC 2131 Table 1, 'op': 1 = BOOTREQUEST, 2 = BOOTREPLY. -/
inductive Op
  | bootRequest
  | bootReply
  deriving DecidableEq, Repr

/-- RFC 2132 §9.6 values 1 to 8. -/
inductive MessageType
  | discover | offer | request | decline | ack | nak | release | inform
  deriving DecidableEq, Repr

def MessageType.code : MessageType → UInt8
  | .discover => 1 | .offer => 2 | .request => 3 | .decline => 4
  | .ack => 5 | .nak => 6 | .release => 7 | .inform => 8

def MessageType.ofCode (n : Nat) : Option MessageType :=
  match n with
  | 1 => some .discover | 2 => some .offer | 3 => some .request | 4 => some .decline
  | 5 => some .ack | 6 => some .nak | 7 => some .release | 8 => some .inform
  | _ => none

/-- RFC 2132 §9.3: 1 = 'file' holds options, 2 = 'sname', 3 = both. -/
inductive Overload
  | file | sname | both
  deriving DecidableEq, Repr

def Overload.usesFile : Overload → Bool
  | .file | .both => true
  | .sname => false

def Overload.usesSname : Overload → Bool
  | .sname | .both => true
  | .file => false

/-- RFC 2132 §8.7: B-node, P-node, M-node, H-node. -/
inductive NodeType
  | b | p | m | h
  deriving DecidableEq, Repr

/-- RFC 2131 §3.3: times are seconds; 0xffffffff is "infinity". -/
inductive Duration
  | seconds (n : Nat)
  | infinity
  deriving DecidableEq, Repr

def Duration.ofWord (w : UInt32) : Duration :=
  if w = 0xFFFFFFFF then .infinity else .seconds w.toNat

/-- The typed value of an option. -/
inductive Value
  | addr (a : IPv4)
  | addrs (l : List IPv4)
  | addrPairs (l : List (IPv4 × IPv4))
  | i32 (n : Int)
  | u32 (n : UInt32)
  | u16 (n : UInt16)
  | u8 (n : UInt8)
  | flag (on : Bool)
  | text (s : Bytes)
  | opaque (s : Bytes)
  | u16s (l : List UInt16)
  | duration (d : Duration)
  | messageType (t : MessageType)
  | overload (o : Overload)
  | nodeType (t : NodeType)
  | clientId (type : UInt8) (id : Bytes)
  | codes (l : List UInt8)
  deriving DecidableEq, Repr

/-- The length rule and value rule of an option (RFC 2132 §3 to §9). -/
inductive Kind
  /-- Exactly one address: length 4. -/
  | addr
  /-- A list of addresses: length a multiple of 4 and at least `min`. -/
  | addrs (min : Nat)
  /-- §4.3 policy filter: address/mask pairs, length ≥ 8 and a multiple of 8. -/
  | addrMaskPairs
  /-- §5.8 static routes: destination/router pairs, length ≥ 8 and a
  multiple of 8; "The default route (0.0.0.0) is an illegal destination". -/
  | staticRoutes
  /-- §3.4: two's complement 32-bit integer, length 4. -/
  | i32
  /-- 32-bit unsigned integer, length 4. -/
  | u32
  /-- §9.2, §9.11, §9.12 with RFC 2131 §3.3: seconds, 0xffffffff = infinity. -/
  | duration
  /-- 16-bit unsigned integer, length 2, value at least `lo`. -/
  | u16Min (lo : Nat)
  /-- One octet, value at least `lo`. -/
  | u8Min (lo : Nat)
  /-- One octet, "A value of 0 means ..., and a value of 1 means ...". -/
  | flag
  /-- A string, minimum length 1; `nvt` when the RFC says NVT ASCII. -/
  | text (nvt : Bool)
  /-- Opaque octets, length at least `min`. -/
  | opaque (min : Nat)
  /-- §4.7: 16-bit sizes, length ≥ 2 and a multiple of 2, "ordered from
  smallest to largest", none smaller than 68. -/
  | plateau
  | messageType
  | overload
  | nodeType
  /-- §9.14: type octet then identifier, minimum length 2. -/
  | clientId
  /-- §9.8: option codes, minimum length 1. -/
  | codes
  /-- §3.14 host name: minimum length 1, "See RFC 1035 for character set
  restrictions". -/
  | hostName
  /-- RFC 2132 §8.8, RFC 1001 §9 and §14.1: a NetBIOS scope name. -/
  | netbiosScope
  deriving DecidableEq, Repr

/-- The rule of each option code defined in RFC 2132. Codes 0 (pad) and 255
(end) are not tag-length-value options (§2). Codes 128 to 254 are
site-specific (§2): opaque, no length rule. Codes RFC 2132 does not define
have no rule. -/
def kindOf (c : UInt8) : Option Kind :=
  match c.toNat with
  | 1 => some .addr                        -- §3.3 subnet mask
  | 2 => some .i32                         -- §3.4 time offset
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => some (.addrs 4)  -- §3.5 to §3.13
  | 12 => some .hostName                   -- §3.14 host name
  | 13 => some (.u16Min 0)                 -- §3.15 boot file size
  | 14 => some (.text true)                -- §3.16 merit dump file
  | 15 => some (.text false)               -- §3.17 domain name
  | 16 => some .addr                       -- §3.18 swap server
  | 17 => some (.text true)                -- §3.19 root path
  | 18 => some (.text false)               -- §3.20 extensions path
  | 19 | 20 => some .flag                  -- §4.1, §4.2
  | 21 => some .addrMaskPairs              -- §4.3 policy filter
  | 22 => some (.u16Min 576)               -- §4.4 max datagram reassembly size
  | 23 => some (.u8Min 1)                  -- §4.5 default IP TTL, 1 to 255
  | 24 => some .u32                        -- §4.6 path MTU aging timeout
  | 25 => some .plateau                    -- §4.7 path MTU plateau table
  | 26 => some (.u16Min 68)                -- §5.1 interface MTU
  | 27 => some .flag                       -- §5.2 all subnets are local
  | 28 => some .addr                       -- §5.3 broadcast address
  | 29 | 30 | 31 => some .flag             -- §5.4 to §5.6
  | 32 => some .addr                       -- §5.7 router solicitation address
  | 33 => some .staticRoutes               -- §5.8 static route
  | 34 => some .flag                       -- §6.1 trailer encapsulation
  | 35 => some .u32                        -- §6.2 ARP cache timeout
  | 36 => some .flag                       -- §6.3 ethernet encapsulation
  | 37 => some (.u8Min 1)                  -- §7.1 TCP default TTL
  | 38 => some .u32                        -- §7.2 TCP keepalive interval
  | 39 => some .flag                       -- §7.3 TCP keepalive garbage
  | 40 => some (.text true)                -- §8.1 NIS domain
  | 41 | 42 => some (.addrs 4)             -- §8.2 NIS servers, §8.3 NTP servers
  | 43 => some (.opaque 1)                 -- §8.4 vendor specific information
  | 44 | 45 => some (.addrs 4)             -- §8.5, §8.6 NetBIOS NBNS, NBDD
  | 46 => some .nodeType                   -- §8.7 NetBIOS node type
  | 47 => some .netbiosScope               -- §8.8 NetBIOS scope
  | 48 | 49 => some (.addrs 4)             -- §8.9, §8.10 X font, X display manager
  | 50 => some .addr                       -- §9.1 requested IP address
  | 51 => some .duration                   -- §9.2 IP address lease time
  | 52 => some .overload                   -- §9.3 option overload
  | 53 => some .messageType                -- §9.6 DHCP message type
  | 54 => some .addr                       -- §9.7 server identifier
  | 55 => some .codes                      -- §9.8 parameter request list
  | 56 => some (.text true)                -- §9.9 message
  | 57 => some (.u16Min 576)               -- §9.10 maximum DHCP message size
  | 58 | 59 => some .duration              -- §9.11 T1, §9.12 T2
  | 60 => some (.opaque 1)                 -- §9.13 vendor class identifier
  | 61 => some .clientId                   -- §9.14 client identifier
  | 64 => some (.text true)                -- §8.11 NIS+ domain
  | 65 => some (.addrs 4)                  -- §8.12 NIS+ servers
  | 66 => some (.text false)               -- §9.4 TFTP server name
  | 67 => some (.text false)               -- §9.5 bootfile name
  | 68 => some (.addrs 0)                  -- §8.13 mobile IP home agent, min 0
  | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 => some (.addrs 4)  -- §8.14 to §8.21
  | n => if 128 ≤ n ∧ n ≤ 254 then some (.opaque 0) else none

/-- The length rule on the reassembled value (RFC 2132 §3 to §9,
RFC 3396 §7); a portion's length octet only bounds that portion. -/
def Kind.lengthOk : Kind → Nat → Bool
  | .addr, n => n == 4
  | .addrs m, n => m ≤ n && n % 4 == 0
  | .addrMaskPairs, n => 8 ≤ n && n % 8 == 0
  | .staticRoutes, n => 8 ≤ n && n % 8 == 0
  | .i32, n => n == 4
  | .u32, n => n == 4
  | .duration, n => n == 4
  | .u16Min _, n => n == 2
  | .u8Min _, n => n == 1
  | .flag, n => n == 1
  | .text _, n => 1 ≤ n
  | .opaque m, n => m ≤ n
  | .plateau, n => 2 ≤ n && n % 2 == 0
  | .messageType, n => n == 1
  | .overload, n => n == 1
  | .nodeType, n => n == 1
  | .clientId, n => 2 ≤ n
  | .codes, n => 1 ≤ n
  | .hostName, n => 1 ≤ n
  | .netbiosScope, n => 1 ≤ n

/-! ### RFC 1035 §2.3.1 character set (for RFC 2132 §3.14) -/

/-- `<letter>`: "any one of the 52 alphabetic characters A through Z in
upper case and a through z in lower case". -/
def isLetter (x : UInt8) : Bool :=
  (65 ≤ x.toNat && x.toNat ≤ 90) || (97 ≤ x.toNat && x.toNat ≤ 122)

/-- `<digit>`: "any one of the ten digits 0 through 9". -/
def isDigit (x : UInt8) : Bool := 48 ≤ x.toNat && x.toNat ≤ 57

/-- RFC 2132 §3.14 "See RFC 1035 for character set restrictions": the
characters of the RFC 1035 §2.3.1 preferred syntax, letters, digits,
hyphen (45) and the label separator '.' (46). Only the character set is a
rule here: RFC 1035 §2.3.1 offers the label shape (first and last
character, 63-octet labels) as what "the prudent user will select", and
RFC 2132 points to it for the character set alone. -/
def hostNameCharsOk (s : Bytes) : Bool :=
  s.all (fun x => isLetter x || isDigit x || x == 45 || x == 46)

/-- RFC 1001 §9 and §14.1, referenced by RFC 2132 §8.8: the scope is a
domain name without a leading dot. RFC 1035 §2.3.4 limits labels to 63
octets and the complete encoded name to 255. The NetBIOS name contributes
a 32-octet first label, its length octet and the final root octet. A final
dot denotes that root; the empty scope denotes the default scope. -/
def netbiosScopeOk (s : Bytes) : Bool :=
  let labelsOk := fun (s : Bytes) =>
    let state := s.foldl (fun (st : Nat × Bool) c =>
      if c == 46 then (0, st.2 && 0 < st.1 && st.1 ≤ 63)
      else (st.1 + 1, st.2)) (0, true)
    state.2 && state.1 ≤ 63
  hostNameCharsOk s && labelsOk s &&
    (s.isEmpty || s.length + 35 - (if s.getLast? == some 46 then 1 else 0) ≤ 255)

/-- The typed value of a (joined) option value, or `none` if it breaks the
option's length rule or value rule. -/
def Kind.decode (k : Kind) (v : Bytes) : Option Value :=
  if !(k.lengthOk v.length) then none else
  match k with
  | .addr => some (.addr (word32 v 0))
  | .addrs _ => some (.addrs (addrsOf v))
  | .addrMaskPairs => some (.addrPairs (pairsOf (addrsOf v)))
  | .staticRoutes =>
    let ps := pairsOf (addrsOf v)
    if ps.all (fun p => p.1 != 0) then some (.addrPairs ps) else none
  | .i32 =>
    let w := (word32 v 0).toNat
    some (.i32 (if w < 2 ^ 31 then (w : Int) else (w : Int) - 2 ^ 32))
  | .u32 => some (.u32 (word32 v 0))
  | .duration => some (.duration (Duration.ofWord (word32 v 0)))
  | .u16Min lo =>
    let x := be16 (byteAt v 0) (byteAt v 1)
    if lo ≤ x.toNat then some (.u16 x) else none
  | .u8Min lo =>
    let x := byteAt v 0
    if lo ≤ x.toNat then some (.u8 x) else none
  | .flag =>
    match (byteAt v 0).toNat with
    | 0 => some (.flag false)
    | 1 => some (.flag true)
    | _ => none
  | .text nvt =>
    if nvt && !(v.all (fun x => x.toNat < 128)) then none
    else some (.text (stripTrailingNul v))
  | .opaque _ => some (.opaque v)
  | .plateau =>
    let l := u16sOf v
    if l.all (fun x => 68 ≤ x.toNat) && sortedNondecreasing l then some (.u16s l) else none
  | .messageType => (MessageType.ofCode (byteAt v 0).toNat).map Value.messageType
  | .overload =>
    match (byteAt v 0).toNat with
    | 1 => some (.overload .file)
    | 2 => some (.overload .sname)
    | 3 => some (.overload .both)
    | _ => none
  | .nodeType =>
    match (byteAt v 0).toNat with
    | 1 => some (.nodeType .b)
    | 2 => some (.nodeType .p)
    | 4 => some (.nodeType .m)
    | 8 => some (.nodeType .h)
    | _ => none
  | .clientId => some (.clientId (byteAt v 0) (v.drop 1))
  | .codes =>
    -- §9.8: "each octet is a valid DHCP option code as defined in this
    -- document".
    if v.all (fun x => x == 0 || x == 255 || (kindOf x).isSome) then some (.codes v) else none
  | .hostName =>
    let s := stripTrailingNul v
    if hostNameCharsOk s then some (.text s) else none
  | .netbiosScope =>
    let s := stripTrailingNul v
    if netbiosScopeOk s then some (.text s) else none

/-! ### Scanning an option area

RFC 2132 §2, §3.1, §3.2: pad (0) and end (255) are single octets; every
other option is tag, length octet, then that many data octets. RFC 2131
§4.1: "Any individual option in the 'options', 'sname' and 'file' fields
MUST be entirely contained in that field." -/

inductive ScanStop
  /-- An 'end' option was found; the octets after it. -/
  | ended (rest : Bytes)
  /-- The area ran out with no 'end' option. -/
  | unterminated
  /-- An option ran past the end of its area: no reading exists. -/
  | overrun
  deriving DecidableEq, Repr

structure ScanResult where
  /-- The options found, in order, pads dropped: (code, data). -/
  insts : List (UInt8 × Bytes)
  stop : ScanStop

def scan (b : Bytes) : ScanResult :=
  match b with
  | [] => ⟨[], .unterminated⟩
  | c :: rest =>
    if c = 0 then scan rest
    else if c = 255 then ⟨[], .ended rest⟩
    else
      match rest with
      | [] => ⟨[], .overrun⟩
      | l :: data =>
        if l.toNat ≤ data.length then
          let r := scan (data.drop l.toNat)
          ⟨(c, data.take l.toNat) :: r.insts, r.stop⟩
        else ⟨[], .overrun⟩
termination_by b.length
decreasing_by
  all_goals simp_wf
  all_goals (try simp [List.length_drop])
  all_goals omega

/-- RFC 2131 §4.1: "The client concatenates the values of multiple instances
of the same option into a single parameter list"; RFC 3396 §7: two or more
options with one code are "split portions of an option", and "the contents
MUST be reassembled in the order" of the aggregate option buffer (§5:
options field, then 'file', then 'sname'), which is the order of `insts`.
The joined value of each code, `none` if absent. -/
def collect (insts : List (UInt8 × Bytes)) (c : UInt8) : Option Bytes :=
  match insts.filter (fun p => p.1 == c) with
  | [] => none
  | l => some (l.foldr (fun p acc => p.2 ++ acc) [])

/-! ### The decoded message -/

/-- Which option area. -/
inductive Area
  | options | file | sname
  deriving DecidableEq, Repr

/-- What the 'sname' or 'file' header field means. -/
inductive FieldContent
  /-- Not overloaded: the "null terminated string" (RFC 2131 Table 1), i.e.
  the octets before the first NUL (all octets if there is none). -/
  | text (s : Bytes)
  /-- Overloaded (RFC 2132 §9.3): the field held options, which are part of
  `Message.opts`. -/
  | options
  deriving DecidableEq, Repr

/-- The meaning of a DHCP message: every header field (RFC 2131 Figure 1,
Table 1, Figure 2) and the joined value of every option. -/
structure Message where
  op : Op
  htype : UInt8
  /-- At most 16. -/
  hlen : UInt8
  hops : UInt8
  xid : UInt32
  secs : UInt16
  /-- Figure 2: the leftmost bit of 'flags'. -/
  broadcast : Bool
  /-- Figure 2: the other 15 bits of 'flags' (MBZ), as a number below 2^15. -/
  reservedFlags : UInt16
  ciaddr : IPv4
  yiaddr : IPv4
  siaddr : IPv4
  giaddr : IPv4
  /-- All 16 octets of 'chaddr'. -/
  chaddr : Bytes
  sname : FieldContent
  file : FieldContent
  /-- The joined value of each option code, in the order of interpretation
  (options field, then 'file', then 'sname'). Never defined at 0 or 255. -/
  opts : UInt8 → Option Bytes

/-- The client hardware address: the first 'hlen' octets of 'chaddr'. -/
def Message.hwAddr (m : Message) : Bytes := m.chaddr.take m.hlen.toNat

def Message.has (m : Message) (c : UInt8) : Bool := (m.opts c).isSome

/-- The typed value of option `c`, if present and valid. -/
def Message.value (m : Message) (c : UInt8) : Option Value :=
  match m.opts c, kindOf c with
  | some v, some k => k.decode v
  | _, _ => none

def Message.msgType (m : Message) : Option MessageType :=
  match m.value 53 with
  | some (.messageType t) => some t
  | _ => none

def Message.addrOpt (m : Message) (c : UInt8) : Option IPv4 :=
  match m.value c with
  | some (.addr a) => some a
  | _ => none

def Message.durationOpt (m : Message) (c : UInt8) : Option Duration :=
  match m.value c with
  | some (.duration d) => some d
  | _ => none

def Message.u16Opt (m : Message) (c : UInt8) : Option UInt16 :=
  match m.value c with
  | some (.u16 x) => some x
  | _ => none

/-- RFC 2132 §9.8: the requested codes, the octets of option 55 (whether or
not each is a code RFC 2132 defines). -/
def Message.prl (m : Message) : Option (List UInt8) := m.opts 55

/-- Whether the message requests code `c` in its 'parameter request
list'. -/
def Message.requests (m : Message) (c : UInt8) : Bool := (m.prl.getD []).contains c

/-- RFC 2132 §9.7. -/
def Message.serverId (m : Message) : Option IPv4 := m.addrOpt 54

/-- RFC 2132 §9.1. -/
def Message.requestedIp (m : Message) : Option IPv4 := m.addrOpt 50

/-! ### Reject reasons and deviations -/

/-- Inputs the RFCs give no reading. -/
inductive Reject
  /-- Shorter than the 236-octet fixed header plus the 4-octet magic cookie
  (RFC 2131 Figure 1, §3). -/
  | tooShort
  /-- RFC 2131 §4.1 uses UDP over IPv4: RFC 791 §3.1 permits at most
  65535 octets including at least 20 IP and 8 UDP header octets. -/
  | tooLong
  /-- 'op' is neither 1 nor 2 (Table 1). -/
  | badOp
  /-- 'hlen' > 16: the address cannot be in 'chaddr' (Figure 1). -/
  | badHlen
  /-- The options field does not begin with 99, 130, 83, 99 (§3). -/
  | badCookie
  /-- An option runs past the end of the options field (§4.1). -/
  | optionsOverrun
  /-- Option 52 in the options field is not one octet of value 1, 2 or 3
  (RFC 2132 §9.3), so it is unknown which fields hold options. -/
  | badOverload
  /-- An option runs past the end of an overloaded 'file' field (§4.1). -/
  | fileOverrun
  /-- An option runs past the end of an overloaded 'sname' field (§4.1). -/
  | snameOverrun
  /-- Option 52 inside 'file' or 'sname': §4.1 "the 'option overload'
  option MUST appear in the 'options' field", which "MUST be interpreted
  first, so that any 'option overload' options may be interpreted". -/
  | overloadOutsideOptions
  /-- No option 53: §3, it "must be included in every DHCP message". -/
  | noMessageType
  /-- Option 53 is not one octet of value 1 to 8 (RFC 2132 §9.6). -/
  | badMessageType
  deriving DecidableEq, Repr

/-- Sender rules a readable input breaks. (The MBZ bits of 'flags' are not
one: "They MUST be set to zero by clients and ignored by servers and relay
agents" (RFC 2131 §2), so a receiver may not reject on them; the client
rule is in `ClientSendMust`.) -/
inductive Deviation
  /-- An area with no 'end' option: "The last option must always be the
  'end' option" (§4.1); overloaded fields "MUST be terminated by an 'end'
  option" (§4.1). -/
  | unterminated (a : Area)
  /-- Octets other than pad after 'end' in an overloaded field: it "MUST be
  followed by 'pad' options to fill the remainder of the field" (§4.1). -/
  | trailing (a : Area)
  /-- 'sname' or 'file' used as a string, with no NUL (Table 1). -/
  | textUnterminated (a : Area)
  /-- The joined value breaks the option's length or value rule
  (RFC 2132 §3 to §9). Split portions (RFC 3396 §6, "Options can be split
  on any octet boundary") are not judged one by one. -/
  | badValue (code : UInt8)
  /-- 'op' does not match the direction of the message type (§3): client
  messages (DHCPDISCOVER, DHCPREQUEST, DHCPDECLINE, DHCPRELEASE,
  DHCPINFORM) carry BOOTREQUEST, server messages (DHCPOFFER, DHCPACK,
  DHCPNAK) carry BOOTREPLY. -/
  | opMismatch
  deriving DecidableEq, Repr

/-- RFC 2131 §3: the magic cookie. -/
def cookie : Bytes := [99, 130, 83, 99]

/-- The fixed header is 236 octets; the options field starts at 236. -/
def optionsOffset : Nat := 236
def snameOffset : Nat := 44
def fileOffset : Nat := 108

def overloadOf (insts : List (UInt8 × Bytes)) : Except Unit (Option Overload) :=
  match collect insts 52 with
  | none => .ok none
  | some v =>
    match Kind.overload.decode v with
    | some (.overload o) => .ok (some o)
    | _ => .error ()

def usesFile (o : Option Overload) : Bool := (o.map Overload.usesFile).getD false
def usesSname (o : Option Overload) : Bool := (o.map Overload.usesSname).getD false

structure AreaScan where
  insts : List (UInt8 × Bytes)
  devs : List Deviation

/-- An overloaded 'file' or 'sname' field (RFC 2131 §4.1): options "MUST
begin with the first octet of the field, MUST be terminated by an 'end'
option, and MUST be followed by 'pad' options". -/
def scanOverloaded (a : Area) (overrun : Reject) (bytes : Bytes) : Except Reject AreaScan :=
  let r := scan bytes
  match r.stop with
  | .overrun => .error overrun
  | .unterminated => .ok ⟨r.insts, [.unterminated a]⟩
  | .ended rest => .ok ⟨r.insts, if rest.all (· == 0) then [] else [.trailing a]⟩

def textField (a : Area) (raw : Bytes) : FieldContent × List Deviation :=
  (.text (raw.takeWhile (· != 0)), if raw.any (· == 0) then [] else [.textUnterminated a])

/-- All option codes that can carry a value (1 to 254). -/
def allCodes : List UInt8 := (List.range 254).map (fun i => UInt8.ofNat (i + 1))

/-- The option-level deviations of an instance list (RFC 2132 §3 to §9 on
the joined value of each code, RFC 3396 §7). -/
def optionDeviations (insts : List (UInt8 × Bytes)) : List Deviation :=
  allCodes.filterMap fun c =>
    match collect insts c, kindOf c with
    | some v, some k => if (k.decode v).isSome then none else some (Deviation.badValue c)
    | _, _ => none

/-- RFC 2131 §3: the message types a client sends. -/
def MessageType.fromClient : MessageType → Bool
  | .discover | .request | .decline | .release | .inform => true
  | .offer | .ack | .nak => false

/-! ### Legal broadcast addresses (RFC 2132 §5.3, RFC 1122 §3.2.1.3) -/

/-- The class network mask of a class A, B or C address; `none` for class D
and E (RFC 1122 §3.2.1.3). -/
def classMask (a : IPv4) : Option IPv4 :=
  if a < 0x80000000 then some 0xFF000000
  else if a < 0xC0000000 then some 0xFFFF0000
  else if a < 0xE0000000 then some 0xFFFFFF00
  else none

/-- The class bits (leading 0, 10, 110) inside the class mask. -/
def classBits (a : IPv4) : IPv4 :=
  if a < 0x80000000 then 0x80000000
  else if a < 0xC0000000 then 0xC0000000
  else 0xE0000000

/-- RFC 1122 §3.2.1.3: the legal broadcast addresses are (c) {-1, -1},
(d) {<Network-number>, -1}, (e) {<Network-number>, <Subnet-number>, -1}
and (f) {<Network-number>, -1, -1}; "IP addresses are not permitted to
have the value 0 or -1 for any of the <Host-number>, <Network-number>, or
<Subnet-number> fields (except in the special cases listed above)", and
{127, <any>} "MUST NOT appear outside a host". `mask` is the subnet mask
in the same message (option 1), which names the subnet field; without it
any subnet mask may name it. -/
def legalBroadcast (mask : Option IPv4) (a : IPv4) : Bool :=
  a == 0xFFFFFFFF ||
  match classMask a with
  | none => false
  | some cm =>
    let netField := cm &&& ~~~(classBits a)
    let net := a &&& netField
    net != 0 && net != netField &&
    ((a ||| cm) == 0xFFFFFFFF ||
      match mask with
      | some sm =>
        let subField := sm &&& ~~~cm
        let sub := a &&& subField
        let hostField := ~~~sm
        (sm &&& cm) == cm && subField != 0 &&
          (hostField &&& (hostField - 1)) != 0 && (a ||| sm) == 0xFFFFFFFF &&
          sub != 0 && sub != subField
      | none =>
        -- No subnet mask in the message: legal when it is {net, subnet, -1}
        -- for some subnet mask (RFC 2132 §5.3 does not tie option 28 to
        -- option 1). With `low` the bits below the class mask, a mask exists
        -- exactly when `low` has a 0 bit (subnet field not -1) and at least
        -- three 1 bits (two for the host field, one for a subnet field
        -- not 0). RFC 1122 §3.2.1.3 requires at least two bits per field;
        -- RFC 950 only recommends contiguous subnet bits.
        let low := a &&& ~~~cm
        let two := low &&& (low - 1)
        low != ~~~cm && (two &&& (two - 1)) != 0)

/-- Value rules that depend on two options of one message: the broadcast
address (option 28) is legal for the subnet mask (option 1). -/
def crossDeviations (insts : List (UInt8 × Bytes)) : List Deviation :=
  let addrOf (c : UInt8) : Option IPv4 :=
    match collect insts c with
    | some v =>
      match Kind.addr.decode v with
      | some (.addr x) => some x
      | _ => none
    | none => none
  match addrOf 28 with
  | some b => if legalBroadcast (addrOf 1) b then [] else [Deviation.badValue 28]
  | none => []

/-- The reading of a datagram. -/
structure Reading where
  msg : Message
  /-- Every option instance, in interpretation order (needed for order rules). -/
  instances : List (UInt8 × Bytes)
  deviations : List Deviation

/-- The reading RFC 2131 and RFC 2132 give a DHCP message `b` (the UDP
payload). -/
def decode (b : Bytes) : Except Reject Reading := do
  if b.length < optionsOffset + 4 then throw .tooShort
  if 65507 < b.length then throw .tooLong
  let op ← match (byteAt b 0).toNat with
    | 1 => pure Op.bootRequest
    | 2 => pure Op.bootReply
    | _ => throw Reject.badOp
  let hlen := byteAt b 2
  if 16 < hlen.toNat then throw .badHlen
  if slice b optionsOffset 4 ≠ cookie then throw .badCookie
  let os := scan (b.drop (optionsOffset + 4))
  let optDevs ← match os.stop with
    | .overrun => throw Reject.optionsOverrun
    | .unterminated => pure [Deviation.unterminated .options]
    -- RFC 2132 §3.2: octets after 'end' are not valid information; they
    -- "should be filled with pad options" (a SHOULD only).
    | .ended _ => pure []
  let ov ← match overloadOf os.insts with
    | .ok o => pure o
    | .error _ => throw Reject.badOverload
  let fileRaw := slice b fileOffset 128
  let snameRaw := slice b snameOffset 64
  -- §4.1: 'file' is interpreted next, then 'sname'.
  let fs ← if usesFile ov then scanOverloaded .file .fileOverrun fileRaw
    else pure ⟨[], []⟩
  let ss ← if usesSname ov then scanOverloaded .sname .snameOverrun snameRaw
    else pure ⟨[], []⟩
  if (fs.insts ++ ss.insts).any (fun p => p.1 == 52) then throw .overloadOutsideOptions
  let insts := os.insts ++ fs.insts ++ ss.insts
  let opts := collect insts
  let t ← match opts 53 with
    | none => throw Reject.noMessageType
    | some v =>
      match Kind.messageType.decode v with
      | some (.messageType t) => pure t
      | _ => throw Reject.badMessageType
  -- §3: BOOTREQUEST from clients, BOOTREPLY from servers.
  let opDevs := if (op == Op.bootRequest) == t.fromClient then [] else [Deviation.opMismatch]
  let flagsHi := byteAt b 10
  let broadcast := decide (128 ≤ flagsHi.toNat)
  let reserved := UInt16.ofNat ((flagsHi.toNat % 128) * 256 + (byteAt b 11).toNat)
  let (fileC, fileDevs) :=
    if usesFile ov then (FieldContent.options, []) else textField .file fileRaw
  let (snameC, snameDevs) :=
    if usesSname ov then (FieldContent.options, []) else textField .sname snameRaw
  pure {
    msg := {
      op := op
      htype := byteAt b 1
      hlen := hlen
      hops := byteAt b 3
      xid := word32 b 4
      secs := be16 (byteAt b 8) (byteAt b 9)
      broadcast := broadcast
      reservedFlags := reserved
      ciaddr := word32 b 12
      yiaddr := word32 b 16
      siaddr := word32 b 20
      giaddr := word32 b 24
      chaddr := slice b 28 16
      sname := snameC
      file := fileC
      opts := opts }
    instances := insts
    deviations := opDevs ++ optDevs ++ fs.devs ++ ss.devs ++ snameDevs ++ fileDevs ++
      optionDeviations insts ++ crossDeviations insts }

/-! ### Which reject reasons an input actually has

Each reason is stated on its own, needing only the data it depends on, so
a decoder may check the rules in any order the data allows. -/

def lenOk (b : Bytes) : Prop := optionsOffset + 4 ≤ b.length
def optScan (b : Bytes) : ScanResult := scan (b.drop (optionsOffset + 4))

/-- The overload mode, when the options field scans without overrun and its
option 52 is valid. -/
def OverloadIs (b : Bytes) (o : Option Overload) : Prop :=
  lenOk b ∧ (optScan b).stop ≠ .overrun ∧ overloadOf (optScan b).insts = .ok o

/-- The instances of the overloaded fields, when they scan without overrun. -/
def ExtraInsts (b : Bytes) (fi si : List (UInt8 × Bytes)) : Prop :=
  ∃ o, OverloadIs b o ∧
    (if usesFile o then (∃ s, scanOverloaded .file .fileOverrun (slice b fileOffset 128) = .ok s
        ∧ s.insts = fi) else fi = []) ∧
    (if usesSname o then (∃ s, scanOverloaded .sname .snameOverrun (slice b snameOffset 64) = .ok s
        ∧ s.insts = si) else si = [])

def Violates (b : Bytes) : Reject → Prop
  | .tooShort => ¬ lenOk b
  | .tooLong => 65507 < b.length
  | .badOp => lenOk b ∧ (byteAt b 0).toNat ≠ 1 ∧ (byteAt b 0).toNat ≠ 2
  | .badHlen => lenOk b ∧ 16 < (byteAt b 2).toNat
  | .badCookie => lenOk b ∧ slice b optionsOffset 4 ≠ cookie
  | .optionsOverrun => lenOk b ∧ (optScan b).stop = .overrun
  | .badOverload => lenOk b ∧ (optScan b).stop ≠ .overrun ∧
      ∃ e, overloadOf (optScan b).insts = .error e
  | .fileOverrun => ∃ o, OverloadIs b o ∧ usesFile o ∧
      (scan (slice b fileOffset 128)).stop = .overrun
  | .snameOverrun => ∃ o, OverloadIs b o ∧ usesSname o ∧
      (scan (slice b snameOffset 64)).stop = .overrun
  | .overloadOutsideOptions => ∃ fi si, ExtraInsts b fi si ∧ (fi ++ si).any (fun p => p.1 == 52)
  | .noMessageType => ∃ fi si, ExtraInsts b fi si ∧
      collect ((optScan b).insts ++ fi ++ si) 53 = none
  | .badMessageType => ∃ fi si v, ExtraInsts b fi si ∧
      collect ((optScan b).insts ++ fi ++ si) 53 = some v ∧ Kind.messageType.decode v = none

/-- `b` obeys every format rule and means `m`. -/
def Conforms (b : Bytes) (m : Message) : Prop :=
  ∃ rd, decode b = .ok rd ∧ rd.msg = m ∧ rd.deviations = []

/-- The error a decoder reports. -/
inductive DecodeError
  | reject (r : Reject)
  | deviation (d : Deviation)

/-- The decoder contract (Part 1). Accept only with the RFC reading; reject
an unreadable input naming a rule it breaks; reject a readable one only
for a deviation it has. A conforming input is therefore always accepted. -/
def DecoderCorrect (dec : Bytes → Except DecodeError Message) : Prop :=
  ∀ b, match dec b with
    | .ok m => ∃ rd, decode b = .ok rd ∧ rd.msg = m
    | .error (.reject r) => (∀ rd, decode b ≠ .ok rd) ∧ Violates b r
    | .error (.deviation d) => ∃ rd, decode b = .ok rd ∧ d ∈ rd.deviations

/-- The encoder contract (Part 1): whatever an encoder emits for `m`
conforms and means `m`, and every message that has a conforming encoding
gets one. The free choices are the ones the format leaves open: option
order, pads, whether and where a value is split into portions (RFC 3396
§6, "Options can be split on any octet boundary"; a value longer than 255
octets must be), use of 'file' and 'sname' for options, octets after
'end' in the options field and after the NUL of 'sname'/'file' text. The
RFC 3396 §6 rules on portions (in sequence in the aggregate buffer, the
same code, lengths adding up to the value) hold by construction: the
meaning is the joined value in that order. -/
def EncoderCorrect (enc : Message → Option Bytes) : Prop :=
  (∀ m b, enc m = some b → Conforms b m) ∧
  (∀ m, (∃ b, Conforms b m) → (enc m).isSome)

/-- RFC 2132 §2 and §3.2, recommendations on an encoding: octets after the
options field's 'end' are pads, and NVT ASCII options carry no trailing
NUL. RFC 3396 §4: "A DHCP protocol agent SHOULD NOT split an option as
described in this document unless it has no choice, or it knows that its
peer can properly handle split options". `peerSplits` says the agent knows
that; `limit` is the size the encoding must fit (the agent has no choice
when no encoding of the same message within `limit` holds that option in
one piece). -/
def EncodingShould (peerSplits : Bool) (limit : Nat) (b : Bytes) : Prop :=
  (∀ rest, (optScan b).stop = .ended rest → rest.all (· == 0)) ∧
  ∀ rd, decode b = .ok rd →
    (∀ c v, kindOf c = some (.text true) → rd.msg.opts c = some v → v.getLast? ≠ some 0) ∧
    (∀ c, 1 < (rd.instances.filter (fun p => p.1 == c)).length → peerSplits = false →
      ¬ ∃ b' rd', b'.length ≤ limit ∧ decode b' = .ok rd' ∧ rd'.msg = rd.msg ∧
        rd'.deviations = [] ∧ (rd'.instances.filter (fun p => p.1 == c)).length ≤ 1)

/-! ## Part 2: what each message must carry -/

/-- A requirement level from the tables of RFC 2131 §4.3 and §4.4. -/
inductive Req
  | must | mustNot | may | should | shouldNot
  deriving DecidableEq, Repr

def Req.mustHold : Req → Bool → Prop
  | .must, p => p = true
  | .mustNot, p => p = false
  | _, _ => True

def Req.shouldHold : Req → Bool → Prop
  | .should, p => p = true
  | .shouldNot, p => p = false
  | r, p => r.mustHold p

/-- A message a client sends, with the data its rules refer to
(RFC 2131 §4.3.2 Table 4, §4.4 Table 5). -/
inductive ClientSend
  /-- §4.4.1, §4.4.4: `dst` is the IP destination the client chose, the
  limited broadcast or a DHCP server it knows. -/
  | discover (dst : IPv4)
  /-- §4.4.3: `addr` is the externally configured address. -/
  | inform (addr : IPv4)
  /-- §4.3.2 SELECTING: the chosen DHCPOFFER, and the 'secs' and IP
  destination of the DHCPDISCOVER (§3.1 step 3). §4.1 permits a fresh
  transaction identifier on a retransmission. -/
  | requestSelecting (offer : Message) (discoverSecs : UInt16) (discoverDst : IPv4)
      (retransmit : Bool)
  /-- §4.3.2 INIT-REBOOT: the remembered address. -/
  | requestInitReboot (known : IPv4)
  /-- §4.3.2 RENEWING (also a renewal from BOUND before T1, §4.4.5): the
  client address and the leasing server. -/
  | requestRenewing (addr server : IPv4)
  /-- §4.3.2 REBINDING. -/
  | requestRebinding (addr : IPv4)
  /-- §3.1 step 5, §4.4.1: the address found in use and its server. -/
  | decline (addr server : IPv4)
  /-- §3.1 step 6, §4.4.6. -/
  | release (addr server : IPv4)

def ClientSend.type : ClientSend → MessageType
  | .discover _ => .discover
  | .inform _ => .inform
  | .requestSelecting .. | .requestInitReboot _ | .requestRenewing .. | .requestRebinding _ => .request
  | .decline .. => .decline
  | .release .. => .release

def ClientSend.declineOrRelease : ClientSend → Bool
  | .decline .. | .release .. => true
  | _ => false

/-- RFC 2131 Table 5 'ciaddr', Table 4. -/
def ClientSend.ciaddr : ClientSend → IPv4
  | .discover _ => 0
  | .inform a => a
  | .requestSelecting .. => 0
  | .requestInitReboot _ => 0
  | .requestRenewing a _ => a
  | .requestRebinding a => a
  | .decline .. => 0
  | .release a _ => a

/-- RFC 2131 Table 5 (options), with Table 4 for the DHCPREQUEST states.
Codes 128 to 254 are the "Site-specific" row; codes not listed are "All
others". -/
def clientOptionRule (s : ClientSend) (c : UInt8) : Req :=
  let dr := s.declineOrRelease
  match c.toNat with
  | 50 =>
    match s with
    | .discover _ => .may
    | .inform _ => .mustNot
    | .requestSelecting .. => .must
    | .requestInitReboot _ => .must
    | .requestRenewing .. => .mustNot
    | .requestRebinding _ => .mustNot
    | .decline .. => .must
    | .release .. => .mustNot
  | 51 =>
    match s with
    | .inform _ => .mustNot
    | _ => if dr then .mustNot else .may
  | 52 => .may
  | 53 => .must
  | 54 =>
    match s with
    | .requestSelecting .. | .decline .. | .release .. => .must
    | _ => .mustNot
  | 55 => if dr then .mustNot else .may
  | 56 => if dr then .should else .shouldNot
  | 57 => if dr then .mustNot else .may
  | 60 => if dr then .mustNot else .may
  | 61 => .may
  | _ => if dr then .mustNot else .may

/-- The MUSTs on a message a client sends, as the allowed set. `hw` is the
client's hardware address and `htype` its type (Table 5 'chaddr', 'htype',
'hlen'; §4.4.1 "MUST include its hardware address in the 'chaddr'
field"). -/
def ClientSendMust (htype : UInt8) (hw : Bytes) (s : ClientSend) (m : Message) : Prop :=
  m.op = .bootRequest ∧                                   -- §3, Table 5
  m.htype = htype ∧ m.hlen.toNat = hw.length ∧ m.hwAddr = hw ∧
  m.hops = 0 ∧                                            -- Table 5
  m.yiaddr = 0 ∧ m.siaddr = 0 ∧ m.giaddr = 0 ∧            -- Table 5
  m.reservedFlags = 0 ∧                                   -- §2 MBZ
  m.ciaddr = s.ciaddr ∧                                   -- Table 4, Table 5
  m.msgType = some s.type ∧                               -- §3, Table 5
  (∀ c, (clientOptionRule s c).mustHold (m.has c)) ∧       -- Table 5
  (match s with
   | .requestSelecting offer secs _ retry =>
     -- §4.3.2, §4.4.1: server identifier of the chosen server, requested IP
     -- = its 'yiaddr', initial 'xid' from the DHCPOFFER; §4.1 permits a
     -- fresh 'xid' on retry; §3.1 step 3: same 'secs'.
     m.serverId = offer.serverId ∧ m.serverId.isSome ∧
     m.requestedIp = some offer.yiaddr ∧ (retry = false → m.xid = offer.xid) ∧ m.secs = secs
   | .requestInitReboot a => m.requestedIp = some a       -- §4.3.2, §4.4.2
   | .decline a srv =>
     -- Table 5: 'secs' 0, 'flags' 0; requested IP and server identifier MUST.
     m.requestedIp = some a ∧ m.serverId = some srv ∧ m.secs = 0 ∧ m.broadcast = false
   | .release _ srv =>
     m.serverId = some srv ∧ m.secs = 0 ∧ m.broadcast = false
   | _ => True)

/-- RFC 2131 SHOULDs on client messages: BROADCAST bit when the client
cannot receive unicast before configuration (§4.1, Table 5); 'message'
option per Table 5; 'maximum DHCP message size' in DHCPDISCOVER and
DHCPREQUEST (§3.5); no lease time in DHCPINFORM (§4.4.3). -/
def ClientSendShould (needsBroadcast : Bool) (s : ClientSend) (m : Message) : Prop :=
  (∀ c, (clientOptionRule s c).shouldHold (m.has c)) ∧
  (s.declineOrRelease = false → m.broadcast = needsBroadcast) ∧
  (s.type = .discover ∨ s.type = .request → m.has 57 = true) ∧
  -- §4.4.3: "The client SHOULD NOT request lease time parameters."
  (s.type = .inform → ∀ l, m.prl = some l → ¬ (51 ∈ l ∨ 58 ∈ l ∨ 59 ∈ l))

/-- Rules across all messages one client sends, in order (RFC 2131 §2,
§3.1 step 6, §3.2 step 1, §4.2, §4.3.2): once a 'client identifier' is
used, every later message carries the same one; once a DHCPDISCOVER
carries a 'parameter request list', every later DHCPDISCOVER, DHCPREQUEST
and DHCPINFORM carries the same list (§3.5, §4.3.2, §4.4.1). -/
def ClientSessionMust (msgs : List Message) : Prop :=
  ∀ i j, i < j → ∀ (hi : i < msgs.length) (hj : j < msgs.length),
    let a := msgs[i]
    let b := msgs[j]
    (∀ id, a.opts 61 = some id → b.opts 61 = some id) ∧
    (a.msgType = some .discover → ∀ l, a.opts 55 = some l →
      b.msgType = some .discover ∨ b.msgType = some .request ∨ b.msgType = some .inform →
      b.opts 55 = some l)

/-- A message a server sends, with the client message it answers. -/
inductive ServerSend
  | offer (req : Message)
  | ackRequest (req : Message)
  | ackInform (req : Message)
  | nak (req : Message)

def ServerSend.req : ServerSend → Message
  | .offer r | .ackRequest r | .ackInform r | .nak r => r

def ServerSend.type : ServerSend → MessageType
  | .offer _ => .offer
  | .ackRequest _ | .ackInform _ => .ack
  | .nak _ => .nak

/-- The client message type each reply answers (Table 3 'xid' row, §4.3.5). -/
def ServerSend.reqType : ServerSend → MessageType
  | .offer _ => .discover
  | .ackRequest _ | .nak _ => .request
  | .ackInform _ => .inform

/-- RFC 2131 Table 3 (options), with the 'client identifier' row of RFC 6842
§3. For a DHCPACK to a DHCPINFORM, §4.3.5 "The
server MUST NOT send a lease expiration time" (51) and §3.4 "without ...
including lease time parameters" (58 and 59, no requirement word: SHOULD
NOT). -/
def serverOptionRule (s : ServerSend) (c : UInt8) : Req :=
  let isNak := match s with | .nak _ => true | _ => false
  match c.toNat with
  | 50 => .mustNot
  | 51 =>
    match s with
    | .offer _ | .ackRequest _ => .must
    | _ => .mustNot
  | 52 => if isNak then .mustNot else .may
  | 53 => .must
  | 54 => .must
  | 55 => .mustNot
  | 56 => .should
  | 57 => .mustNot
  | 58 | 59 =>
    match s with
    | .nak _ => .mustNot
    | .ackInform _ => .shouldNot
    | _ => .may
  | 60 => .may
  -- RFC 6842 §3 replaces the RFC 2131 row: "Client identifier (if sent by
  -- client)" MUST, "(if not sent by client)" MUST NOT, in all three.
  | 61 => if s.req.has 61 then .must else .mustNot
  | _ => if isNak then .mustNot else .may

/-- A DHCPREQUEST from INIT-REBOOT (Table 4: no server identifier,
requested IP present, 'ciaddr' zero). -/
def Message.isInitRebootRequest (m : Message) : Bool :=
  m.msgType == some .request && !m.has 54 && m.has 50 && m.ciaddr == 0

/-- The address a DHCPREQUEST asks for (Table 4): 'ciaddr' in RENEWING and
REBINDING, else the 'requested IP address' (SELECTING, INIT-REBOOT). -/
def Message.requestAddr (m : Message) : Option IPv4 :=
  if m.ciaddr ≠ 0 then some m.ciaddr else m.requestedIp

/-- The MUSTs on a server reply (RFC 2131 Table 3, §4.1, §4.3), as the
allowed set. `self` holds the server's own addresses: §4.1 "A DHCP server
always returns its own address in the 'server identifier' option". -/
def ServerSendMust (self : IPv4 → Prop) (s : ServerSend) (m : Message) : Prop :=
  let req := s.req
  req.msgType = some s.reqType ∧
  m.op = .bootReply ∧
  -- Table 3 'htype', 'hlen' with 'chaddr' copied: the client's hardware
  -- address type and length.
  m.htype = req.htype ∧ m.hlen = req.hlen ∧
  m.hops = 0 ∧ m.xid = req.xid ∧ m.secs = 0 ∧
  (match s with
   | .offer _ => m.ciaddr = 0
   | .ackRequest _ | .ackInform _ => m.ciaddr = req.ciaddr ∨ m.ciaddr = 0
   | .nak _ => m.ciaddr = 0) ∧
  (match s with
   | .nak _ => m.yiaddr = 0 ∧ m.siaddr = 0
   -- §3.1 step 4: "The 'yiaddr' field in the DHCPACK messages is filled in
   -- with the selected network address": the address the request names.
   | .ackRequest _ => req.requestAddr = some m.yiaddr
   | _ => True) ∧
  m.reservedFlags = req.reservedFlags ∧
  (if (match s with | .nak _ => true | _ => false) && req.giaddr != 0 && req.isInitRebootRequest
   then m.broadcast = true                               -- §4.3.2
   else m.broadcast = req.broadcast) ∧
  m.giaddr = req.giaddr ∧ m.chaddr = req.chaddr ∧
  m.msgType = some s.type ∧
  (∀ c, (serverOptionRule s c).mustHold (m.has c)) ∧
  -- RFC 6842 §3: "the server MUST return the 'client identifier' option,
  -- unaltered, in its response message".
  (∀ id, req.opts 61 = some id → m.opts 61 = some id) ∧
  (∃ a, m.serverId = some a ∧ self a) ∧
  (match s with
   | .offer _ | .ackRequest _ => (m.durationOpt 51).isSome
   | _ => True)

/-- Option codes that are configuration parameters for the §4.3.1 rules:
exclude message controls whose rules are Table 3, but include configurable
renewal and rebinding intervals (RFC 2132 §9.11 and §9.12). -/
def isConfigParam (c : UInt8) : Bool :=
  (!(50 ≤ c.toNat && c.toNat ≤ 61) || c == 58 || c == 59) && c != 0 && c != 255

/-- RFC 2131 §3.3, §4.4.5: strict time order. Infinity is later than
every finite time and is not earlier than itself. -/
def durBefore : Duration → Duration → Bool
  | .seconds a, .seconds b => a < b
  | .seconds _, .infinity => true
  | .infinity, .infinity => false
  | .infinity, .seconds _ => false

def durLe : Duration → Duration → Bool
  | .seconds a, .seconds b => a ≤ b
  | _, .infinity => true
  | .infinity, .seconds _ => false

def Duration.scale (k : Nat) : Duration → Duration
  | .seconds n => .seconds (k * n)
  | .infinity => .infinity

/-- RFC 2131 §4.4.5 on the times a server sends: "T1 MUST be earlier than
T2, which, in turn, MUST be earlier than the time at which the client's
lease will expire", where "T1 defaults to (0.5 * duration_of_lease). T2
defaults to (0.875 * duration_of_lease)". Times are multiplied by 8 so the
defaults are exact. -/
def ServerTimesMust (m : Message) : Prop :=
  let t1 := (m.durationOpt 58).map (Duration.scale 8)
  let t2 := (m.durationOpt 59).map (Duration.scale 8)
  match m.durationOpt 51 with
  | some lease =>
    let e1 := t1.getD (lease.scale 4)
    let e2 := t2.getD (lease.scale 7)
    (durBefore e1 e2 = true ∧ durBefore e2 (lease.scale 8) = true) ∨
      (lease = .infinity ∧ e1 = .infinity ∧ e2 = .infinity)
  | none =>
    ∀ a b, t1 = some a → t2 = some b → durBefore a b = true

/-- The IPv4 header (20 octets, no IP options) and the UDP header (8
octets) around a DHCP message. RFC 2131 §2 counts both in the "message of
up to 576 octets, the minimum IP datagram size": 236 + 312 + 28 = 576. -/
def ipUdpHeaders : Nat := 28

/-- Byte-level MUSTs on a server reply: RFC 2132 §3.3 "If both the subnet
mask and the router option are specified in a DHCP reply, the subnet mask
option MUST be first". RFC 3396 §7 treats split portions as one option;
order is measured at its first portion, as for `InRequestedOrder`.
RFC 2131 §3.5 and RFC 2132 §9.10, the reply fits
the client's 'maximum DHCP message size', and without that option it fits
the 576 octets of RFC 2131 §2. Both limits count the IP datagram, so the
DHCP message (`b`, the UDP payload) is at most the limit less 28 octets of
IP and UDP headers: 548 octets without option 57, the 236-octet header
and a 312-octet 'options' field. -/
def ServerBytesMust (s : ServerSend) (b : Bytes) : Prop :=
  (∀ rd, decode b = .ok rd →
    rd.msg.has 1 = true → rd.msg.has 3 = true →
      rd.instances.findIdx (fun p => p.1 == 1) <
        rd.instances.findIdx (fun p => p.1 == 3)) ∧
  (match s.req.u16Opt 57 with
   | some n => b.length + ipUdpHeaders ≤ n.toNat
   | none => b.length + ipUdpHeaders ≤ 576)

/-- The number of codes in `cs` for which `m` carries the selected value. -/
def carried (want : UInt8 → Option Bytes) (m : Message) (cs : List UInt8) : Nat :=
  (cs.filter (fun c => (want c).isSome && m.opts c == want c)).length

/-- An alternative 'sname' or 'file' for the maximality rule: the same, or
emptied (Table 3: "Server host name or options", "Client boot file name or
options", MAY content), or used for options. -/
def FieldContent.altOf (orig alt : FieldContent) : Prop :=
  alt = orig ∨ alt = .text [] ∨ alt = .options

/-- RFC 2131 §4.3.1 (and §4.3.5 for DHCPINFORM): the parameters a server
returns. `want c` is the value the §4.3.1 rules select for code `c` (see
`ServerConfig.SelectOk`), `none` when no rule supplies one. A requested
parameter with no value "MUST NOT" be returned; a selected value is
returned exactly, or left out only when "as many of the requested
parameters as possible" do not fit. The alternatives it is measured
against carry any subset of the selected values and may drop everything
the server is only allowed to send: unselected options whose Table 3 rule
is not MUST (unrequested MAY parameters, site-specific options, 'message',
T1 and T2), the server host name and boot file name; and they may use
'sname' and 'file' for options (option 52). Optional content never pushes
out a requested parameter: no such alternative that still meets the
message, encoding and size MUSTs carries more requested values. Among
replies carrying the same number of requested values, maximize the other
selected values too.
Unrequested parameters with no selected value are "All others: MAY"
(Table 3). -/
def ServerParamsMust (self : IPv4 → Prop) (want : UInt8 → Option Bytes) (s : ServerSend)
    (m : Message) : Prop :=
  match s with
  | .nak _ => True
  | _ =>
    let sel := fun c => isConfigParam c && (want c).isSome
    let requested := allCodes.filter s.req.requests
    (∀ c, isConfigParam c = true → s.req.requests c = true → want c = none →
      m.has c = false) ∧
    (∀ c v, isConfigParam c = true → want c = some v → m.opts c = some v ∨ m.opts c = none) ∧
    (∀ m', { m' with opts := m.opts, sname := m.sname, file := m.file } = m →
      FieldContent.altOf m.sname m'.sname → FieldContent.altOf m.file m'.file →
      (∀ c, sel c = false → c ≠ 52 →
        m'.opts c = m.opts c ∨ (m'.opts c = none ∧ serverOptionRule s c ≠ .must)) →
      (∀ c, sel c = true → m'.opts c = want c ∨ m'.opts c = none) →
      ServerSendMust self s m' → ServerTimesMust m' →
      (∃ b', Conforms b' m' ∧ ServerBytesMust s b') →
      carried want m' requested ≤ carried want m requested ∧
      (carried want m' requested = carried want m requested →
        carried want m' allCodes ≤ carried want m allCodes))

/-- RFC 2131 SHOULDs on server replies: 'message' option (Table 3); no
'yiaddr' in DHCPACK to DHCPINFORM (§4.3.5); a DHCPACK's parameters do not
conflict with the DHCPOFFER it follows (§3.1 step 4, §4.3.2); §4.4.5 "The
server SHOULD return T1 and T2" in a DHCPOFFER and a DHCPACK to a
DHCPREQUEST (their values are in `ServerStepShould`). -/
def ServerSendShould (s : ServerSend) (priorOffer : Option Message) (m : Message) : Prop :=
  (∀ c, (serverOptionRule s c).shouldHold (m.has c)) ∧
  (match s with | .ackInform _ => m.yiaddr = 0 | _ => True) ∧
  (match s, priorOffer with
   | .ackRequest _, some o => ∀ c, isConfigParam c → o.has c → m.has c → m.opts c = o.opts c
   | _, _ => True) ∧
  (match s with
   | .offer _ | .ackRequest _ => m.has 58 = true ∧ m.has 59 = true
   | _ => True)

/-- The requested options of a datagram, in the order they appear, are in
the order of the client's 'parameter request list' `l` (RFC 2132 §9.8). An
option split into portions (RFC 3396) counts at its first portion. -/
def InRequestedOrder (l : List UInt8) (b : Bytes) : Prop :=
  ∀ rd, decode b = .ok rd →
    let sent := ((rd.instances.map (·.1)).filter (fun c => l.contains c)).eraseDups
    sent = (l.filter (fun c => sent.contains c)).eraseDups

/-- RFC 2132 §9.8: "The DHCP server is not required to return the options
in the requested order, but MUST try to insert the requested options in
the order requested by the client." The server may fall back on another
order only when it has to: a reply `b` whose requested options are out of
order breaks the MUST when the same message `m` has an encoding with them
in order that still meets the byte MUSTs (`ServerBytesMust`: size limit,
subnet mask before router). -/
def ServerOrderMust (s : ServerSend) (m : Message) (b : Bytes) : Prop :=
  ∀ l, s.req.prl = some l → ¬ InRequestedOrder l b →
    ¬ ∃ b', Conforms b' m ∧ ServerBytesMust s b' ∧ InRequestedOrder l b'

/-! ## Part 3: where messages go -/

/-- RFC 2131 §4.1: client to server messages go to UDP port 67. -/
def serverPort : Nat := 67
/-- RFC 2131 §4.1: server to client messages go to UDP port 68. -/
def clientPort : Nat := 68
def limitedBroadcast : IPv4 := 0xFFFFFFFF

/-- An IP datagram's addressing. `linkBroadcast`: sent to the link-layer
broadcast address; otherwise to `linkDst` when given. -/
structure Dest where
  srcIp : Option IPv4
  dstIp : IPv4
  dstPort : Nat
  linkBroadcast : Bool
  linkDst : Option Bytes
  /-- RFC 791 §3.1: the actual IPv4 header length, including options. -/
  ipHeaderLength : Nat := 20

/-- RFC 2131 §4.1, RFC 791 §3.1 and RFC 768: a DHCP payload fits its
actual IPv4 datagram. The four-bit IHL counts 32-bit words. -/
def DatagramSizeOk (b : Bytes) (d : Dest) : Prop :=
  20 ≤ d.ipHeaderLength ∧ d.ipHeaderLength ≤ 60 ∧ d.ipHeaderLength % 4 = 0 ∧
    b.length + d.ipHeaderLength + 8 ≤ 65535

/-- Client message addressing (RFC 2131 §3.1 step 3, §4.1, §4.3.2, §4.4.1
to §4.4.4). `known` is a DHCP server address the client knows, if any.
"DHCP messages broadcast by a client prior to that client obtaining its IP
address must have the source address field in the IP header set to 0". -/
def ClientDestOk (s : ClientSend) (known : Option IPv4) (d : Dest) : Prop :=
  let bcast := d.dstIp = limitedBroadcast ∧ d.linkBroadcast = true
  let toKnown := ∃ a, known = some a ∧ d.dstIp = a
  d.dstPort = serverPort ∧
  match s with
  | .discover dst =>
    d.dstIp = dst ∧ (bcast ∨ toKnown) ∧ d.srcIp = some 0
  | .requestSelecting _ _ dst _ =>
    -- §3.1 step 3: "sent to the same IP broadcast address as the original
    -- DHCPDISCOVER message"; §4.4.4 lets that be a known server.
    d.dstIp = dst ∧ (dst = limitedBroadcast → d.linkBroadcast = true) ∧ d.srcIp = some 0
  | .requestInitReboot _ => (bcast ∨ toKnown) ∧ d.srcIp = some 0
  | .requestRenewing a srv => d.dstIp = srv ∧ d.srcIp = some a
  | .requestRebinding a => bcast ∧ d.srcIp = some a
  | .decline .. => bcast ∧ d.srcIp = some 0
  | .release a srv => d.dstIp = srv ∧ d.srcIp = some a
  | .inform a => (bcast ∨ toKnown) ∧ d.srcIp = some a

/-- Server reply addressing (RFC 2131 §4.1, §3.2 step 2, §4.3.2, §4.3.5).
The INFORM-specific direct unicast rule (§3.4, §4.3.5) overrides the
general giaddr rule; the request's broadcast flag does not change it. -/
def ReplyDestOk (canUnicast : IPv4 → Bytes → Bool)
    (s : ServerSend) (reply : Message) (d : Dest) : Prop :=
  let req := s.req
  let toRelay := d.dstIp = req.giaddr ∧ d.dstPort = serverPort
  let bcast := d.dstIp = limitedBroadcast ∧ d.linkBroadcast = true ∧ d.dstPort = clientPort
  let fallback := legalBroadcast none d.dstIp = true ∧
    d.linkBroadcast = true ∧ d.dstPort = clientPort
  let toCiaddr := d.dstIp = req.ciaddr ∧ d.dstPort = clientPort ∧ d.linkBroadcast = false
  let toHw := d.dstIp = reply.yiaddr ∧ d.linkBroadcast = false ∧
    d.linkDst = some req.hwAddr ∧ d.dstPort = clientPort
  match s with
  | .nak _ => if req.giaddr ≠ 0 then toRelay else bcast
  | .ackInform _ => toCiaddr
  | _ =>
    if req.giaddr ≠ 0 then toRelay
    else if req.ciaddr ≠ 0 then toCiaddr
    else if req.broadcast then bcast
    -- "If unicasting is not possible, the message MAY be sent as an IP
    -- broadcast".
    else toHw ∨ (canUnicast reply.yiaddr req.hwAddr = false ∧ fallback)

/-! ## Part 4: behavior -/

/-! ### Server -/

/-- RFC 2131 §4.2: the client is identified by its 'client identifier' if
present, else by the contents of 'chaddr'. -/
inductive ClientKey
  | clientId (id : Bytes)
  | hw (htype : UInt8) (addr : Bytes)
  /-- RFC 2131 §2.1: identifiers are scoped to an IP subnet. -/
  | scoped (subnet : IPv4) (client : ClientKey)
  deriving DecidableEq

def Message.key (m : Message) : ClientKey :=
  match m.opts 61 with
  | some id => .clientId id
  | none => .hw m.htype m.hwAddr

/-- Times are seconds on one clock; `none` is never (infinity). -/
def ltT : Option Nat → Option Nat → Bool
  | some x, some y => x < y
  | some _, none => true
  | none, _ => false

/-- The time from `now` to the moment `t`, as a message carries it
(§3.3: "times are represented in DHCP messages as relative times"). -/
def relTo (now : Nat) : Option Nat → Duration
  | some t => .seconds (t - now)
  | none => .infinity

/-- A binding (RFC 2131 §2.1, §4.3): the client's address, the expiry and
T1 and T2 the server committed (moments on the server's clock, `none` =
infinity), the configuration parameters recorded for the client, and
whether the client released it (§4.3.4: the address is "not allocated";
"The server SHOULD retain a record of the client's initialization
parameters"). A binding past its expiry, or released, is the client's
"previous address" of §4.3.1. -/
structure Binding where
  addr : IPv4
  expiry : Option Nat
  t1 : Option Nat
  t2 : Option Nat
  params : UInt8 → Option Bytes
  released : Bool

/-- The server's binding database (RFC 2131 §2.1, §4). -/
structure ServerDb where
  binding : ClientKey → Option Binding
  /-- Addresses marked "not available" (§4.3.3). -/
  unavailable : IPv4 → Prop
  /-- §4.3.1: "The server may choose to record the address as offered to
  the client": the client an address is on record as offered to. -/
  offered : IPv4 → Option ClientKey

/-- The step leaves bindings and unavailable addresses as they were. The
record of offers is the server's own bookkeeping: "servers have not
committed any network address assignments on the basis of a DHCPOFFER" and
"may use an implementation-specific timeout mechanism to decide when to
reuse an offered address" (§4.3.2), so the MUSTs leave it free. -/
def ServerDb.sameLeases (db db' : ServerDb) : Prop :=
  db'.binding = db.binding ∧ db'.unavailable = db.unavailable

/-- The client's current binding at `now`: recorded, not released, not
expired. -/
def ServerDb.active (db : ServerDb) (now : Nat) (k : ClientKey) : Option Binding :=
  match db.binding k with
  | some b => if !b.released && ltT (some now) b.expiry then some b else none
  | none => none

/-- §4.3.1: "The client's previous address as recorded in the client's (now
expired or released) binding". -/
def ServerDb.previous (db : ServerDb) (now : Nat) (k : ClientKey) : Option IPv4 :=
  match db.binding k, db.active now k with
  | some b, none => some b.addr
  | _, _ => none

/-- An address may be given to `k` at `now`: not marked unavailable
(§4.3.3) and not allocated to another client by a current binding (§1.6:
"Guarantee that any specific network address will not be in use by more
than one DHCP client at a time"; an expired lease frees its address). -/
def ServerDb.mayGive (db : ServerDb) (now : Nat) (k : ClientKey) (a : IPv4) : Prop :=
  ¬ db.unavailable a ∧ ∀ k', k' ≠ k → ∀ b, db.active now k' = some b → b.addr ≠ a

/-- What a server is configured with (RFC 2131 §4.3.1). `netOf` locates
the client's network and `subnetOf` converts that address to the canonical
subnet used by binding, parameter and address-pool lookups. -/
structure ServerConfig where
  /-- "the server has been explicitly configured with a default value for
  the parameter". -/
  explicit : UInt8 → Option Bytes
  /-- Actual Host Requirements parameter recognition, fixed for the run
  (RFC 2131 §4.3.1), not a per-response omission choice. -/
  recognizesHostParameter : UInt8 → Bool
  /-- The bounded keepalive default; the shared HostDefaults catalog
  determines values, not a caller-supplied table. Client capability flags
  do not restrict what a server can supply to other hosts. -/
  hostContext : DhcpHostDefaults.Context := {}
  /-- "parameters specific to this client (as identified by the contents of
  'chaddr' or 'client identifier' ...)". -/
  perClient : ClientKey → UInt8 → Option Bytes
  /-- "parameters specific to this client's class", keyed by the class
  identifier octets, so the lookup is the "exact match between the client's
  vendor class identifiers and the client's classes identified in the
  server". -/
  perClass : Bytes → UInt8 → Option Bytes
  /-- "Parameters with non-default values on the client's subnet". -/
  perSubnet : IPv4 → UInt8 → Option Bytes
  /-- "the server's pool of available addresses" for a subnet. -/
  pool : IPv4 → IPv4 → Prop
  /-- RFC 2131 §2.1, §4.3.2: the canonical subnet number of an address,
  determined by the local or remote subnet mask. Addresses on the same
  subnet have the same number, including different relay addresses. -/
  subnetOf : IPv4 → IPv4
  /-- RFC 1122 §3.3.6: the actual mask for each canonical client subnet,
  including remote subnets. Used to derive its standard broadcast. -/
  subnetMask : IPv4 → IPv4
  /-- RFC 2131 §4.1: the server's knowledge of which of its addresses is
  reachable from a client's subnet. This is network knowledge, not a
  per-response permission to disregard reachability. -/
  reachable : IPv4 → IPv4 → Prop
  /-- RFC 2132 §9.13: class identifiers this server can interpret. -/
  understandsClass : Bytes → Bool
  /-- RFC 2132 §8.4: whether vendor-specific information can be
  interpreted, including through configuration when option 60 is absent. -/
  understandsVendor : Option Bytes → Bool
  /-- RFC 2131 §4.1: whether the network interface can deliver a unicast
  to this IP and hardware address. The broadcast fallback is conditional
  on this capability, not a free choice on each reply. -/
  canUnicast : IPv4 → Bytes → Bool
  /-- "a locally configured default lease time". -/
  defaultLease : Duration
  /-- §4.3.2: addresses whose leases the server has "local administrative
  authority" to extend. -/
  authority : IPv4 → Prop

/-- RFC 2131 §4.3.1: only recognized parameters with an actual default
given by the Host Requirements Document qualify. Bounds and host-specific
values are not invented defaults; use `explicit` for configured values.
The complete parameter/default catalog is in `HostDefaults`. -/
def ServerConfig.hostReq (cfg : ServerConfig) (net : IPv4) (code : UInt8) : Option Bytes :=
  if cfg.recognizesHostParameter code then
    (DhcpHostDefaults.subnetDefault cfg.hostContext (cfg.subnetOf net)
      (cfg.subnetMask (cfg.subnetOf net)) code.toNat).map (·.bytes)
  else none

/-- §4.3.1: locate an unconfigured client's subnet through giaddr or the
receiving interface. For configured clients (§4.3.2 RENEWING, §4.3.5),
ciaddr locates the client's subnet even when a unicast request was routed
to a server on another subnet. -/
def netOf (req : Message) (rxIface : IPv4) : IPv4 :=
  if req.giaddr ≠ 0 then req.giaddr
  else if req.ciaddr ≠ 0 then req.ciaddr else rxIface

/-- RFC 2131 §4.3.2 and §3.4: the observed arrival network, independent
of the address the client claims. It is used for consistency checks on
relayed or local broadcast requests, not to locate a routed unicast's
client subnet. -/
def arrivalNetOf (req : Message) (rxIface : IPv4) : IPv4 :=
  if req.giaddr ≠ 0 then req.giaddr else rxIface

/-- RFC 2131 §4.3.2: test the local or remote subnet mask. -/
def ServerConfig.onSubnet (cfg : ServerConfig) (net addr : IPv4) : Prop :=
  cfg.subnetOf net = cfg.subnetOf addr

/-- RFC 2131 §2.1 and §4.2: the subnet and the opaque client identity
together identify a binding. -/
def ServerConfig.key (cfg : ServerConfig) (req : Message) (rxIface : IPv4) : ClientKey :=
  .scoped (cfg.subnetOf (netOf req rxIface)) req.key

/-- RFC 2131 §4.3.1, the rules after the requested parameters, "in the
order given": "Any parameters from the existing binding that differ from
the Host Requirements Document defaults", "Any parameters specific to this
client", "Any parameters specific to this client's class", "Parameters
with non-default values on the client's subnet"; the first rule that
supplies a value for `c`. `binding` is the client's existing binding
(`none` for DHCPINFORM, where the server "MUST NOT check for an existing
lease", §3.4). -/
def ServerConfig.later (cfg : ServerConfig) (binding : Option Binding) (net : IPv4)
    (req : Message) (c : UInt8) : Option Bytes :=
  let differs : Option Bytes → Option Bytes := fun v =>
    match v with
    | some x => if cfg.hostReq net c = some x then none else some x
    | none => none
  let fromBinding := differs (binding.bind (fun b => b.params c))
  let fromClient := cfg.perClient (.scoped (cfg.subnetOf net) req.key) c
  let fromClass := (req.opts 60).bind (fun cls =>
    if cfg.understandsClass cls then cfg.perClass cls c else none)
  let fromSubnet := differs (cfg.perSubnet (cfg.subnetOf net) c)
  fromBinding <|> fromClient <|> fromClass <|> fromSubnet

/-- RFC 2131 §4.3.1: apply the rules in the stated order. A requested
parameter takes the explicit default, otherwise the recognized Host
Requirements default, otherwise no value. Later rules cannot override
that selection or the explicit MUST NOT. For unrequested parameters the
first applicable binding, client, class or subnet rule supplies the value. -/
def ServerConfig.choices (cfg : ServerConfig) (binding : Option Binding) (net : IPv4)
    (req : Message) (c : UInt8) : List (Option Bytes) :=
  if req.requests c then
    [cfg.explicit c <|> cfg.hostReq net c]
  else [cfg.later binding net req c]

/-- A selection `want` of every parameter's value obeys §4.3.1. -/
def ServerConfig.SelectOk (cfg : ServerConfig) (binding : Option Binding) (net : IPv4)
    (req : Message) (want : UInt8 → Option Bytes) : Prop :=
  ∀ c, want c ∈ cfg.choices binding net req c

/-- RFC 2131 §4.3.1, the lease expiration in a DHCPOFFER: with no lease
requested and a current address, "the lease expiration time previously
assigned to that address"; with no lease requested and no address, "a
locally configured default lease time"; with a lease requested, the
server's choice. §3.3: "the server may return a shorter lease duration to
the client than the server commits". -/
def OfferLeaseMust (cfg : ServerConfig) (db : ServerDb) (now : Nat) (rxIface : IPv4)
    (req m : Message) : Prop :=
  ∃ d, m.durationOpt 51 = some d ∧
    (req.has 51 = false →
      match db.active now (cfg.key req rxIface) with
      | some b => durLe d (relTo now b.expiry) = true
      | none => durLe d cfg.defaultLease = true)

/-- A DHCPACK to a DHCPREQUEST commits the binding (§3.1 step 4: "commits
the binding for the client to persistent storage"): the acknowledged
address may be given to the client, the new binding holds it unexpired,
the lease sent is at most the one committed (§3.3), and an extension of a
lease named by 'ciaddr' needs "local administrative authority" (§4.3.2). -/
def AckCommits (cfg : ServerConfig) (db db' : ServerDb) (now : Nat) (rxIface : IPv4)
    (req m : Message) : Prop :=
  let k := cfg.key req rxIface
  db.mayGive now k m.yiaddr ∧
  (∃ b', db'.binding k = some b' ∧ b'.addr = m.yiaddr ∧ b'.released = false ∧
    ltT (some now) b'.expiry = true ∧
    (∃ d, m.durationOpt 51 = some d ∧ durLe d (relTo now b'.expiry) = true) ∧
    (∀ c v, isConfigParam c = true → m.opts c = some v → b'.params c = some v) ∧
    (req.ciaddr ≠ 0 → ¬ cfg.authority req.ciaddr →
      ∃ b, db.binding k = some b ∧ b.addr = req.ciaddr ∧ b.expiry = b'.expiry)) ∧
  db'.unavailable = db.unavailable ∧
  (∀ k', k' ≠ k → db'.binding k' = db.binding k')

/-- One server step at time `now` on receiving `req` on the interface with
address `rxIface` (RFC 2131 §3.1, §3.2, §3.4, §4.2, §4.3): the reply it
may send (or none) and the new database. Servers "are not required to
respond to every DHCPDISCOVER and DHCPREQUEST" (§4.2). -/
def ServerStep (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (rxIface : IPv4)
    (db : ServerDb) (req : Message) (reply : Option (ServerSend × Message)) (db' : ServerDb) :
    Prop :=
  let k := cfg.key req rxIface
  let net := netOf req rxIface
  match req.op, req.msgType with
  | .bootRequest, some .discover =>
    -- §3.1 step 2, §4.3.1: an OFFER of an available address, or nothing.
    -- "servers have not committed any network address assignments on the
    -- basis of a DHCPOFFER" (§4.3.2).
    db.sameLeases db' ∧
    (reply = none ∨ ∃ m, reply = some (.offer req, m) ∧ db.mayGive now k m.yiaddr ∧
      OfferLeaseMust cfg db now rxIface req m)
  | .bootRequest, some .request =>
    match req.serverId with
    | some sid =>
      -- §3.1 step 4: the selected server commits the binding and ACKs, or
      -- NAKs if it cannot satisfy the request.
      (self sid →
        (reply = none ∧ db.sameLeases db') ∨
        (∃ m, reply = some (.nak req, m) ∧ db.sameLeases db') ∨
        (∃ m, reply = some (.ackRequest req, m) ∧ AckCommits cfg db db' now rxIface req m)) ∧
      -- §3.1 step 4: a server not selected takes it as a decline of its
      -- offer and does not answer.
      (¬ self sid → reply = none ∧ db.sameLeases db')
    | none =>
      -- §4.3.2 INIT-REBOOT: with the network correct, "If the DHCP server
      -- has no record of this client, then it MUST remain silent".
      (req.isInitRebootRequest = true → db.binding k = none →
        (∀ r, req.requestedIp = some r → cfg.onSubnet net r) → reply = none) ∧
      ((reply = none ∧ db.sameLeases db') ∨
       (∃ m, reply = some (.nak req, m) ∧ db.sameLeases db') ∨
       (∃ m, reply = some (.ackRequest req, m) ∧ AckCommits cfg db db' now rxIface req m))
  | .bootRequest, some .decline =>
    -- §4.3.3: "The server MUST mark the network address as not available".
    reply = none ∧
    (∀ a, db'.unavailable a ↔ (db.unavailable a ∨ req.requestedIp = some a)) ∧
    (match db.binding k with
     | none => db'.binding k = none
     | some b => if req.requestedIp = some b.addr then
         db'.binding k = some b ∨ db'.binding k = none ∨
           db'.binding k = some { b with released := true }
       else db'.binding k = some b) ∧
    (∀ k', k' ≠ k → db'.binding k' = db.binding k')
  | .bootRequest, some .release =>
    -- §4.3.4: "the server marks the network address as not allocated" and
    -- may keep the record (the lease is named by the client and 'ciaddr',
    -- §3.1 step 6); retaining initialization parameters is a SHOULD.
    reply = none ∧ db'.unavailable = db.unavailable ∧
    (match db.binding k with
     | some b => if b.addr = req.ciaddr then
         db'.binding k = none ∨ db'.binding k = some { b with released := true }
       else db'.binding k = db.binding k
     | none => db'.binding k = none) ∧
    (∀ k', k' ≠ k → db'.binding k' = db.binding k')
  | .bootRequest, some .inform =>
    -- §3.4, §4.3.5: an ACK with local parameters, no address allocation;
    -- the server "MUST NOT check for an existing lease".
    db.sameLeases db' ∧ (∃ m, reply = some (.ackInform req, m))
  | _, _ =>
    -- §4.3: a server receives DHCPDISCOVER, DHCPREQUEST, DHCPDECLINE,
    -- DHCPRELEASE and DHCPINFORM from clients only.
    reply = none ∧ db.sameLeases db'

/-- All server MUSTs on one reply datagram, with `want` the §4.3.1
selection. -/
def ServerEncodeMust (self : IPv4 → Prop) (want : UInt8 → Option Bytes)
    (s : ServerSend) (m : Message) (b : Bytes) : Prop :=
  Conforms b m ∧ ServerSendMust self s m ∧ ServerTimesMust m ∧
    ServerParamsMust self want s m ∧ ServerBytesMust s b ∧ ServerOrderMust s m b

/-- A whole server step is correct when the step is allowed and its reply
(message, datagram and addressing) meets every MUST. -/
def ServerStepOk (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (rxIface : IPv4)
    (db : ServerDb) (req : Message) (reply : Option (ServerSend × Message × Bytes × Dest))
    (db' : ServerDb) : Prop :=
  ServerStep self cfg now rxIface db req (reply.map fun x => (x.1, x.2.1)) db' ∧
  ∀ x, reply = some x →
    let binding := match x.1 with
      | .ackInform _ => none
      | _ => db.binding (cfg.key req rxIface)
    (∃ want, cfg.SelectOk binding (netOf req rxIface) req want ∧
      ServerEncodeMust self want x.1 x.2.1 x.2.2.1) ∧
      ReplyDestOk cfg.canUnicast x.1 x.2.1 x.2.2.2 ∧
      DatagramSizeOk x.2.2.1 x.2.2.2 ∧
      x.2.2.1.length + x.2.2.2.ipHeaderLength + 8 ≤
        ((req.u16Opt 57).map UInt16.toNat).getD 576 ∧
      (∃ a, x.2.2.2.srcIp = some a ∧ self a) ∧
      (∃ a, x.2.1.serverId = some a ∧ cfg.reachable (cfg.subnetOf (netOf req rxIface)) a)

/-- RFC 2131 §2 and RFC 2132 §8.4, §9.13: fields the server must ignore
cannot influence its decision. Reserved flags are still copied to replies
as Table 3 requires. Vendor data and class identifiers are ignored when
the server does not interpret that vendor's information. -/
def ServerConfig.effectiveRequest (cfg : ServerConfig) (req : Message) : Message :=
  let vendor := cfg.understandsVendor (req.opts 60)
  let cls := (req.opts 60).any cfg.understandsClass
  { req with reservedFlags := 0, opts := fun c =>
      if (c == 43 && !vendor) || (c == 60 && !cls) then none else req.opts c }

/-- RFC 2131 Table 3: compare reply decisions after removing the copied
reserved bits and the embedded request. Padding and option splitting are
encoding choices, so the comparison is on decoded messages and routing. -/
def serverReplyMeaning (out : Option (ServerSend × Message × Bytes × Dest)) :
    Option (Message × Dest) :=
  out.map (fun x => ({ x.2.1 with reservedFlags := 0 }, x.2.2.2))

/-- RFC 2131 §2, §3 and Table 5: a well-formed client request, allowing
the relay to change hops and giaddr and allowing reserved flags that the
server is required to ignore. Malformed packets retain the separate
`DecoderCorrect` contract; the behavior contract does not require a
server to manufacture a reply to an impossible client message. -/
def ServerRequestOk (req : Message) : Prop :=
  ∃ b intent, Conforms b req ∧
    ClientSendMust req.htype req.hwAddr intent
      { req with hops := 0, giaddr := 0, reservedFlags := 0 }

/-- RFC 2131 §2, §3.4, §4.3.5 and RFC 2132 §8.4, §9.13: a server
implementation, with its explicit internal/random state `σ`, obeys each
step contract. For the same state, ignored input fields cannot change
its reply or lease updates. DHCPINFORM replies cannot depend on any
existing binding, even indirectly through optional parameters or whether
to answer. This relational obligation cannot be expressed by checking a
single output alone. -/
def ServerImplOk {σ : Type} (self : IPv4 → Prop) (cfg : ServerConfig)
    (step : σ → Nat → IPv4 → ServerDb → Message →
      Option (ServerSend × Message × Bytes × Dest) × ServerDb) : Prop :=
  (∀ st now iface db req, ServerRequestOk req →
    let out := step st now iface db req
    ServerStepOk self cfg now iface db req out.1 out.2) ∧
  (∀ st now iface db a b, ServerRequestOk a → ServerRequestOk b →
    cfg.effectiveRequest a = cfg.effectiveRequest b →
    let x := step st now iface db a
    let y := step st now iface db b
    serverReplyMeaning x.1 = serverReplyMeaning y.1 ∧
      x.2.binding = y.2.binding ∧ x.2.unavailable = y.2.unavailable) ∧
  (∀ st now iface db db' req, ServerRequestOk req → req.msgType = some .inform →
    serverReplyMeaning (step st now iface db req).1 =
      serverReplyMeaning (step st now iface db' req).1)

/-- RFC 2131 §2 and RFC 2132 §9.14: client identifiers assigned to
different interfaces on one subnet must be distinct. This is an
obligation on the actual population and its administrative assignment,
not a requirement that a client discover other clients' identifiers. -/
def ClientIdentifiersMust {ι : Type} (subnet : ι → IPv4) (id : ι → Option Bytes) : Prop :=
  ∀ a b v, subnet a = subnet b → id a = some v → id b = some v → a = b

/-- RFC 2131 §4.4.1: when probing a proposed address with ARP before
configuration, use the client's hardware address and a zero sender IP.
The result of that external probe is the client's `inUse` input. -/
def ClientArpProbeMust (hw senderHw : Bytes) (senderIp : IPv4) : Prop :=
  senderHw = hw ∧ senderIp = 0

/-- RFC 2131 §4.3.1: the new address "SHOULD be chosen as follows: The
client's current address as recorded in the client's current binding,
ELSE The client's previous address as recorded in the client's (now
expired or released) binding, if that address is in the server's pool of
available addresses and not already allocated, ELSE The address requested
in the 'Requested IP Address' option, if that address is valid and not
already allocated, ELSE A new address allocated from the server's pool of
available addresses" on the request's subnet. -/
def OfferAddrShould (cfg : ServerConfig) (db : ServerDb) (now : Nat) (net : IPv4)
    (req : Message) (a : IPv4) : Prop :=
  let k := ClientKey.scoped (cfg.subnetOf net) req.key
  let usable := fun p => cfg.pool (cfg.subnetOf net) p ∧ db.mayGive now k p
  let prevUnusable := ∀ p, db.previous now k = some p → ¬ usable p
  let reqUnusable := ∀ r, req.requestedIp = some r → ¬ usable r
  (∀ b, db.active now k = some b → a = b.addr) ∧
  (db.active now k = none → ∀ p, db.previous now k = some p → usable p → a = p) ∧
  (db.active now k = none → prevUnusable → ∀ r, req.requestedIp = some r → usable r → a = r) ∧
  (db.active now k = none → prevUnusable → reqUnusable → cfg.pool (cfg.subnetOf net) a)

/-- RFC 2131 SHOULDs on a server step: `rxSrc` and `rxDst` are the actual
received IP addresses, distinguishing routed unicast from local broadcast.
The address choice of §4.3.1; T1 and
T2 "adjusted from their original values to take account of the time
remaining on the lease" (§4.4.5): they name the same moments as the
binding's; a NAK when the selected server "is unable to satisfy the
DHCPREQUEST" (§3.1 step 4); for INIT-REBOOT a NAK when the client "is on
the wrong net" or "the client's notion of its IP address" is not correct
(§4.3.2); for RENEWING "should return a DHCPACK message regardless"
(§4.3.2); for REBINDING "SHOULD check 'ciaddr' for correctness before
replying" (§4.3.2); the 'server identifier' "the IP address the server
is using for communication on that subnet" (giaddr zero) or "an address
from the interface on which the message was recieved" (through a relay),
§4.1, both an address of the server on the receiving interface's subnet;
"the server SHOULD NOT reuse the selected network address before the
client responds to the server's DHCPOFFER message" (§4.3.1) and "servers
SHOULD NOT reuse offered addresses" (§4.3.2): an offer is recorded, and an
address on record as offered to another client is not offered or
acknowledged; "The server SHOULD check the network address in a
DHCPINFORM message for consistency" (§3.4). -/
def ServerStepShould (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (rxIface : IPv4)
    (rxSrc rxDst : IPv4)
    (db : ServerDb) (req : Message) (reply : Option (ServerSend × Message)) (db' : ServerDb) :
    Prop :=
  let k := cfg.key req rxIface
  let net := netOf req rxIface
  (∀ m, reply = some (.offer req, m) → OfferAddrShould cfg db now net req m.yiaddr) ∧
  (∀ m b, reply = some (.offer req, m) → req.has 51 = false → db.active now k = some b →
    m.durationOpt 58 = some (relTo now b.t1) ∧ m.durationOpt 59 = some (relTo now b.t2)) ∧
  (∀ m b', reply = some (.ackRequest req, m) → db'.binding k = some b' →
    m.durationOpt 58 = some (relTo now b'.t1) ∧ m.durationOpt 59 = some (relTo now b'.t2)) ∧
  (∀ sid r, req.msgType = some .request → req.serverId = some sid → self sid →
    req.requestedIp = some r → ¬ db.mayGive now k r → ∃ m, reply = some (.nak req, m)) ∧
  (req.isInitRebootRequest = true → ∀ r, req.requestedIp = some r →
    (¬ cfg.onSubnet net r ∨ ∃ b, db.binding k = some b ∧ b.addr ≠ r) →
    ∃ m, reply = some (.nak req, m)) ∧
  (req.msgType = some .request → req.has 54 = false → req.ciaddr ≠ 0 →
    (∃ b, db.active now k = some b ∧ b.addr = req.ciaddr) →
    ∃ m, reply = some (.ackRequest req, m)) ∧
  (∀ m, reply = some (.ackRequest req, m) → req.ciaddr ≠ 0 →
    (req.giaddr ≠ 0 ∨ rxDst = limitedBroadcast) →
    cfg.onSubnet (arrivalNetOf req rxIface) req.ciaddr) ∧
  (∀ x m, reply = some (x, m) →
    ∃ a, m.serverId = some a ∧ (a = rxIface ∨ (self a ∧ cfg.onSubnet rxIface a))) ∧
  (∀ m, reply = some (.offer req, m) → db'.offered m.yiaddr = some k) ∧
  (∀ m k', (reply = some (.offer req, m) ∨ reply = some (.ackRequest req, m)) →
    db.offered m.yiaddr = some k' → k' = k) ∧
  (∀ m, reply = some (.ackInform req, m) → req.ciaddr ≠ 0 ∧
    (if req.giaddr ≠ 0 ∨ rxDst = limitedBroadcast
     then cfg.onSubnet (arrivalNetOf req rxIface) req.ciaddr
     else req.ciaddr = rxSrc)) ∧
  (req.msgType = some .release → ∀ b, db.binding k = some b → b.addr = req.ciaddr →
    db'.binding k = some { b with released := true })

/-! ### Client (RFC 2131 Figure 5, §3.1, §3.2, §4.4) -/

inductive ClientPhase
  | init | selecting | requesting | initReboot | rebooting | bound | renewing | rebinding
  | informing | informed
  deriving DecidableEq, Repr

/-- A lease as the client records it; times are seconds on the client's
clock (`ltT`). -/
structure Lease where
  addr : IPv4
  server : IPv4
  t1 : Option Nat
  t2 : Option Nat
  expiry : Option Nat

structure ClientState where
  phase : ClientPhase
  /-- 'xid' of the request now outstanding. -/
  xid : UInt32
  /-- When the request the lease will count from was sent (§4.4.1, §4.4.2,
  §4.4.5). -/
  sentAt : Nat
  /-- Table 5: the beginning of the current DHCP initialization or renewal
  process, used by the elapsed 'secs' field. -/
  processStartedAt : Nat
  /-- 'secs' of the DHCPDISCOVER (§3.1 step 3). -/
  discoverSecs : UInt16
  /-- IP destination of the DHCPDISCOVER (§3.1 step 3). -/
  discoverDst : IPv4
  offers : List Message
  /-- The DHCPOFFER selected in SELECTING. -/
  chosen : Option Message
  lease : Option Lease
  /-- The lease remembered from before, verified from INIT-REBOOT (§3.2,
  §4.4.2). -/
  remembered : Option Lease
  /-- The externally configured address used for this DHCPINFORM exchange
  (§4.4.3), retained for retransmission. -/
  informAddr : Option IPv4
  /-- §4.4.4: finite remaining unicast retries before falling back to
  broadcast. Chosen once per exchange; no fixed retry count is required. -/
  unicastLeft : Nat
  /-- The actual destination of the last initialization request. -/
  lastDst : IPv4
  /-- Whether this exchange has tried the broadcast fallback (§4.4.4). -/
  broadcastTried : Bool
  /-- The 'client identifier' the client "is configured to send" (RFC 6842
  §3), if any. No step changes it. -/
  clientId : Option Bytes
  /-- Addresses the client may not reuse through INIT-REBOOT: §3.2 step 3,
  "If the client receives a DHCPNAK message, it cannot reuse its
  remembered network address. It must instead request a new address by
  restarting the configuration process, this time using the
  (non-abbreviated) procedure described in section 3.1." An address leaves
  the list when that procedure gives it to the client again. -/
  noReuse : List IPv4

/-- §4.4.4: an unanswered exchange may keep unicasting only while its
finite retry budget remains. Once broadcast is used, subsequent retries
continue to use it. The budget decreases in each retransmission step. -/
def ClientState.fallbackDestOk (s : ClientState) (dst : IPv4) : Prop :=
  dst = limitedBroadcast ∨
    (dst = s.lastDst ∧ dst ≠ limitedBroadcast ∧ 0 < s.unicastLeft)

/-- §4.4.5: "T1 MUST be earlier than T2, which, in turn, MUST be earlier
than the time at which the client's lease will expire." -/
def LeaseTimesOk (t1 t2 expiry : Option Nat) : Prop :=
  (ltT t1 t2 ∧ ltT t2 expiry) ∨ (expiry = none ∧ t1 = none ∧ t2 = none)

/-- A lease the client may record from DHCPACK `ack` to a request sent at
`sentAt` (§3.3, §4.4.1, §4.4.2, §4.4.5): expiry = send time + lease time;
provided T1 and T2 are the intervals specified by RFC 2132 §9.11 and
§9.12, measured from that send time. Unspecified timers obey
`LeaseTimesOk`, with the defaults and random fuzz in `LeaseTimesShould`. -/
def LeaseFrom (sentAt : Nat) (serverFallback : IPv4) (ack : Message) (l : Lease) : Prop :=
  l.addr = ack.yiaddr ∧
  l.server = (ack.serverId.getD serverFallback) ∧
  (match ack.durationOpt 51 with
   | some (.seconds n) => l.expiry = some (sentAt + n)
   | some .infinity => l.expiry = none
   | none => False) ∧
  (∀ d, ack.durationOpt 58 = some d →
    l.t1 = (match d with | .seconds n => some (sentAt + n) | .infinity => none)) ∧
  (∀ d, ack.durationOpt 59 = some d →
    l.t2 = (match d with | .seconds n => some (sentAt + n) | .infinity => none)) ∧
  LeaseTimesOk l.t1 l.t2 l.expiry

/-- §4.4.5: "T1 defaults to (0.5 * duration_of_lease). T2 defaults to
(0.875 * duration_of_lease)", server values when given; SHOULD be chosen
"with some random fuzz around a fixed value" (stated as within `fuzz`). -/
def LeaseTimesShould (fuzz sentAt : Nat) (ack : Message) (l : Lease) : Prop :=
  match ack.durationOpt 51 with
  | some (.seconds n) =>
    let base1 := match ack.durationOpt 58 with | some (.seconds x) => x | _ => n / 2
    let base2 := match ack.durationOpt 59 with | some (.seconds x) => x | _ => n * 7 / 8
    (∃ x, l.t1 = some x ∧ sentAt + base1 ≤ x + fuzz ∧ x ≤ sentAt + base1 + fuzz) ∧
    (∃ x, l.t2 = some x ∧ sentAt + base2 ≤ x + fuzz ∧ x ≤ sentAt + base2 + fuzz)
  | _ => True

/-- Messages the client is waiting for: BOOTREPLY with the outstanding
'xid' (§4.4.1, §4.4.2, §4.4.3, §4.4.5), and a 'client identifier', when
present, equal to the configured one: RFC 6842 §3, "the client MUST
compare that client identifier to the one it is configured to send. If the
two client identifiers do not match, the client MUST silently discard the
message". Every other message falls to a discard step. -/
def ClientState.matches (s : ClientState) (m : Message) : Prop :=
  m.op = .bootReply ∧ m.xid = s.xid ∧ ∀ id, m.opts 61 = some id → s.clientId = some id

inductive ClientEvent
  /-- Start, or restart from INIT, with no remembered lease (INIT) or
  with one (INIT-REBOOT). -/
  | boot (remembered : Option Lease) (now : Nat)
  /-- Start with an externally configured address (§4.4.3). -/
  | startInform (addr : IPv4) (now : Nat)
  /-- A message arrives. `inUse`: the client's check of the address in a
  DHCPACK found it in use (§3.1 step 5, §3.2 step 3, §4.4.1). -/
  | recv (m : Message) (inUse : Bool) (now : Nat)
  /-- The client picks a collected DHCPOFFER (§4.4.1). -/
  | select (offer : Message) (now : Nat)
  | timeT1 (now : Nat)
  | timeT2 (now : Nat)
  | expire (now : Nat)
  | retransmit (now : Nat)
  /-- Retransmissions gave no answer (§3.1 step 5, §3.2 step 3, §4.4.3). -/
  | giveUp (now : Nat)
  | release (now : Nat)

/-- The time an event happens, on the client's clock. -/
def ClientEvent.time : ClientEvent → Nat
  | .boot _ t | .startInform _ t | .recv _ _ t | .select _ t | .timeT1 t | .timeT2 t
  | .expire t | .retransmit t | .giveUp t | .release t => t

def ClientEvent.isRetransmit : ClientEvent → Bool
  | .retransmit _ => true
  | _ => false

/-- One client step: from `s` on event `e` to `s'`, sending `out` (each a
message with the data its rules refer to). Every sent message must also
satisfy `ClientSendMust` and `ClientDestOk`. `hw` and `htype` identify the
interface. -/
inductive ClientStep : ClientState → ClientEvent → ClientState → List (ClientSend × Message) → Prop
  /-- INIT: send DHCPDISCOVER with a fresh 'xid', go to SELECTING (§4.4.1). -/
  | discover (s : ClientState) (now : Nat) (dst : IPv4) (budget : Nat) (m : Message) :
      ClientStep s (.boot none now)
        { s with phase := .selecting, xid := m.xid, sentAt := now, processStartedAt := now,
                 discoverSecs := m.secs,
                 discoverDst := dst, offers := [], chosen := none, lease := none,
                 remembered := none, informAddr := none, unicastLeft := budget,
                 lastDst := dst, broadcastTried := dst == limitedBroadcast }
        [(.discover dst, m)]
  /-- INIT-REBOOT: send DHCPREQUEST with the remembered address, go to
  REBOOTING (§4.4.2), unless a DHCPNAK took that address (§3.2 step 3). -/
  | reboot (s : ClientState) (l : Lease) (now : Nat) (dst : IPv4) (budget : Nat) (m : Message) :
      (s.remembered = some l ∨ s.lease = some l) →
      LeaseTimesOk l.t1 l.t2 l.expiry →
      l.addr ∉ s.noReuse →
      ClientStep s (.boot (some l) now)
        { s with phase := .rebooting, xid := m.xid, sentAt := now, processStartedAt := now,
                 offers := [], chosen := none,
                 lease := none, remembered := some l, informAddr := none,
                 unicastLeft := budget, lastDst := dst, broadcastTried := dst == limitedBroadcast }
        [(.requestInitReboot l.addr, m)]
  /-- §4.4.3: send DHCPINFORM. -/
  | inform (s : ClientState) (a : IPv4) (now : Nat) (dst : IPv4) (budget : Nat) (m : Message) :
      ClientStep s (.startInform a now)
        { s with phase := .informing, xid := m.xid, sentAt := now, processStartedAt := now,
                 informAddr := some a,
                 lease := none, remembered := none, chosen := none, offers := [],
                 unicastLeft := budget, lastDst := dst, broadcastTried := dst == limitedBroadcast }
        [(.inform a, m)]
  /-- SELECTING: collect DHCPOFFERs with the DHCPDISCOVER's 'xid'. -/
  | collect (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .selecting → s.matches m → m.msgType = some .offer →
      ClientStep s (.recv m u now) { s with offers := s.offers ++ [m] } []
  /-- SELECTING: an offer with another 'xid' "must be silently discarded";
  "Any arriving DHCPACK messages must be silently discarded" (§4.4.1). -/
  | selectingDiscard (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .selecting → ¬ (s.matches m ∧ m.msgType = some .offer) →
      ClientStep s (.recv m u now) s []
  /-- SELECTING: pick an offer carrying a server identifier and broadcast
  the DHCPREQUEST, go to REQUESTING (§3.1 step 3, §4.4.1). -/
  | select (s : ClientState) (o : Message) (now : Nat) (budget : Nat) (m : Message) :
      s.phase = .selecting → o ∈ s.offers → o.serverId.isSome →
      ClientStep s (.select o now)
        { s with phase := .requesting, chosen := some o, xid := m.xid,
                 unicastLeft := budget, lastDst := s.discoverDst,
                 broadcastTried := s.discoverDst == limitedBroadcast }
        [(.requestSelecting o s.discoverSecs s.discoverDst false, m)]
  /-- REQUESTING or REBOOTING: a matching DHCPACK whose address is not in
  use: record the lease, go to BOUND (§4.4.1, §4.4.2). -/
  | ackBound (s : ClientState) (m : Message) (now : Nat) (l : Lease) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.matches m → m.msgType = some .ack →
      LeaseFrom s.sentAt ((s.chosen.bind Message.serverId).getD 0) m l →
      ltT (some now) l.expiry = true →
      (s.phase = .rebooting → l.addr ∉ s.noReuse) →
      ClientStep s (.recv m false now)
        { s with phase := .bound, lease := some l, remembered := some l,
                 noReuse := if s.phase = .requesting then s.noReuse.filter (· ≠ l.addr)
                            else s.noReuse } []
  /-- REQUESTING or REBOOTING: the DHCPACK's address is in use: the client
  "MUST send a DHCPDECLINE message to the server" and goes to INIT (§3.1
  step 5, §3.2 step 3, §4.4.1). -/
  | ackDecline (s : ClientState) (m : Message) (now : Nat) (srv : IPv4) (d : Message) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.matches m → m.msgType = some .ack →
      m.serverId = some srv →
      ClientStep s (.recv m true now)
        { s with phase := .init, lease := none, remembered := none, chosen := none, offers := [] }
        [(.decline m.yiaddr srv, d)]
  /-- REQUESTING, REBOOTING, RENEWING, REBINDING: a matching DHCPNAK: go to
  INIT (Figure 5, §3.1 step 5, §3.2 step 3); stop using the address. In
  REBOOTING the remembered address may not be reused (§3.2 step 3). -/
  | nak (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
        s.phase = .rebinding) →
      s.matches m → m.msgType = some .nak →
      ClientStep s (.recv m u now)
        { s with phase := .init, lease := none, chosen := none, offers := [],
                 remembered := none,
                 noReuse := (if s.phase = .rebooting then (s.remembered.map (·.addr)).toList
                             else []) ++ s.noReuse } []
  /-- Messages a state does not act on are discarded: in REQUESTING and
  REBOOTING anything but a matching DHCPACK or DHCPNAK (Figure 5
  "DHCPOFFER/Discard"); in BOUND everything (Figure 5); in RENEWING and
  REBINDING anything but a matching DHCPACK or DHCPNAK (§4.4.5 "Any
  DHCPACK messages that arrive with an 'xid' that does not match ... are
  silently discarded"); in INFORMING anything but a matching DHCPACK. -/
  | discard (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      (s.phase = .bound ∨ s.phase = .informed ∨ s.phase = .init ∨ s.phase = .initReboot ∨
        ((s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
          s.phase = .rebinding) ∧
          ¬ (s.matches m ∧ (m.msgType = some .ack ∨ m.msgType = some .nak))) ∨
        (s.phase = .informing ∧ ¬ (s.matches m ∧ m.msgType = some .ack))) →
      ClientStep s (.recv m u now) s []
  /-- INFORMING: a matching DHCPACK completes configuration (§4.4.3). -/
  | informAck (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .informing → s.matches m → m.msgType = some .ack →
      ClientStep s (.recv m u now) { s with phase := .informed } []
  /-- BOUND: at T1, unicast a DHCPREQUEST to the leasing server, go to
  RENEWING (§4.4.5). A renewal before T1 is allowed ("A client MAY choose
  to renew or extend its lease prior to T1"). -/
  | renew (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .bound → s.lease = some l →
      ClientStep s (.timeT1 now)
        { s with phase := .renewing, xid := m.xid, sentAt := now, processStartedAt := now }
        [(.requestRenewing l.addr l.server, m)]
  /-- RENEWING: at T2, broadcast a DHCPREQUEST, go to REBINDING (§4.4.5). -/
  | rebind (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .renewing → s.lease = some l → (∃ t, l.t2 = some t ∧ t ≤ now) →
      ClientStep s (.timeT2 now) { s with phase := .rebinding, xid := m.xid, sentAt := now }
        [(.requestRebinding l.addr, m)]
  /-- RENEWING or REBINDING: a matching DHCPACK: new lease counted from the
  time the DHCPREQUEST was sent, back to BOUND (§4.4.5). -/
  | reacquire (s : ClientState) (l l' : Lease) (m : Message) (now : Nat) :
      (s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l → s.matches m →
      m.msgType = some .ack → LeaseFrom s.sentAt l.server m l' →
      ltT (some now) l'.expiry = true →
      ClientStep s (.recv m false now)
        { s with phase := .bound, lease := some l', remembered := some l' } []
  /-- §3.7 and §4.4.5: an ACK received after its lease has already expired
  cannot authorize use of that address; restart configuration. -/
  | expiredAck (s : ClientState) (m : Message) (now : Nat) (l : Lease) :
      (s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
        s.phase = .rebinding) → s.matches m → m.msgType = some .ack →
      LeaseFrom s.sentAt ((s.chosen.bind Message.serverId).getD 0) m l →
      ltT (some now) l.expiry = false →
      ClientStep s (.recv m false now)
        { s with phase := .init, lease := none, chosen := none, offers := [] } []
  /-- Lease expired before a DHCPACK: go to INIT and "MUST immediately stop
  any other network processing" (§4.4.5, §3.7). `ClientExpiryMust` makes
  this the only step once the expiry has come. -/
  | expire (s : ClientState) (l : Lease) (now : Nat) :
      (s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l →
      ltT (some now) l.expiry = false →
      ClientStep s (.expire now) { s with phase := .init, lease := none, chosen := none } []
  /-- Retransmission of the outstanding message (§4.1, §3.1 step 5, §4.4.5):
  same kind of message; a DHCPDISCOVER may take a new 'xid' (§4.1), and a
  new destination: "If the client receives
  no response to DHCP messages sent to the IP address of a known DHCP
  server, the DHCP client reverts to using the IP broadcast address"
  (§4.4.4). -/
  | retransmitDiscover (s : ClientState) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .selecting → s.fallbackDestOk dst →
      ClientStep s (.retransmit now)
        { s with xid := m.xid, discoverDst := dst,
                 discoverSecs := if m.xid = s.xid then s.discoverSecs else m.secs,
                 offers := if m.xid = s.xid then s.offers else [],
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.discover dst, m)]
  | retransmitRequest (s : ClientState) (o : Message) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .requesting → s.chosen = some o → s.fallbackDestOk dst →
      ClientStep s (.retransmit now)
        { s with xid := m.xid,
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.requestSelecting o s.discoverSecs dst true, m)]
  | retransmitReboot (s : ClientState) (l : Lease) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .rebooting → s.remembered = some l → s.fallbackDestOk dst →
      ClientStep s (.retransmit now)
        { s with xid := m.xid,
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.requestInitReboot l.addr, m)]
  | retransmitRenew (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .renewing → s.lease = some l →
      ClientStep s (.retransmit now)
        { s with xid := m.xid, sentAt := if m.xid = s.xid then s.sentAt else now }
        [(.requestRenewing l.addr l.server, m)]
  | retransmitRebind (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .rebinding → s.lease = some l →
      ClientStep s (.retransmit now)
        { s with xid := m.xid, sentAt := if m.xid = s.xid then s.sentAt else now }
        [(.requestRebinding l.addr, m)]
  | retransmitInform (s : ClientState) (a : IPv4) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .informing → s.informAddr = some a → s.fallbackDestOk dst →
      ClientStep s (.retransmit now)
        { s with xid := m.xid,
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.inform a, m)]
  /-- No DHCPACK or DHCPNAK after retransmitting: back to INIT (§3.1 step 5,
  §3.2 step 3). -/
  | giveUp (s : ClientState) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.broadcastTried = true →
      ClientStep s (.giveUp now)
        { s with phase := .init, lease := none, chosen := none, offers := [] } []
  /-- §3.2 step 3: after REBOOTING gets no answer, the client "MAY choose to
  use the previously allocated network address and configuration
  parameters for the remainder of the unexpired lease" (BOUND): the
  remembered lease, before its expiry. -/
  | giveUpKeep (s : ClientState) (l : Lease) (now : Nat) :
      s.phase = .rebooting → s.remembered = some l → ltT (some now) l.expiry = true →
      s.broadcastTried = true →
      ClientStep s (.giveUp now) { s with phase := .bound, lease := some l } []
  /-- §4.4.3: with no DHCPACK to its DHCPINFORM "within a reasonable period
  of time", the client "SHOULD begin network processing using suitable
  defaults" (`InformGiveUpDue` says when). -/
  | informGiveUp (s : ClientState) (now : Nat) :
      s.phase = .informing → s.broadcastTried = true →
      ClientStep s (.giveUp now) { s with phase := .informed } []
  /-- §3.1 step 6, §4.4.6: relinquish the lease with a DHCPRELEASE. -/
  | release (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      (s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l →
      ClientStep s (.release now) { s with phase := .init, lease := none, chosen := none }
        [(.release l.addr l.server, m)]

/-- The client may use its leased address only in BOUND, RENEWING and
REBINDING (§3.7, §4.4.5). -/
def ClientState.usesAddress (s : ClientState) : Bool :=
  s.phase == .bound || s.phase == .renewing || s.phase == .rebinding

/-- §4.4.5: "If the lease expires before the client receives a DHCPACK,
the client moves to INIT state, MUST immediately stop any other network
processing"; §3.7: "the client must immediately discontinue use of the
previous network address". In a state that uses the address, once the
lease's expiry has come the only step is `expire`: no message received,
retransmitted or released, and no DHCPACK taken, after that moment. -/
def ClientExpiryMust (s : ClientState) (e : ClientEvent) : Prop :=
  ∀ l x, s.usesAddress = true → s.lease = some l → l.expiry = some x → x ≤ e.time →
    e = .expire e.time

/-- §4.4.5: a run cannot skip T1 or T2 and continue in the earlier phase.
An already expired lease takes priority. `ClientRunOk` fixes the transition
time from the preceding observation; a newly received lease can have T1
already past, in which case renewal is immediate. -/
def ClientTimersMust (s : ClientState) (e : ClientEvent) (s' : ClientState) : Prop :=
  (∀ l t, s.phase = .bound → s.lease = some l → ltT (some e.time) l.expiry = true →
    l.t1 = some t → t ≤ e.time → s'.phase ≠ .bound) ∧
  (∀ l t, s.phase = .renewing → s.lease = some l → ltT (some e.time) l.expiry = true →
    l.t2 = some t → t ≤ e.time → s'.phase ≠ .renewing)

/-- A whole client step is correct when the step is allowed, it obeys the
expiry rule, and every message it sends meets its MUSTs and addressing
rules, with any 'client identifier' it carries the configured one
(RFC 6842 §3). -/
def ClientStepOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (s : ClientState) (e : ClientEvent) (s' : ClientState)
    (out : List (ClientSend × Message × Bytes × Dest)) : Prop :=
  ClientStep s e s' (out.map fun x => (x.1, x.2.1)) ∧
  ClientExpiryMust s e ∧ ClientTimersMust s e s' ∧
  ∀ x ∈ out, ClientSendMust htype hw x.1 x.2.1 ∧ Conforms x.2.2.1 x.2.1 ∧
    ClientDestOk x.1 known x.2.2.2 ∧ DatagramSizeOk x.2.2.1 x.2.2.2 ∧
    x.2.1.opts 61 = s.clientId ∧
    (s'.phase = .selecting ∨ s'.phase = .requesting ∨ s'.phase = .rebooting ∨
      s'.phase = .informing → x.2.2.2.dstIp = s'.lastDst) ∧
    -- Table 5 permits zero instead of elapsed seconds; SELECTING keeps
    -- the DISCOVER value under the more specific rule of §3.1 step 3.
    (match x.1 with
     | .requestSelecting .. => True
     | _ => x.2.1.secs = 0 ∨ x.2.1.secs.toNat = e.time - s'.processStartedAt)

/-- §4.1 retransmission recommendation: delay before retransmission `k`
(0-based) is 4 s doubled each time up to 64 s, randomized by ±1 s;
§4.4.5: in RENEWING and REBINDING, wait half the remaining time to T2 or
to expiry, at least 60 s. Delays in seconds. -/
def BackoffShould (k : Nat) (delay : Nat) : Prop :=
  let base := min (4 * 2 ^ k) 64
  base ≤ delay + 1 ∧ delay ≤ base + 1

def RenewWaitShould (now target : Nat) (delay : Nat) : Prop :=
  delay = max ((target - now) / 2) 60

/-- The random words a client draws, uniform 32-bit values from its random
source: `xid i` for the message sent in step `i` of a run (§4.4.1 "The
client generates and records a random transaction identifier"), and
`jitter i k` for the delay before retransmission `k` of that message
(§4.1 "randomized"). -/
structure RandomSource where
  xid : Nat → UInt32
  jitter : Nat → Nat → UInt32

/-- A retransmission strategy: the delay in seconds before retransmission
`k` (0-based), given the random word drawn for it. -/
abbrev Backoff := Nat → UInt32 → Nat

/-- The sum of a stage's delays over all possible words. Dividing by
2^32 gives its expected delay for the uniform source of §4.1. This is a
mathematical finite sum, not a sampling approximation. -/
def backoffMass (pol : Backoff) (k : Nat) : Nat :=
  (List.range (2 ^ 32)).foldl (fun total w => total + pol k (UInt32.ofNat w)) 0

/-- §4.1 randomized exponential backoff, interpreted through expected
delays: their finite sums follow a fixed ratio greater than one, optionally
capped, within one second of rounding. The sums strictly increase whenever
the target increases, so a constant randomized delay cannot pass. Each
stage varies with its draw. There is no bound on an individual draw's
jitter amplitude and no mandated distribution, growth factor or cap.
This states the precise exponential interpretation used by the model;
the RFC gives an example, not a quantitative definition of the term. -/
def BackoffMust (pol : Backoff) : Prop :=
  ∃ (cap : Option Nat), ∃ base num den,
    let target := fun k =>
      let grown := base * num ^ k / den ^ k
      min grown (cap.getD grown)
    0 < base ∧ (∀ c, cap = some c → base < c) ∧ 0 < den ∧ den < num ∧
    (∀ k, backoffMass pol k ≤ target k + 2 ^ 32 ∧
      target k ≤ backoffMass pol k + 2 ^ 32) ∧
    (∀ k, target k < target (k + 1) → backoffMass pol k < backoffMass pol (k + 1)) ∧
    ∀ k, ∃ w w', pol k w ≠ pol k w'

/-- §4.1: 'xid's chosen "to minimize the chance of using an 'xid' identical
to one used by another client": a picked 'xid' is `xidOf` of a uniform
random word, and a one-to-one `xidOf` keeps it uniform over all 2^32
values. -/
def XidMapMust (xidOf : UInt32 → UInt32) : Prop :=
  ∀ a b, xidOf a = xidOf b → a = b

/-- The randomness MUSTs on a client's strategy. -/
def ClientRandomMust (pol : Backoff) (xidOf : UInt32 → UInt32) : Prop :=
  BackoffMust pol ∧ XidMapMust xidOf

/-- One step of a client's run: state, event, next state, and the datagrams
sent. -/
structure ClientRunStep where
  s : ClientState
  e : ClientEvent
  s' : ClientState
  out : List (ClientSend × Message × Bytes × Dest)

/-- Retransmission times before the next phase change or other send.
`ClientRetryDeadlineMust` additionally checks intervening observations
and ends an unanswered interval when a response arrives. -/
def retransmitTimes (rest : List ClientRunStep) : List Nat :=
  ((rest.takeWhile fun r =>
      r.e.isRetransmit || (r.s'.phase == r.s.phase && r.out.isEmpty)).filter
    (fun r => r.e.isRetransmit)).map (fun r => r.e.time)

/-- The gaps between consecutive recorded times. -/
def gaps : List Nat → List Nat
  | a :: b :: rest => (b - a) :: gaps (b :: rest)
  | _ => []

/-- A start or restart of the client (INIT, INIT-REBOOT, §4.4.3). -/
def ClientEvent.isStart : ClientEvent → Bool
  | .boot .. | .startInform .. => true
  | _ => false

/-- Messages whose 'xid' the client picks: all but the first DHCPREQUEST
in SELECTING, which carries the DHCPOFFER's (§4.4.1, Table 5 "'xid' from
server"). A retransmission may pick another identifier (§4.1). -/
def ClientSend.picksXid : ClientSend → Bool
  | .requestSelecting _ _ _ retry => retry
  | _ => true

/-- §3.1, §3.2 and §4.4.3: phases that can have an outstanding
initialization request. Whether one is still unanswered is determined by
`clientRetryContext`; retaining older offers does not answer a new send.
RENEWING and REBINDING use the separate §4.4.5 timer rules. -/
def ClientState.retryWaiting (s : ClientState) : Bool :=
  s.phase == .selecting || s.phase == .requesting ||
    s.phase == .rebooting || s.phase == .informing

/-- The outstanding unanswered exchange (§4.1): its initial send's run
index, the number of retries already sent, and its last send time.
Unrelated receives preserve this context; a response or a new exchange
ends it. Sending another DISCOVER after collecting unacceptable offers
starts a fresh unanswered interval. -/
def clientRetryContext (pre : List ClientRunStep) : Option (Nat × Nat × Nat) :=
  pre.zipIdx.foldl (fun ctx entry =>
    let r := entry.1
    if !r.s'.retryWaiting then none
    else if r.out.isEmpty then
      if r.s.phase == .selecting && r.s.offers.length < r.s'.offers.length then none else ctx
    else if r.e.isRetransmit then
      match ctx with
      | some (start, count, _) => some (start, count + 1, r.e.time)
      | none => some (entry.2, 0, r.e.time)
    else some (entry.2, 0, r.e.time)) none

/-- §4.1 and §3.1/§3.2 timeout behavior: unrelated incoming packets cannot
postpone the next randomized retransmission deadline. At the deadline the
client retries, obtains a response, restarts externally, or leaves the
waiting state. Ordinary give-up is a timeout decision, not an immediate
escape from the retransmission algorithm. No fixed retry count is imposed. -/
def ClientRetryDeadlineMust (src : RandomSource) (pol : Backoff)
    (pre : List ClientRunStep) (r : ClientRunStep) : Prop :=
  match clientRetryContext pre with
  | none => True
  | some (start, count, sentAt) =>
    let deadline := sentAt + pol count (src.jitter start count)
    r.s.retryWaiting = true →
      r.e.time ≤ deadline ∧
      (r.e.isRetransmit = true → deadline ≤ r.e.time) ∧
      (r.e = .giveUp r.e.time → deadline ≤ r.e.time) ∧
      (deadline ≤ r.e.time → r.e.isRetransmit = true ∨ r.e.isStart = true ∨
        r.s'.retryWaiting = false ∨ r.s'.phase ≠ r.s.phase ∨
        (r.s.phase = .selecting ∧ r.s.offers.length < r.s'.offers.length))

/-- §4.4.5 deadlines in a run: the next event may precede the pending
deadline, or occur at it; a deadline already past when the state was
entered is handled at that same time. Later observations therefore cannot
skip a pending renewal, rebinding or expiry deadline. -/
def ClientDeadlineMust (previousTime : Nat) (r : ClientRunStep) : Prop :=
  ∀ l, r.s.lease = some l →
    (∀ t, r.s.phase = .bound → l.t1 = some t → r.e.time ≤ max previousTime t) ∧
    (∀ t, r.s.phase = .renewing → l.t2 = some t → r.e.time ≤ max previousTime t) ∧
    (∀ t, r.s.usesAddress = true → l.expiry = some t → r.e.time ≤ max previousTime t)

/-- The last 'xid' the client picked since it last started, after the
steps `pre`. -/
def lastXid (pre : List ClientRunStep) : Option UInt32 :=
  pre.foldl
    (fun acc r =>
      (r.out.filter (fun x => x.1.picksXid)).foldl (fun _ x => some x.2.1.xid)
        (if r.e.isStart then none else acc))
    none

/-- §4.1 and §4.4.1 to §4.4.3 on the 'xid' of each message the client
picks one for, in a step with random word `w` and last picked 'xid'
`last`: a random 'xid' (`xidOf w`); or, after the first since the client
started, the next sequential one ("a different, random initial 'xid' each
time the client is rebooted, and subsequently use sequential 'xid's");
or, on a retransmission, the outstanding 'xid' ("A client may choose to
reuse the same 'xid' or select a new 'xid' for each retransmitted
message"). -/
def XidMust (xidOf : UInt32 → UInt32) (w : UInt32) (last : Option UInt32)
    (r : ClientRunStep) : Prop :=
  ∀ x ∈ r.out, x.1.picksXid = true →
    x.2.1.xid = xidOf w ∨
    (r.e.isStart = false ∧ ∃ p, last = some p ∧ x.2.1.xid = p + 1) ∨
    (r.e.isRetransmit = true ∧ x.2.1.xid = r.s.xid)

/-- A client run on random source `src`, with retransmission strategy `pol`
and 'xid' map `xidOf`, is correct (RFC 2131 Figure 5, §4.1, §4.4.5): each
step starts where the one before ended, each step is correct
(`ClientStepOk`), the messages sent over the run obey the rules across
messages (`ClientSessionMust`), event times do not go back, each picked
'xid' obeys `XidMust`, and the retransmissions of each message come at
the delays `pol` gives for the words drawn for them. Intervening unrelated
receives cannot skip the next retry deadline. A DHCPREQUEST in RENEWING or REBINDING is
excepted from the backoff: §4.4.5 gives those retransmissions their own
schedule ("wait one-half of the remaining time until T2 ... down to a
minimum of 60 seconds", `RenewWaitShould`). -/
def ClientRunOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (src : RandomSource) (pol : Backoff) (xidOf : UInt32 → UInt32)
    (run : List ClientRunStep) : Prop :=
  (∀ r, run.head? = some r → r.e.isStart = true ∧ r.s.lease = none ∧
    (r.s.phase = .init ∨ r.s.phase = .initReboot)) ∧
  (∀ i (h : i + 1 < run.length), run[i].s' = run[i + 1].s ∧
    ClientDeadlineMust run[i].e.time run[i + 1]) ∧
  (∀ r ∈ run, ClientStepOk htype hw known r.s r.e r.s' r.out) ∧
  ClientSessionMust (run.flatMap fun r => r.out.map fun x => x.2.1) ∧
  (∀ i (h : i + 1 < run.length), run[i].e.time ≤ run[i + 1].e.time) ∧
  (∀ i (h : i < run.length), XidMust xidOf (src.xid i) (lastXid (run.take i)) run[i]) ∧
  (∀ i (h : i < run.length), ClientRetryDeadlineMust src pol (run.take i) run[i])

/-- Trace correctness for a client with a retransmission strategy and
'xid' map (§4.1): each run produced on a source obeys that source and the
protocol rules. The source represents external random draws; uniformity,
independence and progress of an implementation are not established by a
predicate on its finite traces alone. -/
def ClientRunsOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (runs : RandomSource → List ClientRunStep → Prop) : Prop :=
  ∃ pol xidOf, ClientRandomMust pol xidOf ∧
    ∀ src run, runs src run → ClientRunOk htype hw known src pol xidOf run

/-- A finite protocol prefix with the actual configured initial state,
fixed independently of the random source (§4.4.1 to §4.4.3). -/
def ClientPrefixOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (initial : ClientState) (src : RandomSource) (pol : Backoff)
    (xidOf : UInt32 → UInt32) (run : List ClientRunStep) : Prop :=
  (∀ r, run.head? = some r → r.s = initial) ∧
  ClientRunOk htype hw known src pol xidOf run

/-- A total event-driven client implementation (§4.4): on every valid
history and every enabled event, it returns a valid next step. The initial
configuration is fixed for all random sources. Unlike a predicate selecting
arbitrary traces, this function cannot suppress an enabled invocation or
omit a random source. The event source supplies receives and timer events;
`ClientDeadlineMust` bounds when the next observation can occur. This is
total event response, not a claim about fairness of an infinite scheduler. -/
def ClientImplOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (initial : ClientState)
    (step : RandomSource → List ClientRunStep → ClientEvent → ClientRunStep) : Prop :=
  initial.lease = none ∧ (initial.phase = .init ∨ initial.phase = .initReboot) ∧
  ∃ pol xidOf, ClientRandomMust pol xidOf ∧
    (∀ src, ∃ r, ClientPrefixOk htype hw known initial src pol xidOf [r]) ∧
    ∀ src pre e, ClientPrefixOk htype hw known initial src pol xidOf pre →
      (∃ r, r.e = e ∧ ClientPrefixOk htype hw known initial src pol xidOf (pre ++ [r])) →
      let r := step src pre e
      r.e = e ∧ r.s = ((pre.getLast?).map (·.s')).getD initial ∧
        ClientPrefixOk htype hw known initial src pol xidOf (pre ++ [r])

/-- §3.1 step 5: after sending a DHCPDECLINE, "The client SHOULD wait a
minimum of ten seconds before restarting the configuration process". -/
def DeclineRestartShould (declineAt restartAt : Nat) : Prop :=
  declineAt + 10 ≤ restartAt

/-- §4.4.1: "The client SHOULD wait a random time between one and ten
seconds to desynchronize the use of DHCP at startup": the first
DHCPDISCOVER goes out between 1 and 10 seconds after the start. -/
def StartDelayShould (startAt firstDiscoverAt : Nat) : Prop :=
  startAt + 1 ≤ firstDiscoverAt ∧ firstDiscoverAt ≤ startAt + 10

/-- §4.4.3: "If the client does not receive a DHCPACK within a reasonable
period of time (60 seconds or 4 tries if using timeout suggested in
section 4.1), then it ... SHOULD begin network processing using suitable
defaults": once this holds for the DHCPINFORM first sent at `sentAt` and
sent `tries` times, the client SHOULD take `ClientStep.informGiveUp`. -/
def InformGiveUpDue (sentAt now tries : Nat) : Prop :=
  sentAt + 60 ≤ now ∨ 4 ≤ tries

/-! ## RFC examples and rejection checks

RFC 3396 section 8 gives the concrete bootfile name and both encodings
below. The other RFCs give field diagrams and behavioral examples rather
than complete packet captures. The remaining fixtures instantiate those
diagrams and exercise their stated boundaries. They are specification
checks, independent of any Rust translation.

Reject unreadable packets with a short header, wrong cookie, missing or
invalid message type, overflowing option, invalid overload or hardware
address longer than its field. Readable sender deviations (including
unterminated options) are checked separately, not promoted to rejections.
-/

namespace Examples

private def bootfile : Bytes :=
  [47, 100, 105, 115, 107, 108, 101, 115, 115, 47, 102, 111, 111]

private def wholeBootfile : Bytes :=
  [67, 13, 47, 100, 105, 115, 107, 108, 101, 115, 115, 47, 102, 111, 111]

private def splitBootfile : Bytes :=
  [67, 7, 47, 100, 105, 115, 107, 108, 101,
   67, 6, 115, 115, 47, 102, 111, 111]

-- RFC 3396 section 8: whole and split options both mean /diskless/foo.
example : (scan wholeBootfile).insts = [(67, bootfile)] := by decide +kernel
example : (scan splitBootfile).insts =
    [(67, [47, 100, 105, 115, 107, 108, 101]),
     (67, [115, 115, 47, 102, 111, 111])] := by decide +kernel
example : collect (scan wholeBootfile).insts 67 = some bootfile := by decide +kernel
example : collect (scan splitBootfile).insts 67 = some bootfile := by decide +kernel
example : ((collect (scan splitBootfile).insts 67).bind (Kind.decode (.text false))) =
    some (.text bootfile) := by decide +kernel

-- RFC 2131 Figure 1, Table 1: Ethernet htype 1, hlen 6, 16-byte chaddr.
private def ethernetHeader : Bytes :=
  [1, 1, 6, 0, 0x12, 0x34, 0x56, 0x78, 0, 0, 128, 0] ++
  List.replicate 16 0 ++ [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0

private def packet (options : Bytes) : Bytes :=
  ethernetHeader ++ List.replicate 192 0 ++ cookie ++ options

private def discover : Bytes := packet [53, 1, 1, 255]

example : (decode discover).map (fun r =>
    (r.msg.msgType, r.msg.hwAddr, r.msg.xid, r.msg.broadcast, r.deviations)) =
    .ok (some .discover, [2, 0, 0, 0, 0, 1], 0x12345678, true, []) := by decide +kernel

-- RFC 3396 section 8 in a complete DHCP message, not only an option scan.
example : (decode (packet ([53, 1, 1] ++ wholeBootfile ++ [255]))).map
    (fun r => (r.msg.value 67, r.deviations)) = .ok (some (.text bootfile), []) := by decide +kernel
example : (decode (packet ([53, 1, 1] ++ splitBootfile ++ [255]))).map
    (fun r => (r.msg.value 67, r.deviations)) = .ok (some (.text bootfile), []) := by decide +kernel

-- RFC 3396 sections 5 and 6: physical sname/file/options order differs
-- from interpretation order. Split the same example across all three.
private def overloadedBootfile : Bytes :=
  ethernetHeader ++
  ([67, 6, 115, 115, 47, 102, 111, 111, 255] ++ List.replicate 55 0) ++
  ([67, 3, 107, 108, 101, 255] ++ List.replicate 122 0) ++
  cookie ++ [53, 1, 1, 52, 1, 3, 67, 4, 47, 100, 105, 115, 255]

example : (decode overloadedBootfile).map
    (fun r => (r.msg.value 67, r.msg.file, r.msg.sname, r.deviations)) =
    .ok (some (.text bootfile), .options, .options, []) := by decide +kernel

-- RFC 2132 sections 2, 3.1, 3.2: pad/end and optional trailing NULs.
example : (scan [0, 0, 255, 53, 1, 8]).insts = [] := by decide +kernel
example : (scan [0, 0, 255, 53, 1, 8]).stop = .ended [53, 1, 8] := by decide +kernel
example : Kind.decode (.text true) [102, 111, 111] = some (.text [102, 111, 111]) := by decide
example : Kind.decode (.text true) [102, 111, 111, 0, 0] =
    some (.text [102, 111, 111]) := by decide

-- RFC 2132 sections 9.6, 9.10 and RFC 2131 section 3.3: tabulated
-- message types, minimum maximum-size value, and infinite lease sentinel.
example : ([1, 2, 3, 4, 5, 6, 7, 8] : List UInt8).map
    (fun n => Kind.messageType.decode [n]) =
    [some (.messageType .discover), some (.messageType .offer),
     some (.messageType .request), some (.messageType .decline),
     some (.messageType .ack), some (.messageType .nak),
     some (.messageType .release), some (.messageType .inform)] := by decide
example : Kind.decode (.u16Min 576) [2, 64] = some (.u16 576) := by decide
example : Kind.decode (.u16Min 576) [2, 63] = none := by decide
example : Kind.duration.decode [255, 255, 255, 255] = some (.duration .infinity) := by decide
example : (Kind.addrs 4).decode [192, 0, 2, 1, 192] = none := by decide

-- RFC 2131 section 4.1: the Ethernet example's jitter intervals and cap.
example : BackoffShould 0 3 ∧ BackoffShould 0 4 ∧ BackoffShould 0 5 := by
  unfold BackoffShould; decide
example : BackoffShould 1 7 ∧ BackoffShould 1 8 ∧ BackoffShould 1 9 := by
  unfold BackoffShould; decide
example : BackoffShould 4 64 ∧ BackoffShould 5 64 := by
  unfold BackoffShould; decide
example : ¬ BackoffShould 0 2 ∧ ¬ BackoffShould 1 10 := by
  unfold BackoffShould; decide

example : (decode []).map (fun _ => ()) = .error .tooShort := by decide +kernel
example : (decode (List.replicate 240 0)).map (fun _ => ()) = .error .badOp := by decide +kernel
example : (decode (packet [255])).map (fun _ => ()) = .error .noMessageType := by decide +kernel
example : (decode (packet [53, 1, 0, 255])).map (fun _ => ()) = .error .badMessageType := by decide +kernel
example : (decode (packet [53, 1, 9, 255])).map (fun _ => ()) = .error .badMessageType := by decide +kernel
example : (decode (packet [53, 2, 1])).map (fun _ => ()) = .error .optionsOverrun := by decide +kernel
example : (decode (packet [53, 1, 1, 52, 1, 4, 255])).map (fun _ => ()) = .error .badOverload := by decide +kernel
example : (decode (discover.set 2 17)).map (fun _ => ()) = .error .badHlen := by decide +kernel
example : (decode (discover.set 236 0)).map (fun _ => ()) = .error .badCookie := by decide +kernel
example : (decode (packet [53, 1, 1])).map (·.deviations) =
    .ok [.unterminated .options] := by decide +kernel

-- RFC 2131 Figure 3 and section 4.4.1: a concrete INIT-to-SELECTING run
-- sends a conforming DISCOVER to the broadcast address on server port 67.
private def discoverMessage : Message := {
  op := .bootRequest
  htype := 1
  hlen := 6
  hops := 0
  xid := 0x12345678
  secs := 0
  broadcast := true
  reservedFlags := 0
  ciaddr := 0
  yiaddr := 0
  siaddr := 0
  giaddr := 0
  chaddr := [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0
  sname := .text []
  file := .text []
  opts := collect [(53, [1])] }

-- RFC 2131 sections 4.3.2 and 4.4.1: the DISCOVER's list goes in "all
-- subsequent messages", INFORM included; an INFORM that drops code 51 fails.
private def retentionDiscover : Message :=
  { discoverMessage with opts := collect [(53, [1]), (55, [1, 51])] }

private def filteredInform : Message :=
  { discoverMessage with
    ciaddr := 0xc000020a
    broadcast := false
    opts := collect [(53, [8]), (55, [1])] }

example : ¬ ClientSessionMust [retentionDiscover, filteredInform] := by
  intro session
  have retained := (session 0 1 (by decide) (by decide) (by decide)).2
    rfl [1, 51] rfl (Or.inr (Or.inr rfl))
  exact (by decide : (some ([1] : Bytes)) ≠ some [1, 51]) retained

private def initial : ClientState := {
  phase := .init
  xid := 0
  sentAt := 0
  processStartedAt := 0
  discoverSecs := 0
  discoverDst := limitedBroadcast
  offers := []
  chosen := none
  lease := none
  remembered := none
  informAddr := none
  unicastLeft := 0
  lastDst := limitedBroadcast
  broadcastTried := false
  clientId := none
  noReuse := [] }

private def started : ClientState :=
  { initial with phase := .selecting, xid := 0x12345678, broadcastTried := true }

private def broadcastDest : Dest :=
  ⟨some 0, limitedBroadcast, 67, true, none, 20⟩

private def discoveryRun : List ClientRunStep := [{
  s := initial
  e := .boot none 0
  s' := started
  out := [(.discover limitedBroadcast, discoverMessage, discover, broadcastDest)] }]

set_option maxRecDepth 4096 in
private theorem discoverConforms : Conforms discover discoverMessage := by
  refine ⟨⟨discoverMessage, [(53, [1])], []⟩, ?_, rfl, rfl⟩
  with_unfolding_all rfl

private theorem discoveryStep : ClientStepOk 1 [2, 0, 0, 0, 0, 1] none
    initial (.boot none 0) started
    [(.discover limitedBroadcast, discoverMessage, discover, broadcastDest)] := by
  refine ⟨ClientStep.discover initial 0 limitedBroadcast 0 discoverMessage, ?_, ?_, ?_⟩
  · simp [ClientExpiryMust, ClientState.usesAddress, initial]
  · simp [ClientTimersMust, initial]
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    refine ⟨?_, discoverConforms, ?_, ?_, rfl, ?_, Or.inl rfl⟩
    · unfold ClientSendMust
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, trivial⟩
      · decide +kernel
      · intro c
        unfold clientOptionRule Req.mustHold
        split <;> decide +revert +kernel
    · simp [ClientDestOk, broadcastDest, serverPort]
    · unfold DatagramSizeOk
      decide +kernel
    · intro; rfl

example : ClientRunOk 1 [2, 0, 0, 0, 0, 1] none
    ⟨fun _ => 0x12345678, fun _ _ => 0⟩ (fun _ _ => 4) id discoveryRun := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [discoveryRun, initial, ClientEvent.isStart]
  · simp [discoveryRun]
  · simpa only [discoveryRun, List.mem_singleton, forall_eq] using discoveryStep
  · intro i j hij hi hj
    have : i = 0 := by simpa [discoveryRun] using hi
    have : j = 0 := by simpa [discoveryRun] using hj
    omega
  · simp [discoveryRun]
  · intro i hi
    have : i = 0 := by simpa [discoveryRun] using hi
    subst i
    simp [XidMust, discoveryRun, discoverMessage, initial]
  · intro i hi
    have : i = 0 := by simpa [discoveryRun] using hi
    subst i
    trivial

-- The same named run with its initial state incorrectly marked BOUND
-- violates the run contract before it can authorize any address use.
private def badDiscoveryRun : List ClientRunStep :=
  discoveryRun.map (fun step => { step with s := { initial with phase := .bound } })

example : ¬ ClientRunOk 1 [2, 0, 0, 0, 0, 1] none
    ⟨fun _ => 0x12345678, fun _ _ => 0⟩ (fun _ _ => 4) id badDiscoveryRun := by
  intro h
  simpa [badDiscoveryRun, discoveryRun, initial] using h.1

end Examples

end Dhcp
