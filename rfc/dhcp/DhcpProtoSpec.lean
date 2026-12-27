module
public import HostDefaults
public import WirePrelude
public import Batteries.Data.Except
import all Batteries.Data.Except
@[expose] public section

/-!
# DHCP for IPv4: the specification

## MUST and MUST NOT coverage

The table covers the RFCs named below, including the Part 4 behavior
predicates in `DhcpBehavior`. Repeated requirements share a
row only when the same definition states them. The RFC 6842 reply rule
replaces the old client-identifier row of RFC 2131 Table 3. RFC 3396
replaces the old ban on repeated options. Sender deviations remain distinct from unreadable input.

| RFC section | Mandatory requirement | Definition |
| --- | --- | --- |
| 2131 §2 | Identifier unique within the subnet | `ClientIdentifiersMust` |
| 2131 §2, §3.1 step 6, §3.2 step 1, §4.2, §4.3.2 | Keep the same client identifier in subsequent messages, including REQUEST and RELEASE | `ClientSessionMust` |
| 2131 §2, Figure 2 | Clients zero reserved flag bits; servers ignore them | `ClientSendMust`, `ServerConfig.effectiveRequest`, `ServerImplOk` |
| 2131 §3, Table 1 | Cookie and message type distinguish DHCP; direction agrees with op | `cookie`, `decode`, `Deviation.opMismatch` |
| 2131 §3.1, §4.3.2, §4.3.3 | Server runs chain committed bindings, preserve active leases on tick, and clear decline marks only after probation | `ServerTickStep`, `ServerRunStepOk`, `ServerRunOk` |
| 2131 §3.1 step 3 | Selecting REQUEST carries selected server and offered address, same secs and broadcast destination as DISCOVER | `ClientSendMust`, `ClientDestOk` |
| 2131 §3.1 step 5, §3.2 step 3, §4.4.1 | Address conflict sends DECLINE and restarts configuration | `ClientStep.ackDecline` |
| 2131 §3.1 step 5, §3.2 step 3, §4.4.5, Figure 5 | After DECLINE, DHCPNAK, lease expiry or unanswered retransmissions, the client restarts from INIT | `ClientRestartMust`, `ClientLiveRunOk` |
| 2131 §3.2 step 1 | Reboot REQUEST leaves ciaddr zero | `ClientSend.ciaddr`, `ClientSendMust` |
| 2131 §3.2 step 3, §4.1, §4.3.2 | Direct NAK goes to IP 0xffffffff, at the link broadcast address when the BROADCAST bit is set, else there or at 'chaddr'; relayed NAK goes to giaddr | `ReplyDestOk` |
| 2131 §3.4 | INFORM processing does not consult an existing lease | `ServerConfig.later`, `ServerImplOk` |
| 2131 §3.5, §4.3.2, §4.4.1 | Retain the DISCOVER parameter request list in subsequent permitted messages | `ClientSessionMust` |
| 2131 §3.6 | A client with several interfaces runs DHCP through each one independently | `InterfacesMust` |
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
| 1122 §3.2.1.3, 3021 §2.1 | The address a server offers or assigns, and the address a client requests or binds, is one a host may have | `hostAddress`, `usableAddress`, `ServerAddressMust`, `ClientStep.select`, `LeaseFrom` |
| 1122 §3.2.1.3 (a) | No reply is sent to address 0 | `ReplyDestOk` |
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
(DHCP Options and BOOTP Vendor Extensions), with the three Standards Track
documents that update RFC 2131 on the format and messages: RFC 3396
(Encoding Long Options in DHCPv4, "Updates: 2131"), RFC 4361 ("Updates:
2131, 2132", Node-specific Client Identifiers for Dynamic Host Configuration
Protocol Version Four (DHCPv4)), and RFC 6842 ("Updates: 2131", Client
Identifier Option in DHCP Server Replies). It is independent of any
implementation. Each definition cites the section it comes from. Where an
update changes RFC 2131 or RFC 2132, the update wins.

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
* Part 4, behavior, in `DhcpBehavior` (still
  namespace `Dhcp`), as it relates messages over time: the server's
  response and binding updates per request (§3.1, §3.2, §4.3), with
  leases that expire, the §4.3.1 selection of parameters from the
  server's configuration (`ServerConfig.SelectOk`), the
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
* ENCODING, at the end: the size limit of a reply (RFC 2131 §2, RFC 2132
  §9.10) and the encoding recommendations of RFC 2132 §§2 and 3.2 and RFC
  3396 §4, with proofs that they can be met together with the MUSTs.

## Readings where the RFC text is loose or self-contradictory

* Repeated options: RFC 2131 §4.1 says "Options may appear only once,
  unless otherwise specified" and "The client concatenates the values of
  multiple instances". RFC 3396, which updates RFC 2131, settles it: a
  decoding agent that "finds two or more options with the same option code
  ... MUST consider them to be split portions of an option" (RFC 3396 §7),
  joined in the order of the aggregate option buffer, "the optional
  parameters field, the file field, and the sname field, in that order"
  (RFC 3396 §5); the split method "also MUST be used for splitting options that
  are shorter than 255 bytes, if for some reason the encoding agent needs to
  do so" (RFC 3396 §1), and "Options can be split on any octet boundary"
  (RFC 3396 §6). So a repeat is not a deviation, the RFC 2132 length rules
  apply to the joined value and not to each portion, and the one rule left
  on splitting a short option is the RFC 3396 §4 SHOULD NOT (`EncodingShould`).
* 'op' (RFC 2131 §3): "The 'op' field of each DHCP message sent from a
  client to a server contains BOOTREQUEST. BOOTREPLY is used in the 'op'
  field of each DHCP message sent from a server to a client." An 'op' that
  does not match the message type's direction is the deviation `opMismatch`.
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
  prudent user will select a name which satisfies", RFC 1035 §2.3.1) and
  RFC 2132 cites it for the character set only, so it is not a rule:
  "3com-printer" and a trailing dot are legal.
* Broadcast address: "Legal values for broadcast addresses are specified in
  section 3.2.1.3 of [4]" (RFC 2132 §5.3, citing RFC 1122): the
  limited broadcast {-1, -1}, the directed broadcasts {net, -1} and
  {net, -1, -1}, and {net, subnet, -1} on the subnet given by the
  message's subnet mask option, or, when the message has no subnet mask
  option, on the subnet of any subnet mask (the client may know its mask
  by other means), where no network or subnet number is 0 or -1 and the
  network is not 127 (loopback). Classes are those of
  RFC 1122 §3.2.1.3; class D and E addresses other than {-1, -1} are not
  legal.
* Host addresses (RFC 1122 §3.2.1.3): RFC 2131 gives no rule on the value
  of 'yiaddr', but the address becomes a host's own, and RFC 1122 lists
  the addresses no host may send from: { 0, 0 }, { 0, <Host-number> },
  { -1, -1 }, the directed broadcasts, { 127, <any> }, with class D and E
  set apart; and "IP addresses are not permitted to have the value 0 or -1
  for any of the <Host-number>, <Network-number>, or <Subnet-number>
  fields". The network number is the prefix the subnet mask names
  (RFC 4632 §3 deprecates the class A, B and C numbers), so the rule is
  read on two fields, host number and network number; the subnet number
  has none of its own (RFC 1812 §4.2.2.11: "meaningless in view of CIDR").
  A 31-bit mask has two host addresses (RFC 3021 §2.1). A reply without a
  subnet mask option is judged under the unsubnetted mask of the address
  (RFC 1122 §3.2.2.9). `legalBroadcast` (option 28, RFC 2132 §5.3) still
  reads the 1989 text field by field, subnet number included.
* A DHCPINFORM with 'ciaddr' 0: RFC 2131 §4.3.5 sends the DHCPACK
  "directly to the address given in the 'ciaddr' field" (RFC 2131 §4.3.5),
  and { 0, 0 } "MUST NOT be sent, except as a source address" (RFC 1122
  §3.2.1.3 (a)). No destination is allowed, so the server sends nothing.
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
  sender fields are `ClientArpProbeMust`. The parts of address and lease
  choice RFC 2131 §4.3.1 leaves to the server ("a server MAY, for
  administrative reasons, assign an address other than the one requested",
  RFC 2131 §4.3.1; "the server may choose either to return the requested
  lease ... or select another lease", RFC 2131 §4.3.1) are free choices;
  the rest of §4.3.1 is stated (`OfferLeaseMust`, `OfferAddrShould`).
* RFC 3396 "concatenation-requiring options": RFC 3396 §4 defines them as
  options whose own specification requires RFC 3396; RFC 2132 defines
  none, so no option in scope is one. Whether the peer handles split
  options is an input to `EncodingShould`.
-/

namespace Dhcp

/-! ## Part 0: octets and numbers -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (octet list type).
-/
abbrev Bytes := List UInt8

/- RFC text (verbatim):
RFC 2132 2:
  All multi-octet quantities are in network byte-order.
-/
/-- An IPv4 address, as the 32-bit big-endian number on the wire. -/
abbrev IPv4 := UInt32

/- RFC text (verbatim):
RFC 2132 2:
  All multi-octet quantities are in network byte-order.
-/
/-- RFC 2132 §2: "All multi-octet quantities are in network byte-order."
The big-endian number is the shared prelude's `Wire.beNat`. -/
def be16 (a b : UInt8) : UInt16 := UInt16.ofNat (Wire.beNat ([a, b].map (⟨·.toBitVec⟩)))

/- RFC text (verbatim):
RFC 2132 2:
  All multi-octet quantities are in network byte-order.
-/
def be32 (a b c d : UInt8) : UInt32 :=
  UInt32.ofNat (Wire.beNat ([a, b, c, d].map (⟨·.toBitVec⟩)))

/- RFC text (verbatim):
  None: this definition states no RFC rule (octet accessor).
-/
/-- Octets `off .. off+len-1` of `b`. -/
def slice (b : Bytes) (off len : Nat) : Bytes := (b.drop off).take len

/- RFC text (verbatim):
  None: this definition states no RFC rule (octet accessor).
-/
def byteAt (b : Bytes) (i : Nat) : UInt8 := b.getD i 0

/- RFC text (verbatim):
RFC 2132 2:
  All multi-octet quantities are in network byte-order.
-/
def word32 (b : Bytes) (off : Nat) : UInt32 :=
  be32 (byteAt b off) (byteAt b (off + 1)) (byteAt b (off + 2)) (byteAt b (off + 3))

/- RFC text (verbatim):
RFC 2132 2:
  All multi-octet quantities are in network byte-order.

  Many options supply one or more 32-bit IP address.  Use of IP
  addresses rather than fully-qualified Domain Names (FQDNs) may make
  future renumbering of IP hosts more difficult.  Use of these
  addresses is discouraged at sites that may require renumbering.
-/
/-- Consecutive 4-octet addresses; used only on lengths that are multiples of 4. -/
def addrsOf : Bytes → List IPv4
  | a :: b :: c :: d :: rest => be32 a b c d :: addrsOf rest
  | _ => []

/- RFC text (verbatim):
RFC 2132 4.3:
  This option specifies policy filters for non-local source routing.
  The filters consist of a list of IP addresses and masks which specify
  destination/mask pairs with which to filter incoming source routes.

RFC 2132 5.8:
  The routes consist of a list of IP address pairs.  The first address
  is the destination address, and the second address is the router for
  the destination.
-/
def pairsOf : List IPv4 → List (IPv4 × IPv4)
  | x :: y :: rest => (x, y) :: pairsOf rest
  | _ => []

/- RFC text (verbatim):
RFC 2132 4.7:
  This option specifies a table of MTU sizes to use when performing
  Path MTU Discovery as defined in RFC 1191.  The table is formatted as
  a list of 16-bit unsigned integers, ordered from smallest to largest.
  The minimum MTU value cannot be smaller than 68.
-/
def u16sOf : Bytes → List UInt16
  | a :: b :: rest => be16 a b :: u16sOf rest
  | _ => []

/- RFC text (verbatim):
RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.
-/
/-- RFC 2132 §2: NVT ASCII receivers "MUST be prepared to delete trailing
nulls if they exist" and "MUST NOT require that a trailing null be
included". -/
def stripTrailingNul (s : Bytes) : Bytes := ((s.reverse).dropWhile (· == 0)).reverse

/- RFC text (verbatim):
RFC 2132 4.7:
  This option specifies a table of MTU sizes to use when performing
  Path MTU Discovery as defined in RFC 1191.  The table is formatted as
  a list of 16-bit unsigned integers, ordered from smallest to largest.
  The minimum MTU value cannot be smaller than 68.
-/
def sortedNondecreasing : List UInt16 → Bool
  | x :: y :: rest => x.toNat ≤ y.toNat && sortedNondecreasing (y :: rest)
  | _ => true

/-! ## Part 1: the wire format -/

/- RFC text (verbatim):
RFC 2131 2:
  op            1  Message op code / message type.
                   1 = BOOTREQUEST, 2 = BOOTREPLY
  htype         1  Hardware address type, see ARP section in "Assigned
                   Numbers" RFC; e.g., '1' = 10mb ethernet.
  hlen          1  Hardware address length (e.g.  '6' for 10mb
                   ethernet).
  hops          1  Client sets to zero, optionally used by relay agents
                   when booting via a relay agent.
  xid           4  Transaction ID, a random number chosen by the
                   client, used by the client and server to associate
                   messages and responses between a client and a
                   server.
  secs          2  Filled in by client, seconds elapsed since client
                   began address acquisition or renewal process.
  flags         2  Flags (see figure 2).
  ciaddr        4  Client IP address; only filled in if client is in
                   BOUND, RENEW or REBINDING state and can respond
                   to ARP requests.
  yiaddr        4  'your' (client) IP address.
  siaddr        4  IP address of next server to use in bootstrap;
                   returned in DHCPOFFER, DHCPACK by server.
  giaddr        4  Relay agent IP address, used in booting via a
                   relay agent.
  chaddr       16  Client hardware address.
  sname        64  Optional server host name, null terminated string.
  file        128  Boot file name, null terminated string; "generic"
                   name or null in DHCPDISCOVER, fully qualified
                   directory-path name in DHCPOFFER.
  options     var  Optional parameters field.  See the options
                   documents for a list of defined options.
-/
/-- RFC 2131 Table 1: "op 1 Message op code / message type. 1 =
BOOTREQUEST, 2 = BOOTREPLY". -/
inductive Op
  | bootRequest
  | bootReply
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2132 9.6:
  This option is used to convey the type of the DHCP message.  The code
  for this option is 53, and its length is 1.  Legal values for this
  option are:

  Value   Message Type
  -----   ------------
    1     DHCPDISCOVER
    2     DHCPOFFER
    3     DHCPREQUEST
    4     DHCPDECLINE
    5     DHCPACK
    6     DHCPNAK
    7     DHCPRELEASE
    8     DHCPINFORM
-/
/-- RFC 2132 §9.6: "This option is used to convey the type of the DHCP
message. The code for this option is 53, and its length is 1. Legal
values for this option are:

        Value   Message Type
        -----   ------------
          1     DHCPDISCOVER
          2     DHCPOFFER
          3     DHCPREQUEST
          4     DHCPDECLINE
          5     DHCPACK
          6     DHCPNAK
          7     DHCPRELEASE
          8     DHCPINFORM" -/
inductive MessageType
  | discover | offer | request | decline | ack | nak | release | inform
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2132 9.6:
  This option is used to convey the type of the DHCP message.  The code
  for this option is 53, and its length is 1.  Legal values for this
  option are:

  Value   Message Type
  -----   ------------
    1     DHCPDISCOVER
    2     DHCPOFFER
    3     DHCPREQUEST
    4     DHCPDECLINE
    5     DHCPACK
    6     DHCPNAK
    7     DHCPRELEASE
    8     DHCPINFORM
-/
def MessageType.code : MessageType → UInt8
  | .discover => 1 | .offer => 2 | .request => 3 | .decline => 4
  | .ack => 5 | .nak => 6 | .release => 7 | .inform => 8

/- RFC text (verbatim):
RFC 2132 9.6:
  This option is used to convey the type of the DHCP message.  The code
  for this option is 53, and its length is 1.  Legal values for this
  option are:

  Value   Message Type
  -----   ------------
    1     DHCPDISCOVER
    2     DHCPOFFER
    3     DHCPREQUEST
    4     DHCPDECLINE
    5     DHCPACK
    6     DHCPNAK
    7     DHCPRELEASE
    8     DHCPINFORM
-/
def MessageType.ofCode (n : Nat) : Option MessageType :=
  match n with
  | 1 => some .discover | 2 => some .offer | 3 => some .request | 4 => some .decline
  | 5 => some .ack | 6 => some .nak | 7 => some .release | 8 => some .inform
  | _ => none

/- RFC text (verbatim):
RFC 2132 9.3:
  The code for this option is 52, and its length is 1.  Legal values
  for this option are:

  Value   Meaning
  -----   --------
    1     the 'file' field is used to hold options
    2     the 'sname' field is used to hold options
    3     both fields are used to hold options
-/
/-- RFC 2132 §9.3: "The code for this option is 52, and its length is 1.
Legal values for this option are:

        Value   Meaning
        -----   --------
          1     the 'file' field is used to hold options
          2     the 'sname' field is used to hold options
          3     both fields are used to hold options" -/
inductive Overload
  | file | sname | both
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2132 9.3:
  Value   Meaning
  -----   --------
    1     the 'file' field is used to hold options
    2     the 'sname' field is used to hold options
    3     both fields are used to hold options
-/
def Overload.usesFile : Overload → Bool
  | .file | .both => true
  | .sname => false

/- RFC text (verbatim):
RFC 2132 9.3:
  Value   Meaning
  -----   --------
    1     the 'file' field is used to hold options
    2     the 'sname' field is used to hold options
    3     both fields are used to hold options
-/
def Overload.usesSname : Overload → Bool
  | .sname | .both => true
  | .file => false

/- RFC text (verbatim):
RFC 2132 8.7:
  The NetBIOS node type option allows NetBIOS over TCP/IP clients which
  are configurable to be configured as described in RFC 1001/1002.  The
  value is specified as a single octet which identifies the client type
  as follows:

     Value         Node Type
     -----         ---------
     0x1           B-node
     0x2           P-node
     0x4           M-node
     0x8           H-node
  In the above chart, the notation '0x' indicates a number in base-16
  (hexadecimal).
-/
/-- RFC 2132 §8.7: "The value is specified as a single octet which
identifies the client type as follows:

   Value         Node Type
   -----         ---------
   0x1           B-node
   0x2           P-node
   0x4           M-node
   0x8           H-node" -/
inductive NodeType
  | b | p | m | h
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2131 3.3:
  A client acquires a lease for a network address for a fixed period of
  time (which may be infinite).  Throughout the protocol, times are to
  be represented in units of seconds.  The time value of 0xffffffff is
  reserved to represent "infinity".
-/
/-- RFC 2131 §3.3: "Throughout the protocol, times are to be represented
in units of seconds. The time value of 0xffffffff is reserved to
represent "infinity"." -/
inductive Duration
  | seconds (n : Nat)
  | infinity
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2131 3.3:
  A client acquires a lease for a network address for a fixed period of
  time (which may be infinite).  Throughout the protocol, times are to
  be represented in units of seconds.  The time value of 0xffffffff is
  reserved to represent "infinity".

RFC 2132 9.2:
  The time is in units of seconds, and is specified as a 32-bit
  unsigned integer.
-/
def Duration.ofWord (w : UInt32) : Duration :=
  if w = 0xFFFFFFFF then .infinity else .seconds w.toNat

/- RFC text (verbatim):
RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.

  Many of these options have their default values specified in other
  documents.  In particular, RFC 1122 [4] specifies default values for
  most IP and TCP configuration parameters.
-/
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

/- RFC text (verbatim):
RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.

RFC 2132 3.14:
  This option specifies the name of the client.  The name may or may
  not be qualified with the local domain name (see section 3.17 for the
  preferred way to retrieve the domain name).  See RFC 1035 for
  character set restrictions.

RFC 2132 4.1:
  This option specifies whether the client should configure its IP
  layer for packet forwarding.  A value of 0 means disable IP
  forwarding, and a value of 1 means enable IP forwarding.

RFC 2132 4.7:
  This option specifies a table of MTU sizes to use when performing
  Path MTU Discovery as defined in RFC 1191.  The table is formatted as
  a list of 16-bit unsigned integers, ordered from smallest to largest.
  The minimum MTU value cannot be smaller than 68.

RFC 2132 5.8:
  The default route (0.0.0.0) is an illegal destination for a static
  route.  See section 3.5 for information about the router option.
-/
/-- The length rule and value rule of an option (RFC 2132 §3 to §9). -/
inductive Kind
  /-- Exactly one address: length 4. -/
  | addr
  /-- §3.3 subnet mask: 4-octet non-zero contiguous CIDR mask. -/
  | subnetMask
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

/- RFC text (verbatim):
RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.

  Any options defined subsequent to this document MUST contain a length
  octet even if the length is fixed or zero.

  Option codes 128 to 254 (decimal) are reserved for site-specific
  options.

RFC 2132 3.1:
  The code for the pad option is 0, and its length is 1 octet.

RFC 2132 3.2:
  The code for the end option is 255, and its length is 1 octet.

RFC 2132 3.3:
  The code for the subnet mask option is 1, and its length is 4 octets.

RFC 2132 3.4:
  The code for the time offset option is 2, and its length is 4 octets.

RFC 2132 3.5:
  The code for the router option is 3.  The minimum length for the
  router option is 4 octets, and the length MUST always be a multiple
  of 4.

RFC 2132 3.6:
  The code for the time server option is 4.  The minimum length for
  this option is 4 octets, and the length MUST always be a multiple of
  4.

RFC 2132 3.7:
  The code for the name server option is 5.  The minimum length for
  this option is 4 octets, and the length MUST always be a multiple of
  4.

RFC 2132 3.8:
  The code for the domain name server option is 6.  The minimum length
  for this option is 4 octets, and the length MUST always be a multiple
  of 4.

RFC 2132 3.9:
  The code for the log server option is 7.  The minimum length for this
  option is 4 octets, and the length MUST always be a multiple of 4.

RFC 2132 3.10:
  The code for the log server option is 8.  The minimum length for this
  option is 4 octets, and the length MUST always be a multiple of 4.

RFC 2132 3.11:
  The code for the LPR server option is 9.  The minimum length for this
  option is 4 octets, and the length MUST always be a multiple of 4.

RFC 2132 3.12:
  The code for the Impress server option is 10.  The minimum length for
  this option is 4 octets, and the length MUST always be a multiple of
  4.

RFC 2132 3.13:
  The code for this option is 11.  The minimum length for this option
  is 4 octets, and the length MUST always be a multiple of 4.

RFC 2132 3.14:
  The code for this option is 12, and its minimum length is 1.

RFC 2132 3.15:
  This option specifies the length in 512-octet blocks of the default
  boot image for the client.  The file length is specified as an
  unsigned 16-bit integer.

  The code for this option is 13, and its length is 2.

RFC 2132 3.16:
  The code for this option is 14.  Its minimum length is 1.

RFC 2132 3.17:
  The code for this option is 15.  Its minimum length is 1.

RFC 2132 3.18:
  The code for this option is 16 and its length is 4.

RFC 2132 3.19:
  The code for this option is 17.  Its minimum length is 1.

RFC 2132 3.20:
  The code for this option is 18.  Its minimum length is 1.

RFC 2132 4.1:
  The code for this option is 19, and its length is 1.

RFC 2132 4.2:
  The code for this option is 20, and its length is 1.

RFC 2132 4.3:
  The code for this option is 21.  The minimum length of this option is
  8, and the length MUST be a multiple of 8.

RFC 2132 4.4:
  This option specifies the maximum size datagram that the client
  should be prepared to reassemble.  The size is specified as a 16-bit
  unsigned integer.  The minimum value legal value is 576.

  The code for this option is 22, and its length is 2.

RFC 2132 4.5:
  This option specifies the default time-to-live that the client should
  use on outgoing datagrams.  The TTL is specified as an octet with a
  value between 1 and 255.

  The code for this option is 23, and its length is 1.

RFC 2132 4.6:
  The code for this option is 24, and its length is 4.

RFC 2132 4.7:
  This option specifies a table of MTU sizes to use when performing
  Path MTU Discovery as defined in RFC 1191.  The table is formatted as
  a list of 16-bit unsigned integers, ordered from smallest to largest.
  The minimum MTU value cannot be smaller than 68.

  The code for this option is 25.  Its minimum length is 2, and the
  length MUST be a multiple of 2.

RFC 2132 5.1:
  This option specifies the MTU to use on this interface.  The MTU is
  specified as a 16-bit unsigned integer.  The minimum legal value for
  the MTU is 68.

  The code for this option is 26, and its length is 2.

RFC 2132 5.2:
  The code for this option is 27, and its length is 1.

RFC 2132 5.3:
  This option specifies the broadcast address in use on the client's
  subnet.  Legal values for broadcast addresses are specified in
  section 3.2.1.3 of [4].

  The code for this option is 28, and its length is 4.

RFC 2132 5.4:
  The code for this option is 29, and its length is 1.

RFC 2132 5.5:
  The code for this option is 30, and its length is 1.

RFC 2132 5.6:
  The code for this option is 31, and its length is 1.

RFC 2132 5.7:
  The code for this option is 32, and its length is 4.

RFC 2132 5.8:
  The code for this option is 33.  The minimum length of this option is
  8, and the length MUST be a multiple of 8.

RFC 2132 6.1:
  The code for this option is 34, and its length is 1.

RFC 2132 6.2:
  The code for this option is 35, and its length is 4.

RFC 2132 6.3:
  The code for this option is 36, and its length is 1.

RFC 2132 7.1:
  This option specifies the default TTL that the client should use when
  sending TCP segments.  The value is represented as an 8-bit unsigned
  integer.  The minimum value is 1.

  The code for this option is 37, and its length is 1.

RFC 2132 7.2:
  The code for this option is 38, and its length is 4.

RFC 2132 7.3:
  The code for this option is 39, and its length is 1.

RFC 2132 8.1:
  The code for this option is 40.  Its minimum length is 1.

RFC 2132 8.2:
  The code for this option is 41.  Its minimum length is 4, and the
  length MUST be a multiple of 4.

RFC 2132 8.3:
  The code for this option is 42.  Its minimum length is 4, and the
  length MUST be a multiple of 4.

RFC 2132 8.4:
  The code for this option is 43 and its minimum length is 1.

RFC 2132 8.5:
  The code for this option is 44.  The minimum length of the option is
  4 octets, and the length must always be a multiple of 4.

RFC 2132 8.6:
  The NetBIOS datagram distribution server (NBDD) option specifies a
  list of RFC 1001/1002 NBDD servers listed in order of preference. The
  code for this option is 45.  The minimum length of the option is 4
  octets, and the length must always be a multiple of 4.

RFC 2132 8.7:
  The code for this option is 46.  The length of this option is always
  1.

RFC 2132 8.8:
  The code for this option is 47.  The minimum length of this option is
  1.

RFC 2132 8.9:
  The code for this option is 48.  The minimum length of this option is
  4 octets, and the length MUST be a multiple of 4.

RFC 2132 8.10:
  The code for the this option is 49. The minimum length of this option
  is 4, and the length MUST be a multiple of 4.

RFC 2132 8.11:
  The code for this option is 64.  Its minimum length is 1.

RFC 2132 8.12:
  The code for this option is 65.  Its minimum length is 4, and the
  length MUST be a multiple of 4.

RFC 2132 8.13:
  The code for this option is 68.  Its minimum length is 0 (indicating
  no home agents are available) and the length MUST be a multiple of 4.
  It is expected that the usual length will be four octets, containing
  a single home agent's address.

RFC 2132 8.14:
  The code for the SMTP server option is 69.  The minimum length for
  this option is 4 octets, and the length MUST always be a multiple of
  4.

RFC 2132 8.15:
  The code for the POP3 server option is 70.  The minimum length for
  this option is 4 octets, and the length MUST always be a multiple of
  4.

RFC 2132 8.16:
  The code for the NNTP server option is 71. The minimum length for
  this option is 4 octets, and the length MUST always be a multiple of
  4.

RFC 2132 8.17:
  The code for the WWW server option is 72.  The minimum length for
  this option is 4 octets, and the length MUST always be a multiple of
  4.

RFC 2132 8.18:
  The code for the Finger server option is 73.  The minimum length for
  this option is 4 octets, and the length MUST always be a multiple of
  4.

RFC 2132 8.19:
  The code for the IRC server option is 74.  The minimum length for
  this option is 4 octets, and the length MUST always be a multiple of
  4.

RFC 2132 8.20:
  The code for the StreetTalk server option is 75.  The minimum length
  for this option is 4 octets, and the length MUST always be a multiple
  of 4.

RFC 2132 8.21:
  The code for the StreetTalk Directory Assistance server option is 76.
  The minimum length for this option is 4 octets, and the length MUST
  always be a multiple of 4.

RFC 2132 9.1:
  The code for this option is 50, and its length is 4.

RFC 2132 9.2:
  The code for this option is 51, and its length is 4.

RFC 2132 9.3:
  The code for this option is 52, and its length is 1.  Legal values
  for this option are:

RFC 2132 9.4:
  The code for this option is 66, and its minimum length is 1.

RFC 2132 9.5:
  The code for this option is 67, and its minimum length is 1.

RFC 2132 9.6:
  This option is used to convey the type of the DHCP message.  The code
  for this option is 53, and its length is 1.  Legal values for this
  option are:

RFC 2132 9.7:
  The code for this option is 54, and its length is 4.

RFC 2132 9.8:
  The code for this option is 55.  Its minimum length is 1.

RFC 2132 9.9:
  The code for this option is 56 and its minimum length is 1.

RFC 2132 9.10:
  The code for this option is 57, and its length is 2.  The minimum
  legal value is 576 octets.

RFC 2132 9.11:
  The code for this option is 58, and its length is 4.

RFC 2132 9.12:
  The code for this option is 59, and its length is 4.

RFC 2132 9.13:
  The code for this option is 60, and its minimum length is 1.

RFC 2132 9.14:
  The code for this option is 61, and its minimum length is 2.
-/
/-- The rule of each option code defined in RFC 2132. Codes 0 (pad) and 255
(end) are not tag-length-value options (§2). Codes 128 to 254 are
site-specific (§2): opaque, no length rule. Codes RFC 2132 does not define
have no rule. RFC 2132 §2: "Options may be fixed length or variable
length. All options begin with a tag octet, which uniquely identifies the
option. Fixed-length options without data consist of only a tag octet.
Only options 0 and 255 are fixed length. All other options are
variable-length with a length octet following the tag octet. The value of
the length octet does not include the two octets specifying the tag and
length." Each code's length rule is quoted at its case; value rules are
quoted at `Kind.decode`. -/
def kindOf (c : UInt8) : Option Kind :=
  match c.toNat with
  -- §3.3 "The code for the subnet mask option is 1, and its length is 4 octets."
  | 1 => some .subnetMask
  -- §3.4 "The code for the time offset option is 2, and its length is 4 octets."
  | 2 => some .i32
  -- §3.5 to §3.13, codes 3 to 11: "The minimum length for this option is 4
  -- octets, and the length MUST always be a multiple of 4."
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => some (.addrs 4)
  -- §3.14 "The code for this option is 12, and its minimum length is 1."
  | 12 => some .hostName
  -- §3.15 "The file length is specified as an unsigned 16-bit integer."
  -- "The code for this option is 13, and its length is 2."
  | 13 => some (.u16Min 0)
  -- §3.16 "The code for this option is 14. Its minimum length is 1."
  | 14 => some (.text true)
  -- §3.17 "The code for this option is 15. Its minimum length is 1."
  | 15 => some (.text false)
  -- §3.18 "The code for this option is 16 and its length is 4."
  | 16 => some .addr
  -- §3.19 "The code for this option is 17. Its minimum length is 1."
  | 17 => some (.text true)
  -- §3.20 "The code for this option is 18. Its minimum length is 1."
  | 18 => some (.text false)
  -- §4.1 "The code for this option is 19, and its length is 1."
  -- §4.2 "The code for this option is 20, and its length is 1."
  | 19 | 20 => some .flag
  -- §4.3 "The code for this option is 21. The minimum length of this option
  -- is 8, and the length MUST be a multiple of 8."
  | 21 => some .addrMaskPairs
  -- §4.4 "The minimum value legal value is 576. The code for this option is
  -- 22, and its length is 2."
  | 22 => some (.u16Min 576)
  -- §4.5 "The TTL is specified as an octet with a value between 1 and 255.
  -- The code for this option is 23, and its length is 1."
  | 23 => some (.u8Min 1)
  -- §4.6 "The code for this option is 24, and its length is 4."
  | 24 => some .u32
  -- §4.7 "The minimum MTU value cannot be smaller than 68. The code for this
  -- option is 25. Its minimum length is 2, and the length MUST be a multiple
  -- of 2."
  | 25 => some .plateau
  -- §5.1 "The minimum legal value for the MTU is 68. The code for this
  -- option is 26, and its length is 2."
  | 26 => some (.u16Min 68)
  -- §5.2 "The code for this option is 27, and its length is 1."
  | 27 => some .flag
  -- §5.3 "Legal values for broadcast addresses are specified in section
  -- 3.2.1.3 of [4]. The code for this option is 28, and its length is 4."
  | 28 => some .addr
  -- §5.4, §5.5, §5.6 "The code for this option is 29, and its length is 1."
  -- "The code for this option is 30, and its length is 1." "The code for
  -- this option is 31, and its length is 1."
  | 29 | 30 | 31 => some .flag
  -- §5.7 "The code for this option is 32, and its length is 4."
  | 32 => some .addr
  -- §5.8 "The code for this option is 33. The minimum length of this option
  -- is 8, and the length MUST be a multiple of 8."
  | 33 => some .staticRoutes
  -- §6.1 "The code for this option is 34, and its length is 1."
  | 34 => some .flag
  -- §6.2 "The code for this option is 35, and its length is 4."
  | 35 => some .u32
  -- §6.3 "The code for this option is 36, and its length is 1."
  | 36 => some .flag
  -- §7.1 "The value is represented as an 8-bit unsigned integer. The
  -- minimum value is 1. The code for this option is 37, and its length is 1."
  | 37 => some (.u8Min 1)
  -- §7.2 "The code for this option is 38, and its length is 4."
  | 38 => some .u32
  -- §7.3 "The code for this option is 39, and its length is 1."
  | 39 => some .flag
  -- §8.1 "The code for this option is 40. Its minimum length is 1."
  | 40 => some (.text true)
  -- §8.2, §8.3 "The code for this option is 41. Its minimum length is 4, and
  -- the length MUST be a multiple of 4." "The code for this option is 42.
  -- Its minimum length is 4, and the length MUST be a multiple of 4."
  | 41 | 42 => some (.addrs 4)
  -- §8.4 "The code for this option is 43 and its minimum length is 1."
  | 43 => some (.opaque 1)
  -- §8.5, §8.6 "The minimum length of the option is 4 octets, and the
  -- length must always be a multiple of 4."
  | 44 | 45 => some (.addrs 4)
  -- §8.7 "The code for this option is 46. The length of this option is
  -- always 1."
  | 46 => some .nodeType
  -- §8.8 "The code for this option is 47. The minimum length of this option
  -- is 1."
  | 47 => some .netbiosScope
  -- §8.9 "The code for this option is 48. The minimum length of this option
  -- is 4 octets, and the length MUST be a multiple of 4." §8.10 "The code
  -- for the this option is 49. The minimum length of this option is 4, and
  -- the length MUST be a multiple of 4."
  | 48 | 49 => some (.addrs 4)
  -- §9.1 "The code for this option is 50, and its length is 4."
  | 50 => some .addr
  -- §9.2 "The code for this option is 51, and its length is 4."
  | 51 => some .duration
  -- §9.3 "The code for this option is 52, and its length is 1."
  | 52 => some .overload
  -- §9.6 "The code for this option is 53, and its length is 1."
  | 53 => some .messageType
  -- §9.7 "The code for this option is 54, and its length is 4."
  | 54 => some .addr
  -- §9.8 "The code for this option is 55. Its minimum length is 1."
  | 55 => some .codes
  -- §9.9 "The code for this option is 56 and its minimum length is 1."
  | 56 => some (.text true)
  -- §9.10 "The code for this option is 57, and its length is 2. The
  -- minimum legal value is 576 octets."
  | 57 => some (.u16Min 576)
  -- §9.11, §9.12 "The code for this option is 58, and its length is 4."
  -- "The code for this option is 59, and its length is 4."
  | 58 | 59 => some .duration
  -- §9.13 "The code for this option is 60, and its minimum length is 1."
  | 60 => some (.opaque 1)
  -- §9.14 "The code for this option is 61, and its minimum length is 2."
  | 61 => some .clientId
  -- §8.11 "The code for this option is 64. Its minimum length is 1."
  | 64 => some (.text true)
  -- §8.12 "The code for this option is 65. Its minimum length is 4, and the
  -- length MUST be a multiple of 4."
  | 65 => some (.addrs 4)
  -- §9.4 "The code for this option is 66, and its minimum length is 1."
  | 66 => some (.text false)
  -- §9.5 "The code for this option is 67, and its minimum length is 1."
  | 67 => some (.text false)
  -- §8.13 "The code for this option is 68. Its minimum length is 0
  -- (indicating no home agents are available) and the length MUST be a
  -- multiple of 4."
  | 68 => some (.addrs 0)
  -- §8.14 to §8.21, codes 69 to 76: "The minimum length for this option is
  -- 4 octets, and the length MUST always be a multiple of 4."
  | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 => some (.addrs 4)
  -- §2 "Option codes 128 to 254 (decimal) are reserved for site-specific
  -- options."
  | n => if 128 ≤ n ∧ n ≤ 254 then some (.opaque 0) else none

/- RFC text (verbatim):
RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.

RFC 3396 7:
  When a decoding agent is scanning an incoming DHCP packet's option
  buffer and finds two or more options with the same option code, it
  MUST consider them to be split portions of an option as described in
  the preceding section.
-/
/-- The length rule on the reassembled value (RFC 2132 §3 to §9,
RFC 3396 §7); a portion's length octet only bounds that portion. -/
def Kind.lengthOk : Kind → Nat → Bool
  | .addr, n => n == 4
  | .subnetMask, n => n == 4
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

/- RFC text (verbatim):
RFC 1035 2.3.1:
  <letter> ::= any one of the 52 alphabetic characters A through Z in
  upper case and a through z in lower case
-/
/-- `<letter>`: "any one of the 52 alphabetic characters A through Z in
upper case and a through z in lower case". -/
def isLetter (x : UInt8) : Bool :=
  (65 ≤ x.toNat && x.toNat ≤ 90) || (97 ≤ x.toNat && x.toNat ≤ 122)

/- RFC text (verbatim):
RFC 1035 2.3.1:
  <digit> ::= any one of the ten digits 0 through 9
-/
/-- `<digit>`: "any one of the ten digits 0 through 9". -/
def isDigit (x : UInt8) : Bool := 48 ≤ x.toNat && x.toNat ≤ 57

/- RFC text (verbatim):
RFC 2132 3.14:
  This option specifies the name of the client.  The name may or may
  not be qualified with the local domain name (see section 3.17 for the
  preferred way to retrieve the domain name).  See RFC 1035 for
  character set restrictions.

RFC 1035 2.3.1:
  However, when assigning a domain name for an object, the prudent user
  will select a name which satisfies both the rules of the domain system
  and any existing rules for the object, whether these rules are published
  or implied by existing programs.
-/
/-- RFC 2132 §3.14 "See RFC 1035 for character set restrictions": the
characters of the RFC 1035 §2.3.1 preferred syntax, letters, digits,
hyphen (45) and the label separator '.' (46). Only the character set is a
rule here: RFC 1035 §2.3.1 offers the label shape (first and last
character, 63-octet labels) as what "the prudent user will select" (RFC 1035
§2.3.1), and RFC 2132 points to it for the character set alone. -/
def hostNameCharsOk (s : Bytes) : Bool :=
  s.all (fun x => isLetter x || isDigit x || x == 45 || x == 46)

/- RFC text (verbatim):
RFC 2132 8.8:
  The NetBIOS scope option specifies the NetBIOS over TCP/IP scope
  parameter for the client as specified in RFC 1001/1002. See [19],
  [20], and [8] for character-set restrictions.

  The code for this option is 47.  The minimum length of this option is
  1.

RFC 1001 9:
  Each NetBIOS scope has a "scope identifier".  This identifier is a
  character string meeting the requirements of the domain name system
  for domain names.

RFC 1001 11.1.1:
  Second, a scope identifier is appended to each NetBIOS name.  This
  identifier meets the restricted character set of the domain system
  and has a leading period.  This makes the NetBIOS name, in
  conjunction with its scope identifier, a valid domain system name.

RFC 1035 2.3.4:
  labels          63 octets or less
-/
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

/- RFC text (verbatim):
RFC 2131 4.1:
  If the options in a DHCP message extend into the 'sname' and 'file'
  fields, the 'option overload' option MUST appear in the 'options'
  field, with value 1, 2 or 3, as specified in RFC 1533.  If the
  'option overload' option is present in the 'options' field, the
  options in the 'options' field MUST be terminated by an 'end' option,
  and MAY contain one or more 'pad' options to fill the options field.
  The options in the 'sname' and 'file' fields (if in use as indicated
  by the 'options overload' option) MUST begin with the first octet of
  the field, MUST be terminated by an 'end' option, and MUST be
  followed by 'pad' options to fill the remainder of the field.  Any
  individual option in the 'options', 'sname' and 'file' fields MUST be
  entirely contained in that field.  The options in the 'options' field
  MUST be interpreted first, so that any 'option overload' options may
  be interpreted.  The 'file' field MUST be interpreted next (if the
  'option overload' option indicates that the 'file' field contains
  DHCP options), followed by the 'sname' field.

RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.

RFC 2132 3.4:
  The time offset field specifies the offset of the client's subnet in
  seconds from Coordinated Universal Time (UTC).  The offset is
  expressed as a two's complement 32-bit integer.  A positive offset
  indicates a location east of the zero meridian and a negative offset
  indicates a location west of the zero meridian.

RFC 2132 3.16:
  This option specifies the path-name of a file to which the client's
  core image should be dumped in the event the client crashes.  The
  path is formatted as a character string consisting of characters from
  the NVT ASCII character set.

RFC 2132 4.1:
  This option specifies whether the client should configure its IP
  layer for packet forwarding.  A value of 0 means disable IP
  forwarding, and a value of 1 means enable IP forwarding.

RFC 2132 4.7:
  This option specifies a table of MTU sizes to use when performing
  Path MTU Discovery as defined in RFC 1191.  The table is formatted as
  a list of 16-bit unsigned integers, ordered from smallest to largest.
  The minimum MTU value cannot be smaller than 68.

RFC 2132 5.8:
  The routes consist of a list of IP address pairs.  The first address
  is the destination address, and the second address is the router for
  the destination.

  The default route (0.0.0.0) is an illegal destination for a static
  route.  See section 3.5 for information about the router option.

RFC 2132 9.8:
  This option is used by a DHCP client to request values for specified
  configuration parameters.  The list of requested parameters is
  specified as n octets, where each octet is a valid DHCP option code
  as defined in this document.
-/
/-- The typed value of a (joined) option value, or `none` if it breaks the
option's length rule or value rule. -/
def Kind.decode (k : Kind) (v : Bytes) : Option Value :=
  if !(k.lengthOk v.length) then none else
  match k with
  | .addr => some (.addr (word32 v 0))
  -- §3.3 "The subnet mask option specifies the client's subnet mask as per
  -- RFC 950 [5]." Must be non-zero and contiguous (CIDR prefix mask).
  | .subnetMask =>
    let w := word32 v 0
    let inv := ~~~w
    if w != 0 && (inv &&& (inv + 1)) == 0 then some (.addr w) else none
  | .addrs _ => some (.addrs (addrsOf v))
  | .addrMaskPairs => some (.addrPairs (pairsOf (addrsOf v)))
  -- §5.8: "The first address is the destination address, and the second
  -- address is the router for the destination. The default route
  -- (0.0.0.0) is an illegal destination for a static route."
  | .staticRoutes =>
    let ps := pairsOf (addrsOf v)
    if ps.all (fun p => p.1 != 0) then some (.addrPairs ps) else none
  -- §3.4: "The offset is expressed as a two's complement 32-bit integer."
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
  -- RFC 2132 §4.1, for example: "A value of 0 means disable IP forwarding, and a
  -- value of 1 means enable IP forwarding." Every one-octet switch option
  -- of RFC 2132 defines the values 0 and 1 only.
  | .flag =>
    match (byteAt v 0).toNat with
    | 0 => some (.flag false)
    | 1 => some (.flag true)
    | _ => none
  -- §3.16, for example: "The path is formatted as a character string
  -- consisting of characters from the NVT ASCII character set." §2:
  -- "Options containing NVT ASCII data SHOULD NOT include a trailing NULL;
  -- however, the receiver of such options MUST be prepared to delete
  -- trailing nulls if they exist." Reject all-NUL payloads (empty after
  -- stripping trailing NULs) and embedded NULs in NVT ASCII strings.
  | .text nvt =>
    let s := stripTrailingNul v
    if s.isEmpty then none
    else if nvt && !(s.all (fun x => 0 < x.toNat && x.toNat < 128)) then none
    else some (.text s)
  | .opaque _ => some (.opaque v)
  -- §4.7: "The table is formatted as a list of 16-bit unsigned integers,
  -- ordered from smallest to largest. The minimum MTU value cannot be
  -- smaller than 68."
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
    -- "Only options 0 and 255 are fixed length. ... Any options defined
    -- subsequent to this document MUST contain a length octet even if the
    -- length is fixed or zero." (RFC 2132 §2). "The list of requested
    -- parameters is specified as n octets, where each octet is a valid DHCP
    -- option code as defined in this document." (RFC 2132 §9.8). Accept all non-framing option
    -- (including post-1997 IANA options such as 81, 114, 119, 121) and reject
    -- PAD (0) and END (255).
    if v.all (fun x => x != 0 && x != 255) then some (.codes v) else none
  | .hostName =>
    let s := stripTrailingNul v
    if !s.isEmpty && hostNameCharsOk s then some (.text s) else none
  | .netbiosScope =>
    let s := stripTrailingNul v
    if netbiosScopeOk s then some (.text s) else none

/-! ### Scanning an option area

RFC 2132 §2, §3.1, §3.2: pad (0) and end (255) are single octets; every
other option is tag, length octet, then that many data octets. RFC 2131
§4.1: "Any individual option in the 'options', 'sname' and 'file' fields
MUST be entirely contained in that field." -/

/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP clients and servers both construct DHCP messages by filling in
  fields in the fixed format section of the message and appending
  tagged data items in the variable length option area.  The options
  area includes first a four-octet 'magic cookie' (which was described
  in section 3), followed by the options.  The last option must always
  be the 'end' option.
-/
inductive ScanStop
  /-- An 'end' option was found; the octets after it. -/
  | ended (rest : Bytes)
  /-- The area ran out with no 'end' option. -/
  | unterminated
  /-- An option ran past the end of its area: no reading exists. -/
  | overrun
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2132 3.1:
  The pad option can be used to cause subsequent fields to align on
  word boundaries.

RFC 2132 3.2:
  The end option marks the end of valid information in the vendor
  field.  Subsequent octets should be filled with pad options.
-/
structure ScanResult where
  /-- The options found, in order, pads dropped: (code, data). -/
  insts : List (UInt8 × Bytes)
  stop : ScanStop

/- RFC text (verbatim):
RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.
-/
/-- Check only the advertised prefix, rather than measuring the entire
remaining area for every option. RFC 2132 section 2 gives the length in
one octet; no suffix beyond that value needs to be visited. -/
def hasPrefix (n : Nat) (b : Bytes) : Bool := (b.take n).length == n

@[simp] theorem hasPrefix_iff (n : Nat) (b : Bytes) :
    hasPrefix n b = true ↔ n ≤ b.length := by
  simp only [hasPrefix, beq_iff_eq, List.length_take]
  omega

/- RFC text (verbatim):
RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.

  Any options defined subsequent to this document MUST contain a length
  octet even if the length is fixed or zero.

RFC 2132 3.1:
  The pad option can be used to cause subsequent fields to align on
  word boundaries.

RFC 2132 3.2:
  The end option marks the end of valid information in the vendor
  field.  Subsequent octets should be filled with pad options.

RFC 2131 4.1:
  DHCP clients and servers both construct DHCP messages by filling in
  fields in the fixed format section of the message and appending
  tagged data items in the variable length option area.  The options
  area includes first a four-octet 'magic cookie' (which was described
  in section 3), followed by the options.  The last option must always
  be the 'end' option.
-/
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
        if hasPrefix l.toNat data then
          let r := scan (data.drop l.toNat)
          ⟨(c, data.take l.toNat) :: r.insts, r.stop⟩
        else ⟨[], .overrun⟩
termination_by b.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/- RFC text (verbatim):
RFC 2131 4.1:
  The values to be passed in an 'option' tag may be too long to fit in
  the 255 octets available to a single option (e.g., a list of routers
  in a 'router' option [21]).  Options may appear only once, unless
  otherwise specified in the options document.  The client concatenates
  the values of multiple instances of the same option into a single
  parameter list for configuration.

RFC 3396 1:
  This document updates RFC 2131 [3] by clarifying the rules for option
  concatenation specified in section 4.1.  It is expected that the
  reader will be familiar with this portion of RFC 2131.  The text in
  section 4.1 that reads "Options may appear only once, unless
  otherwise specified in the options document."  should be considered
  as deleted.

  We specify here the ordering that MUST be used by DHCP protocol
  agents when sending options with more than 255 bytes.  This method
  also MUST be used for splitting options that are shorter than 255
  bytes, if for some reason the encoding agent needs to do so.  DHCP
  protocol agents MUST use this method whenever they receive a DHCP
  packet containing more than one occurrence of a certain type of
  option.

RFC 3396 4:
  This specification also applies in any case where a DHCP protocol
  agent has received a DHCP packet that contains more than one instance
  of an option of a given type.  In this case, the agent MUST
  concatenate these separate instances of the same option in the way
  that we specify here.

  Some implementors may find it easiest to only split concatenation-
  requiring options, and never split non-concatenation-requiring
  options.  This is permissible.  However, an implementation which
  supports any concatenation-requiring option MUST be capable of
  concatenating received options for both concatenation-requiring and
  non-concatenation-requiring options.

  No restrictions apply to option concatenation when a DHCP agent
  receives a DHCP message.  Any DHCP protocol agent that implements the
  mechanisms described in this document can assume that when it
  receives two options of the same type, it should concatenate them.

RFC 3396 7:
  When a decoding agent is scanning an incoming DHCP packet's option
  buffer and finds two or more options with the same option code, it
  MUST consider them to be split portions of an option as described in
  the preceding section.

  In the case that a decoding agent finds a split option, it MUST treat
  the contents of that option as a single option, and the contents MUST
  be reassembled in the order that was described above under encoding
  agent behavior.

  There is no semantic meaning to where an option is split - the
  encoding agent is free to split the option at any point, and the
  decoding agent MUST reassemble the split option parts into a single
  object, and MUST NOT treat each split portion of the option as a
  separate object.
-/
/-- "The client concatenates the values of multiple instances of the same
option into a single parameter list" (RFC 2131 §4.1); RFC 3396 §7: two or
more options with one code are "split portions of an option", and "the
contents MUST be reassembled in the order" of the aggregate option buffer
(§5: options field, then 'file', then 'sname'), which is the order of `insts`.
The joined value of each code, `none` if absent. -/
def collect (insts : List (UInt8 × Bytes)) (c : UInt8) : Option Bytes :=
  match insts.filter (fun p => p.1 == c) with
  | [] => none
  | l => some (l.foldr (fun p acc => p.2 ++ acc) [])

/-! ### The decoded message -/

/- RFC text (verbatim):
RFC 2131 4.1:
  If the options in a DHCP message extend into the 'sname' and 'file'
  fields, the 'option overload' option MUST appear in the 'options'
  field, with value 1, 2 or 3, as specified in RFC 1533.  If the
  'option overload' option is present in the 'options' field, the
  options in the 'options' field MUST be terminated by an 'end' option,
  and MAY contain one or more 'pad' options to fill the options field.
  The options in the 'sname' and 'file' fields (if in use as indicated
  by the 'options overload' option) MUST begin with the first octet of
  the field, MUST be terminated by an 'end' option, and MUST be
  followed by 'pad' options to fill the remainder of the field.  Any
  individual option in the 'options', 'sname' and 'file' fields MUST be
  entirely contained in that field.  The options in the 'options' field
  MUST be interpreted first, so that any 'option overload' options may
  be interpreted.  The 'file' field MUST be interpreted next (if the
  'option overload' option indicates that the 'file' field contains
  DHCP options), followed by the 'sname' field.
-/
/-- Which option area. -/
inductive Area
  | options | file | sname
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2131 2:
  op            1  Message op code / message type.
                   1 = BOOTREQUEST, 2 = BOOTREPLY
  htype         1  Hardware address type, see ARP section in "Assigned
                   Numbers" RFC; e.g., '1' = 10mb ethernet.
  hlen          1  Hardware address length (e.g.  '6' for 10mb
                   ethernet).
  hops          1  Client sets to zero, optionally used by relay agents
                   when booting via a relay agent.
  xid           4  Transaction ID, a random number chosen by the
                   client, used by the client and server to associate
                   messages and responses between a client and a
                   server.
  secs          2  Filled in by client, seconds elapsed since client
                   began address acquisition or renewal process.
  flags         2  Flags (see figure 2).
  ciaddr        4  Client IP address; only filled in if client is in
                   BOUND, RENEW or REBINDING state and can respond
                   to ARP requests.
  yiaddr        4  'your' (client) IP address.
  siaddr        4  IP address of next server to use in bootstrap;
                   returned in DHCPOFFER, DHCPACK by server.
  giaddr        4  Relay agent IP address, used in booting via a
                   relay agent.
  chaddr       16  Client hardware address.
  sname        64  Optional server host name, null terminated string.
  file        128  Boot file name, null terminated string; "generic"
                   name or null in DHCPDISCOVER, fully qualified
                   directory-path name in DHCPOFFER.
  options     var  Optional parameters field.  See the options
                   documents for a list of defined options.
-/
/-- What the 'sname' or 'file' header field means. -/
inductive FieldContent
  /-- Not overloaded: the "null terminated string" (RFC 2131 Table 1), i.e.
  the octets before the first NUL (all octets if there is none). -/
  | text (s : Bytes)
  /-- Overloaded (RFC 2132 §9.3): the field held options, which are part of
  `Message.opts`. -/
  | options
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2131 2:
  FIELD      OCTETS       DESCRIPTION
  -----      ------       -----------

  op            1  Message op code / message type.
                   1 = BOOTREQUEST, 2 = BOOTREPLY
  htype         1  Hardware address type, see ARP section in "Assigned
                   Numbers" RFC; e.g., '1' = 10mb ethernet.
  hlen          1  Hardware address length (e.g.  '6' for 10mb
                   ethernet).
  hops          1  Client sets to zero, optionally used by relay agents
                   when booting via a relay agent.
  xid           4  Transaction ID, a random number chosen by the
                   client, used by the client and server to associate
                   messages and responses between a client and a
                   server.
  secs          2  Filled in by client, seconds elapsed since client
                   began address acquisition or renewal process.
  flags         2  Flags (see figure 2).
  ciaddr        4  Client IP address; only filled in if client is in
                   BOUND, RENEW or REBINDING state and can respond
                   to ARP requests.
  yiaddr        4  'your' (client) IP address.
  siaddr        4  IP address of next server to use in bootstrap;
                   returned in DHCPOFFER, DHCPACK by server.
  giaddr        4  Relay agent IP address, used in booting via a
                   relay agent.
  chaddr       16  Client hardware address.
  sname        64  Optional server host name, null terminated string.
  file        128  Boot file name, null terminated string; "generic"
                   name or null in DHCPDISCOVER, fully qualified
                   directory-path name in DHCPOFFER.
  options     var  Optional parameters field.  See the options
                   documents for a list of defined options.

  To work around some clients that cannot accept IP unicast datagrams
  before the TCP/IP software is configured as discussed in the previous
  paragraph, DHCP uses the 'flags' field [21].  The leftmost bit is
  defined as the BROADCAST (B) flag.  The semantics of this flag are
  discussed in section 4.1 of this document.  The remaining bits of the
  flags field are reserved for future use.  They MUST be set to zero by
  clients and ignored by servers and relay agents.  Figure 2 gives the
  format of the 'flags' field.

  MBZ:  MUST BE ZERO (reserved for future use)
-/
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

/- RFC text (verbatim):
RFC 2131 2:
  op            1  Message op code / message type.
                   1 = BOOTREQUEST, 2 = BOOTREPLY
  htype         1  Hardware address type, see ARP section in "Assigned
                   Numbers" RFC; e.g., '1' = 10mb ethernet.
  hlen          1  Hardware address length (e.g.  '6' for 10mb
                   ethernet).
  hops          1  Client sets to zero, optionally used by relay agents
                   when booting via a relay agent.
  xid           4  Transaction ID, a random number chosen by the
                   client, used by the client and server to associate
                   messages and responses between a client and a
                   server.
  secs          2  Filled in by client, seconds elapsed since client
                   began address acquisition or renewal process.
  flags         2  Flags (see figure 2).
  ciaddr        4  Client IP address; only filled in if client is in
                   BOUND, RENEW or REBINDING state and can respond
                   to ARP requests.
  yiaddr        4  'your' (client) IP address.
  siaddr        4  IP address of next server to use in bootstrap;
                   returned in DHCPOFFER, DHCPACK by server.
  giaddr        4  Relay agent IP address, used in booting via a
                   relay agent.
  chaddr       16  Client hardware address.
  sname        64  Optional server host name, null terminated string.
  file        128  Boot file name, null terminated string; "generic"
                   name or null in DHCPDISCOVER, fully qualified
                   directory-path name in DHCPOFFER.
  options     var  Optional parameters field.  See the options
                   documents for a list of defined options.
-/
/-- The client hardware address: the first 'hlen' octets of 'chaddr'. -/
def Message.hwAddr (m : Message) : Bytes := m.chaddr.take m.hlen.toNat

/- RFC text (verbatim):
  None: this definition states no RFC rule (option accessor).
-/
def Message.has (m : Message) (c : UInt8) : Bool := (m.opts c).isSome

/- RFC text (verbatim):
RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.
-/
/-- The typed value of option `c`, if present and valid. -/
def Message.value (m : Message) (c : UInt8) : Option Value :=
  match m.opts c, kindOf c with
  | some v, some k => k.decode v
  | _, _ => none

/- RFC text (verbatim):
RFC 2132 9.6:
  This option is used to convey the type of the DHCP message.  The code
  for this option is 53, and its length is 1.  Legal values for this
  option are:
-/
def Message.msgType (m : Message) : Option MessageType :=
  match m.value 53 with
  | some (.messageType t) => some t
  | _ => none

/- RFC text (verbatim):
  None: this definition states no RFC rule (option accessor).
-/
def Message.addrOpt (m : Message) (c : UInt8) : Option IPv4 :=
  match m.value c with
  | some (.addr a) => some a
  | _ => none

/- RFC text (verbatim):
  None: this definition states no RFC rule (option accessor).
-/
def Message.durationOpt (m : Message) (c : UInt8) : Option Duration :=
  match m.value c with
  | some (.duration d) => some d
  | _ => none

/- RFC text (verbatim):
  None: this definition states no RFC rule (option accessor).
-/
def Message.u16Opt (m : Message) (c : UInt8) : Option UInt16 :=
  match m.value c with
  | some (.u16 x) => some x
  | _ => none

/- RFC text (verbatim):
RFC 2132 9.8:
  This option is used by a DHCP client to request values for specified
  configuration parameters.  The list of requested parameters is
  specified as n octets, where each octet is a valid DHCP option code
  as defined in this document.
-/
/-- RFC 2132 §9.8: the requested codes, the octets of option 55 (whether or
not each is a code RFC 2132 defines). -/
def Message.prl (m : Message) : Option (List UInt8) := m.opts 55

/- RFC text (verbatim):
RFC 2132 9.8:
  This option is used by a DHCP client to request values for specified
  configuration parameters.  The list of requested parameters is
  specified as n octets, where each octet is a valid DHCP option code
  as defined in this document.
-/
/-- Whether the message requests code `c` in its 'parameter request
list'. -/
def Message.requests (m : Message) (c : UInt8) : Bool := (m.prl.getD []).contains c

/- RFC text (verbatim):
RFC 2132 9.7:
  This option is used in DHCPOFFER and DHCPREQUEST messages, and may
  optionally be included in the DHCPACK and DHCPNAK messages.  DHCP
  servers include this option in the DHCPOFFER in order to allow the
  client to distinguish between lease offers.  DHCP clients use the
  contents of the 'server identifier' field as the destination address
  for any DHCP messages unicast to the DHCP server.  DHCP clients also
  indicate which of several lease offers is being accepted by including
  this option in a DHCPREQUEST message.
-/
/-- RFC 2132 §9.7. -/
def Message.serverId (m : Message) : Option IPv4 := m.addrOpt 54

/- RFC text (verbatim):
RFC 2132 9.1:
  This option is used in a client request (DHCPDISCOVER) to allow the
  client to request that a particular IP address be assigned.
-/
/-- RFC 2132 §9.1. -/
def Message.requestedIp (m : Message) : Option IPv4 := m.addrOpt 50

/-! ### Reject reasons and deviations -/

/- RFC text (verbatim):
RFC 2131 3:
  Several options have been defined so far.  One particular option -
  the "DHCP message type" option - must be included in every DHCP
  message.  This option defines the "type" of the DHCP message.
  Additional options may be allowed, required, or not allowed,
  depending on the DHCP message type.

RFC 2131 4.1:
  If the options in a DHCP message extend into the 'sname' and 'file'
  fields, the 'option overload' option MUST appear in the 'options'
  field, with value 1, 2 or 3, as specified in RFC 1533.  If the
  'option overload' option is present in the 'options' field, the
  options in the 'options' field MUST be terminated by an 'end' option,
  and MAY contain one or more 'pad' options to fill the options field.
  The options in the 'sname' and 'file' fields (if in use as indicated
  by the 'options overload' option) MUST begin with the first octet of
  the field, MUST be terminated by an 'end' option, and MUST be
  followed by 'pad' options to fill the remainder of the field.  Any
  individual option in the 'options', 'sname' and 'file' fields MUST be
  entirely contained in that field.  The options in the 'options' field
  MUST be interpreted first, so that any 'option overload' options may
  be interpreted.  The 'file' field MUST be interpreted next (if the
  'option overload' option indicates that the 'file' field contains
  DHCP options), followed by the 'sname' field.

RFC 2132 9.3:
  The code for this option is 52, and its length is 1.  Legal values
  for this option are:
-/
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
  /-- Option 53 is not one octet of value 1 to 8: RFC 2132 §9.6 "Legal
  values for this option are:" 1 (DHCPDISCOVER) to 8 (DHCPINFORM). -/
  | badMessageType
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2131 2:
  To work around some clients that cannot accept IP unicast datagrams
  before the TCP/IP software is configured as discussed in the previous
  paragraph, DHCP uses the 'flags' field [21].  The leftmost bit is
  defined as the BROADCAST (B) flag.  The semantics of this flag are
  discussed in section 4.1 of this document.  The remaining bits of the
  flags field are reserved for future use.  They MUST be set to zero by
  clients and ignored by servers and relay agents.  Figure 2 gives the
  format of the 'flags' field.

RFC 2131 4.1:
  DHCP clients and servers both construct DHCP messages by filling in
  fields in the fixed format section of the message and appending
  tagged data items in the variable length option area.  The options
  area includes first a four-octet 'magic cookie' (which was described
  in section 3), followed by the options.  The last option must always
  be the 'end' option.

  If the options in a DHCP message extend into the 'sname' and 'file'
  fields, the 'option overload' option MUST appear in the 'options'
  field, with value 1, 2 or 3, as specified in RFC 1533.  If the
  'option overload' option is present in the 'options' field, the
  options in the 'options' field MUST be terminated by an 'end' option,
  and MAY contain one or more 'pad' options to fill the options field.
  The options in the 'sname' and 'file' fields (if in use as indicated
  by the 'options overload' option) MUST begin with the first octet of
  the field, MUST be terminated by an 'end' option, and MUST be
  followed by 'pad' options to fill the remainder of the field.  Any
  individual option in the 'options', 'sname' and 'file' fields MUST be
  entirely contained in that field.  The options in the 'options' field
  MUST be interpreted first, so that any 'option overload' options may
  be interpreted.  The 'file' field MUST be interpreted next (if the
  'option overload' option indicates that the 'file' field contains
  DHCP options), followed by the 'sname' field.

RFC 3396 6:
  Options can be split on any octet boundary.  No split portion of an
  option that has been split can contain more than 255 octets.  The
  split portions of the option MUST be stored in the aggregate option
  buffer in sequential order - the first split portion MUST be stored
  first in the aggregate option buffer, then the second portion, and so
  on.  The encoding agent MUST NOT attempt to specify any semantic
  information based on how the option is split.
-/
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

/- RFC text (verbatim):
RFC 2131 3:
  The first four octets of the 'options' field of the DHCP message
  contain the (decimal) values 99, 130, 83 and 99, respectively (this
  is the same magic cookie as is defined in RFC 1497 [17]).  The
  remainder of the 'options' field consists of a list of tagged
  parameters that are called "options".  All of the "vendor extensions"
  listed in RFC 1497 are also DHCP options.  RFC 1533 gives the
  complete set of options defined for use with DHCP.
-/
/-- RFC 2131 §3: "The first four octets of the 'options' field of the DHCP
message contain the (decimal) values 99, 130, 83 and 99, respectively
(this is the same magic cookie as is defined in RFC 1497 [17])." -/
def cookie : Bytes := [99, 130, 83, 99]

/- RFC text (verbatim):
RFC 2131 2:
  Figure 1 gives the format of a DHCP message and table 1 describes
  each of the fields in the DHCP message.  The numbers in parentheses
  indicate the size of each field in octets.  The names for the fields
  given in the figure will be used throughout this document to refer to
  the fields in DHCP messages.

  op            1  Message op code / message type.
                   1 = BOOTREQUEST, 2 = BOOTREPLY
  htype         1  Hardware address type, see ARP section in "Assigned
                   Numbers" RFC; e.g., '1' = 10mb ethernet.
  hlen          1  Hardware address length (e.g.  '6' for 10mb
                   ethernet).
  hops          1  Client sets to zero, optionally used by relay agents
                   when booting via a relay agent.
  xid           4  Transaction ID, a random number chosen by the
                   client, used by the client and server to associate
                   messages and responses between a client and a
                   server.
  secs          2  Filled in by client, seconds elapsed since client
                   began address acquisition or renewal process.
  flags         2  Flags (see figure 2).
  ciaddr        4  Client IP address; only filled in if client is in
                   BOUND, RENEW or REBINDING state and can respond
                   to ARP requests.
  yiaddr        4  'your' (client) IP address.
  siaddr        4  IP address of next server to use in bootstrap;
                   returned in DHCPOFFER, DHCPACK by server.
  giaddr        4  Relay agent IP address, used in booting via a
                   relay agent.
  chaddr       16  Client hardware address.
  sname        64  Optional server host name, null terminated string.
  file        128  Boot file name, null terminated string; "generic"
                   name or null in DHCPDISCOVER, fully qualified
                   directory-path name in DHCPOFFER.
  options     var  Optional parameters field.  See the options
                   documents for a list of defined options.
-/
/-- The fixed header is 236 octets; the options field starts at 236. -/
def optionsOffset : Nat := 236
/- RFC text (verbatim):
RFC 2131 2:
  op            1  Message op code / message type.
                   1 = BOOTREQUEST, 2 = BOOTREPLY
  htype         1  Hardware address type, see ARP section in "Assigned
                   Numbers" RFC; e.g., '1' = 10mb ethernet.
  hlen          1  Hardware address length (e.g.  '6' for 10mb
                   ethernet).
  hops          1  Client sets to zero, optionally used by relay agents
                   when booting via a relay agent.
  xid           4  Transaction ID, a random number chosen by the
                   client, used by the client and server to associate
                   messages and responses between a client and a
                   server.
  secs          2  Filled in by client, seconds elapsed since client
                   began address acquisition or renewal process.
  flags         2  Flags (see figure 2).
  ciaddr        4  Client IP address; only filled in if client is in
                   BOUND, RENEW or REBINDING state and can respond
                   to ARP requests.
  yiaddr        4  'your' (client) IP address.
  siaddr        4  IP address of next server to use in bootstrap;
                   returned in DHCPOFFER, DHCPACK by server.
  giaddr        4  Relay agent IP address, used in booting via a
                   relay agent.
  chaddr       16  Client hardware address.
  sname        64  Optional server host name, null terminated string.
  file        128  Boot file name, null terminated string; "generic"
                   name or null in DHCPDISCOVER, fully qualified
                   directory-path name in DHCPOFFER.
  options     var  Optional parameters field.  See the options
                   documents for a list of defined options.
-/
def snameOffset : Nat := 44
/- RFC text (verbatim):
RFC 2131 2:
  op            1  Message op code / message type.
                   1 = BOOTREQUEST, 2 = BOOTREPLY
  htype         1  Hardware address type, see ARP section in "Assigned
                   Numbers" RFC; e.g., '1' = 10mb ethernet.
  hlen          1  Hardware address length (e.g.  '6' for 10mb
                   ethernet).
  hops          1  Client sets to zero, optionally used by relay agents
                   when booting via a relay agent.
  xid           4  Transaction ID, a random number chosen by the
                   client, used by the client and server to associate
                   messages and responses between a client and a
                   server.
  secs          2  Filled in by client, seconds elapsed since client
                   began address acquisition or renewal process.
  flags         2  Flags (see figure 2).
  ciaddr        4  Client IP address; only filled in if client is in
                   BOUND, RENEW or REBINDING state and can respond
                   to ARP requests.
  yiaddr        4  'your' (client) IP address.
  siaddr        4  IP address of next server to use in bootstrap;
                   returned in DHCPOFFER, DHCPACK by server.
  giaddr        4  Relay agent IP address, used in booting via a
                   relay agent.
  chaddr       16  Client hardware address.
  sname        64  Optional server host name, null terminated string.
  file        128  Boot file name, null terminated string; "generic"
                   name or null in DHCPDISCOVER, fully qualified
                   directory-path name in DHCPOFFER.
  options     var  Optional parameters field.  See the options
                   documents for a list of defined options.
-/
def fileOffset : Nat := 108

/- RFC text (verbatim):
RFC 2132 9.3:
  If this option is present, the client interprets the specified
  additional fields after it concludes interpretation of the standard
  option fields.

  Value   Meaning
  -----   --------
    1     the 'file' field is used to hold options
    2     the 'sname' field is used to hold options
    3     both fields are used to hold options
-/
def overloadOf (insts : List (UInt8 × Bytes)) : Except Unit (Option Overload) :=
  match collect insts 52 with
  | none => .ok none
  | some v =>
    match Kind.overload.decode v with
    | some (.overload o) => .ok (some o)
    | _ => .error ()

/- RFC text (verbatim):
RFC 2132 9.3:
  Value   Meaning
  -----   --------
    1     the 'file' field is used to hold options
    2     the 'sname' field is used to hold options
    3     both fields are used to hold options
-/
def usesFile (o : Option Overload) : Bool := (o.map Overload.usesFile).getD false
/- RFC text (verbatim):
RFC 2132 9.3:
  Value   Meaning
  -----   --------
    1     the 'file' field is used to hold options
    2     the 'sname' field is used to hold options
    3     both fields are used to hold options
-/
def usesSname (o : Option Overload) : Bool := (o.map Overload.usesSname).getD false

/- RFC text (verbatim):
RFC 2131 4.1:
  If the options in a DHCP message extend into the 'sname' and 'file'
  fields, the 'option overload' option MUST appear in the 'options'
  field, with value 1, 2 or 3, as specified in RFC 1533.  If the
  'option overload' option is present in the 'options' field, the
  options in the 'options' field MUST be terminated by an 'end' option,
  and MAY contain one or more 'pad' options to fill the options field.
  The options in the 'sname' and 'file' fields (if in use as indicated
  by the 'options overload' option) MUST begin with the first octet of
  the field, MUST be terminated by an 'end' option, and MUST be
  followed by 'pad' options to fill the remainder of the field.  Any
  individual option in the 'options', 'sname' and 'file' fields MUST be
  entirely contained in that field.  The options in the 'options' field
  MUST be interpreted first, so that any 'option overload' options may
  be interpreted.  The 'file' field MUST be interpreted next (if the
  'option overload' option indicates that the 'file' field contains
  DHCP options), followed by the 'sname' field.
-/
structure AreaScan where
  insts : List (UInt8 × Bytes)
  devs : List Deviation

/- RFC text (verbatim):
RFC 2131 4.1:
  If the options in a DHCP message extend into the 'sname' and 'file'
  fields, the 'option overload' option MUST appear in the 'options'
  field, with value 1, 2 or 3, as specified in RFC 1533.  If the
  'option overload' option is present in the 'options' field, the
  options in the 'options' field MUST be terminated by an 'end' option,
  and MAY contain one or more 'pad' options to fill the options field.
  The options in the 'sname' and 'file' fields (if in use as indicated
  by the 'options overload' option) MUST begin with the first octet of
  the field, MUST be terminated by an 'end' option, and MUST be
  followed by 'pad' options to fill the remainder of the field.  Any
  individual option in the 'options', 'sname' and 'file' fields MUST be
  entirely contained in that field.  The options in the 'options' field
  MUST be interpreted first, so that any 'option overload' options may
  be interpreted.  The 'file' field MUST be interpreted next (if the
  'option overload' option indicates that the 'file' field contains
  DHCP options), followed by the 'sname' field.
-/
/-- An overloaded 'file' or 'sname' field (RFC 2131 §4.1): options "MUST
begin with the first octet of the field, MUST be terminated by an 'end'
option, and MUST be followed by 'pad' options". -/
def scanOverloaded (a : Area) (overrun : Reject) (bytes : Bytes) : Except Reject AreaScan :=
  let r := scan bytes
  match r.stop with
  | .overrun => .error overrun
  | .unterminated => .ok ⟨r.insts, [.unterminated a]⟩
  | .ended rest => .ok ⟨r.insts, if rest.all (· == 0) then [] else [.trailing a]⟩

/- RFC text (verbatim):
RFC 2131 2:
  op            1  Message op code / message type.
                   1 = BOOTREQUEST, 2 = BOOTREPLY
  htype         1  Hardware address type, see ARP section in "Assigned
                   Numbers" RFC; e.g., '1' = 10mb ethernet.
  hlen          1  Hardware address length (e.g.  '6' for 10mb
                   ethernet).
  hops          1  Client sets to zero, optionally used by relay agents
                   when booting via a relay agent.
  xid           4  Transaction ID, a random number chosen by the
                   client, used by the client and server to associate
                   messages and responses between a client and a
                   server.
  secs          2  Filled in by client, seconds elapsed since client
                   began address acquisition or renewal process.
  flags         2  Flags (see figure 2).
  ciaddr        4  Client IP address; only filled in if client is in
                   BOUND, RENEW or REBINDING state and can respond
                   to ARP requests.
  yiaddr        4  'your' (client) IP address.
  siaddr        4  IP address of next server to use in bootstrap;
                   returned in DHCPOFFER, DHCPACK by server.
  giaddr        4  Relay agent IP address, used in booting via a
                   relay agent.
  chaddr       16  Client hardware address.
  sname        64  Optional server host name, null terminated string.
  file        128  Boot file name, null terminated string; "generic"
                   name or null in DHCPDISCOVER, fully qualified
                   directory-path name in DHCPOFFER.
  options     var  Optional parameters field.  See the options
                   documents for a list of defined options.
-/
def textField (a : Area) (raw : Bytes) : FieldContent × List Deviation :=
  (.text (raw.takeWhile (· != 0)), if raw.any (· == 0) then [] else [.textUnterminated a])

/- RFC text (verbatim):
RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.
-/
/-- All option codes that can carry a value (1 to 254). -/
def allCodes : List UInt8 := (List.range 254).map (fun i => UInt8.ofNat (i + 1))

/- RFC text (verbatim):
RFC 3396 7:
  When a decoding agent is scanning an incoming DHCP packet's option
  buffer and finds two or more options with the same option code, it
  MUST consider them to be split portions of an option as described in
  the preceding section.
-/
/-- The option-level deviations of an instance list (RFC 2132 §3 to §9 on
the joined value of each code, RFC 3396 §7). -/
def optionDeviations (insts : List (UInt8 × Bytes)) : List Deviation :=
  allCodes.filterMap fun c =>
    match collect insts c, kindOf c with
    | some v, some k => if (k.decode v).isSome then none else some (Deviation.badValue c)
    | _, _ => none

/- RFC text (verbatim):
RFC 2131 3.1:
  Message         Use
  -------         ---

  DHCPDISCOVER -  Client broadcast to locate available servers.

  DHCPOFFER    -  Server to client in response to DHCPDISCOVER with
                  offer of configuration parameters.

  DHCPREQUEST  -  Client message to servers either (a) requesting
                  offered parameters from one server and implicitly
                  declining offers from all others, (b) confirming
                  correctness of previously allocated address after,
                  e.g., system reboot, or (c) extending the lease on a
                  particular network address.

  DHCPACK      -  Server to client with configuration parameters,
                  including committed network address.

  DHCPNAK      -  Server to client indicating client's notion of network
                  address is incorrect (e.g., client has moved to new
                  subnet) or client's lease as expired

  DHCPDECLINE  -  Client to server indicating network address is already
                  in use.

  DHCPRELEASE  -  Client to server relinquishing network address and
                  cancelling remaining lease.

  DHCPINFORM   -  Client to server, asking only for local configuration
                  parameters; client already has externally configured
                  network address.

                         Table 2:  DHCP messages
-/
/-- RFC 2131 §3.1 Table 2: the message types a client sends. -/
def MessageType.fromClient : MessageType → Bool
  | .discover | .request | .decline | .release | .inform => true
  | .offer | .ack | .nak => false

/-! ### Class masks (RFC 791 §2.3, RFC 1122 §3.2.1.3) -/

/- RFC text (verbatim):
RFC 791 2.3:
  Addresses are fixed length of four octets (32 bits).  An address
  begins with a network number, followed by local address (called the
  "rest" field).  There are three formats or classes of internet
  addresses:  in class a, the high order bit is zero, the next 7 bits
  are the network, and the last 24 bits are the local address; in
  class b, the high order two bits are one-zero, the next 14 bits are
  the network and the last 16 bits are the local address; in class c,
  the high order three bits are one-one-zero, the next 21 bits are the
  network and the last 8 bits are the local address.
-/
/-- The class network mask of a class A, B or C address; `none` for class D
and E (RFC 1122 §3.2.1.3). -/
def classMask (a : IPv4) : Option IPv4 :=
  if a < 0x80000000 then some 0xFF000000
  else if a < 0xC0000000 then some 0xFFFF0000
  else if a < 0xE0000000 then some 0xFFFFFF00
  else none

/- RFC text (verbatim):
RFC 791 2.3:
  Addresses are fixed length of four octets (32 bits).  An address
  begins with a network number, followed by local address (called the
  "rest" field).  There are three formats or classes of internet
  addresses:  in class a, the high order bit is zero, the next 7 bits
  are the network, and the last 24 bits are the local address; in
  class b, the high order two bits are one-zero, the next 14 bits are
  the network and the last 16 bits are the local address; in class c,
  the high order three bits are one-one-zero, the next 21 bits are the
  network and the last 8 bits are the local address.
-/
/-- The class bits (leading 0, 10, 110) inside the class mask. -/
def classBits (a : IPv4) : IPv4 :=
  if a < 0x80000000 then 0x80000000
  else if a < 0xC0000000 then 0xC0000000
  else 0xE0000000

/-! ### Host addresses (RFC 1122 §3.2.1.3, RFC 3021 §2.1, RFC 1812 §4.2.2.11)

The address a server offers or assigns in 'yiaddr' becomes a host's own
address: the client sends from it (RFC 2131 §4.4.5), and RFC 1122
§3.2.1.3 says "When a host sends any datagram, the IP source address MUST
be one of its own IP addresses (but not a broadcast or multicast
address)". -/

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  There are now five classes of IP addresses: Class A through
  Class E.  Class D addresses are used for IP multicasting
  [IP:4], while Class E addresses are reserved for
  experimental use.

  (a)  { 0, 0 }

  This host on this network.  MUST NOT be sent, except as
  a source address as part of an initialization procedure
  by which the host learns its own IP address.

  (b)  { 0, <Host-number> }

  Specified host on this network.  It MUST NOT be sent,
  except as a source address as part of an initialization
  procedure by which the host learns its full IP address.

  (c)  { -1, -1 }

  Limited broadcast.  It MUST NOT be used as a source
  address.

  (g)  { 127, <any> }

  Internal host loopback address.  Addresses of this form
  MUST NOT appear outside a host.
-/
/-- RFC 1122 §3.2.1.3: an address a host may take as its own, before any
mask is known. "(a) { 0, 0 } This host on this network. MUST NOT be sent,
except as a source address as part of an initialization procedure by which
the host learns its own IP address." "(b) { 0, <Host-number> } Specified
host on this network. It MUST NOT be sent, except as a source address as
part of an initialization procedure by which the host learns its full IP
address." "(c) { -1, -1 } Limited broadcast. It MUST NOT be used as a
source address." "(g) { 127, <any> } Internal host loopback address.
Addresses of this form MUST NOT appear outside a host." "Class D addresses
are used for IP multicasting [IP:4], while Class E addresses are reserved
for experimental use." So 0/8, 127/8 and 224/3 (which holds
255.255.255.255) are not host addresses. -/
def hostAddress (a : IPv4) : Bool :=
  (a >>> 24) != 0 && (a >>> 24) != 127 && (a >>> 28) < 14

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (d)  { <Network-number>, -1 }

  Directed broadcast to the specified network.  It MUST
  NOT be used as a source address.

  (e)  { <Network-number>, <Subnet-number>, -1 }

  Directed broadcast to the specified subnet.  It MUST
  NOT be used as a source address.

  IP addresses are not permitted to have the value 0 or -1 for
  any of the <Host-number>, <Network-number>, or <Subnet-
  number> fields (except in the special cases listed above).
  This implies that each of these fields will be at least two
  bits long.

RFC 3021 2.1:
  These addresses have historically been associated with network and
  broadcast addresses (see Section 2.2).  In a point-to-point link with
  a 31-bit subnet mask, the two addresses above MUST be interpreted as
  host addresses.
-/
/-- RFC 1122 §3.2.1.3: under `mask`, the host number of `a` is all ones,
"(d) { <Network-number>, -1 } Directed broadcast to the specified network.
It MUST NOT be used as a source address", "(e) { <Network-number>,
<Subnet-number>, -1 } Directed broadcast to the specified subnet. It MUST
NOT be used as a source address", or all zeros: "IP addresses are not
permitted to have the value 0 or -1 for any of the <Host-number>,
<Network-number>, or <Subnet-number> fields (except in the special cases
listed above). This implies that each of these fields will be at least two
bits long." A host number of fewer than two bits has no such values: with
a 31-bit mask "the two addresses above MUST be interpreted as host
addresses" (RFC 3021 §2.1). -/
def reservedHost (a mask : IPv4) : Bool :=
  let host := ~~~mask
  host != 0 && (host &&& (host - 1)) != 0 && ((a &&& host) == host || (a &&& host) == 0)

/- RFC text (verbatim):
RFC 4632 3.1:
  In the simplest sense, the change from Class A/B/C network numbers to
  classless prefixes is to make explicit which bits in a 32-bit IPv4
  address are interpreted as the network number (or prefix) associated
  with a site and which are the used to number individual end systems
  within the site.  In CIDR notation, a prefix is shown as a 4-octet
  quantity, just like a traditional IPv4 address or network number,
  followed by the "/" (slash) character, followed by a decimal value
  between 0 and 32 that describes the number of significant bits.

RFC 1812 4.2.2.11:
  DISCUSSION
     Previous versions of this document also noted that subnet numbers
     must be neither 0 nor -1, and must be at least two bits in length.
     In a CIDR world, the subnet number is clearly an extension of the
     network prefix and cannot be interpreted without the remainder of
     the prefix.  This restriction of subnet numbers is therefore
     meaningless in view of CIDR and may be safely ignored.
-/
/-- The same sentence of RFC 1122 §3.2.1.3 on the network number: it is
neither 0 nor -1. The mask names the network number: "the change from
Class A/B/C network numbers to classless prefixes is to make explicit
which bits in a 32-bit IPv4 address are interpreted as the network number
(or prefix)" (RFC 4632 §3). The subnet number is part of that prefix and
has no rule of its own: "In a CIDR world, the subnet number is clearly an
extension of the network prefix and cannot be interpreted without the
remainder of the prefix. This restriction of subnet numbers is therefore
meaningless in view of CIDR and may be safely ignored" (RFC 1812
§4.2.2.11). -/
def reservedNetwork (a mask : IPv4) : Bool :=
  (a &&& mask) == 0 || (a &&& mask) == mask

/-! ### Legal broadcast addresses (RFC 2132 §5.3, RFC 1122 §3.2.1.3, RFC 1812 §4.2.2.11) -/

/- RFC text (verbatim):
RFC 2132 5.3:
  This option specifies the broadcast address in use on the client's
  subnet.  Legal values for broadcast addresses are specified in
  section 3.2.1.3 of [4].

RFC 1122 3.2.1.3:
  (c)  { -1, -1 }

  Limited broadcast.  It MUST NOT be used as a source
  address.

  (d)  { <Network-number>, -1 }

  Directed broadcast to the specified network.  It MUST
  NOT be used as a source address.

  (e)  { <Network-number>, <Subnet-number>, -1 }

  Directed broadcast to the specified subnet.  It MUST
  NOT be used as a source address.

  (f)  { <Network-number>, -1, -1 }

  Directed broadcast to all subnets of the specified
  subnetted network.  It MUST NOT be used as a source
  address.

  (g)  { 127, <any> }

  Internal host loopback address.  Addresses of this form
  MUST NOT appear outside a host.

  IP addresses are not permitted to have the value 0 or -1 for
  any of the <Host-number>, <Network-number>, or <Subnet-
  number> fields (except in the special cases listed above).
  This implies that each of these fields will be at least two
  bits long.

RFC 1812 4.2.2.11:
  DISCUSSION
     Previous versions of this document also noted that subnet numbers
     must be neither 0 nor -1, and must be at least two bits in length.
     In a CIDR world, the subnet number is clearly an extension of the
     network prefix and cannot be interpreted without the remainder of
     the prefix.  This restriction of subnet numbers is therefore
     meaningless in view of CIDR and may be safely ignored.
-/
/-- RFC 2132 §5.3, RFC 1122 §3.2.1.3, RFC 1812 §4.2.2.11: the legal
broadcast addresses are limited broadcast `255.255.255.255`, or a
directed broadcast on a non-reserved CIDR prefix whose host field has at
least two bits and is all ones (in CIDR, the subnet number is an
extension of the network prefix, so RFC 1812 §4.2.2.11 lifts the
all-zeros / all-ones subnet restriction). `mask` is the subnet mask in
the same message (option 1); without it, any valid CIDR prefix with a
host field of at least two bits (`(a &&& 0x3) == 0x3`) qualifies. -/
def legalBroadcast (mask : Option IPv4) (a : IPv4) : Bool :=
  a == 0xFFFFFFFF ||
  (hostAddress a &&
    match mask with
    | some sm =>
      let host := ~~~sm
      host != 0 && (host &&& (host - 1)) != 0 &&
        (a ||| sm) == 0xFFFFFFFF && !reservedNetwork a sm
    | none =>
      (a &&& 0x3) == 0x3)

/- RFC text (verbatim):
RFC 2132 5.3:
  This option specifies the broadcast address in use on the client's
  subnet.  Legal values for broadcast addresses are specified in
  section 3.2.1.3 of [4].

RFC 1122 3.2.1.3:
  (c)  { -1, -1 }

  Limited broadcast.  It MUST NOT be used as a source
  address.

  (d)  { <Network-number>, -1 }

  Directed broadcast to the specified network.  It MUST
  NOT be used as a source address.

  (e)  { <Network-number>, <Subnet-number>, -1 }

  Directed broadcast to the specified subnet.  It MUST
  NOT be used as a source address.

  (f)  { <Network-number>, -1, -1 }

  Directed broadcast to all subnets of the specified
  subnetted network.  It MUST NOT be used as a source
  address.
-/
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
  let maskOf : Option IPv4 :=
    match collect insts 1 with
    | some v =>
      match Kind.subnetMask.decode v with
      | some (.addr x) => some x
      | _ => none
    | none => none
  match addrOf 28 with
  | some b => if legalBroadcast maskOf b then [] else [Deviation.badValue 28]
  | none => []

/- RFC text (verbatim):
RFC 1122 3.2.2.9:
  Getting no reply to its Address Mask Request messages,
  a host will assume there is no agent and use an
  unsubnetted mask, but the agent may be only temporarily
  unreachable.  An agent will broadcast an unsolicited
  Address Mask Reply whenever it initializes, in order to
  update the masks of all hosts that have initialized in
  the meantime.
-/
/-- RFC 1122 §3.2.2.9: a host that is given no address mask will "use an
unsubnetted mask", the mask of the address's class. Class D and E
addresses have none; they are not host addresses. -/
def unsubnettedMask (a : IPv4) : IPv4 := (classMask a).getD 0xFFFFFFFF

/- RFC text (verbatim):
RFC 1122 3.2.2.9:
  Getting no reply to its Address Mask Request messages,
  a host will assume there is no agent and use an
  unsubnetted mask, but the agent may be only temporarily
  unreachable.  An agent will broadcast an unsolicited
  Address Mask Reply whenever it initializes, in order to
  update the masks of all hosts that have initialized in
  the meantime.
-/
/-- RFC 1122 §3.2.1.3: an address a server may give a client. `mask` is
the subnet mask in the same message (option 1, RFC 2132 §3.3); without it
the address is judged under its unsubnetted mask. -/
def usableAddress (a : IPv4) (mask : Option IPv4) : Bool :=
  let m := mask.getD (unsubnettedMask a)
  hostAddress a && !reservedHost a m && !reservedNetwork a m

/- RFC text (verbatim):
RFC 2131 3:
  The first four octets of the 'options' field of the DHCP message
  contain the (decimal) values 99, 130, 83 and 99, respectively (this
  is the same magic cookie as is defined in RFC 1497 [17]).  The
  remainder of the 'options' field consists of a list of tagged
  parameters that are called "options".  All of the "vendor extensions"
  listed in RFC 1497 are also DHCP options.  RFC 1533 gives the
  complete set of options defined for use with DHCP.
-/
/-- The reading of a datagram. -/
structure Reading where
  msg : Message
  /-- Every option instance, in interpretation order (needed for order rules). -/
  instances : List (UInt8 × Bytes)
  deviations : List Deviation

/- RFC text (verbatim):
RFC 2132 3.2:
  The end option marks the end of valid information in the vendor
  field.  Subsequent octets should be filled with pad options.

RFC 3396 5:
  To simplify this discussion, we will talk about an aggregate option
  buffer, which will be the aggregate of the three buffers.  This is a
  logical aggregation - the buffers MUST appear in the locations in the
  DHCP packet described in RFC 2131 [3].

  The encoding agent is free to choose to use either or both the sname
  field and file field.  If the encoding agent does not choose to use
  either or both of these two fields, then they MUST NOT be considered
  part of the aggregate option buffer in that case.
-/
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

/- RFC text (verbatim):
RFC 2131 3:
  The first four octets of the 'options' field of the DHCP message
  contain the (decimal) values 99, 130, 83 and 99, respectively (this
  is the same magic cookie as is defined in RFC 1497 [17]).  The
  remainder of the 'options' field consists of a list of tagged
  parameters that are called "options".  All of the "vendor extensions"
  listed in RFC 1497 are also DHCP options.  RFC 1533 gives the
  complete set of options defined for use with DHCP.
-/
def lenOk (b : Bytes) : Prop := optionsOffset + 4 ≤ b.length
/- RFC text (verbatim):
RFC 2131 3:
  The first four octets of the 'options' field of the DHCP message
  contain the (decimal) values 99, 130, 83 and 99, respectively (this
  is the same magic cookie as is defined in RFC 1497 [17]).  The
  remainder of the 'options' field consists of a list of tagged
  parameters that are called "options".  All of the "vendor extensions"
  listed in RFC 1497 are also DHCP options.  RFC 1533 gives the
  complete set of options defined for use with DHCP.
-/
def optScan (b : Bytes) : ScanResult := scan (b.drop (optionsOffset + 4))

/- RFC text (verbatim):
RFC 2131 4.1:
  If the options in a DHCP message extend into the 'sname' and 'file'
  fields, the 'option overload' option MUST appear in the 'options'
  field, with value 1, 2 or 3, as specified in RFC 1533.  If the
  'option overload' option is present in the 'options' field, the
  options in the 'options' field MUST be terminated by an 'end' option,
  and MAY contain one or more 'pad' options to fill the options field.
  The options in the 'sname' and 'file' fields (if in use as indicated
  by the 'options overload' option) MUST begin with the first octet of
  the field, MUST be terminated by an 'end' option, and MUST be
  followed by 'pad' options to fill the remainder of the field.  Any
  individual option in the 'options', 'sname' and 'file' fields MUST be
  entirely contained in that field.  The options in the 'options' field
  MUST be interpreted first, so that any 'option overload' options may
  be interpreted.  The 'file' field MUST be interpreted next (if the
  'option overload' option indicates that the 'file' field contains
  DHCP options), followed by the 'sname' field.
-/
/-- The overload mode, when the options field scans without overrun and its
option 52 is valid. -/
def OverloadIs (b : Bytes) (o : Option Overload) : Prop :=
  lenOk b ∧ (optScan b).stop ≠ .overrun ∧ overloadOf (optScan b).insts = .ok o

/- RFC text (verbatim):
RFC 2131 4.1:
  If the options in a DHCP message extend into the 'sname' and 'file'
  fields, the 'option overload' option MUST appear in the 'options'
  field, with value 1, 2 or 3, as specified in RFC 1533.  If the
  'option overload' option is present in the 'options' field, the
  options in the 'options' field MUST be terminated by an 'end' option,
  and MAY contain one or more 'pad' options to fill the options field.
  The options in the 'sname' and 'file' fields (if in use as indicated
  by the 'options overload' option) MUST begin with the first octet of
  the field, MUST be terminated by an 'end' option, and MUST be
  followed by 'pad' options to fill the remainder of the field.  Any
  individual option in the 'options', 'sname' and 'file' fields MUST be
  entirely contained in that field.  The options in the 'options' field
  MUST be interpreted first, so that any 'option overload' options may
  be interpreted.  The 'file' field MUST be interpreted next (if the
  'option overload' option indicates that the 'file' field contains
  DHCP options), followed by the 'sname' field.
-/
/-- The instances of the overloaded fields, when they scan without overrun. -/
def ExtraInsts (b : Bytes) (fi si : List (UInt8 × Bytes)) : Prop :=
  ∃ o, OverloadIs b o ∧
    (if usesFile o then (∃ s, scanOverloaded .file .fileOverrun (slice b fileOffset 128) = .ok s
        ∧ s.insts = fi) else fi = []) ∧
    (if usesSname o then (∃ s, scanOverloaded .sname .snameOverrun (slice b snameOffset 64) = .ok s
        ∧ s.insts = si) else si = [])

/- RFC text (verbatim):
  None: this definition states no RFC rule (the rejection reasons of `Reject`, each quoted there).
-/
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

/- RFC text (verbatim):
  None: this definition states no RFC rule (every format rule at once, each quoted at its definition).
-/
/-- `b` obeys every format rule and means `m`. -/
def Conforms (b : Bytes) (m : Message) : Prop :=
  ∃ rd, decode b = .ok rd ∧ rd.msg = m ∧ rd.deviations = []

/- RFC text (verbatim):
  None: this definition states no RFC rule (error carrier for `DecoderCorrect`).
-/
/-- The error a decoder reports. -/
inductive DecodeError
  | reject (r : Reject)
  | deviation (d : Deviation)

/- RFC text (verbatim):
RFC 2131 3:
  Several options have been defined so far.  One particular option -
  the "DHCP message type" option - must be included in every DHCP
  message.  This option defines the "type" of the DHCP message.
  Additional options may be allowed, required, or not allowed,
  depending on the DHCP message type.

RFC 2131 4.1:
  If the options in a DHCP message extend into the 'sname' and 'file'
  fields, the 'option overload' option MUST appear in the 'options'
  field, with value 1, 2 or 3, as specified in RFC 1533.  If the
  'option overload' option is present in the 'options' field, the
  options in the 'options' field MUST be terminated by an 'end' option,
  and MAY contain one or more 'pad' options to fill the options field.
  The options in the 'sname' and 'file' fields (if in use as indicated
  by the 'options overload' option) MUST begin with the first octet of
  the field, MUST be terminated by an 'end' option, and MUST be
  followed by 'pad' options to fill the remainder of the field.  Any
  individual option in the 'options', 'sname' and 'file' fields MUST be
  entirely contained in that field.  The options in the 'options' field
  MUST be interpreted first, so that any 'option overload' options may
  be interpreted.  The 'file' field MUST be interpreted next (if the
  'option overload' option indicates that the 'file' field contains
  DHCP options), followed by the 'sname' field.

RFC 2132 9.6:
  Value   Message Type
  -----   ------------
    1     DHCPDISCOVER
    2     DHCPOFFER
    3     DHCPREQUEST
    4     DHCPDECLINE
    5     DHCPACK
    6     DHCPNAK
    7     DHCPRELEASE
    8     DHCPINFORM
-/
/-- The decoder contract (Part 1). Accept only with the RFC reading; reject
an unreadable input naming a rule it breaks; reject a readable one only
for a deviation it has. A conforming input is therefore always accepted. -/
def DecoderCorrect (dec : Bytes → Except DecodeError Message) : Prop :=
  ∀ b, match dec b with
    | .ok m => ∃ rd, decode b = .ok rd ∧ rd.msg = m
    | .error (.reject r) => (∀ rd, decode b ≠ .ok rd) ∧ Violates b r
    | .error (.deviation d) => ∃ rd, decode b = .ok rd ∧ d ∈ rd.deviations

/- RFC text (verbatim):
RFC 3396 1:
  We specify here the ordering that MUST be used by DHCP protocol
  agents when sending options with more than 255 bytes.  This method
  also MUST be used for splitting options that are shorter than 255
  bytes, if for some reason the encoding agent needs to do so.  DHCP
  protocol agents MUST use this method whenever they receive a DHCP
  packet containing more than one occurrence of a certain type of
  option.

RFC 3396 4:
  This specification applies when a DHCP agent is encoding a packet
  containing options, where some of those options must be broken into
  parts.  This need can occur for two reasons.  First, it can occur
  because the value of an option that needs to be sent is longer than
  255 bytes.  In this case, the encoding agent MUST follow the
  algorithm specified here.  It can also occur because there is not
  sufficient space in the current output buffer to store the option,
  but there is space for part of the option, and there is space in
  another output buffer for the rest.  In this case, the encoding agent
  MUST either use this algorithm or not send the option at all.

RFC 3396 5:
  To further complicate matters, an option that doesn't fit into one
  field can't overlap the boundary into another field - the encoding
  agent must instead break the option into two parts and store one part
  in each buffer.

  Options MUST NOT be stored in the aggregate option buffer in such a
  way that they cross either boundary between the three fields in the
  aggregate buffer.

  The encoding agent is free to choose to use either or both the sname
  field and file field.  If the encoding agent does not choose to use
  either or both of these two fields, then they MUST NOT be considered
  part of the aggregate option buffer in that case.

RFC 3396 6:
  Options can be split on any octet boundary.  No split portion of an
  option that has been split can contain more than 255 octets.  The
  split portions of the option MUST be stored in the aggregate option
  buffer in sequential order - the first split portion MUST be stored
  first in the aggregate option buffer, then the second portion, and so
  on.  The encoding agent MUST NOT attempt to specify any semantic
  information based on how the option is split.

  Each split portion of an option MUST be stored in the aggregate
  option buffer as if it were a normal variable-length option as
  described in RFC 2132 [4].  The length fields of each split portion
  of the option MUST add up to the total length of the option data.
  For any given option being split, the option code field in each split
  portion MUST be the same.
-/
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

/- RFC text (verbatim):
RFC 3396 4:
  This option updates the Dynamic Host Configuration Protocol [3] and
  DHCP Options and BOOTP vendor extensions [4] documents.  However,
  because many currently-deployed DHCP protocol agents do not implement
  option concatenation, DHCP protocol agents should be careful not to
  transmit split options unless either it will not matter if the
  recipient cannot correctly reassemble the options, or it is certain
  that the recipient implements concatenation.

  A DHCP protocol agent SHOULD NOT split an option as described in this
  document unless it has no choice, or it knows that its peer can
  properly handle split options.  A peer is assumed to properly handle
  split options if it has provided or requested at least one
  concatenation-requiring option.  Alternatively, the administrator of
  the agent generating the option can specifically configure the agent
  to assume that the recipient can correctly concatenate options split
  as described in this document.
-/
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

/- RFC text (verbatim):
RFC 2119 1:
  1. MUST   This word, or the terms "REQUIRED" or "SHALL", mean that the
     definition is an absolute requirement of the specification.

RFC 2119 2:
  2. MUST NOT   This phrase, or the phrase "SHALL NOT", mean that the
     definition is an absolute prohibition of the specification.

RFC 2119 3:
  3. SHOULD   This word, or the adjective "RECOMMENDED", mean that there
     may exist valid reasons in particular circumstances to ignore a
     particular item, but the full implications must be understood and
     carefully weighed before choosing a different course.

RFC 2119 4:
  4. SHOULD NOT   This phrase, or the phrase "NOT RECOMMENDED" mean that
     there may exist valid reasons in particular circumstances when the
     particular behavior is acceptable or even useful, but the full
     implications should be understood and the case carefully weighed
     before implementing any behavior described with this label.

RFC 2119 5:
  5. MAY   This word, or the adjective "OPTIONAL", mean that an item is
     truly optional.  One vendor may choose to include the item because a
     particular marketplace requires it or because the vendor feels that
     it enhances the product while another vendor may omit the same item.
     An implementation which does not include a particular option MUST be
     prepared to interoperate with another implementation which does
     include the option, though perhaps with reduced functionality. In the
     same vein an implementation which does include a particular option
     MUST be prepared to interoperate with another implementation which
     does not include the option (except, of course, for the feature the
     option provides.)

RFC 2131 1.4:
  Throughout this document, the words that are used to define the
  significance of particular requirements are capitalized.  These words
  are:

  o "MUST"

  This word or the adjective "REQUIRED" means that the
  item is an absolute requirement of this specification.

  o "MUST NOT"

  This phrase means that the item is an absolute prohibition
  of this specification.

  o "SHOULD"

  This word or the adjective "RECOMMENDED" means that there
  may exist valid reasons in particular circumstances to ignore
  this item, but the full implications should be understood and
  the case carefully weighed before choosing a different course.

  o "SHOULD NOT"

  This phrase means that there may exist valid reasons in
  particular circumstances when the listed behavior is acceptable
  or even useful, but the full implications should be understood
  and the case carefully weighed before implementing any behavior
  described with this label.

  o "MAY"

  This word or the adjective "OPTIONAL" means that this item is
  truly optional.  One vendor may choose to include the item
  because a particular marketplace requires it or because it
  enhances the product, for example; another vendor may omit the
  same item.
-/
/-- A requirement level from the tables of RFC 2131 §4.3 and §4.4. -/
inductive Req
  | must | mustNot | may | should | shouldNot
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2119 1:
  1. MUST   This word, or the terms "REQUIRED" or "SHALL", mean that the
     definition is an absolute requirement of the specification.

RFC 2119 2:
  2. MUST NOT   This phrase, or the phrase "SHALL NOT", mean that the
     definition is an absolute prohibition of the specification.
-/
def Req.mustHold : Req → Bool → Prop
  | .must, p => p = true
  | .mustNot, p => p = false
  | _, _ => True

/- RFC text (verbatim):
RFC 2119 3:
  3. SHOULD   This word, or the adjective "RECOMMENDED", mean that there
     may exist valid reasons in particular circumstances to ignore a
     particular item, but the full implications must be understood and
     carefully weighed before choosing a different course.

RFC 2119 4:
  4. SHOULD NOT   This phrase, or the phrase "NOT RECOMMENDED" mean that
     there may exist valid reasons in particular circumstances when the
     particular behavior is acceptable or even useful, but the full
     implications should be understood and the case carefully weighed
     before implementing any behavior described with this label.
-/
def Req.shouldHold : Req → Bool → Prop
  | .should, p => p = true
  | .shouldNot, p => p = false
  | r, p => r.mustHold p

/- RFC text (verbatim):
RFC 2131 4.3.6:
  ---------------------------------------------------------------------
  |              |INIT-REBOOT  |SELECTING    |RENEWING     |REBINDING |
  ---------------------------------------------------------------------
  |broad/unicast |broadcast    |broadcast    |unicast      |broadcast |
  |server-ip     |MUST NOT     |MUST         |MUST NOT     |MUST NOT  |
  |requested-ip  |MUST         |MUST         |MUST NOT     |MUST NOT  |
  |ciaddr        |zero         |zero         |IP address   |IP address|
  ---------------------------------------------------------------------

RFC 2131 4.4.1:
  Field      DHCPDISCOVER          DHCPREQUEST           DHCPDECLINE,
             DHCPINFORM                                  DHCPRELEASE
  -----      ------------          -----------           -----------
  'op'       BOOTREQUEST           BOOTREQUEST           BOOTREQUEST
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                     0                     0
  'xid'      selected by client    'xid' from server     selected by
                                   DHCPOFFER message     client
  'secs'     0 or seconds since    0 or seconds since    0
             DHCP process started  DHCP process started
  'flags'    Set 'BROADCAST'       Set 'BROADCAST'       0
             flag if client        flag if client
             requires broadcast    requires broadcast
             reply                 reply
  'ciaddr'   0 (DHCPDISCOVER)      0 or client's         0 (DHCPDECLINE)
             client's              network address       client's network
             network address       (BOUND/RENEW/REBIND)  address
             (DHCPINFORM)                                (DHCPRELEASE)
  'yiaddr'   0                     0                     0
  'siaddr'   0                     0                     0
  'giaddr'   0                     0                     0
  'chaddr'   client's hardware     client's hardware     client's hardware
             address               address               address
  'sname'    options, if           options, if           (unused)
             indicated in          indicated in
             'sname/file'          'sname/file'
             option; otherwise     option; otherwise
             unused                unused
  'file'     options, if           options, if           (unused)
             indicated in          indicated in
             'sname/file'          'sname/file'
             option; otherwise     option; otherwise
             unused                unused
  'options'  options               options               (unused)
-/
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

/- RFC text (verbatim):
RFC 2131 4.4.1:
  Option                     DHCPDISCOVER  DHCPREQUEST      DHCPDECLINE,
                             DHCPINFORM                     DHCPRELEASE
  ------                     ------------  -----------      -----------
  Requested IP address       MAY           MUST (in         MUST
                             (DISCOVER)    SELECTING or     (DHCPDECLINE),
                             MUST NOT      INIT-REBOOT)     MUST NOT
                             (INFORM)      MUST NOT (in     (DHCPRELEASE)
                                           BOUND or
                                           RENEWING)
  IP address lease time      MAY           MAY              MUST NOT
                             (DISCOVER)
                             MUST NOT
                             (INFORM)
  Use 'file'/'sname' fields  MAY           MAY              MAY
  DHCP message type          DHCPDISCOVER/ DHCPREQUEST      DHCPDECLINE/
                             DHCPINFORM                     DHCPRELEASE
  Client identifier          MAY           MAY              MAY
  Vendor class identifier    MAY           MAY              MUST NOT
  Server identifier          MUST NOT      MUST (after      MUST
                                           SELECTING)
                                           MUST NOT (after
                                           INIT-REBOOT,
                                           BOUND, RENEWING
                                           or REBINDING)
  Parameter request list     MAY           MAY              MUST NOT
  Maximum message size       MAY           MAY              MUST NOT
  Message                    SHOULD NOT    SHOULD NOT       SHOULD
  Site-specific              MAY           MAY              MUST NOT
  All others                 MAY           MAY              MUST NOT
-/
def ClientSend.type : ClientSend → MessageType
  | .discover _ => .discover
  | .inform _ => .inform
  | .requestSelecting .. | .requestInitReboot _ | .requestRenewing .. | .requestRebinding _ => .request
  | .decline .. => .decline
  | .release .. => .release

/- RFC text (verbatim):
RFC 2131 4.4.1:
  Field      DHCPDISCOVER          DHCPREQUEST           DHCPDECLINE,
             DHCPINFORM                                  DHCPRELEASE
  -----      ------------          -----------           -----------
  'op'       BOOTREQUEST           BOOTREQUEST           BOOTREQUEST
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                     0                     0
  'xid'      selected by client    'xid' from server     selected by
                                   DHCPOFFER message     client
  'secs'     0 or seconds since    0 or seconds since    0
             DHCP process started  DHCP process started
  'flags'    Set 'BROADCAST'       Set 'BROADCAST'       0
             flag if client        flag if client
             requires broadcast    requires broadcast
             reply                 reply
  'ciaddr'   0 (DHCPDISCOVER)      0 or client's         0 (DHCPDECLINE)
             client's              network address       client's network
             network address       (BOUND/RENEW/REBIND)  address
             (DHCPINFORM)                                (DHCPRELEASE)
  'yiaddr'   0                     0                     0
  'siaddr'   0                     0                     0
  'giaddr'   0                     0                     0
  'chaddr'   client's hardware     client's hardware     client's hardware
             address               address               address
  'sname'    options, if           options, if           (unused)
             indicated in          indicated in
             'sname/file'          'sname/file'
             option; otherwise     option; otherwise
             unused                unused
  'file'     options, if           options, if           (unused)
             indicated in          indicated in
             'sname/file'          'sname/file'
             option; otherwise     option; otherwise
             unused                unused
  'options'  options               options               (unused)
-/
def ClientSend.declineOrRelease : ClientSend → Bool
  | .decline .. | .release .. => true
  | _ => false

/- RFC text (verbatim):
RFC 2131 4.3.6:
  ---------------------------------------------------------------------
  |              |INIT-REBOOT  |SELECTING    |RENEWING     |REBINDING |
  ---------------------------------------------------------------------
  |broad/unicast |broadcast    |broadcast    |unicast      |broadcast |
  |server-ip     |MUST NOT     |MUST         |MUST NOT     |MUST NOT  |
  |requested-ip  |MUST         |MUST         |MUST NOT     |MUST NOT  |
  |ciaddr        |zero         |zero         |IP address   |IP address|
  ---------------------------------------------------------------------

RFC 2131 4.4.1:
  Field      DHCPDISCOVER          DHCPREQUEST           DHCPDECLINE,
             DHCPINFORM                                  DHCPRELEASE
  -----      ------------          -----------           -----------
  'op'       BOOTREQUEST           BOOTREQUEST           BOOTREQUEST
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                     0                     0
  'xid'      selected by client    'xid' from server     selected by
                                   DHCPOFFER message     client
  'secs'     0 or seconds since    0 or seconds since    0
             DHCP process started  DHCP process started
  'flags'    Set 'BROADCAST'       Set 'BROADCAST'       0
             flag if client        flag if client
             requires broadcast    requires broadcast
             reply                 reply
  'ciaddr'   0 (DHCPDISCOVER)      0 or client's         0 (DHCPDECLINE)
             client's              network address       client's network
             network address       (BOUND/RENEW/REBIND)  address
             (DHCPINFORM)                                (DHCPRELEASE)
  'yiaddr'   0                     0                     0
  'siaddr'   0                     0                     0
  'giaddr'   0                     0                     0
  'chaddr'   client's hardware     client's hardware     client's hardware
             address               address               address
  'sname'    options, if           options, if           (unused)
             indicated in          indicated in
             'sname/file'          'sname/file'
             option; otherwise     option; otherwise
             unused                unused
  'file'     options, if           options, if           (unused)
             indicated in          indicated in
             'sname/file'          'sname/file'
             option; otherwise     option; otherwise
             unused                unused
  'options'  options               options               (unused)
-/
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

/- RFC text (verbatim):
RFC 2131 3.1:
  1. The client broadcasts a DHCPDISCOVER message on its local physical
     subnet.  The DHCPDISCOVER message MAY include options that suggest
     values for the network address and lease duration.  BOOTP relay
     agents may pass the message on to DHCP servers not on the same
     physical subnet.

RFC 2131 4.3.6:
  ---------------------------------------------------------------------
  |              |INIT-REBOOT  |SELECTING    |RENEWING     |REBINDING |
  ---------------------------------------------------------------------
  |broad/unicast |broadcast    |broadcast    |unicast      |broadcast |
  |server-ip     |MUST NOT     |MUST         |MUST NOT     |MUST NOT  |
  |requested-ip  |MUST         |MUST         |MUST NOT     |MUST NOT  |
  |ciaddr        |zero         |zero         |IP address   |IP address|
  ---------------------------------------------------------------------

RFC 2131 4.4.1:
  Option                     DHCPDISCOVER  DHCPREQUEST      DHCPDECLINE,
                             DHCPINFORM                     DHCPRELEASE
  ------                     ------------  -----------      -----------
  Requested IP address       MAY           MUST (in         MUST
                             (DISCOVER)    SELECTING or     (DHCPDECLINE),
                             MUST NOT      INIT-REBOOT)     MUST NOT
                             (INFORM)      MUST NOT (in     (DHCPRELEASE)
                                           BOUND or
                                           RENEWING)
  IP address lease time      MAY           MAY              MUST NOT
                             (DISCOVER)
                             MUST NOT
                             (INFORM)
  Use 'file'/'sname' fields  MAY           MAY              MAY
  DHCP message type          DHCPDISCOVER/ DHCPREQUEST      DHCPDECLINE/
                             DHCPINFORM                     DHCPRELEASE
  Client identifier          MAY           MAY              MAY
  Vendor class identifier    MAY           MAY              MUST NOT
  Server identifier          MUST NOT      MUST (after      MUST
                                           SELECTING)
                                           MUST NOT (after
                                           INIT-REBOOT,
                                           BOUND, RENEWING
                                           or REBINDING)
  Parameter request list     MAY           MAY              MUST NOT
  Maximum message size       MAY           MAY              MUST NOT
  Message                    SHOULD NOT    SHOULD NOT       SHOULD
  Site-specific              MAY           MAY              MUST NOT
  All others                 MAY           MAY              MUST NOT
-/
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

/- RFC text (verbatim):
RFC 2131 2:
  MBZ:  MUST BE ZERO (reserved for future use)

RFC 2131 3.2:
  1. The client broadcasts a DHCPREQUEST message on its local subnet.
     The message includes the client's network address in the
     'requested IP address' option. As the client has not received its
     network address, it MUST NOT fill in the 'ciaddr' field. BOOTP
     relay agents pass the message on to DHCP servers not on the same
     subnet.  If the client used a 'client identifier' to obtain its
     address, the client MUST use the same 'client identifier' in the
     DHCPREQUEST message.

RFC 2131 4.3.2:
  Client inserts the address of the selected server in 'server
  identifier', 'ciaddr' MUST be zero, 'requested IP address' MUST be
  filled in with the yiaddr value from the chosen DHCPOFFER.

  'server identifier' MUST NOT be filled in, 'requested IP address'
  option MUST NOT be filled in, 'ciaddr' MUST be filled in with
  client's IP address. In this situation, the client is completely
  configured, and is trying to extend its lease. This message will
  be unicast, so no relay agents will be involved in its
  transmission.  Because 'giaddr' is therefore not filled in, the
  DHCP server will trust the value in 'ciaddr', and use it when
  replying to the client.

RFC 2131 4.4.1:
  The client begins in INIT state and forms a DHCPDISCOVER message.
  The client SHOULD wait a random time between one and ten seconds to
  desynchronize the use of DHCP at startup.  The client sets 'ciaddr'
  to 0x00000000.  The client MAY request specific parameters by
  including the 'parameter request list' option.  The client MAY
  suggest a network address and/or lease time by including the
  'requested IP address' and 'IP address lease time' options.  The
  client MUST include its hardware address in the 'chaddr' field, if
  necessary for delivery of DHCP reply messages.  The client MAY
  include a different unique identifier in the 'client identifier'
  option, as discussed in section 4.2.  If the client included a list
  of requested parameters in a DHCPDISCOVER message, it MUST include
  that list in all subsequent messages.
-/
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

/- RFC text (verbatim):
RFC 2131 3.5:
  The client SHOULD include the 'maximum DHCP message size' option to
  let the server know how large the server may make its DHCP messages.
  The parameters returned to a client may still exceed the space
  allocated to options in a DHCP message.  In this case, two additional
  options flags (which must appear in the 'options' field of the
  message) indicate that the 'file' and 'sname' fields are to be used
  for options.

RFC 2131 4.1:
  A client that cannot receive unicast IP datagrams until its protocol
  software has been configured with an IP address SHOULD set the
  BROADCAST bit in the 'flags' field to 1 in any DHCPDISCOVER or
  DHCPREQUEST messages that client sends.  The BROADCAST bit will
  provide a hint to the DHCP server and BOOTP relay agent to broadcast
  any messages to the client on the client's subnet.  A client that can
  receive unicast IP datagrams before its protocol software has been
  configured SHOULD clear the BROADCAST bit to 0.  The BOOTP
  clarifications document discusses the ramifications of the use of the
  BROADCAST bit [21].

RFC 2131 4.4.3:
  The client sends a DHCPINFORM message. The client may request
  specific configuration parameters by including the 'parameter request
  list' option. The client generates and records a random transaction
  identifier and inserts that identifier into the 'xid' field. The
  client places its own network address in the 'ciaddr' field. The
  client SHOULD NOT request lease time parameters.
-/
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

/- RFC text (verbatim):
RFC 2131 4.2:
  DHCP clients are free to use any strategy in selecting a DHCP server
  among those from which the client receives a DHCPOFFER message.  The
  client implementation of DHCP SHOULD provide a mechanism for the user
  to select directly the 'vendor class identifier' values.
-/
/-- RFC 2131 §4.2: "The client implementation of DHCP SHOULD provide a
mechanism for the user to select directly the 'vendor class identifier'
values." `selected` is the user's selection; a message that may carry the
option (Table 5: every type but DHCPDECLINE and DHCPRELEASE) carries
exactly it. -/
def VendorClassShould (selected : Option Bytes) (s : ClientSend) (m : Message) : Prop :=
  s.declineOrRelease = false → m.opts 60 = selected

/- RFC text (verbatim):
RFC 2132 9.14:
  The client identifier MAY consist of type-value pairs similar to the
  'htype'/'chaddr' fields defined in [3]. For instance, it MAY consist
  of a hardware type and hardware address. In this case the type field
  SHOULD be one of the ARP hardware types defined in STD2 [22].  A
  hardware type of 0 (zero) should be used when the value field
  contains an identifier other than a hardware address (e.g. a fully
  qualified domain name).

RFC 4361 6.1:
  To send an RFC 3315-style binding identifier in a DHCPv4 'client
  identifier' option, the type of the 'client identifier' option is set
  to 255.  The type field is immediately followed by the IAID, which is
  an opaque 32-bit quantity.  The IAID is immediately followed by the
  DUID, which consumes the remaining contents of the 'client
  identifier' option.

RFC 4361 6.5:
  The text in section 9.14, beginning with "The client identifier MAY
  consist of" through "that meet this requirement for uniqueness." is
  replaced with "the client identifier consists of a type field whose
  value is normally 255, followed by a four-byte IA_ID field, followed
  by the DUID for the client as defined in RFC 3315, section 9."  The
  text "its minimum length is 2" in the following paragraph is deleted.
-/
/-- RFC 2132 §9.14 and RFC 4361 §6.1 / §6.5 on a 'client identifier' made
of a type and a value: either an RFC 4361 Type-255 identifier (type 255 +
4-octet IAID + ≥3-octet DUID, total length ≥ 8), or RFC 2132 §9.14
(an ARP hardware type from STD 2 when `hardware = true`, else type 0). -/
def ClientIdTypeShould (arpType : UInt8 → Bool) (hardware : Bool) (id : Bytes) : Prop :=
  match id with
  | type :: _ =>
    (type = 255 ∧ 8 ≤ id.length) ∨
    (if hardware then type ≠ 0 ∧ arpType type = true else type = 0)
  | [] => True

/- RFC text (verbatim):
RFC 2131 3.1:
  6. The client may choose to relinquish its lease on a network address
     by sending a DHCPRELEASE message to the server.  The client
     identifies the lease to be released with its 'client identifier',
     or 'chaddr' and network address in the DHCPRELEASE message. If the
     client used a 'client identifier' when it obtained the lease, it
     MUST use the same 'client identifier' in the DHCPRELEASE message.

RFC 2131 3.2:
  1. The client broadcasts a DHCPREQUEST message on its local subnet.
     The message includes the client's network address in the
     'requested IP address' option. As the client has not received its
     network address, it MUST NOT fill in the 'ciaddr' field. BOOTP
     relay agents pass the message on to DHCP servers not on the same
     subnet.  If the client used a 'client identifier' to obtain its
     address, the client MUST use the same 'client identifier' in the
     DHCPREQUEST message.

RFC 2131 3.5:
  Not all clients require initialization of all parameters listed in
  Appendix A.  Two techniques are used to reduce the number of
  parameters transmitted from the server to the client.  First, most of
  the parameters have defaults defined in the Host Requirements RFCs;
  if the client receives no parameters from the server that override
  the defaults, a client uses those default values.  Second, in its
  initial DHCPDISCOVER or DHCPREQUEST message, a client may provide the
  server with a list of specific parameters the client is interested
  in.  If the client includes a list of parameters in a DHCPDISCOVER
  message, it MUST include that list in any subsequent DHCPREQUEST
  messages.

RFC 2131 4.2:
  A DHCP server needs to use some unique identifier to associate a
  client with its lease.  The client MAY choose to explicitly provide
  the identifier through the 'client identifier' option.  If the client
  supplies a 'client identifier', the client MUST use the same 'client
  identifier' in all subsequent messages, and the server MUST use that
  identifier to identify the client.  If the client does not provide a
  'client identifier' option, the server MUST use the contents of the
  'chaddr' field to identify the client. It is crucial for a DHCP
  client to use an identifier unique within the subnet to which the
  client is attached in the 'client identifier' option.  Use of
  'chaddr' as the client's unique identifier may cause unexpected
  results, as that identifier may be associated with a hardware
  interface that could be moved to a new client.  Some sites may choose
  to use a manufacturer's serial number as the 'client identifier', to
  avoid unexpected changes in a clients network address due to transfer
  of hardware interfaces among computers.  Sites may also choose to use
  a DNS name as the 'client identifier', causing address leases to be
  associated with the DNS name rather than a specific hardware box.

RFC 2131 4.3.2:
  A DHCPREQUEST message may come from a client responding to a
  DHCPOFFER message from a server, from a client verifying a previously
  allocated IP address or from a client extending the lease on a
  network address.  If the DHCPREQUEST message contains a 'server
  identifier' option, the message is in response to a DHCPOFFER
  message.  Otherwise, the message is a request to verify or extend an
  existing lease.  If the client uses a 'client identifier' in a
  DHCPREQUEST message, it MUST use that same 'client identifier' in all
  subsequent messages. If the client included a list of requested
  parameters in a DHCPDISCOVER message, it MUST include that list in
  all subsequent messages.
-/
/-- Rules across all messages one client sends, in order (RFC 2131 §2,
§3.1 step 6, §3.2 step 1, §3.5, §4.2, §4.3.2, §4.4.3): the client
identifier (option 61) stays consistent across the session (neither
changed, dropped, nor added mid-session); once a DHCPDISCOVER carries a
'parameter request list', every subsequent DHCPDISCOVER and DHCPREQUEST
carries the same list ("in any subsequent DHCPREQUEST messages", RFC 2131
§3.5; DHCPINFORM is an independent procedure and SHOULD NOT request lease
time parameters, RFC 2131 §4.4.3). -/
def ClientSessionMust (msgs : List Message) : Prop :=
  ∀ i j, i < j → ∀ (hi : i < msgs.length) (hj : j < msgs.length),
    let a := msgs[i]
    let b := msgs[j]
    a.opts 61 = b.opts 61 ∧
    (a.msgType = some .discover → ∀ l, a.opts 55 = some l →
      b.msgType = some .discover ∨ b.msgType = some .request →
      b.opts 55 = some l)

/- RFC text (verbatim):
RFC 2131 4.3.1:
  Field      DHCPOFFER            DHCPACK             DHCPNAK
  -----      ---------            -------             -------
  'op'       BOOTREPLY            BOOTREPLY           BOOTREPLY
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                    0                   0
  'xid'      'xid' from client    'xid' from client   'xid' from client
             DHCPDISCOVER         DHCPREQUEST         DHCPREQUEST
             message              message             message
  'secs'     0                    0                   0
  'ciaddr'   0                    'ciaddr' from       0
                                  DHCPREQUEST or 0
  'yiaddr'   IP address offered   IP address          0
             to client            assigned to client
  'siaddr'   IP address of next   IP address of next  0
             bootstrap server     bootstrap server
  'flags'    'flags' from         'flags' from        'flags' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'giaddr'   'giaddr' from        'giaddr' from       'giaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'chaddr'   'chaddr' from        'chaddr' from       'chaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'sname'    Server host name     Server host name    (unused)
             or options           or options
  'file'     Client boot file     Client boot file    (unused)
             name or options      name or options
  'options'  options              options
-/
/-- A message a server sends, with the client message it answers. -/
inductive ServerSend
  | offer (req : Message)
  | ackRequest (req : Message)
  | ackInform (req : Message)
  | nak (req : Message)

/- RFC text (verbatim):
RFC 2131 4.3.1:
  Field      DHCPOFFER            DHCPACK             DHCPNAK
  -----      ---------            -------             -------
  'op'       BOOTREPLY            BOOTREPLY           BOOTREPLY
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                    0                   0
  'xid'      'xid' from client    'xid' from client   'xid' from client
             DHCPDISCOVER         DHCPREQUEST         DHCPREQUEST
             message              message             message
  'secs'     0                    0                   0
  'ciaddr'   0                    'ciaddr' from       0
                                  DHCPREQUEST or 0
  'yiaddr'   IP address offered   IP address          0
             to client            assigned to client
  'siaddr'   IP address of next   IP address of next  0
             bootstrap server     bootstrap server
  'flags'    'flags' from         'flags' from        'flags' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'giaddr'   'giaddr' from        'giaddr' from       'giaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'chaddr'   'chaddr' from        'chaddr' from       'chaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'sname'    Server host name     Server host name    (unused)
             or options           or options
  'file'     Client boot file     Client boot file    (unused)
             name or options      name or options
  'options'  options              options
-/
def ServerSend.req : ServerSend → Message
  | .offer r | .ackRequest r | .ackInform r | .nak r => r

/- RFC text (verbatim):
RFC 2131 4.3.1:
  Field      DHCPOFFER            DHCPACK             DHCPNAK
  -----      ---------            -------             -------
  'op'       BOOTREPLY            BOOTREPLY           BOOTREPLY
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                    0                   0
  'xid'      'xid' from client    'xid' from client   'xid' from client
             DHCPDISCOVER         DHCPREQUEST         DHCPREQUEST
             message              message             message
  'secs'     0                    0                   0
  'ciaddr'   0                    'ciaddr' from       0
                                  DHCPREQUEST or 0
  'yiaddr'   IP address offered   IP address          0
             to client            assigned to client
  'siaddr'   IP address of next   IP address of next  0
             bootstrap server     bootstrap server
  'flags'    'flags' from         'flags' from        'flags' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'giaddr'   'giaddr' from        'giaddr' from       'giaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'chaddr'   'chaddr' from        'chaddr' from       'chaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'sname'    Server host name     Server host name    (unused)
             or options           or options
  'file'     Client boot file     Client boot file    (unused)
             name or options      name or options
  'options'  options              options
-/
def ServerSend.type : ServerSend → MessageType
  | .offer _ => .offer
  | .ackRequest _ | .ackInform _ => .ack
  | .nak _ => .nak

/- RFC text (verbatim):
RFC 2131 4.3.1:
  Field      DHCPOFFER            DHCPACK             DHCPNAK
  -----      ---------            -------             -------
  'op'       BOOTREPLY            BOOTREPLY           BOOTREPLY
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                    0                   0
  'xid'      'xid' from client    'xid' from client   'xid' from client
             DHCPDISCOVER         DHCPREQUEST         DHCPREQUEST
             message              message             message
  'secs'     0                    0                   0
  'ciaddr'   0                    'ciaddr' from       0
                                  DHCPREQUEST or 0
  'yiaddr'   IP address offered   IP address          0
             to client            assigned to client
  'siaddr'   IP address of next   IP address of next  0
             bootstrap server     bootstrap server
  'flags'    'flags' from         'flags' from        'flags' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'giaddr'   'giaddr' from        'giaddr' from       'giaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'chaddr'   'chaddr' from        'chaddr' from       'chaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'sname'    Server host name     Server host name    (unused)
             or options           or options
  'file'     Client boot file     Client boot file    (unused)
             name or options      name or options
  'options'  options              options

RFC 2131 4.3.5:
  The server responds to a DHCPINFORM message by sending a DHCPACK
  message directly to the address given in the 'ciaddr' field of the
  DHCPINFORM message.  The server MUST NOT send a lease expiration time
  to the client and SHOULD NOT fill in 'yiaddr'.  The server includes
  other parameters in the DHCPACK message as defined in section 4.3.1.
-/
/-- The client message type each reply answers (Table 3 'xid' row, §4.3.5). -/
def ServerSend.reqType : ServerSend → MessageType
  | .offer _ => .discover
  | .ackRequest _ | .nak _ => .request
  | .ackInform _ => .inform

/- RFC text (verbatim):
RFC 2131 3.4:
  If a client has obtained a network address through some other means
  (e.g., manual configuration), it may use a DHCPINFORM request message
  to obtain other local configuration parameters.  Servers receiving a
  DHCPINFORM message construct a DHCPACK message with any local
  configuration parameters appropriate for the client without:
  allocating a new address, checking for an existing binding, filling
  in 'yiaddr' or including lease time parameters.  The servers SHOULD
  unicast the DHCPACK reply to the address given in the 'ciaddr' field
  of the DHCPINFORM message.

RFC 2131 4.3.5:
  The server responds to a DHCPINFORM message by sending a DHCPACK
  message directly to the address given in the 'ciaddr' field of the
  DHCPINFORM message.  The server MUST NOT send a lease expiration time
  to the client and SHOULD NOT fill in 'yiaddr'.  The server includes
  other parameters in the DHCPACK message as defined in section 4.3.1.

RFC 6842 3:
  Option                    DHCPOFFER    DHCPACK            DHCPNAK
  ------                    ---------    -------            -------
  Client identifier (if     MUST         MUST               MUST
    sent by client)
  Client identifier (if     MUST NOT     MUST NOT           MUST NOT
    not sent by client)
-/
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
  -- RFC 6842 §3 replaces the RFC 2131 row: MUST when client identifier is
  -- sent by client, MUST NOT when not sent by client, in all three.
  | 61 => if s.req.has 61 then .must else .mustNot
  | _ => if isNak then .mustNot else .may

/- RFC text (verbatim):
RFC 2131 4.3.6:
  ---------------------------------------------------------------------
  |              |INIT-REBOOT  |SELECTING    |RENEWING     |REBINDING |
  ---------------------------------------------------------------------
  |broad/unicast |broadcast    |broadcast    |unicast      |broadcast |
  |server-ip     |MUST NOT     |MUST         |MUST NOT     |MUST NOT  |
  |requested-ip  |MUST         |MUST         |MUST NOT     |MUST NOT  |
  |ciaddr        |zero         |zero         |IP address   |IP address|
  ---------------------------------------------------------------------
-/
/-- A DHCPREQUEST from INIT-REBOOT (Table 4: no server identifier,
requested IP present, 'ciaddr' zero). -/
def Message.isInitRebootRequest (m : Message) : Bool :=
  m.msgType == some .request && !m.has 54 && m.has 50 && m.ciaddr == 0

/- RFC text (verbatim):
RFC 2131 4.3.6:
  ---------------------------------------------------------------------
  |              |INIT-REBOOT  |SELECTING    |RENEWING     |REBINDING |
  ---------------------------------------------------------------------
  |broad/unicast |broadcast    |broadcast    |unicast      |broadcast |
  |server-ip     |MUST NOT     |MUST         |MUST NOT     |MUST NOT  |
  |requested-ip  |MUST         |MUST         |MUST NOT     |MUST NOT  |
  |ciaddr        |zero         |zero         |IP address   |IP address|
  ---------------------------------------------------------------------
-/
/-- The address a DHCPREQUEST asks for (Table 4): 'ciaddr' in RENEWING and
REBINDING, else the 'requested IP address' (SELECTING, INIT-REBOOT). -/
def Message.requestAddr (m : Message) : Option IPv4 :=
  if m.ciaddr ≠ 0 then some m.ciaddr else m.requestedIp

/- RFC text (verbatim):
RFC 2131 2:
  DHCP clarifies the interpretation of the 'siaddr' field as the
  address of the server to use in the next step of the client's
  bootstrap process.  A DHCP server may return its own address in the
  'siaddr' field, if the server is prepared to supply the next
  bootstrap service (e.g., delivery of an operating system executable
  image).  A DHCP server always returns its own address in the 'server
  identifier' option.

  To work around some clients that cannot accept IP unicast datagrams
  before the TCP/IP software is configured as discussed in the previous
  paragraph, DHCP uses the 'flags' field [21].  The leftmost bit is
  defined as the BROADCAST (B) flag.  The semantics of this flag are
  discussed in section 4.1 of this document.  The remaining bits of the
  flags field are reserved for future use.  They MUST be set to zero by
  clients and ignored by servers and relay agents.  Figure 2 gives the
  format of the 'flags' field.

RFC 2131 3.1:
  4. The servers receive the DHCPREQUEST broadcast from the client.
     Those servers not selected by the DHCPREQUEST message use the
     message as notification that the client has declined that server's
     offer.  The server selected in the DHCPREQUEST message commits the
     binding for the client to persistent storage and responds with a
     DHCPACK message containing the configuration parameters for the
     requesting client.  The combination of 'client identifier' or
     'chaddr' and assigned network address constitute a unique
     identifier for the client's lease and are used by both the client
     and server to identify a lease referred to in any DHCP messages.
     Any configuration parameters in the DHCPACK message SHOULD NOT
     conflict with those in the earlier DHCPOFFER message to which the
     client is responding.  The server SHOULD NOT check the offered
     network address at this point. The 'yiaddr' field in the DHCPACK
     messages is filled in with the selected network address.

RFC 2131 4.3.1:
  The server MAY choose to return the 'vendor class identifier' used to
  determine the parameters in the DHCPOFFER message to assist the
  client in selecting which DHCPOFFER to accept.  The server inserts
  the 'xid' field from the DHCPDISCOVER message into the 'xid' field of
  the DHCPOFFER message and sends the DHCPOFFER message to the
  requesting client.

RFC 2131 4.3.2:
  If 'giaddr' is set in the DHCPREQUEST message, the client is on a
  different subnet.  The server MUST set the broadcast bit in the
  DHCPNAK, so that the relay agent will broadcast the DHCPNAK to the
  client, because the client may not have a correct network address
  or subnet mask, and the client may not be answering ARP requests.

RFC 6842 3:
  If the 'client identifier' option is present in a message received
  from a client, the server MUST return the 'client identifier' option,
  unaltered, in its response message.
-/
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
  -- "The remaining bits of the flags field are reserved for future use.  They
  -- MUST be set to zero by clients and ignored by servers and relay agents."
  -- (RFC 2131 §2). "Otherwise, the server MUST preserve the state of the
  -- BROADCAST flag so that the relay agent can correctly act upon it."
  -- (RFC 1542 §5.4). Servers may zero the reserved MBZ bits or copy them.
  (m.reservedFlags = 0 ∨ m.reservedFlags = req.reservedFlags) ∧
  -- RFC 2131 §4.3.2: "If 'giaddr' is set in the DHCPREQUEST message, the
  -- client is on a different subnet.  The server MUST set the broadcast bit
  -- in the DHCPNAK, so that the relay agent will broadcast the DHCPNAK to
  -- the client, because the client may not have a correct network address or
  -- subnet mask, and the client may not be answering ARP requests."
  (if (match s with | .nak _ => true | _ => false) && req.giaddr != 0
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

/- RFC text (verbatim):
RFC 2131 4.3.1:
  Once the network address and lease have been determined, the server
  constructs a DHCPOFFER message with the offered configuration
  parameters.  It is important for all DHCP servers to return the same
  parameters (with the possible exception of a newly allocated network
  address) to ensure predictable client behavior regardless of which
  server the client selects.  The configuration parameters MUST be
  selected by applying the following rules in the order given below.
  The network administrator is responsible for configuring multiple
  DHCP servers to ensure uniform responses from those servers.  The
  server MUST return to the client:

RFC 2132 9.11:
  This option specifies the time interval from address assignment until
  the client transitions to the RENEWING state.

RFC 2132 9.12:
  This option specifies the time interval from address assignment until
  the client transitions to the REBINDING state.
-/
/-- Option codes that are configuration parameters for the §4.3.1 rules:
exclude message controls whose rules are Table 3, but include configurable
renewal and rebinding intervals (RFC 2132 §9.11 and §9.12). -/
def isConfigParam (c : UInt8) : Bool :=
  (!(50 ≤ c.toNat && c.toNat ≤ 61) || c == 58 || c == 59) && c != 0 && c != 255

/- RFC text (verbatim):
RFC 2131 3.3:
  A client acquires a lease for a network address for a fixed period of
  time (which may be infinite).  Throughout the protocol, times are to
  be represented in units of seconds.  The time value of 0xffffffff is
  reserved to represent "infinity".

RFC 2131 4.4.5:
  The client maintains two times, T1 and T2, that specify the times at
  which the client tries to extend its lease on its network address.
  T1 is the time at which the client enters the RENEWING state and
  attempts to contact the server that originally issued the client's
  network address.  T2 is the time at which the client enters the
  REBINDING state and attempts to contact any server. T1 MUST be
  earlier than T2, which, in turn, MUST be earlier than the time at
  which the client's lease will expire.
-/
/-- RFC 2131 §3.3, §4.4.5: strict time order. Infinity is later than
every finite time and is not earlier than itself. -/
def durBefore : Duration → Duration → Bool
  | .seconds a, .seconds b => a < b
  | .seconds _, .infinity => true
  | .infinity, .infinity => false
  | .infinity, .seconds _ => false

/- RFC text (verbatim):
RFC 2131 3.3:
  A client acquires a lease for a network address for a fixed period of
  time (which may be infinite).  Throughout the protocol, times are to
  be represented in units of seconds.  The time value of 0xffffffff is
  reserved to represent "infinity".
-/
def durLe : Duration → Duration → Bool
  | .seconds a, .seconds b => a ≤ b
  | _, .infinity => true
  | .infinity, .seconds _ => false

/- RFC text (verbatim):
RFC 2131 4.4.5:
  Times T1 and T2 are configurable by the server through options.  T1
  defaults to (0.5 * duration_of_lease).  T2 defaults to (0.875 *
  duration_of_lease).  Times T1 and T2 SHOULD be chosen with some
  random "fuzz" around a fixed value, to avoid synchronization of
  client reacquisition.
-/
def Duration.scale (k : Nat) : Duration → Duration
  | .seconds n => .seconds (k * n)
  | .infinity => .infinity

/- RFC text (verbatim):
RFC 2131 4.4.5:
  The client maintains two times, T1 and T2, that specify the times at
  which the client tries to extend its lease on its network address.
  T1 is the time at which the client enters the RENEWING state and
  attempts to contact the server that originally issued the client's
  network address.  T2 is the time at which the client enters the
  REBINDING state and attempts to contact any server. T1 MUST be
  earlier than T2, which, in turn, MUST be earlier than the time at
  which the client's lease will expire.

  Times T1 and T2 are configurable by the server through options.  T1
  defaults to (0.5 * duration_of_lease).  T2 defaults to (0.875 *
  duration_of_lease).  Times T1 and T2 SHOULD be chosen with some
  random "fuzz" around a fixed value, to avoid synchronization of
  client reacquisition.
-/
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

/- RFC text (verbatim):
RFC 2131 4.3.1:
  Field      DHCPOFFER            DHCPACK             DHCPNAK
  -----      ---------            -------             -------
  'op'       BOOTREPLY            BOOTREPLY           BOOTREPLY
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                    0                   0
  'xid'      'xid' from client    'xid' from client   'xid' from client
             DHCPDISCOVER         DHCPREQUEST         DHCPREQUEST
             message              message             message
  'secs'     0                    0                   0
  'ciaddr'   0                    'ciaddr' from       0
                                  DHCPREQUEST or 0
  'yiaddr'   IP address offered   IP address          0
             to client            assigned to client
  'siaddr'   IP address of next   IP address of next  0
             bootstrap server     bootstrap server
  'flags'    'flags' from         'flags' from        'flags' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'giaddr'   'giaddr' from        'giaddr' from       'giaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'chaddr'   'chaddr' from        'chaddr' from       'chaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'sname'    Server host name     Server host name    (unused)
             or options           or options
  'file'     Client boot file     Client boot file    (unused)
             name or options      name or options
  'options'  options              options

RFC 1122 3.2.1.3:
  When a host sends any datagram, the IP source address MUST
  be one of its own IP addresses (but not a broadcast or
  multicast address).
-/
/-- RFC 1122 §3.2.1.3 on the address a server gives: 'yiaddr' of a
DHCPOFFER (IP address offered to client, RFC 2131 Table 3) and of a
DHCPACK to a DHCPREQUEST (IP address assigned to client) is an address a
host may have, under the subnet mask the same reply carries
(`usableAddress`). A DHCPACK to a DHCPINFORM assigns no address (§4.3.5),
and a DHCPNAK has 'yiaddr' 0 (Table 3). -/
def ServerAddressMust (s : ServerSend) (m : Message) : Prop :=
  match s with
  | .offer _ | .ackRequest _ => usableAddress m.yiaddr (m.addrOpt 1) = true
  | .ackInform _ | .nak _ => True

/- RFC text (verbatim):
RFC 2131 2:
  The 'options' field is now variable length. A DHCP client must be
  prepared to receive DHCP messages with an 'options' field of at least
  length 312 octets.  This requirement implies that a DHCP client must
  be prepared to receive a message of up to 576 octets, the minimum IP
  datagram size an IP host must be prepared to accept [3].  DHCP
  clients may negotiate the use of larger DHCP messages through the
  'maximum DHCP message size' option.  The options field may be further
  extended into the 'file' and 'sname' fields.
-/
/-- The IPv4 header (20 octets, no IP options) and the UDP header (8
octets) around a DHCP message. RFC 2131 §2 counts both in the "message of
up to 576 octets, the minimum IP datagram size": 236 + 312 + 28 = 576. -/
def ipUdpHeaders : Nat := 28

/- RFC text (verbatim):
RFC 2132 3.3:
  If both the subnet mask and the router option are specified in a DHCP
  reply, the subnet mask option MUST be first.
-/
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

/- RFC text (verbatim):
RFC 2131 4.3.1:
     -- The server MUST NOT return a value for that parameter,
  The server MUST supply as many of the requested parameters as
  possible and MUST omit any parameters it cannot provide.  The
  server MUST include each requested parameter only once unless
  explicitly allowed in the DHCP Options and BOOTP Vendor
  Extensions document.
-/
/-- The number of codes in `cs` for which `m` carries the selected value. -/
def carried (want : UInt8 → Option Bytes) (m : Message) (cs : List UInt8) : Nat :=
  (cs.filter (fun c => (want c).isSome && m.opts c == want c)).length

/- RFC text (verbatim):
RFC 2131 4.3.1:
  Field      DHCPOFFER            DHCPACK             DHCPNAK
  -----      ---------            -------             -------
  'op'       BOOTREPLY            BOOTREPLY           BOOTREPLY
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                    0                   0
  'xid'      'xid' from client    'xid' from client   'xid' from client
             DHCPDISCOVER         DHCPREQUEST         DHCPREQUEST
             message              message             message
  'secs'     0                    0                   0
  'ciaddr'   0                    'ciaddr' from       0
                                  DHCPREQUEST or 0
  'yiaddr'   IP address offered   IP address          0
             to client            assigned to client
  'siaddr'   IP address of next   IP address of next  0
             bootstrap server     bootstrap server
  'flags'    'flags' from         'flags' from        'flags' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'giaddr'   'giaddr' from        'giaddr' from       'giaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'chaddr'   'chaddr' from        'chaddr' from       'chaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'sname'    Server host name     Server host name    (unused)
             or options           or options
  'file'     Client boot file     Client boot file    (unused)
             name or options      name or options
  'options'  options              options
-/
/-- An alternative 'sname' or 'file' for the maximality rule: the same, or
emptied (Table 3: "Server host name or options", "Client boot file name or
options", MAY content), or used for options. -/
def FieldContent.altOf (orig alt : FieldContent) : Prop :=
  alt = orig ∨ alt = .text [] ∨ alt = .options

/- RFC text (verbatim):
RFC 2131 4.3.1:
     -- The server MUST NOT return a value for that parameter,
  The server MUST supply as many of the requested parameters as
  possible and MUST omit any parameters it cannot provide.  The
  server MUST include each requested parameter only once unless
  explicitly allowed in the DHCP Options and BOOTP Vendor
  Extensions document.
-/
/-- RFC 2131 §4.3.1 (and §4.3.5 for DHCPINFORM): the parameters a server
returns. `want c` is the value the §4.3.1 rules select for code `c` (see
`ServerConfig.SelectOk`), `none` when no rule supplies one. Every configuration
parameter value must come from a §4.3.1 rule: when `want c = none`, the server
"MUST NOT" return a value for `c` (both when requested and when unrequested; in
DHCPOFFER and DHCPACK to DHCPREQUEST, unrequested lease timers 58 and 59 are
governed by §4.4.5 `ServerTimesMust` and `ServerSendShould`). A selected value
is returned exactly, or left out only when "as many of the requested parameters
as possible" do not fit. The alternatives it is measured against carry any
subset of the selected values and may drop everything the server is only
allowed to send: unselected options whose Table 3 rule is not MUST
(site-specific options, 'message', T1 and T2), the server host name and boot
file name; and they may use 'sname' and 'file' for options (option 52).
Optional content never pushes out a requested parameter: no such alternative
that still meets the message, timer, address, encoding and size MUSTs carries
more requested values (dropping the subnet mask can change what
`ServerAddressMust` says of 'yiaddr', so such an alternative is no reply at
all). Among replies carrying the same number of requested values, maximize the
other selected values too. -/
def ServerParamsMust (self : IPv4 → Prop) (want : UInt8 → Option Bytes) (s : ServerSend)
    (m : Message) : Prop :=
  match s with
  | .nak _ => True
  | _ =>
    let sel := fun c => isConfigParam c && (want c).isSome
    let requested := allCodes.filter s.req.requests
    (∀ c, isConfigParam c = true → want c = none →
      ((match s with | .offer _ | .ackRequest _ => c ≠ 58 ∧ c ≠ 59 | _ => True) ∨
        s.req.requests c = true) →
      m.has c = false) ∧
    (∀ c v, isConfigParam c = true → want c = some v → m.opts c = some v ∨ m.opts c = none) ∧
    (∀ m', { m' with opts := m.opts, sname := m.sname, file := m.file } = m →
      FieldContent.altOf m.sname m'.sname → FieldContent.altOf m.file m'.file →
      (∀ c, sel c = false → c ≠ 52 →
        m'.opts c = m.opts c ∨ (m'.opts c = none ∧ serverOptionRule s c ≠ .must)) →
      (∀ c, sel c = true → m'.opts c = want c ∨ m'.opts c = none) →
      ServerSendMust self s m' → ServerTimesMust m' → ServerAddressMust s m' →
      (∃ b', Conforms b' m' ∧ ServerBytesMust s b') →
      carried want m' requested ≤ carried want m requested ∧
      (carried want m' requested = carried want m requested →
        carried want m' allCodes ≤ carried want m allCodes))

/- RFC text (verbatim):
RFC 2132 3.5:
  The router option specifies a list of IP addresses for routers on the
  client's subnet.  Routers SHOULD be listed in order of preference.
-/
/-- The address-list options RFC 2132 asks to be "listed in order of
preference": router (§3.5), time, name, domain name, log, cookie, LPR,
Impress and resource location servers (§3.6 to §3.13), NIS and NTP servers
(§8.2, §8.3), NetBIOS name servers and datagram distribution servers
(§8.5, §8.6: "listed in order of preference"), X font servers and display
managers (§8.9, §8.10), NIS+ servers (§8.12), Mobile IP home agents
(§8.13), and SMTP, POP3, NNTP, WWW, Finger, IRC, StreetTalk and STDA
servers (§8.14 to §8.21). -/
def preferenceListed : List UInt8 :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 41, 42, 44, 45, 48, 49, 65, 68, 69, 70, 71, 72, 73, 74, 75,
    76]

/- RFC text (verbatim):
RFC 2132 3.5:
  The router option specifies a list of IP addresses for routers on the
  client's subnet.  Routers SHOULD be listed in order of preference.

RFC 2132 3.6:
  The time server option specifies a list of RFC 868 [6] time servers
  available to the client.  Servers SHOULD be listed in order of
  preference.

RFC 2132 3.7:
  The name server option specifies a list of IEN 116 [7] name servers
  available to the client.  Servers SHOULD be listed in order of
  preference.

RFC 2132 3.8:
  The domain name server option specifies a list of Domain Name System
  (STD 13, RFC 1035 [8]) name servers available to the client.  Servers
  SHOULD be listed in order of preference.

RFC 2132 3.9:
  The log server option specifies a list of MIT-LCS UDP log servers
  available to the client.  Servers SHOULD be listed in order of
  preference.

RFC 2132 3.10:
  The cookie server option specifies a list of RFC 865 [9] cookie
  servers available to the client.  Servers SHOULD be listed in order
  of preference.

RFC 2132 3.11:
  The LPR server option specifies a list of RFC 1179 [10] line printer
  servers available to the client.  Servers SHOULD be listed in order
  of preference.

RFC 2132 3.12:
  The Impress server option specifies a list of Imagen Impress servers
  available to the client.  Servers SHOULD be listed in order of
  preference.

RFC 2132 3.13:
  This option specifies a list of RFC 887 [11] Resource Location
  servers available to the client.  Servers SHOULD be listed in order
  of preference.

RFC 2132 5.8:
  This option specifies a list of static routes that the client should
  install in its routing cache.  If multiple routes to the same
  destination are specified, they are listed in descending order of
  priority.

RFC 2132 8.2:
  This option specifies a list of IP addresses indicating NIS servers
  available to the client.  Servers SHOULD be listed in order of
  preference.

RFC 2132 8.3:
  This option specifies a list of IP addresses indicating NTP [18]
  servers available to the client.  Servers SHOULD be listed in order
  of preference.

RFC 2132 8.5:
  The NetBIOS name server (NBNS) option specifies a list of RFC
  1001/1002 [19] [20] NBNS name servers listed in order of preference.

RFC 2132 8.6:
  The NetBIOS datagram distribution server (NBDD) option specifies a
  list of RFC 1001/1002 NBDD servers listed in order of preference. The
  code for this option is 45.  The minimum length of the option is 4
  octets, and the length must always be a multiple of 4.

RFC 2132 8.9:
  This option specifies a list of X Window System [21] Font servers
  available to the client. Servers SHOULD be listed in order of
  preference.

RFC 2132 8.10:
  Addresses SHOULD be listed in order of preference.

RFC 2132 8.12:
  This option specifies a list of IP addresses indicating NIS+ servers
  available to the client.  Servers SHOULD be listed in order of
  preference.

RFC 2132 8.13:
  This option specifies a list of IP addresses indicating mobile IP
  home agents available to the client.  Agents SHOULD be listed in
  order of preference.

RFC 2132 8.14:
  The SMTP server option specifies a list of SMTP servers available to
  the client.  Servers SHOULD be listed in order of preference.

RFC 2132 8.15:
  The POP3 server option specifies a list of POP3 available to the
  client.  Servers SHOULD be listed in order of preference.

RFC 2132 8.16:
  The NNTP server option specifies a list of NNTP available to the
  client.  Servers SHOULD be listed in order of preference.

RFC 2132 8.17:
  The WWW server option specifies a list of WWW available to the
  client.  Servers SHOULD be listed in order of preference.

RFC 2132 8.18:
  The Finger server option specifies a list of Finger available to the
  client.  Servers SHOULD be listed in order of preference.

RFC 2132 8.19:
  The IRC server option specifies a list of IRC available to the
  client.  Servers SHOULD be listed in order of preference.

RFC 2132 8.20:
  The StreetTalk server option specifies a list of StreetTalk servers
  available to the client.  Servers SHOULD be listed in order of
  preference.

RFC 2132 8.21:
  The StreetTalk Directory Assistance (STDA) server option specifies a
  list of STDA servers available to the client.  Servers SHOULD be
  listed in order of preference.
-/
/-- RFC 2132 §3.5 "Routers SHOULD be listed in order of preference", and
the same sentence for each option of `preferenceListed`. `preference c` is
the order the administrator prefers the addresses of option `c` in; the
list a reply carries keeps that order. -/
def PreferenceOrderShould (preference : UInt8 → List IPv4) (m : Message) : Prop :=
  ∀ c ∈ preferenceListed, ∀ l, m.value c = some (.addrs l) → l.Sublist (preference c)

/- RFC text (verbatim):
RFC 2132 5.8:
  This option specifies a list of static routes that the client should
  install in its routing cache.  If multiple routes to the same
  destination are specified, they are listed in descending order of
  priority.
-/
/-- RFC 2132 §5.8: "If multiple routes to the same destination are
specified, they are listed in descending order of priority." `priority`
is the administrator's list of (destination, router) routes, highest
priority first; for each destination, the routes option 33 carries keep
that order. -/
def StaticRouteOrderShould (priority : List (IPv4 × IPv4)) (m : Message) : Prop :=
  ∀ l, m.value 33 = some (.addrPairs l) →
    ∀ d, (l.filter (·.1 == d)).Sublist (priority.filter (·.1 == d))

/- RFC text (verbatim):
RFC 2132 9.13:
  This option is used by DHCP clients to optionally identify the vendor
  type and configuration of a DHCP client.  The information is a string
  of n octets, interpreted by servers.  Vendors may choose to define
  specific vendor class identifiers to convey particular configuration
  or other identification information about a client.  For example, the
  identifier may encode the client's hardware configuration.  Servers
  not equipped to interpret the class-specific information sent by a
  client MUST ignore it (although it may be reported). Servers that
  respond SHOULD only use option 43 to return the vendor-specific
  information to the client.
-/
/-- RFC 2132 §9.13: "Servers that respond SHOULD only use option 43 to
return the vendor-specific information to the client." `vendorSpecific c`
says the server uses option `c` of this reply for information specific to
the client's vendor class. -/
def VendorReplyShould (vendorSpecific : UInt8 → Bool) (m : Message) : Prop :=
  ∀ c, vendorSpecific c = true → m.has c = true → c = 43

/- RFC text (verbatim):
RFC 2132 8.4:
  If a vendor potentially encodes more than one item of information in
  this option, then the vendor SHOULD encode the option using
  "Encapsulated vendor-specific options" as described below:

  The Encapsulated vendor-specific options field SHOULD be encoded as a
  sequence of code/length/value fields of identical syntax to the DHCP
  options field with the following exceptions:

  1) There SHOULD NOT be a "magic cookie" field in the encapsulated
     vendor-specific extensions field.

  2) Codes other than 0 or 255 MAY be redefined by the vendor within
     the encapsulated vendor-specific extensions field, but SHOULD
     conform to the tag-length-value syntax defined in section 2.
-/
/-- RFC 2132 §8.4: "If a vendor potentially encodes more than one item of
information in this option, then the vendor SHOULD encode the option using
"Encapsulated vendor-specific options"": a sequence of code/length/value
fields "of identical syntax to the DHCP options field", with "There SHOULD
NOT be a "magic cookie" field", and codes other than 0 and 255, which "MAY
be redefined by the vendor", that "SHOULD conform to the tag-length-value
syntax defined in section 2". `multiple`: the vendor encodes more than one
item in option 43. The value then scans as an options field with no option
running past its end, and does not begin with the magic cookie. -/
def VendorEncapsulationShould (multiple : Bool) (m : Message) : Prop :=
  multiple = true → ∀ v, m.opts 43 = some v → (scan v).stop ≠ .overrun ∧ v.take 4 ≠ cookie

/- RFC text (verbatim):
RFC 2132 9.8:
  The client MAY list the options in order of preference.  The DHCP
  server is not required to return the options in the requested order,
  but MUST try to insert the requested options in the order requested
  by the client.
-/
/-- The requested options of a datagram, in the order they appear, are in
the order of the client's 'parameter request list' `l` (RFC 2132 §9.8). An
option split into portions (RFC 3396) counts at its first portion. -/
def InRequestedOrder (l : List UInt8) (b : Bytes) : Prop :=
  ∀ rd, decode b = .ok rd →
    let sent := ((rd.instances.map (·.1)).filter (fun c => l.contains c)).eraseDups
    sent = (l.filter (fun c => sent.contains c)).eraseDups

/- RFC text (verbatim):
RFC 2132 3.3:
  If both the subnet mask and the router option are specified in a DHCP
  reply, the subnet mask option MUST be first.

RFC 2132 9.8:
  The client MAY list the options in order of preference.  The DHCP
  server is not required to return the options in the requested order,
  but MUST try to insert the requested options in the order requested
  by the client.
-/
/-- Normalize a client's parameter request list `l` for the mandatory
RFC 2132 §3.3 constraint (subnet mask option 1 before router option 3):
when both 1 and 3 appear and 3 precedes 1, move 1 immediately before 3
so that all other requested option preferences remain enforced. -/
def normalizePrl (l : List UInt8) : List UInt8 :=
  let dedup := l.eraseDups
  match dedup.idxOf? 1, dedup.idxOf? 3 with
  | some i1, some i3 =>
    if i3 < i1 then
      let without1 := dedup.filter (· != 1)
      let pos3 := without1.idxOf 3
      without1.take pos3 ++ [1] ++ without1.drop pos3
    else dedup
  | _, _ => dedup

/- RFC text (verbatim):
RFC 2132 3.3:
  If both the subnet mask and the router option are specified in a DHCP
  reply, the subnet mask option MUST be first.

RFC 2132 9.8:
  The client MAY list the options in order of preference.  The DHCP
  server is not required to return the options in the requested order,
  but MUST try to insert the requested options in the order requested
  by the client.
-/
/-- RFC 2132 §9.8: "The DHCP server is not required to return the options
in the requested order, but MUST try to insert the requested options in
the order requested by the client." The server may fall back on another
order only when it has to: a reply `b` whose requested options are out of
order breaks the MUST when the same message `m` has an encoding with them
in normalized requested order (`normalizePrl l`, respecting RFC 2132 §3.3
so option 1 precedes option 3 without vacating the rest of the list) that
still meets the byte MUSTs (`ServerBytesMust`). -/
def ServerOrderMust (s : ServerSend) (m : Message) (b : Bytes) : Prop :=
  ∀ l, s.req.prl = some l → ¬ InRequestedOrder (normalizePrl l) b →
    ¬ ∃ b', Conforms b' m ∧ ServerBytesMust s b' ∧ InRequestedOrder (normalizePrl l) b'

/- RFC text (verbatim):
RFC 2131 4.4.5:
  A client MAY choose to renew or extend its lease prior to T1.  The
  server MAY choose to extend the client's lease according to policy
  set by the network administrator.  The server SHOULD return T1 and
  T2, and their values SHOULD be adjusted from their original values to
  take account of the time remaining on the lease.

RFC 2131 4.4.5:
  The client maintains two times, T1 and T2, that specify the times at
  which the client tries to extend its lease on its network address.
  T1 is the time at which the client enters the RENEWING state and
  attempts to contact the server that originally issued the client's
  network address.  T2 is the time at which the client enters the
  REBINDING state and attempts to contact any server. T1 MUST be
  earlier than T2, which, in turn, MUST be earlier than the time at
  which the client's lease will expire.

RFC 2131 4.3.1:
     -- The server MUST NOT return a value for that parameter,
  The server MUST supply as many of the requested parameters as
  possible and MUST omit any parameters it cannot provide.  The
  server MUST include each requested parameter only once unless
  explicitly allowed in the DHCP Options and BOOTP Vendor
  Extensions document.
-/
/-- RFC 2131 §4.4.5 "The server SHOULD return T1 and T2" in a reply `m`
of kind `s`, under every MUST on the reply. A timer the client requested
is governed by the §4.3.1 MUSTs (`ServerParamsMust`: returned when a rule
selects a value and it fits, never when no rule selects one). A timer the
client did not request is left out only when the MUSTs leave no room for
it: no reply `m'` that differs from `m` only in its unrequested timers and
in content the server MAY leave out (an option whose Table 3 rule is MAY
and that no §4.3.1 rule selected, and 'sname' and 'file' as
`FieldContent.altOf` allows), that carries each of its unrequested timers
as a duration, carries every unrequested timer `m` carries, and meets
every MUST of `ServerReplyOk` on the reply (the format, Table 3,
`ServerTimesMust`, `ServerParamsMust` under the same selection `want`, the
size, the option order and the address; `self` is the server's own
addresses), carries an unrequested timer `m` does not. So, with the MUSTs
on the timers' values alone, a 1-second lease gets T1 (of 0 seconds,
before the default T2 of 0.875 seconds) and no T2; with the size MUST,
a reply whose requested and selected parameters fill the message leaves
out the timers that do not fit. -/
def TimersReturned (self : IPv4 → Prop) (want : UInt8 → Option Bytes) (s : ServerSend)
    (m : Message) : Prop :=
  ∀ (m' : Message) (b' : Bytes),
    { m' with opts := m.opts, sname := m.sname, file := m.file } = m →
    FieldContent.altOf m.sname m'.sname → FieldContent.altOf m.file m'.file →
    (∀ c, (c = 58 ∨ c = 59) → s.req.requests c = true → m'.opts c = m.opts c) →
    (∀ c, c ≠ 58 → c ≠ 59 →
      m'.opts c = m.opts c ∨
        (m'.opts c = none ∧ serverOptionRule s c = .may ∧
          (isConfigParam c = true → want c = none))) →
    (∀ c, (c = 58 ∨ c = 59) → s.req.requests c = false → m'.has c = true →
      (m'.durationOpt c).isSome = true) →
    Conforms b' m' → ServerSendMust self s m' → ServerTimesMust m' →
    ServerParamsMust self want s m' → ServerBytesMust s b' → ServerOrderMust s m' b' →
    ServerAddressMust s m' →
    (∀ c, (c = 58 ∨ c = 59) → s.req.requests c = false → m.has c = true → m'.has c = true) →
    ∀ c, (c = 58 ∨ c = 59) → s.req.requests c = false → m'.has c = true → m.has c = true

/- RFC text (verbatim):
RFC 2131 4.4.5:
  A client MAY choose to renew or extend its lease prior to T1.  The
  server MAY choose to extend the client's lease according to policy
  set by the network administrator.  The server SHOULD return T1 and
  T2, and their values SHOULD be adjusted from their original values to
  take account of the time remaining on the lease.
-/
/-- RFC 2131 §4.4.5 "The server SHOULD return T1 and T2" read with no MUST
beside it: the reply `m` carries both T1 (option 58) and T2 (option 59).
`ServerSendShould` first asked this of every DHCPOFFER and every DHCPACK to
a DHCPREQUEST. That contradicts the MUSTs on valid replies: a 1-second
lease has no T2 that meets `ServerTimesMust`, and a requested timer no rule
selects "MUST NOT" be returned (`ServerParamsMust`). So `ServerSendShould`
asks `TimersReturned`, and `timers_returned_both` shows it asks for both
timers wherever a reply can carry them. -/
def TimersBoth (m : Message) : Prop := m.has 58 = true ∧ m.has 59 = true

/- RFC text (verbatim):
RFC 2131 4.4.5:
  A client MAY choose to renew or extend its lease prior to T1.  The
  server MAY choose to extend the client's lease according to policy
  set by the network administrator.  The server SHOULD return T1 and
  T2, and their values SHOULD be adjusted from their original values to
  take account of the time remaining on the lease.

RFC 2131 4.4.5:
  The client maintains two times, T1 and T2, that specify the times at
  which the client tries to extend its lease on its network address.
  T1 is the time at which the client enters the RENEWING state and
  attempts to contact the server that originally issued the client's
  network address.  T2 is the time at which the client enters the
  REBINDING state and attempts to contact any server. T1 MUST be
  earlier than T2, which, in turn, MUST be earlier than the time at
  which the client's lease will expire.

RFC 2131 4.3.1:
     -- The server MUST NOT return a value for that parameter,
  The server MUST supply as many of the requested parameters as
  possible and MUST omit any parameters it cannot provide.  The
  server MUST include each requested parameter only once unless
  explicitly allowed in the DHCP Options and BOOTP Vendor
  Extensions document.
-/
/-- `TimersBoth` can hold for the reply `m` of kind `s`: some reply `m'`
carries T1 and T2, each as a duration, and meets every MUST of
`ServerReplyOk` on the reply (the format, Table 3, `ServerTimesMust`,
`ServerParamsMust` under the selection `want`, the size, the option order
and the address; `self` is the server's own addresses), where `m'` differs
from `m` only in what the server chooses when it returns the timers: its
unrequested timers, and content the server MAY leave out (an option whose
Table 3 rule is MAY and that no §4.3.1 rule selected, and 'sname' and
'file' as `FieldContent.altOf` allows). A timer the client requested is as
`m` has it: the §4.3.1 MUSTs decide it (`ServerParamsMust`). These are the
replies `TimersReturned` compares `m` with. -/
def TimersBothPossible (self : IPv4 → Prop) (want : UInt8 → Option Bytes) (s : ServerSend)
    (m : Message) : Prop :=
  ∃ (m' : Message) (b' : Bytes),
    { m' with opts := m.opts, sname := m.sname, file := m.file } = m ∧
    FieldContent.altOf m.sname m'.sname ∧ FieldContent.altOf m.file m'.file ∧
    (∀ c, (c = 58 ∨ c = 59) → s.req.requests c = true → m'.opts c = m.opts c) ∧
    (∀ c, c ≠ 58 → c ≠ 59 →
      m'.opts c = m.opts c ∨
        (m'.opts c = none ∧ serverOptionRule s c = .may ∧
          (isConfigParam c = true → want c = none))) ∧
    (∀ c, (c = 58 ∨ c = 59) → (m'.durationOpt c).isSome = true) ∧
    Conforms b' m' ∧ ServerSendMust self s m' ∧ ServerTimesMust m' ∧
    ServerParamsMust self want s m' ∧ ServerBytesMust s b' ∧ ServerOrderMust s m' b' ∧
    ServerAddressMust s m'

/-- A message carries an option it reads a duration from. -/
theorem Message.has_of_durationOpt {m : Message} {c : UInt8}
    (h : (m.durationOpt c).isSome = true) : m.has c = true := by
  unfold Message.durationOpt Message.value at h
  unfold Message.has
  cases ho : m.opts c with
  | none => simp [ho] at h
  | some _ => rfl

/-- `TimersReturned` asks for both timers wherever a reply can carry them:
a reply `m` that meets it, when `TimersBoth` can hold for `m`
(`TimersBothPossible`), carries T1 and T2. -/
theorem timers_returned_both {self : IPv4 → Prop} {want : UInt8 → Option Bytes} {s : ServerSend}
    {m : Message} (h : TimersReturned self want s m) (hp : TimersBothPossible self want s m) :
    TimersBoth m := by
  obtain ⟨m', b', hfix, hsn, hfl, hreq, hother, hdur, hconf, hs, ht, hpm, hb, ho, ha⟩ := hp
  have hhas : ∀ c, (c = 58 ∨ c = 59) → m'.has c = true :=
    fun c hc => Message.has_of_durationOpt (hdur c hc)
  have hboth : ∀ c, (c = 58 ∨ c = 59) → m.has c = true := by
    intro c hc
    cases hr : s.req.requests c with
    | true =>
      have he := hreq c hc hr
      have h' := hhas c hc
      unfold Message.has at h' ⊢
      rw [← he]
      exact h'
    | false =>
      exact h m' b' hfix hsn hfl hreq hother (fun c hc _ _ => hdur c hc) hconf hs ht hpm hb ho ha
        (fun c hc _ _ => hhas c hc) c hc hr (hhas c hc)
  exact ⟨hboth 58 (Or.inl rfl), hboth 59 (Or.inr rfl)⟩

/- RFC text (verbatim):
RFC 2131 3.1:
  4. The servers receive the DHCPREQUEST broadcast from the client.
     Those servers not selected by the DHCPREQUEST message use the
     message as notification that the client has declined that server's
     offer.  The server selected in the DHCPREQUEST message commits the
     binding for the client to persistent storage and responds with a
     DHCPACK message containing the configuration parameters for the
     requesting client.  The combination of 'client identifier' or
     'chaddr' and assigned network address constitute a unique
     identifier for the client's lease and are used by both the client
     and server to identify a lease referred to in any DHCP messages.
     Any configuration parameters in the DHCPACK message SHOULD NOT
     conflict with those in the earlier DHCPOFFER message to which the
     client is responding.  The server SHOULD NOT check the offered
     network address at this point. The 'yiaddr' field in the DHCPACK
     messages is filled in with the selected network address.

RFC 2131 4.4.5:
  A client MAY choose to renew or extend its lease prior to T1.  The
  server MAY choose to extend the client's lease according to policy
  set by the network administrator.  The server SHOULD return T1 and
  T2, and their values SHOULD be adjusted from their original values to
  take account of the time remaining on the lease.
-/
/-- RFC 2131 SHOULDs on server replies: 'message' option (Table 3); no 'yiaddr' in DHCPACK to
DHCPINFORM (§4.3.5); a DHCPACK's parameters do not conflict with the DHCPOFFER it follows (§3.1 step
4, §4.3.2). T1 and T2 are compared only at the same lease time: they are to "take account of the time
remaining on the lease" (§4.4.5). "The server SHOULD return T1 and T2" in a DHCPOFFER and a DHCPACK to
a DHCPREQUEST, as `TimersReturned` states it under the MUSTs, `want` being the §4.3.1 selection and
`self` the server's own addresses (their values are in `ServerStepShould`). -/
def ServerSendShould (self : IPv4 → Prop) (want : UInt8 → Option Bytes) (s : ServerSend)
    (priorOffer : Option Message) (m : Message) : Prop :=
  (∀ c, (serverOptionRule s c).shouldHold (m.has c)) ∧
  (match s with | .ackInform _ => m.yiaddr = 0 | _ => True) ∧
  (match s, priorOffer with
   | .ackRequest _, some o => ∀ c, isConfigParam c → o.has c → m.has c → (c = 58 ∨ c = 59 → m.opts 51 = o.opts 51) → m.opts c = o.opts c
   | _, _ => True) ∧
  (match s with
   | .offer _ | .ackRequest _ => TimersReturned self want s m
   | _ => True)

/-- `ServerSendShould` asks for both timers in a DHCPOFFER and a DHCPACK to a
DHCPREQUEST wherever a reply can carry them (`timers_returned_both`). -/
theorem send_should_timers_both {self : IPv4 → Prop} {want : UInt8 → Option Bytes}
    {s : ServerSend} {prior : Option Message} {m : Message}
    (h : ServerSendShould self want s prior m) (hk : s = .offer s.req ∨ s = .ackRequest s.req)
    (hp : TimersBothPossible self want s m) : TimersBoth m := by
  obtain ⟨-, -, -, ht⟩ := h
  cases s with
  | offer _ => exact timers_returned_both ht hp
  | ackRequest _ => exact timers_returned_both ht hp
  | ackInform _ => rcases hk with hk | hk <;> cases hk
  | nak _ => rcases hk with hk | hk <;> cases hk

/-! ## Part 3: where messages go -/

/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP uses UDP as its transport protocol.  DHCP messages from a client
  to a server are sent to the 'DHCP server' port (67), and DHCP
  messages from a server to a client are sent to the 'DHCP client' port
  (68). A server with multiple network address (e.g., a multi-homed
  host) MAY use any of its network addresses in outgoing DHCP messages.
-/
/-- RFC 2131 §4.1: client to server messages go to UDP port 67. -/
def serverPort : Nat := 67
/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP uses UDP as its transport protocol.  DHCP messages from a client
  to a server are sent to the 'DHCP server' port (67), and DHCP
  messages from a server to a client are sent to the 'DHCP client' port
  (68). A server with multiple network address (e.g., a multi-homed
  host) MAY use any of its network addresses in outgoing DHCP messages.
-/
/-- RFC 2131 §4.1: server to client messages go to UDP port 68. -/
def clientPort : Nat := 68
/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (c)  { -1, -1 }

  Limited broadcast.  It MUST NOT be used as a source
  address.

RFC 2131 4.1:
  If the 'giaddr' field in a DHCP message from a client is non-zero,
  the server sends any return messages to the 'DHCP server' port on the
  BOOTP relay agent whose address appears in 'giaddr'. If the 'giaddr'
  field is zero and the 'ciaddr' field is nonzero, then the server
  unicasts DHCPOFFER and DHCPACK messages to the address in 'ciaddr'.
  If 'giaddr' is zero and 'ciaddr' is zero, and the broadcast bit is
  set, then the server broadcasts DHCPOFFER and DHCPACK messages to
  0xffffffff. If the broadcast bit is not set and 'giaddr' is zero and
  'ciaddr' is zero, then the server unicasts DHCPOFFER and DHCPACK
  messages to the client's hardware address and 'yiaddr' address.  In
  all cases, when 'giaddr' is zero, the server broadcasts any DHCPNAK
  messages to 0xffffffff.
-/
def limitedBroadcast : IPv4 := 0xFFFFFFFF

/- RFC text (verbatim):
RFC 2131 4.1:
  A server or relay agent sending or relaying a DHCP message directly
  to a DHCP client (i.e., not to a relay agent specified in the
  'giaddr' field) SHOULD examine the BROADCAST bit in the 'flags'
  field.  If this bit is set to 1, the DHCP message SHOULD be sent as
  an IP broadcast using an IP broadcast address (preferably 0xffffffff)
  as the IP destination address and the link-layer broadcast address as
  the link-layer destination address.  If the BROADCAST bit is cleared
  to 0, the message SHOULD be sent as an IP unicast to the IP address
  specified in the 'yiaddr' field and the link-layer address specified
  in the 'chaddr' field.  If unicasting is not possible, the message
  MAY be sent as an IP broadcast using an IP broadcast address
  (preferably 0xffffffff) as the IP destination address and the link-
  layer broadcast address as the link-layer destination address.
-/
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

/- RFC text (verbatim):
RFC 791 3.1:
  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5.

  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.  Such long datagrams are
  impractical for most hosts and networks.  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).  It is recommended that hosts only send datagrams
  larger than 576 octets if they have assurance that the destination
  is prepared to accept the larger datagrams.

RFC 768 Fields:
  Length  is the length  in octets  of this user datagram  including  this
  header  and the data.   (This  means  the minimum value of the length is
  eight.)
-/
/-- RFC 2131 §4.1, RFC 791 §3.1 and RFC 768: a DHCP payload fits its
actual IPv4 datagram. The four-bit IHL counts 32-bit words. -/
def DatagramSizeOk (b : Bytes) (d : Dest) : Prop :=
  20 ≤ d.ipHeaderLength ∧ d.ipHeaderLength ≤ 60 ∧ d.ipHeaderLength % 4 = 0 ∧
    b.length + d.ipHeaderLength + 8 ≤ 65535

/- RFC text (verbatim):
RFC 2131 3.1:
                  v               v               v
                  |               |               |
                  |     Begins initialization     |
                  |               |               |
                  | _____________/|\____________  |
                  |/DHCPDISCOVER | DHCPDISCOVER  \|
                  |               |               |
              Determines          |          Determines
             configuration        |         configuration
                  |               |               |
                  |\             |  ____________/ |
                  | \________    | /DHCPOFFER     |
                  | DHCPOFFER\   |/               |
                  |           \  |                |
                  |       Collects replies        |
                  |             \|                |
                  |     Selects configuration     |
                  |               |               |
                  | _____________/|\____________  |
                  |/ DHCPREQUEST  |  DHCPREQUEST\ |
                  |               |               |
                  |               |     Commits configuration
                  |               |               |
                  |               | _____________/|
                  |               |/ DHCPACK      |
                  |               |               |
                  |    Initialization complete    |
                  |               |               |
                  .               .               .
                  .               .               .
                  |               |               |
                  |      Graceful shutdown        |
                  |               |               |
                  |               |\ ____________ |
                  |               | DHCPRELEASE  \|
                  |               |               |
                  |               |        Discards lease
                  |               |               |
                  v               v               v
     Figure 3: Timeline diagram of messages exchanged between DHCP
               client and servers when allocating a new network address
  3. The client receives one or more DHCPOFFER messages from one or more
     servers.  The client may choose to wait for multiple responses.
     The client chooses one server from which to request configuration
     parameters, based on the configuration parameters offered in the
     DHCPOFFER messages.  The client broadcasts a DHCPREQUEST message
     that MUST include the 'server identifier' option to indicate which
     server it has selected, and that MAY include other options
     specifying desired configuration values.  The 'requested IP
     address' option MUST be set to the value of 'yiaddr' in the
     DHCPOFFER message from the server.  This DHCPREQUEST message is
     broadcast and relayed through DHCP/BOOTP relay agents.  To help
     ensure that any BOOTP relay agents forward the DHCPREQUEST message
     to the same set of DHCP servers that received the original
     DHCPDISCOVER message, the DHCPREQUEST message MUST use the same
     value in the DHCP message header's 'secs' field and be sent to the
     same IP broadcast address as the original DHCPDISCOVER message.
     The client times out and retransmits the DHCPDISCOVER message if
     the client receives no DHCPOFFER messages.

RFC 2131 4.1:
  DHCP messages broadcast by a client prior to that client obtaining
  its IP address must have the source address field in the IP header
  set to 0.

RFC 2131 4.4.3:
  The client then unicasts the DHCPINFORM to the DHCP server if it
  knows the server's address, otherwise it broadcasts the message to
  the limited (all 1s) broadcast address.  DHCPINFORM messages MUST be
  directed to the 'DHCP server' UDP port.
-/
/-- Client message addressing (RFC 2131 §3.1 step 3, §4.1, §4.3.2, §4.4.1
to §4.4.4). `known` is a DHCP server address the client knows, if any.
"DHCP messages broadcast by a client prior to that client obtaining its IP
address must have the source address field in the IP header set to 0". -/
def ClientDestOk (s : ClientSend) (known : Option IPv4) (d : Dest) : Prop :=
  let bcast := d.dstIp = limitedBroadcast ∧ d.linkBroadcast = true
  let toKnown := ∃ a, known = some a ∧ hostAddress a = true ∧ d.dstIp = a ∧ d.linkBroadcast = false
  d.dstPort = serverPort ∧
  match s with
  | .discover dst =>
    d.dstIp = dst ∧ (bcast ∨ toKnown) ∧ d.srcIp = some 0
  | .requestSelecting _ _ dst _ =>
    -- §3.1 step 3: "sent to the same IP broadcast address as the original
    -- DHCPDISCOVER message"; §4.4.4 lets that be a known server.
    d.dstIp = dst ∧ (dst = limitedBroadcast → d.linkBroadcast = true) ∧
      (dst ≠ limitedBroadcast → d.linkBroadcast = false) ∧ d.srcIp = some 0
  | .requestInitReboot _ => (bcast ∨ toKnown) ∧ d.srcIp = some 0
  | .requestRenewing a srv => d.dstIp = srv ∧ d.linkBroadcast = false ∧ d.srcIp = some a
  | .requestRebinding a => bcast ∧ d.srcIp = some a
  | .decline .. => bcast ∧ d.srcIp = some 0
  | .release a srv => d.dstIp = srv ∧ d.linkBroadcast = false ∧ d.srcIp = some a
  | .inform a => (bcast ∨ toKnown) ∧ d.srcIp = some a

/- RFC text (verbatim):
RFC 2131 3.2:
  If 'giaddr' is 0x0 in the DHCPREQUEST message, the client is on
  the same subnet as the server.  The server MUST
  broadcast the DHCPNAK message to the 0xffffffff broadcast address
  because the client may not have a correct network address or subnet
  mask, and the client may not be answering ARP requests.
  Otherwise, the server MUST send the DHCPNAK message to the IP
  address of the BOOTP relay agent, as recorded in 'giaddr'.  The
  relay agent will, in turn, forward the message directly to the
  client's hardware address, so that the DHCPNAK can be delivered even
  if the client has moved to a new network.

RFC 2131 4.1:
  If the 'giaddr' field in a DHCP message from a client is non-zero,
  the server sends any return messages to the 'DHCP server' port on the
  BOOTP relay agent whose address appears in 'giaddr'. If the 'giaddr'
  field is zero and the 'ciaddr' field is nonzero, then the server
  unicasts DHCPOFFER and DHCPACK messages to the address in 'ciaddr'.
  If 'giaddr' is zero and 'ciaddr' is zero, and the broadcast bit is
  set, then the server broadcasts DHCPOFFER and DHCPACK messages to
  0xffffffff. If the broadcast bit is not set and 'giaddr' is zero and
  'ciaddr' is zero, then the server unicasts DHCPOFFER and DHCPACK
  messages to the client's hardware address and 'yiaddr' address.  In
  all cases, when 'giaddr' is zero, the server broadcasts any DHCPNAK
  messages to 0xffffffff.

  A server or relay agent sending or relaying a DHCP message directly
  to a DHCP client (i.e., not to a relay agent specified in the
  'giaddr' field) SHOULD examine the BROADCAST bit in the 'flags'
  field.  If this bit is set to 1, the DHCP message SHOULD be sent as
  an IP broadcast using an IP broadcast address (preferably 0xffffffff)
  as the IP destination address and the link-layer broadcast address as
  the link-layer destination address.  If the BROADCAST bit is cleared
  to 0, the message SHOULD be sent as an IP unicast to the IP address
  specified in the 'yiaddr' field and the link-layer address specified
  in the 'chaddr' field.  If unicasting is not possible, the message
  MAY be sent as an IP broadcast using an IP broadcast address
  (preferably 0xffffffff) as the IP destination address and the link-
  layer broadcast address as the link-layer destination address.

RFC 2131 4.3.2:
  If 'giaddr' is 0x0 in the DHCPREQUEST message, the client is on
  the same subnet as the server.  The server MUST broadcast the
  DHCPNAK message to the 0xffffffff broadcast address because the
  client may not have a correct network address or subnet mask, and
  the client may not be answering ARP requests.

  If 'giaddr' is set in the DHCPREQUEST message, the client is on a
  different subnet.  The server MUST set the broadcast bit in the
  DHCPNAK, so that the relay agent will broadcast the DHCPNAK to the
  client, because the client may not have a correct network address
  or subnet mask, and the client may not be answering ARP requests.

RFC 2131 4.3.5:
  The server responds to a DHCPINFORM message by sending a DHCPACK
  message directly to the address given in the 'ciaddr' field of the
  DHCPINFORM message.  The server MUST NOT send a lease expiration time
  to the client and SHOULD NOT fill in 'yiaddr'.  The server includes
  other parameters in the DHCPACK message as defined in section 4.3.1.

RFC 1122 3.2.1.3:
  This host on this network.  MUST NOT be sent, except as
  a source address as part of an initialization procedure
  by which the host learns its own IP address.
-/
/-- Server reply addressing (RFC 2131 §4.1, §3.2 step 2, §4.3.2, §4.3.5).
The INFORM-specific direct unicast rule (§3.4, §4.3.5) overrides the
general giaddr rule; the request's broadcast flag does not change it.

A direct DHCPNAK (`nakBcast`) fixes the IP destination only. §4.1: "In all
cases, when 'giaddr' is zero, the server broadcasts any DHCPNAK messages to
0xffffffff." That sentence names no link-layer address. The same section
names one only by the BROADCAST bit: "If this bit is set to 1, the DHCP
message SHOULD be sent as an IP broadcast using an IP broadcast address
(preferably 0xffffffff) as the IP destination address and the link-layer
broadcast address as the link-layer destination address. If the BROADCAST
bit is cleared to 0, the message SHOULD be sent as an IP unicast to the IP
address specified in the 'yiaddr' field and the link-layer address
specified in the 'chaddr' field." So a NAK to a request with the bit set
goes to the link broadcast address, and a NAK to a request with the bit
clear goes to the link broadcast address or to 'chaddr'. -/
def ReplyDestOk (canUnicast : IPv4 → Bytes → Bool)
    (s : ServerSend) (reply : Message) (d : Dest) : Prop :=
  let req := s.req
  let toRelay := d.dstIp = req.giaddr ∧ d.dstPort = serverPort ∧ d.linkBroadcast = false
  let bcast := d.dstIp = limitedBroadcast ∧ d.linkBroadcast = true ∧ d.dstPort = clientPort
  let nakBcast := d.dstIp = limitedBroadcast ∧ d.dstPort = clientPort ∧
    (if req.broadcast then d.linkBroadcast = true
     else d.linkBroadcast = true ∨ (d.linkBroadcast = false ∧ d.linkDst = some req.hwAddr))
  let fallback := legalBroadcast none d.dstIp = true ∧
    d.linkBroadcast = true ∧ d.dstPort = clientPort
  let toCiaddr := d.dstIp = req.ciaddr ∧ d.dstPort = clientPort ∧ d.linkBroadcast = false
  let toHw := d.dstIp = reply.yiaddr ∧ d.linkBroadcast = false ∧
    d.linkDst = some req.hwAddr ∧ d.dstPort = clientPort
  match s with
  | .nak _ => if req.giaddr ≠ 0 then toRelay else nakBcast
  -- §4.3.5: "directly to the address given in the 'ciaddr' field". A
  -- DHCPINFORM whose 'ciaddr' is 0 names no address: { 0, 0 } "MUST NOT be
  -- sent, except as a source address" (RFC 1122 §3.2.1.3 (a)), so no
  -- destination is allowed and the server stays silent (`ServerStep`).
  | .ackInform _ => req.ciaddr ≠ 0 ∧ toCiaddr
  -- §4.1, with no SHOULD: "If 'giaddr' is zero and 'ciaddr' is zero, and
  -- the broadcast bit is set, then the server broadcasts DHCPOFFER and
  -- DHCPACK messages to 0xffffffff. If the broadcast bit is not set and
  -- 'giaddr' is zero and 'ciaddr' is zero, then the server unicasts
  -- DHCPOFFER and DHCPACK messages to the client's hardware address and
  -- 'yiaddr' address."
  | _ =>
    if req.giaddr ≠ 0 then toRelay
    else if req.ciaddr ≠ 0 then toCiaddr
    else if req.broadcast then bcast
    -- "If unicasting is not possible, the message MAY be sent as an IP
    -- broadcast".
    else toHw ∨ (canUnicast reply.yiaddr req.hwAddr = false ∧ fallback)

/-! ## RFC examples and rejection checks

RFC 3396 section 8 gives the concrete bootfile name and both encodings
below. The other RFCs give field diagrams and behavioral examples rather
than complete packet captures. The remaining fixtures instantiate those
diagrams and exercise their stated boundaries. They are specification
checks.

Reject unreadable packets with a short header, wrong cookie, missing or
invalid message type, overflowing option, invalid overload or hardware
address longer than its field. Readable sender deviations (including
unterminated options) are checked separately, not promoted to rejections.
-/

namespace Examples

/- RFC text (verbatim):
RFC 3396 8:
  Consider an option, Bootfile name (option code 67), with a value of
  "/diskless/foo".  Normally, this would be encoded as a single option,
  as follows:

  +----+----+---+---+---+---+---+---+---+---+---+---+---+---+---+
  | 67 | 13 | / | d | i | s | k | l | e | s | s | / | f | o | o |
  +----+----+---+---+---+---+---+---+---+---+---+---+---+---+---+

  If an encoding agent needed to split the option in order to fit it
  into the option buffer, it could encode it as two separate options,
  as follows, and store it in the aggregate option buffer in the
  following sequence:

  +----+---+---+---+---+---+---+---+---+
  | 67 | 7 | / | d | i | s | k | l | e |
  +----+---+---+---+---+---+---+---+---+

  +----+---+---+---+---+---+---+---+
  | 67 | 6 | s | s | / | f | o | o |
  +----+---+---+---+---+---+---+---+
-/
private def bootfile : Bytes :=
  [47, 100, 105, 115, 107, 108, 101, 115, 115, 47, 102, 111, 111]

/- RFC text (verbatim):
RFC 3396 8:
  Consider an option, Bootfile name (option code 67), with a value of
  "/diskless/foo".  Normally, this would be encoded as a single option,
  as follows:

  +----+----+---+---+---+---+---+---+---+---+---+---+---+---+---+
  | 67 | 13 | / | d | i | s | k | l | e | s | s | / | f | o | o |
  +----+----+---+---+---+---+---+---+---+---+---+---+---+---+---+

  If an encoding agent needed to split the option in order to fit it
  into the option buffer, it could encode it as two separate options,
  as follows, and store it in the aggregate option buffer in the
  following sequence:

  +----+---+---+---+---+---+---+---+---+
  | 67 | 7 | / | d | i | s | k | l | e |
  +----+---+---+---+---+---+---+---+---+

  +----+---+---+---+---+---+---+---+
  | 67 | 6 | s | s | / | f | o | o |
  +----+---+---+---+---+---+---+---+
-/
private def wholeBootfile : Bytes :=
  [67, 13, 47, 100, 105, 115, 107, 108, 101, 115, 115, 47, 102, 111, 111]

/- RFC text (verbatim):
RFC 3396 8:
  Consider an option, Bootfile name (option code 67), with a value of
  "/diskless/foo".  Normally, this would be encoded as a single option,
  as follows:

  +----+----+---+---+---+---+---+---+---+---+---+---+---+---+---+
  | 67 | 13 | / | d | i | s | k | l | e | s | s | / | f | o | o |
  +----+----+---+---+---+---+---+---+---+---+---+---+---+---+---+

  If an encoding agent needed to split the option in order to fit it
  into the option buffer, it could encode it as two separate options,
  as follows, and store it in the aggregate option buffer in the
  following sequence:

  +----+---+---+---+---+---+---+---+---+
  | 67 | 7 | / | d | i | s | k | l | e |
  +----+---+---+---+---+---+---+---+---+

  +----+---+---+---+---+---+---+---+
  | 67 | 6 | s | s | / | f | o | o |
  +----+---+---+---+---+---+---+---+
-/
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
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
def ethernetHeader : Bytes :=
  [1, 1, 6, 0, 0x12, 0x34, 0x56, 0x78, 0, 0, 128, 0] ++
  List.replicate 16 0 ++ [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
def packet (options : Bytes) : Bytes :=
  ethernetHeader ++ List.replicate 192 0 ++ cookie ++ options

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
def discover : Bytes := packet [53, 1, 1, 255]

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
/- RFC text (verbatim):
RFC 3396 8:
  Consider an option, Bootfile name (option code 67), with a value of
  "/diskless/foo".  Normally, this would be encoded as a single option,
  as follows:

  +----+----+---+---+---+---+---+---+---+---+---+---+---+---+---+
  | 67 | 13 | / | d | i | s | k | l | e | s | s | / | f | o | o |
  +----+----+---+---+---+---+---+---+---+---+---+---+---+---+---+

  If an encoding agent needed to split the option in order to fit it
  into the option buffer, it could encode it as two separate options,
  as follows, and store it in the aggregate option buffer in the
  following sequence:

  +----+---+---+---+---+---+---+---+---+
  | 67 | 7 | / | d | i | s | k | l | e |
  +----+---+---+---+---+---+---+---+---+

  +----+---+---+---+---+---+---+---+
  | 67 | 6 | s | s | / | f | o | o |
  +----+---+---+---+---+---+---+---+
-/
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
/- RFC text (verbatim):
RFC 2131 2:
  DHCP defines a new 'client identifier' option that is used to pass an
  explicit client identifier to a DHCP server.  This change eliminates
  the overloading of the 'chaddr' field in BOOTP messages, where
  'chaddr' is used both as a hardware address for transmission of BOOTP
  reply messages and as a client identifier.  The 'client identifier'
  is an opaque key, not to be interpreted by the server; for example,
  the 'client identifier' may contain a hardware address, identical to
  the contents of the 'chaddr' field, or it may contain another type of
  identifier, such as a DNS name.  The 'client identifier' chosen by a
  DHCP client MUST be unique to that client within the subnet to which
  the client is attached. If the client uses a 'client identifier' in
  one message, it MUST use that same identifier in all subsequent
  messages, to ensure that all servers correctly identify the client.
-/
def discoverMessage : Message := {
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

-- RFC 2131 §3.5 and §4.4.3: a subsequent DHCPREQUEST MUST retain the
-- DISCOVER's parameter request list, while DHCPINFORM is an independent
-- procedure and SHOULD NOT request lease time parameters (so filtering
-- option 51 out of DHCPINFORM satisfies both `ClientSessionMust` and
-- `ClientSendShould`).
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
private def retentionDiscover : Message :=
  { discoverMessage with opts := collect [(53, [1]), (55, [1, 51])] }

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
private def filteredInform : Message :=
  { discoverMessage with
    ciaddr := 0xc000020a
    broadcast := false
    opts := collect [(53, [8]), (55, [1])] }

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
private def filteredRequest : Message :=
  { discoverMessage with
    opts := collect [(53, [3]), (55, [1])] }

example : ClientSessionMust [retentionDiscover, filteredInform] := by
  intro i j hij hi hj
  have hi0 : i = 0 := by simp at hi hj; omega
  have hj1 : j = 1 := by simp at hi hj; omega
  subst hi0; subst hj1
  refine ⟨by decide +revert, fun _ _ _ h => ?_⟩
  rcases h with h | h <;> exact absurd h (by decide +revert)

example : ¬ ClientSessionMust [retentionDiscover, filteredRequest] := by
  intro session
  have retained := (session 0 1 (by decide) (by decide) (by decide)).2
    rfl [1, 51] rfl (Or.inr rfl)
  exact (by decide : (some ([1] : Bytes)) ≠ some [1, 51]) retained

-- RFC 2131 section 4.1: a direct DHCPNAK goes to IP 0xffffffff. When the
-- request has the BROADCAST bit clear, its frame goes to the link broadcast
-- address or to 'chaddr', and a frame to any other link address is refused.
-- When the bit is set, only the link broadcast address is allowed.
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
private def rebootRequest (bit : Bool) : Message :=
  { discoverMessage with
    broadcast := bit
    opts := collect [(53, [3]), (50, [192, 0, 2, 100])] }

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
private def nakFrame (linkBroadcast : Bool) (linkDst : Option Bytes) : Dest :=
  ⟨some 0xc0000201, limitedBroadcast, clientPort, linkBroadcast, linkDst, 20⟩

example : ReplyDestOk (fun _ _ => true) (.nak (rebootRequest false)) discoverMessage
    (nakFrame false (some [2, 0, 0, 0, 0, 1])) := by
  unfold ReplyDestOk ServerSend.req
  dsimp only
  decide

example : ReplyDestOk (fun _ _ => true) (.nak (rebootRequest false)) discoverMessage
    (nakFrame true none) := by
  unfold ReplyDestOk ServerSend.req
  dsimp only
  decide

example : ¬ ReplyDestOk (fun _ _ => true) (.nak (rebootRequest false)) discoverMessage
    (nakFrame false (some [2, 0, 0, 0, 0, 9])) := by
  unfold ReplyDestOk ServerSend.req
  dsimp only
  decide

example : ¬ ReplyDestOk (fun _ _ => true) (.nak (rebootRequest true)) discoverMessage
    (nakFrame false (some [2, 0, 0, 0, 0, 1])) := by
  unfold ReplyDestOk ServerSend.req
  dsimp only
  decide

end Examples

/-! ## ENCODING

The size limit of a reply, and the encoding recommendations, each stated
against the encodings that meet the MUSTs: pads after 'end' (RFC 2132
§3.2), no trailing NUL in NVT ASCII options (RFC 2132 §2), and an option
split only when the sender has no choice (RFC 3396 §4). The proofs at the
end show they can be met together with the MUSTs. -/

/- RFC text (verbatim):
RFC 2131 2:
  The 'options' field is now variable length. A DHCP client must be
  prepared to receive DHCP messages with an 'options' field of at least
  length 312 octets.  This requirement implies that a DHCP client must
  be prepared to receive a message of up to 576 octets, the minimum IP
  datagram size an IP host must be prepared to accept [3].  DHCP
  clients may negotiate the use of larger DHCP messages through the
  'maximum DHCP message size' option.  The options field may be further
  extended into the 'file' and 'sname' fields.

RFC 2132 9.10:
  This option specifies the maximum length DHCP message that it is
  willing to accept.  The length is specified as an unsigned 16-bit
  integer.  A client may use the maximum DHCP message size option in
  DHCPDISCOVER or DHCPREQUEST messages, but should not use the option
  in DHCPDECLINE messages.
-/
/-- The largest DHCP message for a reply to `s`: the request's 'maximum
DHCP message size' (RFC 2132 §9.10), else the 576 octets of RFC 2131 §2,
less the IP and UDP headers. This is the limit of `ServerBytesMust`. -/
def replyLimit (s : ServerSend) : Nat :=
  ((s.req.u16Opt 57).map UInt16.toNat).getD 576 - ipUdpHeaders

/-- A payload the RFCs give a reading is a UDP payload over IPv4: at most
65507 octets (`Reject.tooLong`). -/
theorem decode_length {b : Bytes} {rd : Reading} (h : decode b = .ok rd) :
    b.length ≤ 65507 := by
  apply Classical.byContradiction
  intro hc
  have hl : 65507 < b.length := by omega
  unfold decode at h
  by_cases hs : b.length < optionsOffset + 4
  · simp [hs] at h
    cases h
  · simp [hs, hl] at h
    cases h

/-- A conforming payload fits an IPv4 datagram with a 20-octet header
(RFC 2131 §4.1, RFC 791 §3.1, RFC 768). -/
theorem datagramSize_of_conforms {b : Bytes} {m : Message} (d : Dest)
    (hd : d.ipHeaderLength = 20) (h : Conforms b m) : DatagramSizeOk b d := by
  obtain ⟨rd, hdec, _, _⟩ := h
  have := decode_length hdec
  unfold DatagramSizeOk
  omega

/- RFC text (verbatim):
RFC 2132 3.2:
  The end option marks the end of valid information in the vendor
  field.  Subsequent octets should be filled with pad options.
-/
/-- RFC 2132 §3.2: the octets after the options field's 'end' are pads (the
first clause of `EncodingShould`). -/
def PadsAfterEnd (b : Bytes) : Prop :=
  ∀ rest, (optScan b).stop = .ended rest → rest.all (· == 0)

/- RFC text (verbatim):
RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.
-/
/-- RFC 2132 §2: "Options containing NVT ASCII data SHOULD NOT include a
trailing NULL" (the second clause of `EncodingShould`). This is a
property of the message alone: every conforming encoding of `m` carries
the same values, so the choice of encoding can neither meet it nor break
it. -/
def TextNulFree (m : Message) : Prop :=
  ∀ c v, kindOf c = some (.text true) → m.opts c = some v → v.getLast? ≠ some 0

/- RFC text (verbatim):
RFC 3396 4:
  A DHCP protocol agent SHOULD NOT split an option as described in this
  document unless it has no choice, or it knows that its peer can
  properly handle split options.  A peer is assumed to properly handle
  split options if it has provided or requested at least one
  concatenation-requiring option.  Alternatively, the administrator of
  the agent generating the option can specifically configure the agent
  to assume that the recipient can correctly concatenate options split
  as described in this document.
-/
/-- `b` holds option `c` in at most one instance. -/
def Whole (b : Bytes) (c : UInt8) : Prop :=
  ∀ rd, decode b = .ok rd → (rd.instances.filter (fun p => p.1 == c)).length ≤ 1

/- RFC text (verbatim):
RFC 3396 4:
  A DHCP protocol agent SHOULD NOT split an option as described in this
  document unless it has no choice, or it knows that its peer can
  properly handle split options.  A peer is assumed to properly handle
  split options if it has provided or requested at least one
  concatenation-requiring option.  Alternatively, the administrator of
  the agent generating the option can specifically configure the agent
  to assume that the recipient can correctly concatenate options split
  as described in this document.
-/
/-- RFC 3396 §4, for each option on its own: "SHOULD NOT split an option
... unless it has no choice, or it knows that its peer can properly
handle split options". Unless the peer handles splits, `b` splits an
option `c` only when no encoding in `ok` keeps `c` whole along with every
option `b` keeps whole. Asking instead that `c` stay whole whenever some
encoding keeps it whole cannot always be met: when two long options can
each fit unsplit but not both, every encoding splits one of them. -/
def SplitsOnlyForced (ok : Bytes → Prop) (peerSplits : Bool) (b : Bytes) : Prop :=
  peerSplits = false → ∀ c, ¬ Whole b c →
    ¬ ∃ b', ok b' ∧ Whole b' c ∧ ∀ d, Whole b d → Whole b' d

/- RFC text (verbatim):
  None: this definition states no RFC rule (conformance and size, quoted at `Conforms` and `replyLimit`).
-/
/-- The encodings of a send of `m` within `limit`: conforming and fitting. -/
def EncodeOk (limit : Nat) (m : Message) (b : Bytes) : Prop :=
  Conforms b m ∧ b.length ≤ limit

/- RFC text (verbatim):
  None: this definition states no RFC rule (conjunction of `Conforms`, `ServerBytesMust` and `ServerOrderMust`, each quoted at its definition).
-/
/-- The encodings of a reply `m` of kind `s`: conforming and meeting every
reply MUST. -/
def ReplyOk (s : ServerSend) (m : Message) (b : Bytes) : Prop :=
  Conforms b m ∧ ServerBytesMust s b ∧ ServerOrderMust s m b

/- RFC text (verbatim):
  None: this definition states no RFC rule (counting helper for proofs).
-/
/-- The number of option codes `b` keeps whole. -/
private noncomputable def wholeCount (b : Bytes) : Nat :=
  ((List.range 256).filter
    (fun n => @decide (Whole b (UInt8.ofNat n)) (Classical.propDecidable _))).length

private theorem filter_length_le {α : Type} (l : List α) (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hp : p x = true
    · simp [hp, hpq x hp]
      omega
    · by_cases hq : q x = true
      · simp [hp, hq]
        omega
      · simp [hp, hq]
        omega

private theorem filter_length_lt {α : Type} (l : List α) (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true) (a : α) (ha : a ∈ l) (hq : q a = true)
    (hp : p a = false) : (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | hx
    · have := filter_length_le xs p q hpq
      simp [hp, hq]
      omega
    · have := ih hx
      by_cases hpx : p x = true
      · simp [hpx, hpq x hpx]
        omega
      · by_cases hqx : q x = true
        · simp [hpx, hqx]
          omega
        · simp [hpx, hqx]
          omega

/-- The split recommendation can always be met: whenever some encoding is
in `ok`, one of them splits only what it must (one that keeps a largest
set of options whole). So `SplitsOnlyForced` never conflicts with
`encodeComplete` or `replyComplete`. -/
theorem exists_splitsOnlyForced (ok : Bytes → Prop) (peer : Bool) (h : ∃ b, ok b) :
    ∃ b, ok b ∧ SplitsOnlyForced ok peer b := by
  classical
  apply Classical.byContradiction
  intro hno
  have step : ∀ b, ok b → ∃ b', ok b' ∧ wholeCount b < wholeCount b' := by
    intro b hb
    apply Classical.byContradiction
    intro hn
    refine hno ⟨b, hb, fun _ c hc ⟨b', hb', hc', hd⟩ => hn ⟨b', hb', ?_⟩⟩
    unfold wholeCount
    refine filter_length_lt _ _ _ (fun x hx => ?_) c.toNat
      (List.mem_range.2 c.toNat_lt) ?_ ?_
    · exact decide_eq_true (hd _ (of_decide_eq_true hx))
    · exact decide_eq_true (by rw [UInt8.ofNat_toNat]; exact hc')
    · exact decide_eq_false (by rw [UInt8.ofNat_toNat]; exact hc)
  have grow : ∀ n, ∃ b, ok b ∧ n ≤ wholeCount b := by
    intro n
    induction n with
    | zero =>
      obtain ⟨b, hb⟩ := h
      exact ⟨b, hb, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨b, hb, hn⟩ := ih
      obtain ⟨b', hb', hlt⟩ := step b hb
      exact ⟨b', hb', by omega⟩
  obtain ⟨b, _, hle⟩ := grow 257
  have : wholeCount b ≤ 256 := by
    unfold wholeCount
    exact (List.length_filter_le _ _).trans (by simp)
  omega

/-- The recommendations stated one by one imply the combined form: when
some allowed encoding meets all of `EncodingShould`, so does the one
written. Here `ok` is any set of encodings within `limit`. -/
theorem encodingShould_of {ok : Bytes → Prop} {peer : Bool} {limit : Nat} {m : Message}
    {b : Bytes} (hok : ∀ x, ok x → EncodeOk limit m x) (hb : ok b)
    (hpads : (∃ b', ok b' ∧ PadsAfterEnd b') → PadsAfterEnd b)
    (hsplit : SplitsOnlyForced ok peer b)
    (h' : ∃ b', ok b' ∧ EncodingShould peer limit b') : EncodingShould peer limit b := by
  obtain ⟨b', hb', hp', hrest'⟩ := h'
  obtain ⟨⟨rd', hdec', hmsg', _⟩, _⟩ := hok b' hb'
  obtain ⟨⟨rd0, hdec0, hmsg0, _⟩, _⟩ := hok b hb
  -- `b'` keeps whole every option some encoding within the limit keeps whole.
  have keep : ∀ x d, EncodeOk limit m x → Whole x d → peer = false → Whole b' d := by
    intro x d hx hxd hpeer rd hrd
    rw [hdec'] at hrd
    cases hrd
    apply Classical.byContradiction
    intro hgt
    obtain ⟨⟨rdx, hdecx, hmsgx, hdevx⟩, hlenx⟩ := hx
    exact (hrest' rd' hdec').2 d (by omega) hpeer
      ⟨x, rdx, hlenx, hdecx, by rw [hmsgx, hmsg'], hdevx, hxd rdx hdecx⟩
  refine ⟨hpads ⟨b', hb', hp'⟩, fun rd hrd => ?_⟩
  rw [hdec0] at hrd
  cases hrd
  refine ⟨?_, ?_⟩
  · have := (hrest' rd' hdec').1
    rw [hmsg0, ← hmsg']
    exact this
  · intro c hc hpeer ⟨x, rdx, hlenx, hdecx, hmsgx, hdevx, hwx⟩
    have hwhole : Whole x c := fun r hr => by
      rw [hdecx] at hr
      cases hr
      exact hwx
    refine hsplit hpeer c (fun hw => by have := hw rd0 hdec0; omega)
      ⟨b', hb', keep x c ⟨⟨rdx, hdecx, hmsgx.trans hmsg0, hdevx⟩, hlenx⟩ hwhole hpeer,
        fun d hd => keep b d (hok b hb) hd hpeer⟩

/-- An encoding that meets every reply MUST fits `replyLimit`. -/
theorem ReplyOk.encodeOk {s : ServerSend} {m : Message} {b : Bytes} (h : ReplyOk s m b) :
    EncodeOk (replyLimit s) m b := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2.1.2
  unfold replyLimit
  cases hq : s.req.u16Opt 57 <;> simp only [hq] at h2 <;> simp <;> omega

/-! ### The recommendations can be met together

Zeroing the octets after the options field's 'end' keeps the reading
(`padOptions_decode`): they lie outside every scan (RFC 2132 §3.2), and
'sname' and 'file' sit in the fixed header. So padding the encoding that
`exists_splitsOnlyForced` picks meets the pad and the split clauses at
once (`exists_padded`), and a reply that meets the byte MUSTs has an
encoding that meets RFC 2132 §9.8 too (`exists_replyOk`). -/

/-- One step of `scan`. -/
private theorem scan_cons (c : UInt8) (rest : Bytes) :
    scan (c :: rest) =
      if c = 0 then scan rest
      else if c = 255 then ⟨[], .ended rest⟩
      else match rest with
        | [] => ⟨[], .overrun⟩
        | l :: data =>
          if l.toNat ≤ data.length then
            ⟨(c, data.take l.toNat) :: (scan (data.drop l.toNat)).insts,
              (scan (data.drop l.toNat)).stop⟩
          else ⟨[], .overrun⟩ := by
  rw [scan.eq_def]
  dsimp only
  by_cases h0 : c = 0
  · simp [h0]
  by_cases he : c = 255
  · simp [he]
  cases rest <;> simp [h0, he]

/-- A scan that stops at 'end' reads only the octets before the octets
after 'end': replacing those keeps the options it found. -/
theorem scan_ended : ∀ (n : Nat) (x : Bytes), x.length ≤ n →
    ∀ (i : List (UInt8 × Bytes)) (r : Bytes), scan x = ⟨i, .ended r⟩ →
    ∃ p, x = p ++ r ∧ ∀ r', scan (p ++ r') = ⟨i, .ended r'⟩ := by
  intro n
  induction n with
  | zero =>
    intro x hx i r h
    cases x with
    | nil => simp [scan] at h
    | cons _ _ => simp at hx
  | succ n ih =>
    intro x hx i r h
    cases x with
    | nil => simp [scan] at h
    | cons c rest =>
      rw [scan_cons] at h
      by_cases hc : c = 0
      · simp only [hc, ite_true] at h
        obtain ⟨p, hp, hp'⟩ := ih rest (by simp at hx; omega) i r h
        refine ⟨c :: p, by simp [hp], fun r' => ?_⟩
        rw [List.cons_append, scan_cons]
        simp only [hc, ite_true]
        exact hp' r'
      · by_cases h255 : c = 255
        · simp only [h255, ite_true] at h
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨[c], by simp, fun r' => ?_⟩
          rw [List.singleton_append, scan_cons]
          simp [h255]
        · simp only [hc, h255, ite_false] at h
          cases rest with
          | nil => simp at h
          | cons l data =>
            simp only at h
            by_cases hl : l.toNat ≤ data.length
            · simp only [hl, ite_true] at h
              simp only [ScanResult.mk.injEq] at h
              obtain ⟨hi, hst⟩ := h
              obtain ⟨p, hp, hp'⟩ :=
                ih (data.drop l.toNat) (by simp at hx ⊢; omega) _ r
                  (by rw [← hst])
              refine ⟨c :: l :: (data.take l.toNat ++ p), ?_, fun r' => ?_⟩
              · conv => lhs; rw [← List.take_append_drop l.toNat data]
                simp [hp]
              · have htl : (data.take l.toNat).length = l.toNat := by
                  rw [List.length_take]; omega
                rw [List.cons_append, List.cons_append, scan_cons]
                have hle : l.toNat ≤ (data.take l.toNat ++ p ++ r').length := by
                  simp [List.length_append]; omega
                have hd : (data.take l.toNat ++ p ++ r').drop l.toNat = p ++ r' := by
                  rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
                  simp [htl]
                have ht : (data.take l.toNat ++ p ++ r').take l.toNat = data.take l.toNat := by
                  rw [List.append_assoc, List.take_append_of_le_length (by omega)]
                  simp [htl]
                simp only [hc, h255, ite_false, hle, ite_true, hd, ht, hp' r', ← hi]
            · simp only [hl, ite_false] at h
              simp at h

/-- Two payloads of one length, with the same fixed header and cookie
(the first 240 octets), whose options fields scan to the same options
and both stop at 'end', have the same reading. -/
theorem decode_congr_scan {b b' : Bytes} {i : List (UInt8 × Bytes)} {r r' : Bytes}
    (hlen : b'.length = b.length) (hhd : b'.take 240 = b.take 240)
    (hst : scan (b.drop 240) = ⟨i, .ended r⟩)
    (hst' : scan (b'.drop 240) = ⟨i, .ended r'⟩) :
    decode b' = decode b := by
  have hB : ∀ i, i < 240 → byteAt b' i = byteAt b i := by
    intro i hi
    have h1 : byteAt b' i = byteAt (b'.take 240) i := by
      simp [byteAt, List.getD_eq_getElem?_getD, hi]
    have h2 : byteAt b i = byteAt (b.take 240) i := by
      simp [byteAt, List.getD_eq_getElem?_getD, hi]
    rw [h1, h2, hhd]
  have hS : ∀ off len, off + len ≤ 240 → slice b' off len = slice b off len := by
    intro off len h
    have h1 : slice b' off len = slice (b'.take 240) off len := by
      simp only [slice, List.drop_take]
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : slice b off len = slice (b.take 240) off len := by
      simp only [slice, List.drop_take]
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [h1, h2, hhd]
  have hW : ∀ off, off + 4 ≤ 240 → word32 b' off = word32 b off := by
    intro off h
    simp only [word32, hB off (by omega), hB (off + 1) (by omega), hB (off + 2) (by omega),
      hB (off + 3) (by omega)]
  unfold decode
  simp only [optionsOffset, fileOffset, snameOffset, hlen, hst, hst',
    hB 0 (by omega), hB 1 (by omega), hB 2 (by omega), hB 3 (by omega), hB 8 (by omega),
    hB 9 (by omega), hB 10 (by omega), hB 11 (by omega),
    hW 4 (by omega), hW 12 (by omega), hW 16 (by omega), hW 20 (by omega), hW 24 (by omega),
    hS 236 4 (by omega), hS 108 128 (by omega), hS 44 64 (by omega), hS 28 16 (by omega)]

/- RFC text (verbatim):
RFC 2132 3.2:
  The end option marks the end of valid information in the vendor
  field.  Subsequent octets should be filled with pad options.
-/
/-- `b` with the octets after the options field's 'end' set to pad (0). -/
def padOptions (b : Bytes) : Bytes :=
  match (optScan b).stop with
  | .ended rest => b.take (b.length - rest.length) ++ List.replicate rest.length 0
  | _ => b

theorem padOptions_ended {b rest : Bytes} (h : (optScan b).stop = .ended rest) :
    decode (padOptions b) = decode b ∧ (padOptions b).length = b.length ∧
      (optScan (padOptions b)).stop = .ended (List.replicate rest.length 0) := by
  have hs : scan (b.drop 240) = ⟨(optScan b).insts, .ended rest⟩ := by
    rw [← h]; rfl
  obtain ⟨p, hp, hp'⟩ := scan_ended _ _ (Nat.le_refl _) _ _ hs
  have hge : 240 ≤ b.length := by
    apply Classical.byContradiction
    intro hlt
    rw [List.drop_eq_nil_of_le (by omega)] at hs
    simp [scan] at hs
  have htk : (b.take 240).length = 240 := by simp; omega
  have hb : b = (b.take 240 ++ p) ++ rest := by
    rw [List.append_assoc, ← hp, List.take_append_drop]
  have hq : b.take (b.length - rest.length) = b.take 240 ++ p := by
    have hl : b.length - rest.length = (b.take 240 ++ p).length := by
      have := congrArg List.length hb; simp at this ⊢; omega
    rw [hl]
    calc b.take (b.take 240 ++ p).length
        = (b.take 240 ++ p ++ rest).take (b.take 240 ++ p).length :=
          congrArg (List.take _) hb
      _ = b.take 240 ++ p := by
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have hpad : padOptions b = b.take 240 ++ p ++ List.replicate rest.length 0 := by
    unfold padOptions; rw [h]; simp only [hq]
  have hlen : (padOptions b).length = b.length := by
    rw [hpad]; have := congrArg List.length hb; simp at this ⊢; omega
  have hhd : (padOptions b).take 240 = b.take 240 := by
    rw [hpad, List.append_assoc, List.take_append_of_le_length (by omega)]
    simp [htk]
  have hdr : (padOptions b).drop 240 = p ++ List.replicate rest.length 0 := by
    rw [hpad, List.append_assoc, List.drop_append_of_le_length (by omega)]
    simp [htk]
  have hs' : scan ((padOptions b).drop 240) =
      ⟨(optScan b).insts, .ended (List.replicate rest.length 0)⟩ := by
    rw [hdr, hp']
  refine ⟨decode_congr_scan hlen hhd hs hs', hlen, ?_⟩
  show (scan ((padOptions b).drop 240)).stop = _
  rw [hs']

/-- Padding keeps the reading. -/
theorem padOptions_decode (b : Bytes) : decode (padOptions b) = decode b := by
  cases h : (optScan b).stop with
  | ended rest => exact (padOptions_ended h).1
  | _ => unfold padOptions; rw [h]

theorem padOptions_length (b : Bytes) : (padOptions b).length = b.length := by
  cases h : (optScan b).stop with
  | ended rest => exact (padOptions_ended h).2.1
  | _ => unfold padOptions; rw [h]

/-- A padded payload meets the pad clause. -/
theorem padOptions_pads (b : Bytes) : PadsAfterEnd (padOptions b) := by
  intro r hr
  cases h : (optScan b).stop with
  | ended rest =>
    rw [(padOptions_ended h).2.2] at hr
    cases hr
    simp
  | _ =>
    unfold padOptions at hr; rw [h] at hr; simp only at hr
    rw [h] at hr; cases hr

theorem padOptions_whole (b : Bytes) (c : UInt8) : Whole (padOptions b) c ↔ Whole b c := by
  unfold Whole; rw [padOptions_decode]

theorem padOptions_encodeOk {limit : Nat} {m : Message} {b : Bytes} :
    EncodeOk limit m (padOptions b) ↔ EncodeOk limit m b := by
  unfold EncodeOk Conforms; rw [padOptions_decode, padOptions_length]

theorem padOptions_replyOk {s : ServerSend} {m : Message} {b : Bytes} :
    ReplyOk s m (padOptions b) ↔ ReplyOk s m b := by
  unfold ReplyOk Conforms ServerBytesMust ServerOrderMust InRequestedOrder
  rw [padOptions_decode, padOptions_length]

theorem padOptions_splitsOnlyForced {ok : Bytes → Prop} {peer : Bool} {b : Bytes}
    (h : SplitsOnlyForced ok peer b) : SplitsOnlyForced ok peer (padOptions b) := by
  intro hp c hc ⟨b', hb', hc', hd⟩
  exact h hp c (fun hw => hc ((padOptions_whole b c).2 hw))
    ⟨b', hb', hc', fun d hw => hd d ((padOptions_whole b d).2 hw)⟩

/-- For a set of encodings closed under padding (`EncodeOk`, `ReplyOk`),
one encoding meets the pad and the split clauses at once. -/
theorem exists_padded {ok : Bytes → Prop} (peer : Bool)
    (hpad : ∀ b, ok b → ok (padOptions b)) (h : ∃ b, ok b) :
    ∃ b, ok b ∧ PadsAfterEnd b ∧ SplitsOnlyForced ok peer b := by
  obtain ⟨b, hb, hs⟩ := exists_splitsOnlyForced ok peer h
  exact ⟨padOptions b, hpad b hb, padOptions_pads b, padOptions_splitsOnlyForced hs⟩

/-- RFC 2132 §9.8 can always be met when the byte MUSTs can: a reply
that meets them has an encoding that also meets `ServerOrderMust` (the
requested order when some encoding has it, any one otherwise). -/
theorem exists_replyOk {s : ServerSend} {m : Message}
    (h : ∃ b, Conforms b m ∧ ServerBytesMust s b) : ∃ b, ReplyOk s m b := by
  by_cases hin : ∃ l b', s.req.prl = some l ∧ Conforms b' m ∧ ServerBytesMust s b' ∧
      InRequestedOrder (normalizePrl l) b'
  · obtain ⟨l, b', hl, hc, hbm, hio⟩ := hin
    refine ⟨b', hc, hbm, fun l' hl' hn => ?_⟩
    rw [hl] at hl'
    cases hl'
    exact absurd hio hn
  · obtain ⟨b, hc, hbm⟩ := h
    exact ⟨b, hc, hbm, fun l hl _ ⟨b', hc', hbm', hio⟩ => hin ⟨l, b', hl, hc', hbm', hio⟩⟩

end Dhcp
