module
public import DhcpProtoSpec
@[expose] public section

/-!
# DHCP as deployed servers and clients send it: the Observed layer

Real DHCPv4 implementations depart from a few RFC requirements, and a peer
that talks to them meets what they send. This file names each departure as
a `Relaxation` and states the protocol spec's sender rules again with
exactly the named clauses weakened. The protocol spec keeps every rule as
the RFC writes it and does not import this file. Each relaxation cites the RFC sentence it relaxes and the
implementations seen doing it; `OBSERVED.md` holds the versions and the
captured sessions.

A relaxed clause is `Relaxed allowed r rfc seen`: the RFC clause `rfc`, or
the observed behavior `seen` when `r` is allowed. The one relaxed
addressing condition is stated on `ReplyDestOk` itself
(`ReplyDestObserved`). With no relaxation
allowed each relation here is the protocol spec's relation
(`clientSendObserved_nil`, `serverSendObserved_nil`,
`replyDestObserved_nil`), and allowing more relaxations accepts more
(`clientSendObserved_mono`, `serverSendObserved_mono`,
`replyDestObserved_mono`).
-/

namespace Dhcp.Observed
open Dhcp

/- RFC text (verbatim):
RFC 6842 3:
  If the 'client identifier' option is present in a message received
  from a client, the server MUST return the 'client identifier' option,
  unaltered, in its response message.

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
-/
/-- A named departure from RFC 2131 or RFC 6842 seen in deployed
implementations. -/
inductive Relaxation where
  /-- RFC 6842 §3: "If the 'client identifier' option is present in a
  message received from a client, the server MUST return the 'client
  identifier' option, unaltered, in its response message." Relaxed: the
  reply may leave option 61 out. A reply that carries it still carries it
  unaltered. dnsmasq 2.91, ISC dhcpd 4.4.3-P1, BusyBox udhcpd 1.36.1 and
  1.37.0.git. -/
  | clientIdNotEchoed
  /-- RFC 2131 §4.3.1 Table 3: 'secs' is 0 in DHCPOFFER, DHCPACK and
  DHCPNAK. Relaxed: the reply may copy the request's 'secs'. dnsmasq 2.91,
  ISC dhcpd 4.4.3-P1. -/
  | secsCopied
  /-- RFC 2131 Table 3: a DHCPNAK's 'flags' are the client DHCPREQUEST's;
  §4.3.2 forces the BROADCAST bit only on a relayed INIT-REBOOT NAK.
  Relaxed: a DHCPNAK may set the BROADCAST bit. dnsmasq 2.91, ISC dhcpd
  4.4.3-P1. -/
  | nakBroadcastFlag
  /-- RFC 2131 §4.1: with BROADCAST clear, 'giaddr' and 'ciaddr' zero, the
  server "unicasts DHCPOFFER and DHCPACK messages to the client's hardware
  address and 'yiaddr' address", and "If unicasting is not possible, the
  message MAY be sent as an IP broadcast". Relaxed: the broadcast fallback
  is taken although unicast is possible. BusyBox udhcpd 1.36.1. -/
  | broadcastWhenUnicastPossible
  /-- RFC 2131 §3.1 step 3: the selecting DHCPREQUEST "MUST use the same
  value in the DHCP message header's 'secs' field ... as the original
  DHCPDISCOVER message". Relaxed: its 'secs' may differ. dhcpcd 10.0.6,
  BusyBox udhcpc 1.36.1. -/
  | requestSecsDiffers
  /-- RFC 2131 §4.4.1 Table 5: 'secs' is 0 in DHCPDECLINE and DHCPRELEASE.
  Relaxed: it may be any value. BusyBox udhcpc 1.36.1. -/
  | releaseDeclineSecs
  deriving DecidableEq, Repr

/- RFC text (verbatim):
  None: this definition states no RFC rule (list of the named relaxations).
-/
/-- Every relaxation. -/
def Relaxation.all : List Relaxation :=
  [.clientIdNotEchoed, .secsCopied, .nakBroadcastFlag, .broadcastWhenUnicastPossible,
   .requestSecsDiffers, .releaseDeclineSecs]

theorem Relaxation.mem_all (r : Relaxation) : r ∈ Relaxation.all := by
  cases r <;> decide

/- RFC text (verbatim):
  None: this definition states no RFC rule (combinator of an RFC clause and an observed behavior).
-/
/-- The RFC clause `rfc`, or the observed behavior `seen` when `r` is
allowed. -/
def Relaxed (allowed : List Relaxation) (r : Relaxation) (rfc seen : Prop) : Prop :=
  rfc ∨ (r ∈ allowed ∧ seen)

instance (allowed : List Relaxation) (r : Relaxation) (rfc seen : Prop)
    [Decidable rfc] [Decidable seen] : Decidable (Relaxed allowed r rfc seen) :=
  inferInstanceAs (Decidable (rfc ∨ (r ∈ allowed ∧ seen)))

@[simp] theorem relaxed_nil (r : Relaxation) (rfc seen : Prop) :
    Relaxed [] r rfc seen ↔ rfc := by
  simp [Relaxed]

theorem Relaxed.mono {a b : List Relaxation} (hab : ∀ x, x ∈ a → x ∈ b)
    {r : Relaxation} {rfc seen : Prop} : Relaxed a r rfc seen → Relaxed b r rfc seen
  | .inl h => .inl h
  | .inr ⟨hr, hs⟩ => .inr ⟨hab r hr, hs⟩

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
/-- `Dhcp.ClientSendMust` with 'secs' in the selecting DHCPREQUEST relaxed by
`requestSecsDiffers` and 'secs' in DHCPDECLINE and DHCPRELEASE relaxed by
`releaseDeclineSecs`. -/
def ClientSendObserved (allowed : List Relaxation) (htype : UInt8) (hw : Bytes)
    (s : ClientSend) (m : Message) : Prop :=
  m.op = .bootRequest ∧
  m.htype = htype ∧ m.hlen.toNat = hw.length ∧ m.hwAddr = hw ∧
  m.hops = 0 ∧
  m.yiaddr = 0 ∧ m.siaddr = 0 ∧ m.giaddr = 0 ∧
  m.reservedFlags = 0 ∧
  m.ciaddr = s.ciaddr ∧
  m.msgType = some s.type ∧
  (∀ c, (clientOptionRule s c).mustHold (m.has c)) ∧
  (match s with
   | .requestSelecting offer secs _ retry =>
     m.serverId = offer.serverId ∧ m.serverId.isSome ∧
     m.requestedIp = some offer.yiaddr ∧ (retry = false → m.xid = offer.xid) ∧
     Relaxed allowed .requestSecsDiffers (m.secs = secs) True
   | .requestInitReboot a => m.requestedIp = some a
   | .decline a srv =>
     m.requestedIp = some a ∧ m.serverId = some srv ∧
     Relaxed allowed .releaseDeclineSecs (m.secs = 0) True ∧ m.broadcast = false
   | .release _ srv =>
     m.serverId = some srv ∧ Relaxed allowed .releaseDeclineSecs (m.secs = 0) True ∧
     m.broadcast = false
   | _ => True)

theorem clientSendObserved_nil (htype : UInt8) (hw : Bytes) (s : ClientSend) (m : Message) :
    ClientSendObserved [] htype hw s m ↔ ClientSendMust htype hw s m := by
  cases s <;> simp only [ClientSendObserved, ClientSendMust, relaxed_nil]

theorem clientSendObserved_mono {a b : List Relaxation} (hab : ∀ x, x ∈ a → x ∈ b)
    {htype : UInt8} {hw : Bytes} {s : ClientSend} {m : Message}
    (h : ClientSendObserved a htype hw s m) : ClientSendObserved b htype hw s m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  cases s with
  | requestSelecting =>
    obtain ⟨q1, q2, q3, q4, q5⟩ := h13
    exact ⟨q1, q2, q3, q4, q5.mono hab⟩
  | decline =>
    obtain ⟨q1, q2, q3, q4⟩ := h13
    exact ⟨q1, q2, q3.mono hab, q4⟩
  | release =>
    obtain ⟨q1, q2, q3⟩ := h13
    exact ⟨q1, q2.mono hab, q3⟩
  | _ => exact h13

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

  Option                    DHCPOFFER    DHCPACK            DHCPNAK
  ------                    ---------    -------            -------
  Requested IP address      MUST NOT     MUST NOT           MUST NOT
  IP address lease time     MUST         MUST (DHCPREQUEST) MUST NOT
                                         MUST NOT (DHCPINFORM)
  Use 'file'/'sname' fields MAY          MAY                MUST NOT
  DHCP message type         DHCPOFFER    DHCPACK            DHCPNAK
  Parameter request list    MUST NOT     MUST NOT           MUST NOT
  Message                   SHOULD       SHOULD             SHOULD
  Client identifier         MUST NOT     MUST NOT           MAY
  Vendor class identifier   MAY          MAY                MAY
  Server identifier         MUST         MUST               MUST
  Maximum message size      MUST NOT     MUST NOT           MUST NOT
  All others                MAY          MAY                MUST NOT

RFC 6842 3:
  If the 'client identifier' option is present in a message received
  from a client, the server MUST return the 'client identifier' option,
  unaltered, in its response message.
-/
/-- `Dhcp.ServerSendMust` with 'secs' relaxed by `secsCopied`, the BROADCAST
bit of a DHCPNAK relaxed by `nakBroadcastFlag`, and the client identifier
rules of RFC 6842 §3 (its option rule and its echo) relaxed by
`clientIdNotEchoed`. -/
def ServerSendObserved (allowed : List Relaxation) (self : IPv4 → Prop)
    (s : ServerSend) (m : Message) : Prop :=
  let req := s.req
  req.msgType = some s.reqType ∧
  m.op = .bootReply ∧
  m.htype = req.htype ∧ m.hlen = req.hlen ∧
  m.hops = 0 ∧ m.xid = req.xid ∧
  Relaxed allowed .secsCopied (m.secs = 0) (m.secs = req.secs) ∧
  (match s with
   | .offer _ => m.ciaddr = 0
   | .ackRequest _ | .ackInform _ => m.ciaddr = req.ciaddr ∨ m.ciaddr = 0
   | .nak _ => m.ciaddr = 0) ∧
  (match s with
   | .nak _ => m.yiaddr = 0 ∧ m.siaddr = 0
   | .ackRequest _ => req.requestAddr = some m.yiaddr
   | _ => True) ∧
  m.reservedFlags = req.reservedFlags ∧
  Relaxed allowed .nakBroadcastFlag
    (if (match s with | .nak _ => true | _ => false) && req.giaddr != 0 && req.isInitRebootRequest
     then m.broadcast = true
     else m.broadcast = req.broadcast)
    (s.type = .nak ∧ m.broadcast = true) ∧
  m.giaddr = req.giaddr ∧ m.chaddr = req.chaddr ∧
  m.msgType = some s.type ∧
  (∀ c, Relaxed allowed .clientIdNotEchoed ((serverOptionRule s c).mustHold (m.has c))
    (c = 61 ∧ m.has 61 = false)) ∧
  (∀ id, req.opts 61 = some id →
    Relaxed allowed .clientIdNotEchoed (m.opts 61 = some id) (m.has 61 = false)) ∧
  (∃ a, m.serverId = some a ∧ self a) ∧
  (match s with
   | .offer _ | .ackRequest _ => (m.durationOpt 51).isSome
   | _ => True)

theorem serverSendObserved_nil (self : IPv4 → Prop) (s : ServerSend) (m : Message) :
    ServerSendObserved [] self s m ↔ ServerSendMust self s m := by
  cases s <;> simp only [ServerSendObserved, ServerSendMust, relaxed_nil]

theorem serverSendObserved_mono {a b : List Relaxation} (hab : ∀ x, x ∈ a → x ∈ b)
    {self : IPv4 → Prop} {s : ServerSend} {m : Message}
    (h : ServerSendObserved a self s m) : ServerSendObserved b self s m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7.mono hab, h8, h9, h10, h11.mono hab, h12, h13, h14,
    fun c => (h15 c).mono hab, fun id hid => (h16 id hid).mono hab, h17, h18⟩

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
/-- `Dhcp.ReplyDestOk` with the condition of the broadcast fallback for
DHCPOFFER and DHCPACK ("If unicasting is not possible") relaxed by
`broadcastWhenUnicastPossible`. That condition is the only use of
`canUnicast` in `ReplyDestOk`, so the relaxed relation is `ReplyDestOk`
with unicast taken as impossible: the fallback becomes available and every
other clause stays as it is. -/
def ReplyDestObserved (allowed : List Relaxation) (canUnicast : IPv4 → Bytes → Bool)
    (s : ServerSend) (reply : Message) (d : Dest) : Prop :=
  ReplyDestOk canUnicast s reply d ∨
    (.broadcastWhenUnicastPossible ∈ allowed ∧ ReplyDestOk (fun _ _ => false) s reply d)

theorem replyDestObserved_nil (canUnicast : IPv4 → Bytes → Bool) (s : ServerSend)
    (reply : Message) (d : Dest) :
    ReplyDestObserved [] canUnicast s reply d ↔ ReplyDestOk canUnicast s reply d := by
  simp [ReplyDestObserved]

theorem replyDestObserved_mono {a b : List Relaxation} (hab : ∀ x, x ∈ a → x ∈ b)
    {canUnicast : IPv4 → Bytes → Bool} {s : ServerSend} {reply : Message} {d : Dest} :
    ReplyDestObserved a canUnicast s reply d → ReplyDestObserved b canUnicast s reply d
  | .inl h => .inl h
  | .inr ⟨hr, h⟩ => .inr ⟨hab _ hr, h⟩

end Dhcp.Observed
