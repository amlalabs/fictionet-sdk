/-! Verbatim RFC quotes for `Ip.Spec.HostPaths` (part 1). -/

/- RFC text (verbatim):
RFC 1122 3.3.1.2:
  To efficiently route a series of datagrams to the same
  destination, the source host MUST keep a "route cache" of
  mappings to next-hop gateways.

RFC 1122 3.3.1.3:
  (4)  Next-hop gateway IP address
-/

/- RFC text (verbatim):
RFC 1191 6.3:
  One approach to implementing PMTU aging is to add a timestamp field
  to the routing table entry.  This field is initialized to a
  "reserved" value, indicating that the PMTU has never been changed.
  Whenever the PMTU is decreased in response to a Datagram Too Big
  message, the timestamp is set to the current time.

RFC 1191 3:
  An attempt to
  detect an increase (by sending a datagram larger than the current
  estimate) MUST NOT be done less than 5 minutes after a Datagram Too
  Big message has been received for the given destination, or less than
  1 minute after a previous, successful attempted increase.
-/

/- RFC text (verbatim):
RFC 1122 3.3.1.4:
  The IP layer MUST be able to detect the failure of a "next-
  hop" gateway that is listed in its route cache and to choose
  an alternate gateway (see Section 3.3.1.5).

RFC 1122 3.3.1.4:
  *    Even when it is the only effective way to verify a
       gateway's status, pinging MUST be used only when
       traffic is being sent to the gateway and when there is
       no other positive indication to suggest that the
       gateway is functioning.
-/

/- RFC text (verbatim):
RFC 1191 6.3:
  This field is initialized to a
  "reserved" value, indicating that the PMTU has never been changed.
-/

/- RFC text (verbatim):
  None: this definition states no RFC rule (lookup of a route cache entry, no RFC rule).
-/

/- RFC text (verbatim):
  None: this definition states no RFC rule (lookup of a path entry, no RFC rule).
-/

/- RFC text (verbatim):
  None: this definition reads the local discovery policy for a path.
-/

/- RFC text (verbatim):
RFC 8201 5.2:
  Rather, a node must associate a PMTU value with some local
  representation of a path.  It is left to the implementation to select
  the local representation of a path.

RFC 1191 6.2:
  In general, the IP layer should associate each PMTU value that it has
  learned with a specific path.  A path is identified by a source
  address, a destination address and an IP type-of-service.
-/

/- RFC text (verbatim):
  None: this definition states no RFC rule (lookup of a path's PMTU record under its key, no RFC rule).
-/

/- RFC text (verbatim):
RFC 1191 6.2:
  The PMTU fields in these route
  entries should be initialized to be the MTU of the associated
  first-hop data link, and must never be changed by the PMTU Discovery
  process.

RFC 8201 5.2:
  Initially, the PMTU value for a path is assumed to be the (known) MTU
  of the first-hop link.
-/

/- RFC text (verbatim):
  None: this definition states no RFC rule (whether the family does Path MTU Discovery, a configuration lookup).
-/

/- RFC text (verbatim):
RFC 1122 3.3.1.2:
  When there is no route cache entry for the destination host
  address (and the destination is not on the connected
  network), the IP layer MUST pick a gateway from its list of
  "default" gateways.  The IP layer MUST support multiple
  default gateways.

RFC 4861 5.2:
  Next-hop determination for a given unicast destination operates as
  follows.  The sender performs a longest prefix match against the
  Prefix List to determine whether the packet's destination is on- or
  off-link.  If the destination is on-link, the next-hop address is the
  same as the packet's destination address.  Otherwise, the sender
  selects a router from the Default Router List (following the rules
  described in Section 6.3.6).
-/

/- RFC text (verbatim):
RFC 1191 6.2:
  Until a Datagram Too Big message is received, the
  PMTU associated with the initially-chosen route is presumed to be
  accurate.

RFC 8201 3:
  The basic idea is that a source node initially assumes that
  the PMTU of a path is the (known) MTU of the first hop in the path.
-/

/- RFC text (verbatim):
RFC 1122 3.3.3:
  We designate by EMTU_S ("Effective MTU for sending") the
  maximum IP datagram size that may be sent, for a particular
  combination of IP source and destination addresses and perhaps
  TOS.

RFC 1122 3.3.3:
  If no local fragmentation
  is performed, the value of MMS_S will be:

     MMS_S = EMTU_S - <IP header size>

  and EMTU_S must be less than or equal to the MTU of the
  network interface corresponding to the source address of the
  datagram.

RFC 8201 1:
  Nodes not implementing Path MTU Discovery must use the IPv6 minimum
  link MTU defined in [RFC8200] as the maximum packet size.

RFC 8201 5.4:
  A packetization layer (e.g., TCP) must use the PMTU for the path(s)
  in use by a connection; it should not send segments that would result
  in packets larger than the PMTU, except to probe during PMTU
  Discovery (this probe packet must not be fragmented to the PMTU).
-/

/- RFC text (verbatim):
RFC 1122 3.3.1.5:
  If the failed gateway is not the current default, the IP
  layer can immediately switch to a default gateway.  If it is
  the current default that failed, the IP layer MUST select a
  different default gateway (assuming more than one default is
  known) for the failed route and for establishing new routes.
-/

/- RFC text (verbatim):
RFC 1122 3.3.1:
  The IP layer chooses the correct next hop for each datagram it
  sends.  If the destination is on a connected network, the
  datagram is sent directly to the destination host; otherwise,
  it has to be routed to a gateway on a connected network.

RFC 1122 3.3.1.1:
  (c)  If not, then the destination is accessible only through
       a gateway.  Selection of a gateway is described below
       (3.3.1.2).

RFC 1122 3.3.1.1:
  The host IP layer MUST operate correctly in a minimal
  network environment, and in particular, when there are no
  gateways.  For example, if the IP layer of a host insists on
  finding at least one gateway to initialize, the host will be
  unable to operate on a single isolated broadcast net.

RFC 1122 3.3.1.2:
  (a)  If the route cache contains no information for a
       particular destination, the host chooses a "default"
       gateway and sends the datagram to it.  It also builds a
       corresponding Route Cache entry.

RFC 1122 3.3.1.2:
  When there is no route cache entry for the destination host
  address (and the destination is not on the connected
  network), the IP layer MUST pick a gateway from its list of
  "default" gateways.  The IP layer MUST support multiple
  default gateways.

RFC 1122 3.3.1.4:
  The IP layer MUST be able to detect the failure of a "next-
  hop" gateway that is listed in its route cache and to choose
  an alternate gateway (see Section 3.3.1.5).

RFC 1122 3.3.1.5:
  If the failed gateway is not the current default, the IP
  layer can immediately switch to a default gateway.  If it is
  the current default that failed, the IP layer MUST select a
  different default gateway (assuming more than one default is
  known) for the failed route and for establishing new routes.

RFC 4861 5.2:
  Next-hop determination for a given unicast destination operates as
  follows.  The sender performs a longest prefix match against the
  Prefix List to determine whether the packet's destination is on- or
  off-link.  If the destination is on-link, the next-hop address is the
  same as the packet's destination address.  Otherwise, the sender
  selects a router from the Default Router List (following the rules
  described in Section 6.3.6).
-/

/- RFC text (verbatim):
RFC 1122 3.3.6:
  When a host sends a datagram to a link-layer broadcast address,
  the IP destination address MUST be a legal IP broadcast or IP
  multicast address.
-/

/- RFC text (verbatim):
RFC 1122 3.3.1.2:
  (a)  If the route cache contains no information for a
       particular destination, the host chooses a "default"
       gateway and sends the datagram to it.  It also builds a
       corresponding Route Cache entry.

RFC 1122 3.3.1.5:
  If it is
  the current default that failed, the IP layer MUST select a
  different default gateway (assuming more than one default is
  known) for the failed route and for establishing new routes.

RFC 1122 3.3.1.3:
  A route cache entry may also include control
  information used to choose an entry for replacement.
-/

/- RFC text (verbatim):
RFC 1122 3.2.2.2:
  A Redirect message SHOULD be silently discarded if the new
  gateway address it specifies is not on the same connected
  (sub-) net through which the Redirect arrived [INTRO:2,
  Appendix A], or if the source of the Redirect is not the
  current first-hop gateway for the specified destination (see
  Section 3.3.1).
-/

/- RFC text (verbatim):
RFC 1122 3.3.1.2:
  (c)  When it receives a Redirect, the host updates the
       next-hop gateway in the appropriate route cache entry,
       so later datagrams to the same destination will go
       directly to the best gateway.

RFC 1122 3.3.1.2:
  Since the subnet mask appropriate to the destination address
  is generally not known, a Network Redirect message SHOULD be
  treated identically to a Host Redirect message; i.e., the
  cache entry for the destination host (only) would be updated
  (or created, if an entry for that host did not exist) for
  the new gateway.

RFC 1122 3.3.1.4:
  o    An ICMP Redirect message from a particular gateway
       should be used as positive advice about that gateway.
-/

/- RFC text (verbatim):
RFC 1122 3.2.2.2:
  A host receiving a Redirect message MUST update its routing
  information accordingly.  Every host MUST be prepared to
  accept both Host and Network Redirects and to process them
  as described in Section 3.3.1.2 below.

RFC 1122 3.2.2.2:
  A Redirect message SHOULD be silently discarded if the new
  gateway address it specifies is not on the same connected
  (sub-) net through which the Redirect arrived [INTRO:2,
  Appendix A], or if the source of the Redirect is not the
  current first-hop gateway for the specified destination (see
  Section 3.3.1).
-/

/- RFC text (verbatim):
RFC 1122 3.2.2.2:
  A Redirect message SHOULD be silently discarded if the new
  gateway address it specifies is not on the same connected
  (sub-) net through which the Redirect arrived [INTRO:2,
  Appendix A], or if the source of the Redirect is not the
  current first-hop gateway for the specified destination (see
  Section 3.3.1).
-/

/- RFC text (verbatim):
RFC 1122 3.4:
  *    Advice on Delivery Success

            ADVISE_DELIVPROB(sense, local, remote, TOS)

       Here the parameter sense is a 1-bit flag indicating whether
       positive or negative advice is being given; see the
       discussion in Section 3.3.1.4. The other parameters were
       defined earlier.
-/

/- RFC text (verbatim):
RFC 1122 3.3.1.4:
  *    To avoid pinging, the layers above and/or below the
       Internet layer SHOULD be able to give "advice" on the
       status of route cache entries when either positive
       (gateway OK) or negative (gateway dead) information is
       available.

RFC 1122 3.3.1.4:
  The IP layer MUST be able to detect the failure of a "next-
  hop" gateway that is listed in its route cache and to choose
  an alternate gateway (see Section 3.3.1.5).
-/

/- RFC text (verbatim):
RFC 1122 3.4:
  *    Advice on Delivery Success

            ADVISE_DELIVPROB(sense, local, remote, TOS)

       Here the parameter sense is a 1-bit flag indicating whether
       positive or negative advice is being given; see the
       discussion in Section 3.3.1.4. The other parameters were
       defined earlier.

RFC 1122 3.3.1.4:
  *    To avoid pinging, the layers above and/or below the
       Internet layer SHOULD be able to give "advice" on the
       status of route cache entries when either positive
       (gateway OK) or negative (gateway dead) information is
       available.
-/

/- RFC text (verbatim):
RFC 1122 3.3.1.4:
  o    Link-layer information that reliably detects and
       reports host failures (e.g., ARPANET Destination
       Dead messages) should be used as negative advice.

  o    Failure to ARP or to re-validate ARP mappings may
       be used as negative advice for the corresponding
       IP address.
-/

/- RFC text (verbatim):
RFC 1122 3.3.1.4:
  *    Active probes such as "pinging" (i.e., using an ICMP
       Echo Request/Reply exchange) are expensive and scale
       poorly.  In particular, hosts MUST NOT actively check
       the status of a first-hop gateway by simply pinging the
       gateway continuously.

  *    Even when it is the only effective way to verify a
       gateway's status, pinging MUST be used only when
       traffic is being sent to the gateway and when there is
       no other positive indication to suggest that the
       gateway is functioning.
-/

/- RFC text (verbatim):
RFC 1122 3.2.2.1:
  A Destination Unreachable message that is received with code
  0 (Net), 1 (Host), or 5 (Bad Source Route) may result from a
  routing transient and MUST therefore be interpreted as only
  a hint, not proof, that the specified destination is
  unreachable [IP:11].  For example, it MUST NOT be used as
  proof of a dead gateway (see Section 3.3.1).

RFC 1122 3.2.2.1:
  A Destination Unreachable message that is received MUST be
  reported to the transport layer.  The transport layer SHOULD
  use the information appropriately; for example, see Sections
  4.1.3.3, 4.2.3.9, and 4.2.4 below.
-/

/- RFC text (verbatim):
RFC 1191 3:
  An attempt to
  detect an increase (by sending a datagram larger than the current
  estimate) MUST NOT be done less than 5 minutes after a Datagram Too
  Big message has been received for the given destination, or less than
  1 minute after a previous, successful attempted increase.
-/

/- RFC text (verbatim):
RFC 1191 3:
  Hosts MAY detect increases in Path MTU, but because
  doing so requires sending datagrams larger than the current estimated
  PMTU, and because the likelihood is that the PMTU will not have
  increased, this MUST be done at infrequent intervals.  An attempt to
  detect an increase (by sending a datagram larger than the current
  estimate) MUST NOT be done less than 5 minutes after a Datagram Too
  Big message has been received for the given destination, or less than
  1 minute after a previous, successful attempted increase.

RFC 8201 4:
  Nodes may detect increases in PMTU, but because doing so requires
  sending packets larger than the current estimated PMTU, and because
  the likelihood is that the PMTU will not have increased, this must be
  done at infrequent intervals.  An attempt to detect an increase (by
  sending a packet larger than the current estimate) must not be done
  less than 5 minutes after a Packet Too Big message has been received
  for the given path.
-/

/- RFC text (verbatim):
  None: this definition states no RFC rule (one path's record replaced, everything else kept).
-/

/- RFC text (verbatim):
RFC 1191 3:
  When a host receives a Datagram Too Big message, it MUST reduce its
  estimate of the PMTU for the relevant path, based on the value of the
  Next-Hop MTU field in the message (see section 4).

RFC 1191 3:
  Hosts MUST be able to deal with Datagram Too Big messages that do not
  include the next-hop MTU, since it is not feasible to upgrade all the
  routers in the Internet in any finite time.  A Datagram Too Big
  message from an unmodified router can be recognized by the presence
  of a zero in the (newly-defined) Next-Hop MTU field.

RFC 1191 6.2:
  When a Datagram Too Big message is received, the ICMP layer
  determines a new estimate for the Path MTU (either from a non-zero
  Next-Hop MTU value in the packet, or using the method described in
  section 5).

RFC 1191 6.3:
  Whenever the PMTU is decreased in response to a Datagram Too Big
  message, the timestamp is set to the current time.
-/

/- RFC text (verbatim):
RFC 8201 4:
  If a node receives a Packet Too Big message reporting a next-hop MTU
  that is less than the IPv6 minimum link MTU, it must discard it.  A
  node must not reduce its estimate of the Path MTU below the IPv6
  minimum link MTU on receipt of a Packet Too Big message.

RFC 8201 4:
  When a node receives a Packet Too Big message, it must reduce its
  estimate of the PMTU for the relevant path, based on the value of the
  MTU field in the message.

RFC 8201 4:
  Nodes should appropriately validate the payload of ICMPv6 PTB
  messages to ensure these are received in response to transmitted
  traffic (i.e., a reported error condition that corresponds to an IPv6
  packet actually sent by the application) per [ICMPv6].

RFC 8201 5.2:
  The node then uses the value in the MTU field in the Packet Too Big
  message as a tentative PMTU value or the IPv6 minimum link MTU if
  that is larger, and compares the tentative PMTU to the existing PMTU.
  If the tentative PMTU is less than the existing PMTU estimate, the
  tentative PMTU replaces the existing PMTU as the PMTU value for the
  path.
-/

/- RFC text (verbatim):
RFC 1191 6.3:
  No
  such mechanism exists for realizing that a stale PMTU value is too
  small, so an implementation should "age" cached values.  When a PMTU
  value has not been decreased for a while (on the order of 10
  minutes), the PMTU estimate should be set to the first-hop data-link
  MTU, and the packetization layers should be notified of the change.
  This will cause the complete PMTU Discovery process to take place
  again.

RFC 8201 5.3:
  No such mechanism exists for realizing that a stale PMTU value is too
  small, so an implementation should "age" cached values.  When a PMTU
  value has not been decreased for a while (on the order of 10
  minutes), it should probe to find if a larger PMTU is supported.

RFC 1191 3:
  An attempt to
  detect an increase (by sending a datagram larger than the current
  estimate) MUST NOT be done less than 5 minutes after a Datagram Too
  Big message has been received for the given destination, or less than
  1 minute after a previous, successful attempted increase.
-/

/- RFC text (verbatim):
RFC 1191 6.3:
  PMTU estimates may disappear from the routing table if the per-host
  routes are removed; this can happen in response to an ICMP Redirect
  message, or because certain routing-table daemons delete old routes
  after several minutes.
-/

/- RFC text (verbatim):
RFC 1122 3.4:
  *    Send Datagram

            SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt
                 => result )

       where the parameters are defined in RFC-791.  Passing an Id
       parameter is optional; see Section 3.2.1.5.
-/

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  There MUST be a means for the transport layer to specify IP
  options to be included in transmitted IP datagrams (see
  Section 3.4).
-/

/- RFC text (verbatim):
RFC 1122 3.2.1.6:
  The IP layer MUST provide a means for the transport layer to
  set the TOS field of every datagram that is sent; the
  default is all zero bits.

RFC 1122 3.2.1.7:
  The IP layer MUST provide a means for the transport layer to
  set the TTL field of every datagram that is sent.  When a
  fixed TTL value is used, it MUST be configurable.

RFC 1122 3.2.1.8:
  There MUST be a means for the transport layer to specify IP
  options to be included in transmitted IP datagrams (see
  Section 3.4).

RFC 1122 3.4:
  The interface between the IP layer and the transport layer MUST
  provide full access to all the mechanisms of the IP layer,
  including options, Type-of-Service, and Time-to-Live.

RFC 1191 6.1:
  The packetization layers must still be able to respond to
  changes in the Path MTU, by changing the size of the datagrams they
  send, and must also be able to specify that datagrams are sent with
  the DF bit set.
-/
