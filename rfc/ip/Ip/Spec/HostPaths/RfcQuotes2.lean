/-! Verbatim RFC quotes for `Ip.Spec.HostPaths` (part 2). -/

/- RFC text (verbatim):
RFC 6864 4.1:
  >> All devices that examine IPv4 headers MUST ignore the IPv4 ID
     field of atomic datagrams.

RFC 6864 4.1:
  >> Originating sources MAY set the IPv4 ID field of atomic datagrams
     to any value.

RFC 1122 3.3.6:
  When a host sends a datagram to a link-layer broadcast address,
  the IP destination address MUST be a legal IP broadcast or IP
  multicast address.
-/

/- RFC text (verbatim):
RFC 1191 3.1:
  A host doing PMTU Discovery must obey the rule that it not send IP
  datagrams larger than 576 octets unless it has permission from the
  receiver.
-/

/- RFC text (verbatim):
RFC 1122 3.4:
  *    Send Datagram

            SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt
                 => result )
-/

/- RFC text (verbatim):
RFC 791 3.3:
      result = response
        OK = datagram sent ok
        Error = error in arguments or local network error
-/

/- RFC text (verbatim):
RFC 1122 3.3.3:
  Optionally, the IP layer MAY implement a mechanism to fragment
  outgoing datagrams intentionally.

RFC 1122 3.3.3:
  A host that does not implement local fragmentation MUST ensure
  that the transport layer (for TCP) or the application layer
  (for UDP) obtains MMS_S from the IP layer and does not send a
  datagram exceeding MMS_S in size.

RFC 1191 3:
  We do require that after receiving a Datagram Too Big message, a host
  MUST attempt to avoid eliciting more such messages in the near
  future.  The host may either reduce the size of the datagrams it is
  sending along the path, or cease setting the Don't Fragment bit in
  the headers of those datagrams.

RFC 1191 3:
  An attempt to
  detect an increase (by sending a datagram larger than the current
  estimate) MUST NOT be done less than 5 minutes after a Datagram Too
  Big message has been received for the given destination, or less than
  1 minute after a previous, successful attempted increase.

RFC 791 3.2:
  If the Don't Fragment flag (DF) bit is set, then internet
  fragmentation of this datagram is NOT permitted, although it may be
  discarded.
-/

/- RFC text (verbatim):
RFC 1122 2.4:
  The packet send interface between the IP and link layers MUST
  include the 5-bit TOS field (see Section 3.2.1.6).

RFC 791 3.2:
  The maximum sized datagram that can be transmitted through the
  next network is called the maximum transmission unit (MTU).

  If the total length is less than or equal the maximum transmission
  unit then submit this datagram to the next step in datagram
  processing; otherwise cut the datagram into two fragments, the
  first fragment being the maximum size, and the second fragment
  being the rest of the datagram.
-/

/- RFC text (verbatim):
RFC 791 3.3:
  SEND (src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt => result)

    where:

      src = source address
      dst = destination address
      prot = protocol
      TOS = type of service
      TTL = time to live
      BufPTR = buffer pointer
      len = length of buffer
      Id  = Identifier
      DF = Don't Fragment
      opt = option data
      result = response
        OK = datagram sent ok
        Error = error in arguments or local network error
-/

/- RFC text (verbatim):
RFC 8201 1:
  Nodes not implementing Path MTU Discovery must use the IPv6 minimum
  link MTU defined in [RFC8200] as the maximum packet size.

RFC 8201 5.4:
  A packetization layer (e.g., TCP) must use the PMTU for the path(s)
  in use by a connection; it should not send segments that would result
  in packets larger than the PMTU, except to probe during PMTU
  Discovery (this probe packet must not be fragmented to the PMTU).

RFC 8201 4:
  An attempt to detect an increase (by
  sending a packet larger than the current estimate) must not be done
  less than 5 minutes after a Packet Too Big message has been received
  for the given path.
-/

/- RFC text (verbatim):
RFC 1122 2.4:
  The packet send interface between the IP and link layers MUST
  include the 5-bit TOS field (see Section 3.2.1.6).

RFC 8200 7:
  The 8-bit Traffic Class field in the IPv6 header is used by the
  network for traffic management.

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
RFC 8200 4.5:
  The Fragment header is used by an IPv6 source to send a packet larger
  than would fit in the path MTU to its destination.  (Note: unlike
  IPv4, fragmentation in IPv6 is performed only by source nodes, not by
  routers along a packet's delivery path -- see Section 5.)

RFC 3542 11.2:
  In order to provide for easy porting of existing UDP and raw socket
  applications IPv6 implementations will, when originating packets,
  automatically insert a fragment header in the packet if the packet is
  too big for the path MTU.

RFC 3542 11.2:
  This specification defines a mechanism to turn off the automatic
  inserting of a fragment header for UDP and raw sockets.

RFC 3542 11.2:
  When the data size is larger than the MTU of the outgoing interface,
  the packet will be discarded.

RFC 791 3.3:
      result = response
        OK = datagram sent ok
        Error = error in arguments or local network error
-/

/- RFC text (verbatim):
RFC 4291 2.5.2:
  The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
  must never be assigned to any node.  It indicates the absence of an
  address.  One example of its use is in the Source Address field of
  any IPv6 packets sent by an initializing host before it has learned
  its own address.

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.

RFC 4291 2.7:
  Multicast addresses must not be used as source addresses in IPv6
  packets or appear in any Routing header.

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.

RFC 8200 4:
  In IPv6, optional internet-layer information is encoded in separate
  headers that may be placed between the IPv6 header and the upper-
  layer header in a packet.
-/

/- RFC text (verbatim):
RFC 4862 5.4.2:
  The solicitation's Target Address is set to the address being checked,
  the IP source is set to the unspecified address, and the IP
  destination is set to the solicited-node multicast address of the
  target address.

RFC 4861 6.3.7:
  The IP source address is set to either one of the
  interface's unicast addresses or the unspecified address.

RFC 4861 4.1:
  Destination Address
                 Typically the all-routers multicast address.

RFC 4861 4.1:
  Hop Limit      255
-/

/- RFC text (verbatim):
RFC 6980 5:
  Nodes MUST NOT employ IPv6 fragmentation for sending any of the
  following Neighbor Discovery and SEcure Neighbor Discovery messages:

  o  Neighbor Solicitation

  o  Neighbor Advertisement

  o  Router Solicitation

  o  Router Advertisement

  o  Redirect

  o  Certification Path Solicitation
-/

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a mechanism by which the transport layer can
  learn MMS_R, the maximum message size that can be received and
  reassembled in an IP datagram (see GET_MAXSIZES calls in
  Section 3.4).  If EMTU_R is not indefinite, then the value of
  MMS_R is given by:

     MMS_R = EMTU_R - 20

  since 20 is the minimum size of an IP header.

RFC 1122 3.3.3:
  A host MUST implement a mechanism to allow the transport layer
  to learn MMS_S, the maximum transport-layer message size that
  may be sent for a given {source, destination, TOS} triplet (see
  GET_MAXSIZES call in Section 3.4).  If no local fragmentation
  is performed, the value of MMS_S will be:

     MMS_S = EMTU_S - <IP header size>

  and EMTU_S must be less than or equal to the MTU of the
  network interface corresponding to the source address of the
  datagram.

RFC 1122 3.4:
  *    Find Maximum Datagram Sizes

            GET_MAXSIZES(local, remote, TOS) -> MMS_R, MMS_S

            MMS_R = maximum receive transport-message size.
            MMS_S = maximum send transport-message size.
           (local, remote, TOS defined above)

       See Sections 3.3.2 and 3.3.3.

RFC 1191 6.1:
  To support this layering, packetization layers require an extension
  of the IP service interface defined in [1]:

     A way to learn of changes in the value of MMS_S, the "maximum
     send transport-message size", which is derived from the Path
     MTU by subtracting the minimum IP header size.
-/
