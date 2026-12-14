/-! Verbatim RFC quotes extracted from `Link/Spec/HostRules.lean`. -/

/-
# Link layer: station rules from the standards

Written from the standards' text alone, with no reference to any
implementation. `LinkProtoSpec` states the wire: frames, packets, message
validity and what a sender may put in the fields. This file states the
rules the standards give over a station's own tables and lifetimes: RFC
826's translation table, the on-link and routing effects of a received
Neighbor Discovery message, address lifetimes, which next hops address
resolution may run on, which received packets are authenticated, and what
a disabled interface does. Names are relative to `Link`.

| Standard section | MUST or MUST NOT obligation | Definition |
| --- | --- | --- |
| RFC 826, Packet Generation | A missing translation produces a broadcast request with the station's source fields and target protocol address | `Arp.IsRequest`, `Arp.Resolves`, `Arp.EthRequestEncodes` |
| RFC 826, Packet Reception | Check supported spaces; merge before target and opcode tests; add targeted sender (an add the receiver may decline); swap fields and unicast replies | `Arp.receive`, `Arp.Receives`, `Arp.EthReplyEncodes` |
| RFC 4861 4.6.2, 6.3.4 | L clear conveys no off-link conclusion and preserves prior on-link status; L set installs, refreshes or removes | `Nd.onLinkUpdate`, `Nd.OnLinkEffects`, `Nd.ReceivesWithOnLink` |
| RFC 4861 9 | Absent options cause no update; options are processed independently, in any order | `Nd.OnLinkEffects`, `Nd.ReceivesWithOnLink` |
| RFC 4861 8.2 | Routers preserve routing tables on Redirect receipt | `Nd.ReceivesWithRoutes` |
| RFC 4861 5.2 | On-link prefix matching | `Nd.matchesPrefix` |
| RFC 4861 4.6.2, 6.3.5; RFC 4862 5.5.3 | Lifetimes in seconds, infinity never expiring; a lifetime ends at its deadline | `Nd.Expiry`, `Nd.expiration`, `Nd.alive`, `Nd.remaining` |
| RFC 4862 5.5.3 c) | A prefix whose preferred lifetime exceeds its valid lifetime is ignored | `Nd.lifetimeLe` |
| RFC 4862 5.5.3 e) | The two-hour rule for the valid lifetime of an autoconfigured address, with the authenticated exception | `Nd.updatedValid` |
| RFC 4861 7.2.2; RFC 4291 2.5.2 | Address resolution is never performed on a multicast address, and the unspecified address is no neighbor's | `Nd.unspecified`, `Nd.resolvableHop` |
| RFC 4861 11.2; RFC 4862 5.5.3; RFC 8200 4; RFC 4302 3.4; RFC 4303 3.4 | A received ND packet is authenticated exactly when the security provider opened AH or ESP protection in its actual Next Header chain | `Nd.Opened` |
| RFC 4862 5.4.5 | An interface whose IP operation is disabled sends no IP packet and silently drops every IP packet received | `Nd.IpDisabled` |
| IEEE 802.3 4.2.4.1.1, 4.2.9 | A station recognizes and accepts a frame whose destination is its individual address, the broadcast address or a group address it has activated, every valid frame in promiscuous receive mode, and no other | `Eth.Recognition`, `Eth.Recognition.Recognizes` |
| RFC 1122 2.3.3, 2.4; RFC 894; RFC 2464 3; IEEE 802.3 4.2.4.1.1 | A received RFC 894 frame the station recognizes, of type 0800, goes to IP as IPv4, and one of type 86DD as IPv6, with its data whole; the receive interface to IP carries whether the frame was addressed to a link-layer broadcast address; a frame the station does not recognize goes nowhere | `Eth.cast`, `Eth.HandsUp` (`StackBoundary.IpInput`) |
| RFC 826, Packet Generation; RFC 894; RFC 1112 6.4; RFC 1122 2.3.3, 2.4 | An IPv4 datagram IP sends goes out in an RFC 894 frame to the hardware address the table gives its next hop (a host group to its mapped Ethernet multicast address), or the station broadcasts the ARP request for the next hop; no unreachable report | `Eth.SendsIpv4` |
| RFC 1122 2.4 | The send interface from IP includes the TOS field | `Eth.SendsIpv4` (`StackBoundary.Frame.tos`) |

| Standard section | SHOULD | Definition |
| --- | --- | --- |
| RFC 1122 2.3.3 | Receive RFC 1042 packets intermixed with RFC 894 packets: an IPv4 datagram in an RFC 1042 packet goes to IP too | `Eth.HandsUpRecommended` |
-/

/-
RFC 826, verbatim:

Packet Generation:
------------------

As a packet is sent down through the network layers, routing
determines the protocol address of the next hop for the packet
and on which piece of hardware it expects to find the station
with the immediate target protocol address.  In the case of the
10Mbit Ethernet, address resolution is needed and some lower
layer (probably the hardware driver) must consult the Address
Resolution module (perhaps implemented in the Ethernet support
module) to convert the <protocol type, target protocol address>
pair to a 48.bit Ethernet address.  The Address Resolution module
tries to find this pair in a table.  If it finds the pair, it
gives the corresponding 48.bit Ethernet address back to the
caller (hardware driver) which then transmits the packet.  If it
does not, it probably informs the caller that it is throwing the
packet away (on the assumption the packet will be retransmitted
by a higher network layer), and generates an Ethernet packet with
a type field of ether_type$ADDRESS_RESOLUTION.  The Address
Resolution module then sets the ar$hrd field to
ares_hrd$Ethernet, ar$pro to the protocol type that is being
resolved, ar$hln to 6 (the number of bytes in a 48.bit Ethernet
address), ar$pln to the length of an address in that protocol,
ar$op to ares_op$REQUEST, ar$sha with the 48.bit ethernet address
of itself, ar$spa with the protocol address of itself, and ar$tpa
with the protocol address of the machine that is trying to be
accessed.  It does not set ar$tha to anything in particular,
because it is this value that it is trying to determine.  It
could set ar$tha to the broadcast address for the hardware (all
ones in the case of the 10Mbit Ethernet) if that makes it
convenient for some aspect of the implementation.  It then causes
this packet to be broadcast to all stations on the Ethernet cable
originally determined by the routing mechanism.

Packet Reception:
-----------------

When an address resolution packet is received, the receiving
Ethernet module gives the packet to the Address Resolution module
which goes through an algorithm similar to the following.
Negative conditionals indicate an end of processing and a
discarding of the packet.

?Do I have the hardware type in ar$hrd?
Yes: (almost definitely)
  [optionally check the hardware length ar$hln]
  ?Do I speak the protocol in ar$pro?
  Yes:
    [optionally check the protocol length ar$pln]
    Merge_flag := false
    If the pair <protocol type, sender protocol address> is
        already in my translation table, update the sender
        hardware address field of the entry with the new
        information in the packet and set Merge_flag to true.
    ?Am I the target protocol address?
    Yes:
      If Merge_flag is false, add the triplet <protocol type,
          sender protocol address, sender hardware address> to
          the translation table.
      ?Is the opcode ares_op$REQUEST?  (NOW look at the opcode!!)
      Yes:
        Swap hardware and protocol fields, putting the local
            hardware and protocol addresses in the sender fields.
        Set the ar$op field to ares_op$REPLY
        Send the packet to the (new) target hardware address on
            the same hardware on which the request was received.
-/

/-
RFC 1122, verbatim:

            2.3.2.1  ARP Cache Validation

                 (2)  Unicast Poll -- Actively poll the remote host by
                      periodically sending a point-to-point ARP Request
                      to it, and delete the entry if no ARP Reply is
                      received from N successive polls.  Again, the
                      timeout should be on the order of a minute, and
                      typically N is 2.
-/

/-
RFC 1112, verbatim:

7.3. Extensions to the Local Network Service Interface

   The local network module must not deliver up any multicast packets
   that were transmitted from that module; loopback of multicasts is
   handled at the IP layer or higher.
-/

/-
RFC 894, Address Mappings, verbatim:

   Broadcast Address

      The broadcast Internet address (the address on that network with a
      host part of all binary ones) should be mapped to the broadcast
      Ethernet address (of all binary ones, FF-FF-FF-FF-FF-FF hex).

RFC 1112 section 6.4, verbatim:

   An IP host group address is mapped to an Ethernet multicast address
   by placing the low-order 23-bits of the IP address into the low-order
   23 bits of the Ethernet multicast address 01-00-5E-00-00-00 (hex).
-/

/-
RFC 4861 section 4.6.2, verbatim:

      L              1-bit on-link flag.  When set, indicates that this
                     prefix can be used for on-link determination.  When
                     not set the advertisement makes no statement about
                     on-link or off-link properties of the prefix.  In
                     other words, if the L flag is not set a host MUST
                     NOT conclude that an address derived from the
                     prefix is off-link.  That is, it MUST NOT update a
                     previous indication that the address is on-link.

RFC 4861 section 6.3.4, verbatim:

   For each Prefix Information option with the on-link flag set, a host
   does the following:

      - If the prefix is the link-local prefix, silently ignore the
        Prefix Information option.

      - If the prefix is not already present in the Prefix List, and the
        Prefix Information option's Valid Lifetime field is non-zero,
        create a new entry for the prefix and initialize its
        invalidation timer to the Valid Lifetime value in the Prefix
        Information option.

      - If the prefix is already present in the host's Prefix List as
        the result of a previously received advertisement, reset its
        invalidation timer to the Valid Lifetime value in the Prefix
        Information option.  If the new Lifetime value is zero, time-out
        the prefix immediately (see Section 6.3.5).

      - If the Prefix Information option's Valid Lifetime field is zero,
        and the prefix is not present in the host's Prefix List,
        silently ignore the option.

RFC 4861 section 8.2, verbatim:

   A router MUST NOT update its routing tables upon receipt of a
   Redirect.

RFC 4861 section 9, verbatim:

   In order to ensure that future extensions properly coexist with
   current implementations, all nodes MUST silently ignore any options
   they do not recognize in received ND packets and continue processing
   the packet.  All options specified in this document MUST be
   recognized.  A node MUST NOT ignore valid options just because the ND
   message contains unrecognized ones.

   The current set of options is defined in such a way that receivers
   can process multiple options in the same packet independently of each
   other.
-/

/-
RFC 4862 section 5.5.3, verbatim:

    c)  If the preferred lifetime is greater than the valid lifetime,
      silently ignore the Prefix Information option.  A node MAY wish to
      log a system management error in this case.

    e)  If the advertised prefix is equal to the prefix of an address
      configured by stateless autoconfiguration in the list, the
      preferred lifetime of the address is reset to the Preferred
      Lifetime in the received advertisement.  The specific action to
      perform for the valid lifetime of the address depends on the Valid
      Lifetime in the received advertisement and the remaining time to
      the valid lifetime expiration of the previously autoconfigured
      address.  We call the remaining time "RemainingLifetime" in the
      following discussion:

      1.  If the received Valid Lifetime is greater than 2 hours or
          greater than RemainingLifetime, set the valid lifetime of the
          corresponding address to the advertised Valid Lifetime.

      2.  If RemainingLifetime is less than or equal to 2 hours, ignore
          the Prefix Information option with regards to the valid
          lifetime, unless the Router Advertisement from which this
          option was obtained has been authenticated (e.g., via Secure
          Neighbor Discovery [RFC3971]).  If the Router Advertisement
          was authenticated, the valid lifetime of the corresponding
          address should be set to the Valid Lifetime in the received
          option.

      3.  Otherwise, reset the valid lifetime of the corresponding
          address to 2 hours.
-/

/- `updatedValid` is rules 1 to 3 in milliseconds, with an infinite
lifetime as `none`, greater than every finite one. -/

/-
RFC 4861 section 5.2, verbatim:

   Next-hop determination for a given unicast destination operates as
   follows.  The sender performs a longest prefix match against the
   Prefix List to determine whether the packet's destination is on- or
   off-link.  If the destination is on-link, the next-hop address is the
   same as the packet's destination address.  Otherwise, the sender
   selects a router from the Default Router List (following the rules
   described in Section 6.3.6).

RFC 4861 section 7.2, verbatim:

   Address resolution is never
   performed on multicast addresses.
-/

