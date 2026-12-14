/-! Rfc8684 text, part 6. -/

/- RFC 8684, verbatim:
   [RFC1122]  Braden, R., Ed., "Requirements for Internet Hosts -
              Communication Layers", STD 3, RFC 1122,
              DOI 10.17487/RFC1122, October 1989,
              <https://www.rfc-editor.org/info/rfc1122>.

   [RFC1918]  Rekhter, Y., Moskowitz, B., Karrenberg, D., de Groot, G.
              J., and E. Lear, "Address Allocation for Private
              Internets", BCP 5, RFC 1918, DOI 10.17487/RFC1918,
              February 1996, <https://www.rfc-editor.org/info/rfc1918>.

   [RFC2018]  Mathis, M., Mahdavi, J., Floyd, S., and A. Romanow, "TCP
              Selective Acknowledgment Options", RFC 2018,
              DOI 10.17487/RFC2018, October 1996,
              <https://www.rfc-editor.org/info/rfc2018>.

   [RFC2979]  Freed, N., "Behavior of and Requirements for Internet
              Firewalls", RFC 2979, DOI 10.17487/RFC2979, October 2000,
              <https://www.rfc-editor.org/info/rfc2979>.

   [RFC2992]  Hopps, C., "Analysis of an Equal-Cost Multi-Path
              Algorithm", RFC 2992, DOI 10.17487/RFC2992, November 2000,
              <https://www.rfc-editor.org/info/rfc2992>.

   [RFC3022]  Srisuresh, P. and K. Egevang, "Traditional IP Network
              Address Translator (Traditional NAT)", RFC 3022,
              DOI 10.17487/RFC3022, January 2001,
              <https://www.rfc-editor.org/info/rfc3022>.

   [RFC3135]  Border, J., Kojo, M., Griner, J., Montenegro, G., and Z.
              Shelby, "Performance Enhancing Proxies Intended to
              Mitigate Link-Related Degradations", RFC 3135,
              DOI 10.17487/RFC3135, June 2001,
              <https://www.rfc-editor.org/info/rfc3135>.

   [RFC4086]  Eastlake 3rd, D., Schiller, J., and S. Crocker,
              "Randomness Requirements for Security", BCP 106, RFC 4086,
              DOI 10.17487/RFC4086, June 2005,
              <https://www.rfc-editor.org/info/rfc4086>.

   [RFC4987]  Eddy, W., "TCP SYN Flooding Attacks and Common
              Mitigations", RFC 4987, DOI 10.17487/RFC4987, August 2007,
              <https://www.rfc-editor.org/info/rfc4987>.

   [RFC5681]  Allman, M., Paxson, V., and E. Blanton, "TCP Congestion
              Control", RFC 5681, DOI 10.17487/RFC5681, September 2009,
              <https://www.rfc-editor.org/info/rfc5681>.

   [RFC6181]  Bagnulo, M., "Threat Analysis for TCP Extensions for
              Multipath Operation with Multiple Addresses", RFC 6181,
              DOI 10.17487/RFC6181, March 2011,
              <https://www.rfc-editor.org/info/rfc6181>.

   [RFC6182]  Ford, A., Raiciu, C., Handley, M., Barre, S., and J.
              Iyengar, "Architectural Guidelines for Multipath TCP
              Development", RFC 6182, DOI 10.17487/RFC6182, March 2011,
              <https://www.rfc-editor.org/info/rfc6182>.

   [RFC6356]  Raiciu, C., Handley, M., and D. Wischik, "Coupled
              Congestion Control for Multipath Transport Protocols",
              RFC 6356, DOI 10.17487/RFC6356, October 2011,
              <https://www.rfc-editor.org/info/rfc6356>.

   [RFC6528]  Gont, F. and S. Bellovin, "Defending against Sequence
              Number Attacks", RFC 6528, DOI 10.17487/RFC6528, February
              2012, <https://www.rfc-editor.org/info/rfc6528>.

   [RFC6824]  Ford, A., Raiciu, C., Handley, M., and O. Bonaventure,
              "TCP Extensions for Multipath Operation with Multiple
              Addresses", RFC 6824, DOI 10.17487/RFC6824, January 2013,
              <https://www.rfc-editor.org/info/rfc6824>.

   [RFC6897]  Scharf, M. and A. Ford, "Multipath TCP (MPTCP) Application
              Interface Considerations", RFC 6897, DOI 10.17487/RFC6897,
              March 2013, <https://www.rfc-editor.org/info/rfc6897>.

   [RFC7323]  Borman, D., Braden, B., Jacobson, V., and R.
              Scheffenegger, Ed., "TCP Extensions for High Performance",
              RFC 7323, DOI 10.17487/RFC7323, September 2014,
              <https://www.rfc-editor.org/info/rfc7323>.

   [RFC7413]  Cheng, Y., Chu, J., Radhakrishnan, S., and A. Jain, "TCP
              Fast Open", RFC 7413, DOI 10.17487/RFC7413, December 2014,
              <https://www.rfc-editor.org/info/rfc7413>.

   [RFC7430]  Bagnulo, M., Paasch, C., Gont, F., Bonaventure, O., and C.
              Raiciu, "Analysis of Residual Threats and Possible Fixes
              for Multipath TCP (MPTCP)", RFC 7430,
              DOI 10.17487/RFC7430, July 2015,
              <https://www.rfc-editor.org/info/rfc7430>.

   [RFC8041]  Bonaventure, O., Paasch, C., and G. Detal, "Use Cases and
              Operational Experience with Multipath TCP", RFC 8041,
              DOI 10.17487/RFC8041, January 2017,
              <https://www.rfc-editor.org/info/rfc8041>.

   [RFC8126]  Cotton, M., Leiba, B., and T. Narten, "Guidelines for
              Writing an IANA Considerations Section in RFCs", BCP 26,
              RFC 8126, DOI 10.17487/RFC8126, June 2017,
              <https://www.rfc-editor.org/info/rfc8126>.

   [TCPLO]    Ramaiah, A., "TCP option space extension", Work in
              Progress, Internet-Draft, draft-ananth-tcpm-tcpoptext-00,
              26 March 2012, <https://tools.ietf.org/html/draft-ananth-
              tcpm-tcpoptext-00>.

Appendix A.  Notes on Use of TCP Options

   The TCP option space is limited due to the length of the Data Offset
   field in the TCP header (4 bits), which defines the TCP header length
   in 32-bit words.  With the standard TCP header being 20 bytes, this
   leaves a maximum of 40 bytes for options, and many of these may
   already be used by options such as timestamp and SACK.

   We performed a brief study on the commonly used TCP options in SYN,
   data, and pure ACK packets and found that there is enough room to fit
   all the options discussed in this document.

   SYN packets typically include the following options: Maximum Segment
   Size (MSS) (4 bytes), window scale (3 bytes), SACK permitted
   (2 bytes), and timestamp (10 bytes).  The sum of these options is
   19 bytes.  Some operating systems appear to pad each option up to a
   word boundary, thus using 24 bytes (a brief survey suggests that
   Windows XP and Mac OS X do this, whereas Linux does not).
   Optimistically, therefore, we have 21 bytes available, or 16 if
   options have to be word-aligned.  In either case, however, the SYN
   versions of MP_CAPABLE (12 bytes) and MP_JOIN (12 or 16 bytes) will
   fit in this remaining space.

   Note that due to the use of a 64-bit data-level sequence space, it is
   feasible that MPTCP will not require the timestamp option for
   protection against wrapped sequence numbers (per the Protection
   Against Wrapped Sequences (PAWS) mechanism, as described in
   [RFC7323]), since the data-level sequence space has far less chance
   of wrapping.  Confirmation of the validity of this optimization is
   left for further study.

   TCP data packets typically carry timestamp options in every packet,
   taking 10 bytes (or 12, with padding).  That leaves 30 bytes (or 28,
   if word-aligned).  The DSS option varies in length, depending on
   (1) whether the Data Sequence Mapping, DATA_ACK, or both are
   included, (2) whether the sequence numbers in use are 4 or 8 octets,
   and (3) whether the checksum is present.  The maximum size of the DSS
   option is 28 bytes, so even that will fit in the available space.
   But unless a connection is both bidirectional and high-bandwidth, it
   is unlikely that all that option space will be required on each DSS
   option.

   Within the DSS option, it is not necessary to include the Data
   Sequence Mapping and DATA_ACK in each packet, and in many cases it
   may be possible to alternate their presence (so long as the mapping
   covers the data being sent in the subsequent packet).  It would also
   be possible to alternate between 4-byte and 8-byte sequence numbers
   in each option.

   On subflow and connection setup, an MPTCP option is also set on the
   third packet (an ACK).  These are 20 bytes (for MP_CAPABLE) and
   24 bytes (for MP_JOIN), both of which will fit in the available
   option space.

   Pure ACKs in TCP typically contain only timestamps (10 bytes).  Here,
   Multipath TCP typically needs to encode only the DATA_ACK (maximum of
   12 bytes).  Occasionally, ACKs will contain SACK information.
   Depending on the number of lost packets, SACK may utilize the entire
   option space.  If a DATA_ACK had to be included, then it is probably
   necessary to reduce the number of SACK blocks to accommodate the
   DATA_ACK.  However, the presence of the DATA_ACK is unlikely to be
   necessary in a case where SACK is in use, since until at least some
   of the SACK blocks have been retransmitted, the cumulative data-level
   ACK will not be moving forward (or if it does, due to retransmissions
   on another path, then that path can also be used to transmit the new
   DATA_ACK).

   The ADD_ADDR option can be between 16 and 30 bytes, depending on
   (1) whether IPv4 or IPv6 is used and (2) whether or not the port
   number is present.  It is unlikely that such signaling would fit in a
   data packet (although if there is space, it is fine to include it).
   It is recommended that duplicate ACKs not be used with any other
   payload or options, in order to transmit these rare signals.  Note
   that this is the reason for mandating that duplicate ACKs with MPTCP
   options not be taken as a signal of congestion.

Appendix B.  TCP Fast Open and MPTCP

   TCP Fast Open (TFO) is an experimental TCP extension, described in
   [RFC7413], which has been introduced to allow the sending of data one
   RTT earlier than with regular TCP.  This is considered a valuable
   gain, as very short connections are very common, especially for HTTP
   request/response schemes.  It achieves this by sending the SYN
   segment together with the application's data and allowing the
   listener to reply immediately with data after the SYN/ACK.  [RFC7413]
   secures this mechanism by using a new TCP option that includes a
   cookie that is negotiated in a preceding connection.

   When using TFO in conjunction with MPTCP, there are two key points to
   take into account, as detailed below.

B.1.  TFO Cookie Request with MPTCP

   When a TFO initiator first connects to a listener, it cannot
   immediately include data in the SYN for security reasons [RFC7413].
   Instead, it requests a cookie that will be used in subsequent
   connections.  This is done with the TCP cookie request/response
   options, of 2 bytes and 6-18 bytes, respectively (depending on the
   chosen cookie length).

   TFO and MPTCP can be combined, provided that the total length of all
   the options does not exceed the maximum 40 bytes possible in TCP:

   *  In the SYN: MPTCP uses a 4-byte MP_CAPABLE option.  The sum of the
      MPTCP and TFO options is 6 bytes.  With typical TCP options using
      up to 19 bytes in the SYN (24 bytes if options are padded at a
      word boundary), there is enough space to combine the MP_CAPABLE
      with the TFO cookie request.

   *  In the SYN + ACK: MPTCP uses a 12-byte MP_CAPABLE option, but now
      the TFO option can be as long as 18 bytes.  Since the maximum
      option length may be exceeded, it is up to the listener to avoid
      this problem by using a shorter cookie.  As an example, if we
      consider that 19 bytes are used for classical TCP options, the
      maximum possible cookie length would be 7 bytes.  Note that, for
      the SYN packet, the same limitation applies to subsequent
      connections (because the initiator then echoes the cookie back to
      the listener).  Finally, if the security impact of reducing the
      cookie size is not deemed acceptable, the listener can reduce the
      amount of space used by other TCP options by omitting the TCP
      timestamps (as outlined in Appendix A).

B.2.  Data Sequence Mapping under TFO

   In the TCP establishment phase, MPTCP uses a key exchange that is
   used to generate the Initial Data Sequence Numbers (IDSNs).  In
   particular, the SYN with MP_CAPABLE occupies the first octet of data
   sequence space.  With TFO, one way to handle the data sent together
   with the SYN would be to consider an implicit DSS mapping that covers
   that SYN segment (since there is not enough space in the SYN to
   include a DSS option).  The problem with that approach is that if a
   middlebox modifies the TFO data, this will not be noticed by MPTCP
   because of the absence of a DSS checksum.  For example, a TCP-aware
   (but not MPTCP-aware) middlebox could insert bytes at the beginning
   of the stream and adapt the TCP checksum and sequence numbers
   accordingly.  With an implicit mapping, this information would give
   to the initiator and listener a different view of the DSS mapping;
   there would be no way to detect this inconsistency, because the DSS
   checksum is not present.

   To solve this issue, the TFO data must not be considered part of the
   data sequence number space: the SYN with MP_CAPABLE still occupies
   the first octet of data sequence space, but then the first non-TFO
   data byte occupies the second octet.  This guarantees that, if the
   use of the DSS checksum is negotiated, all data in the data sequence
   number space is checksummed.  We also note that this does not entail
   a loss of functionality, because TFO data is always only sent on the
   initial subflow, before any attempt to create additional subflows.

B.3.  Connection Establishment Examples

   A few examples of possible "TFO + MPTCP" establishment scenarios are
   shown below.

   Before an initiator can send data together with the SYN, it must
   request a cookie from the listener, as shown in Figure 18.  (Note:
   The sequence number and length are annotated in Figure 18 as
   Seq(Length) (e.g., "S. 0(0)") and used as such in the subsequent
   figures (e.g., "S  0(20)" in Figure 19).)  This is done by simply
   combining the TFO and MPTCP options.

   initiator                                                    listener
       |                                                           |
       |   S Seq=0(Length=0) <MP_CAPABLE>, <TFO cookie request>    |
       | --------------------------------------------------------> |
       |                                                           |
       |   S. 0(0) ack 1 <MP_CAPABLE>, <TFO cookie>                |
       | <-------------------------------------------------------- |
       |                                                           |
       |   .  0(0) ack 1 <MP_CAPABLE>                              |
       | --------------------------------------------------------> |
       |                                                           |

                         Figure 18: Cookie Request

   Once this is done, the received cookie can be used for TFO, as shown
   in Figure 19.  In this example, the initiator first sends 20 bytes in
   the SYN.  The listener immediately replies with 100 bytes following
   the SYN-ACK, to which the initiator replies with 20 more bytes.  Note
   that the last segment in the figure has a TCP sequence number of 21,
   while the DSS subflow sequence number is 1 (because the TFO data is
   not part of the data sequence number space, as explained in
   Appendix B.2.

   initiator                                                    listener
       |                                                           |
       |    S  0(20) <MP_CAPABLE>, <TFO cookie>                    |
       | --------------------------------------------------------> |
       |                                                           |
       |    S. 0(0) ack 21 <MP_CAPABLE>                            |
       | <-------------------------------------------------------- |
       |                                                           |
       |    .  1(100) ack 21 <DSS ack=1 seq=1 ssn=1 dlen=100>      |
       | <-------------------------------------------------------- |
       |                                                           |
       |    .  21(0) ack 1 <MP_CAPABLE>                            |
       | --------------------------------------------------------> |
       |                                                           |
       |    .  21(20) ack 101 <DSS ack=101 seq=1 ssn=1 dlen=20>    |
       | --------------------------------------------------------> |
       |                                                           |

                    Figure 19: The Listener Supports TFO

   In Figure 20, the listener does not support TFO.  The initiator
   detects that no state is created in the listener (as no data is
   ACKed) and now sends the MP_CAPABLE in the third packet, in order for
   the listener to build its MPTCP context at the end of the
   establishment.  Now, the TFO data, when retransmitted, becomes part
   of the Data Sequence Mapping because it is effectively sent (in fact
   re-sent) after the establishment.

   initiator                                                    listener
       |                                                           |
       |    S  0(20) <MP_CAPABLE>, <TFO cookie>                    |
       | --------------------------------------------------------> |
       |                                                           |
       |    S. 0(0) ack 1 <MP_CAPABLE>                             |
       | <-------------------------------------------------------- |
       |                                                           |
       |    .  1(0) ack 1 <MP_CAPABLE>                             |
       | --------------------------------------------------------> |
       |                                                           |
       |    .  1(20) ack 1 <DSS ack=1 seq=1 ssn=1 dlen=20>         |
       | --------------------------------------------------------> |
       |                                                           |
       |    .  0(0) ack 21 <DSS ack=21 seq=1 ssn=1 dlen=0>         |
       | <-------------------------------------------------------- |
       |                                                           |

                Figure 20: The Listener Does Not Support TFO

   It is also possible that the listener acknowledges only part of the
   TFO data, as illustrated in Figure 21.  The initiator will simply
   retransmit the missing data together with a DSS mapping.

   initiator                                                    listener
       |                                                           |
       |    S  0(1000) <MP_CAPABLE>, <TFO cookie>                  |
       | --------------------------------------------------------> |
       |                                                           |
       |    S. 0(0) ack 501 <MP_CAPABLE>                           |
       | <-------------------------------------------------------- |
       |                                                           |
       |    .  501(0) ack 1 <MP_CAPABLE>                           |
       | --------------------------------------------------------> |
       |                                                           |
       |    .  501(500) ack 1 <DSS ack=1 seq=1 ssn=1 dlen=500>     |
       | --------------------------------------------------------> |
       |                                                           |

                   Figure 21: Partial Data Acknowledgment

Appendix C.  Control Blocks

   Conceptually, an MPTCP connection can be represented as an MPTCP
   protocol control block (PCB) that contains several variables that
   track the progress and the state of the MPTCP connection and a set of
   linked TCP control blocks that correspond to the subflows that have
   been established.

   RFC 793 [RFC0793] specifies several state variables.  Whenever
   possible, we reuse the same terminology as RFC 793 to describe the
   state variables that are maintained by MPTCP.

C.1.  MPTCP Control Block

   The MPTCP control block contains the following variables per
   connection.

C.1.1.  Authentication and Metadata

   Local.Token (32 bits):  This is the token chosen by the local host on
      this MPTCP connection.  The token must be unique among all
      established MPTCP connections and is generated from the local key.

   Local.Key (64 bits):  This is the key sent by the local host on this
      MPTCP connection.

   Remote.Token (32 bits):  This is the token chosen by the remote host
      on this MPTCP connection, generated from the remote key.

   Remote.Key (64 bits):  This is the key chosen by the remote host on
      this MPTCP connection.

   MPTCP.Checksum (flag):  This flag is set to true if at least one of
      the hosts has set the "A" bit in the MP_CAPABLE options exchanged
      during connection establishment; otherwise, it is set to false.
      If this flag is set, the checksum must be computed in all DSS
      options.

C.1.2.  Sending Side

   SND.UNA (64 bits):  This is the data sequence number of the next byte
      to be acknowledged, at the MPTCP connection level.  This variable
      is updated upon reception of a DSS option containing a DATA_ACK.

   SND.NXT (64 bits):  This is the data sequence number of the next byte
      to be sent.  SND.NXT is used to determine the value of the DSN in
      the DSS option.

   SND.WND (32 bits):  This is the send window.  32 bits if the features
      in RFC 7323 are used; 16 bits otherwise.  MPTCP maintains the send
      window at the MPTCP connection level, and the same window is
      shared by all subflows.  All subflows use the MPTCP connection-
      level SND.WND to compute the SEQ.WND value that is sent in each
      transmitted segment.

C.1.3.  Receiving Side

   RCV.NXT (64 bits):  This is the data sequence number of the next byte
      that is expected on the MPTCP connection.  This state variable is
      modified upon reception of in-order data.  The value of RCV.NXT is
      used to specify the DATA_ACK that is sent in the DSS option on all
      subflows.

   RCV.WND (32 bits):  This is the connection-level receive window,
      which is the maximum of the RCV.WND on all the subflows.  32 bits
      if the features in RFC 7323 are used; 16 bits otherwise.

C.2.  TCP Control Blocks

   The MPTCP control block also contains a list of the TCP control
   blocks that are associated with the MPTCP connection.

   Note that the TCP control block on the TCP subflows does not contain
   the RCV.WND and SND.WND state variables, as these are maintained at
   the MPTCP connection level and not at the subflow level.

   Inside each TCP control block, the following state variables are
   defined.

C.2.1.  Sending Side

   SND.UNA (32 bits):  This is the sequence number of the next byte to
      be acknowledged on the subflow.  This variable is updated upon
      reception of each TCP acknowledgment on the subflow.

   SND.NXT (32 bits):  This is the sequence number of the next byte to
      be sent on the subflow.  SND.NXT is used to set the value of
      SEG.SEQ upon transmission of the next segment.

C.2.2.  Receiving Side

   RCV.NXT (32 bits):  This is the sequence number of the next byte that
      is expected on the subflow.  This state variable is modified upon
      reception of in-order segments.  The value of RCV.NXT is copied to
      the SEG.ACK field of the next segments transmitted on the subflow.

   RCV.WND (32 bits):  This is the subflow-level receive window that is
      updated with the window field from the segments received on this
      subflow.  32 bits if the features in RFC 7323 are used; 16 bits
      otherwise.

Appendix D.  Finite State Machine

   The diagram in Figure 22 shows the Finite State Machine for
   connection-level closure.  This illustrates how the DATA_FIN
   connection-level signal (indicated in the diagram as the DFIN flag on
   a DATA_ACK) (1) interacts with subflow-level FINs and (2) permits
   break-before-make handover between subflows.

                                +---------+
                                | M_ESTAB |
                                +---------+
                       M_CLOSE    |     |    rcv DATA_FIN
                        -------   |     |    -------
   +---------+       snd DATA_FIN /       \ snd DATA_ACK[DFIN] +-------+
   |  M_FIN  |<-----------------           ------------------->|M_CLOSE|
   | WAIT-1  |---------------------------                      |  WAIT |
   +---------+               rcv DATA_FIN \                    +-------+
     | rcv DATA_ACK[DFIN]         ------- |                   M_CLOSE |
     | --------------        snd DATA_ACK |                   ------- |
     | CLOSE all subflows                 |              snd DATA_FIN |
     V                                    V                           V
   +-----------+              +-----------+                 +----------+
   |M_FINWAIT-2|              | M_CLOSING |                 |M_LAST-ACK|
   +-----------+              +-----------+                 +----------+
     |              rcv DATA_ACK[DFIN] |           rcv DATA_ACK[DFIN] |
     | rcv DATA_FIN     -------------- |               -------------- |
     |  -------     CLOSE all subflows |           CLOSE all subflows |
     | snd DATA_ACK[DFIN]              V            delete MPTCP PCB  V
     \                          +-----------+                 +--------+
       ------------------------>|M_TIME WAIT|---------------->|M_CLOSED|
                                +-----------+                 +--------+
                                           All subflows in CLOSED
                                               ------------
                                           delete MPTCP PCB

           Figure 22: Finite State Machine for Connection Closure

Appendix E.  Changes from RFC 6824

   This appendix lists the key technical changes between [RFC6824],
   which specifies MPTCP v0; and this document, which obsoletes
   [RFC6824] and specifies MPTCP v1.  Note that this specification is
   not backward compatible with [RFC6824].

   *  This document incorporates lessons learned from the various
      implementations, deployments, and experiments gathered in the
      documents "Use Cases and Operational Experience with Multipath
      TCP" [RFC8041] and the IETF Journal article "Multipath TCP
      Deployments" [deployments].

   *  Connection initiation, through the exchange of the MP_CAPABLE
      MPTCP option, is different from [RFC6824].  The SYN no longer
      includes the initiator's key, to allow the MP_CAPABLE option on
      the SYN to be shorter in length and to avoid duplicating the
      sending of keying material.

   *  This also ensures reliable delivery of the key on the MP_CAPABLE
      option by allowing its transmission to be combined with data and
      thus using TCP's built-in reliability mechanism.  If the initiator
      does not immediately have data to send, the MP_CAPABLE option with
      the keys will be repeated on the first data packet.  If the other
      end is the first to send, then the presence of the DSS option
      implicitly confirms the receipt of the MP_CAPABLE.

   *  In the Flags field of MP_CAPABLE, "C" is now assigned to mean that
      the sender of this option will not accept additional MPTCP
      subflows to the source address and port.  This improves efficiency
      -- for example, in cases where the sender is behind a strict NAT.

   *  In the Flags field of MP_CAPABLE, "H" now indicates the use of
      HMAC-SHA256 (rather than HMAC-SHA1).

   *  Connection initiation also defines the procedure for version
      negotiation, for implementations that support both v0 [RFC6824]
      and v1 (this document).

   *  The HMAC-SHA256 (rather than HMAC-SHA1) algorithm is used, as it
      provides better security.  It is used to generate the token in the
      MP_JOIN and ADD_ADDR messages and to set the IDSN.

   *  A new subflow-level option exists to signal reasons for sending a
      RST on a subflow (MP_TCPRST (Section 3.6)); this can help an
      implementation decide whether to attempt later reconnection.

   *  The MP_PRIO option (Section 3.3.8), which is used to signal a
      change of priority for a subflow, no longer includes the AddrID
      field.  Its purpose was to allow the changed priority to be
      applied on a subflow other than the one it was sent on.  However,
      it was determined that this could be used by a man-in-the-middle
      to divert all traffic onto its own path, and MP_PRIO does not
      include a token or other type of security mechanism.

   *  The ADD_ADDR option (Section 3.4.1), which is used to inform the
      other host about another potential address, is different in
      several ways.  It now includes an HMAC of the added address, for
      enhanced security.  In addition, reliability for the ADD_ADDR
      option has been added: the IPVer field is replaced with a flag
      field, and one flag is assigned ("E") that is used as an "echo" so
      a host can indicate that it has received the option.

   *  This document describes an additional way of performing a Fast
      Close -- by sending an MP_FASTCLOSE option on a RST on all
      subflows.  This allows the host to tear down the subflows and the
      connection immediately.

   *  IANA has reserved the MPTCP option subtype of value 0xf for
      Private Use (Section 7.2).  This document doesn't define how to
      use that value.

   *  This document adds a new appendix (Appendix B), which discusses
      the usage of both MPTCP options and TFO options on the same
      packet.

Acknowledgments

   The authors gratefully acknowledge significant input into this
   document from Sebastien Barre and Andrew McDonald.

   The authors also wish to acknowledge reviews and contributions from
   Iljitsch van Beijnum, Lars Eggert, Marcelo Bagnulo, Robert Hancock,
   Pasi Sarolahti, Toby Moncaster, Philip Eardley, Sergio Lembo,
   Lawrence Conroy, Yoshifumi Nishida, Bob Briscoe, Stein Gjessing,
   Andrew McGregor, Georg Hampel, Anumita Biswas, Wes Eddy, Alexey
   Melnikov, Francis Dupont, Adrian Farrel, Barry Leiba, Robert Sparks,
   Sean Turner, Stephen Farrell, Martin Stiemerling, Gregory Detal,
   Fabien Duchene, Xavier de Foy, Rahul Jadhav, Klemens Schragel, Mirja
   Kühlewind, Sheng Jiang, Alissa Cooper, Ines Robles, Roman Danyliw,
   Adam Roach, Eric Vyncke, and Ben Kaduk.

Authors' Addresses

   Alan Ford
   Pexip

   Email: alan.ford@gmail.com


   Costin Raiciu
   University Politehnica of Bucharest
   Splaiul Independentei 313
   Bucharest
   Romania

   Email: costin.raiciu@cs.pub.ro


   Mark Handley
   University College London
   Gower Street
   London
   WC1E 6BT
   United Kingdom

   Email: m.handley@cs.ucl.ac.uk


   Olivier Bonaventure
   Université catholique de Louvain
   Pl. Ste Barbe, 2
   1348 Louvain-la-Neuve
   Belgium

   Email: olivier.bonaventure@uclouvain.be


   Christoph Paasch
   Apple, Inc.
   Cupertino, CA
   United States of America

   Email: cpaasch@apple.com
-/
