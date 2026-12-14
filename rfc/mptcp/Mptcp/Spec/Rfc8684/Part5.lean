/-! Rfc8684 text, part 5. -/

/- RFC 8684, verbatim:

   Another issue is that both communicating hosts may simultaneously try
   to set up a subflow between the same pair of addresses.  This leads
   to an inefficient use of resources.

   If the same ports are used on all subflows, as recommended above,
   then standard TCP simultaneous-open logic should take care of this
   situation and only one subflow will be established between the
   address pairs.  However, this relies on the same ports being used at
   both end hosts.  If a host does not support TCP simultaneous open, it
   is RECOMMENDED that some element of randomization be applied to the
   time to wait before opening new subflows, so that only one subflow is
   created between a given address pair.  If, however, hosts signal
   additional ports to use (for example, for leveraging ECMP on-path),
   this heuristic is not appropriate.

   This section has shown some of the factors that an implementer should
   consider when developing MPTCP heuristics, but it is not intended to
   be prescriptive.

3.9.3.  Failure Handling

   Requirements for MPTCP's handling of unexpected signals are given in
   Section 3.8.  There are other failure cases, however, where hosts can
   choose appropriate behavior.

   For example, Section 3.1 suggests that a host SHOULD fall back to
   trying regular TCP SYNs after one or more failures of MPTCP SYNs for
   a connection.  A host may keep a system-wide cache of such
   information, so that it can back off from using MPTCP, firstly for
   that particular destination host and, eventually, on a whole
   interface, if MPTCP connections continue to fail.  The duration of
   such a cache would be implementation specific.

   Another failure could occur when the MP_JOIN handshake fails.
   Section 3.8 specifies that an incorrect handshake MUST lead to the
   subflow being closed with a RST.  A host operating an active
   intrusion-detection system may choose to start blocking MP_JOIN
   packets from the source host if multiple failed MP_JOIN attempts are
   seen.  From the connection initiator's point of view, if an MP_JOIN
   fails, it SHOULD NOT attempt to connect to the same IP address and
   port during the lifetime of the connection, unless the other host
   refreshes the information with another ADD_ADDR option.  Note that
   the ADD_ADDR option is informational only and does not guarantee that
   the other host will attempt a connection.

   In addition, an implementation may learn, over a number of
   connections, that certain interfaces or destination addresses
   consistently fail and may default to not trying to use MPTCP for such
   interfaces or addresses.  The behavior of subflows that perform
   particularly badly or subflows that regularly fail during use could
   also be learned, so that an implementation can temporarily choose not
   to use these paths.

4.  Semantic Issues

   In order to support multipath operation, the semantics of some TCP
   components have changed.  To help clarify, this section lists these
   semantic changes as a point of reference.

   Sequence number:  The (in-header) TCP sequence number is specific to
      the subflow.  To allow the receiver to reorder application data,
      an additional data-level sequence space is used.  In this
      data-level sequence space, the initial SYN and the final DATA_FIN
      occupy 1 octet of sequence space.  This is done to ensure that
      these signals are acknowledged at the connection level.  There is
      an explicit mapping of data sequence space to subflow sequence
      space, which is signaled through TCP options in data packets.

   ACK:  The ACK field in the TCP header acknowledges only the subflow
      sequence number -- not the data-level sequence space.
      Implementations SHOULD NOT attempt to infer a data-level
      acknowledgment from the subflow ACKs.  This separates subflow-
      level and connection-level processing at an end host.

   Duplicate ACK:  A duplicate ACK that includes any MPTCP signaling
      (with the exception of the DSS option) MUST NOT be treated as a
      signal of congestion.  To limit the chances of non-MPTCP-aware
      entities mistakenly interpreting duplicate ACKs as a signal of
      congestion, MPTCP SHOULD NOT send more than two duplicate ACKs
      containing (non-DSS) MPTCP signals in a row.

   Receive Window:  The receive window in the TCP header indicates the
      amount of free buffer space for the whole data-level connection
      (as opposed to the amount of space for this subflow) that is
      available at the receiver.  The semantics are the same as for
      regular TCP, but to maintain these semantics the receive window
      must be interpreted at the sender as relative to the sequence
      number given in the DATA_ACK rather than the subflow ACK in the
      TCP header.  In this way, the original role of flow control is
      preserved.  Note that some middleboxes may change the receive
      window, and so a host SHOULD use the maximum value of those
      recently seen on the constituent subflows for the connection-level
      receive window and also needs to maintain a subflow-level window
      for subflow-level processing.

   FIN:  The FIN flag in the TCP header applies only to the subflow it
      is sent on -- not to the whole connection.  For connection-level
      FIN semantics, the DATA_FIN option is used.

   RST:  The RST flag in the TCP header applies only to the subflow it
      is sent on -- not to the whole connection.  The MP_FASTCLOSE
      option provides the Fast Close functionality of a RST at the MPTCP
      connection level.

   Address List:  Address list management (i.e., knowledge of the local
      and remote hosts' lists of available IP addresses) is handled on a
      per-connection basis (as opposed to per subflow, per host, or per
      pair of communicating hosts).  This permits the application of
      per-connection local policy.  Adding an address to one connection
      (either explicitly through an ADD_ADDR message or implicitly
      through an MP_JOIN) has no implications for other connections
      between the same pair of hosts.

   5-tuple:  The 5-tuple (protocol, local address, local port, remote
      address, remote port) presented by kernel APIs to the application
      layer in a non-multipath-aware application is that of the first
      subflow, even if the subflow has since been closed and removed
      from the connection.  This decision, and other related API issues,
      are discussed in more detail in [RFC6897].

5.  Security Considerations

   As identified in [RFC6181], the addition of multipath capability to
   TCP will bring with it a number of new classes of threats.  In order
   to prevent these threats, [RFC6182] presents a set of requirements
   for a security solution for MPTCP.  The fundamental goal is for the
   security of MPTCP to be "no worse" than regular TCP today.  The key
   security requirements are as follows:

   *  Provide a mechanism to confirm that the parties in a subflow
      handshake are the same as the parties in the original connection
      setup.

   *  Provide verification that the peer can receive traffic at a new
      address before using it as part of a connection.

   *  Provide replay protection, i.e., ensure that a request to
      add/remove a subflow is "fresh".

   In order to achieve these goals, MPTCP includes a hash-based
   handshake algorithm, as documented in Sections 3.1 and 3.2.

   The security of the MPTCP connection hangs on the use of keys that
   are shared once at the start of the first subflow and are never sent
   again over the network (unless used in the Fast Close mechanism
   (Section 3.5)).  To ease demultiplexing while not giving away any
   cryptographic material, future subflows use a truncated cryptographic
   hash of this key as the connection identification "token".  The keys
   are concatenated and used as keys for creating Hash-based Message
   Authentication Codes (HMACs) used on subflow setup, in order to
   verify that the parties in the handshake are the same as the parties
   in the original connection setup.  It also provides verification that
   the peer can receive traffic at this new address.  Replay attacks
   would still be possible when only keys are used; therefore, the
   handshakes use single-use random numbers (nonces) at both ends --
   this ensures that the HMAC will never be the same on two handshakes.
   Guidance on generating random numbers suitable for use as keys is
   given in [RFC4086] and discussed in Section 3.1.  The nonces are
   valid for the lifetime of the TCP connection attempt.  HMAC is also
   used to secure the ADD_ADDR option, due to the threats identified in
   [RFC7430].

   The use of crypto capability bits in the initial connection handshake
   to negotiate the use of a particular algorithm allows the deployment
   of additional crypto mechanisms in the future.  This negotiation
   would nevertheless be susceptible to a bid-down attack by an on-path
   active attacker who could modify the crypto capability bits in the
   response from the receiver to use a less secure crypto mechanism.
   The security mechanism presented in this document should therefore
   protect against all forms of flooding and hijacking attacks discussed
   in [RFC6181].

   The version negotiation specified in Section 3.1, if differing MPTCP
   versions shared a common negotiation format, would allow an on-path
   attacker to apply a theoretical bid-down attack.  Since the v1 and v0
   protocols have a different handshake, such an attack would require
   that the client re-establish the connection using v0 and that the
   server support v0.  Note that an on-path attacker would have access
   to the raw data, negating any other TCP-level security mechanisms.
   As also noted in Appendix E, this document specifies the removal of
   the AddrID field [RFC6824] in the MP_PRIO option (Section 3.3.8).
   This change eliminates the possibility of a theoretical attack where
   a subflow could be placed in "backup" mode by an attacker.

   During normal operation, regular TCP protection mechanisms (such as
   ensuring that sequence numbers are in-window) will provide the same
   level of protection against attacks on individual TCP subflows as the
   level of protection that exists for regular TCP today.
   Implementations will introduce additional buffers compared to regular
   TCP, to reassemble data at the connection level.  The application of
   window sizing will minimize the risk of denial-of-service attacks
   consuming resources.

   As discussed in Section 3.4.1, a host may advertise its private
   addresses, but these might point to different hosts in the receiver's
   network.  The MP_JOIN handshake (Section 3.2) will ensure that this
   does not succeed in setting up a subflow to the incorrect host.
   However, it could still create unwanted TCP handshake traffic.  This
   feature of MPTCP could be a target for denial-of-service exploits,
   with malicious participants in MPTCP connections encouraging the
   recipient to target other hosts in the network.  Therefore,
   implementations should consider heuristics (Section 3.9) at both the
   sender and receiver to reduce the impact of this.

   To further protect against malicious ADD_ADDR messages sent by an
   off-path attacker, the ADD_ADDR includes an HMAC using the keys
   negotiated during the handshake.  This effectively prevents an
   attacker from diverting an MPTCP connection through an off-path
   ADD_ADDR injection into the stream.

   A small security risk could theoretically exist with key reuse, but
   in order to accomplish a replay attack, both the sender and receiver
   keys, and the sender and receiver random numbers, in the MP_JOIN
   handshake (Section 3.2) would have to match.

   While this specification defines a "medium" security solution,
   meeting the criteria specified at the start of this section and in
   the threat analysis document [RFC6181], since attacks only ever get
   worse, it is likely that a future version of MPTCP would need to be
   able to support stronger security.  There are several ways the
   security of MPTCP could potentially be improved; some of these would
   be compatible with MPTCP as defined in this document, while others
   may not be.  For now, the best approach is to gain experience with
   the current approach, establish what might work, and check that the
   threat analysis is still accurate.

   Possible ways of improving MPTCP security could include:

   *  defining a new MPTCP cryptographic algorithm, as negotiated in
      MP_CAPABLE.  If an implementation was being deployed in a
      controlled environment where additional assumptions could be made,
      such as the ability for the servers to store state during the TCP
      handshake, then it may be possible to use a stronger cryptographic
      algorithm than would otherwise be possible.

   *  defining how to secure data transfer with MPTCP, while not
      changing the signaling part of the protocol.

   *  defining security that requires more option space, perhaps in
      conjunction with a "long options" proposal for extending the TCP
      option space (such as those surveyed in [TCPLO]), or perhaps
      building on the current approach with a second stage of security
      based on MPTCP options.

   *  revisiting the working group's decision to exclusively use TCP
      options for MPTCP signaling and instead looking at the possibility
      of using TCP payloads as well.

   MPTCP has been designed with several methods available to indicate a
   new security mechanism, including:

   *  available flags in MP_CAPABLE (Figure 4).

   *  available subtypes in the MPTCP option (Figure 3).

   *  the Version field in MP_CAPABLE (Figure 4).

6.  Interactions with Middleboxes

   Multipath TCP was designed to be deployable in the present world.
   Its design takes into account "reasonable" existing middlebox
   behavior.  In this section, we outline a few representative
   middlebox-related failure scenarios and show how Multipath TCP
   handles them.  Next, we list the design decisions Multipath TCP has
   made to accommodate the different middleboxes.

   A primary concern is our use of a new TCP option.  Middleboxes should
   forward packets with unknown options unchanged, yet there are some
   that don't.  We expect these middleboxes to strip options and pass
   the data, drop packets with new options, copy the same option into
   multiple segments (e.g., when doing segmentation), or drop options
   during segment coalescing.

   MPTCP uses a single new TCP option called "Kind", and all message
   types are defined by "subtype" values (see Section 7).  This should
   reduce the chances of only some types of MPTCP options being passed;
   instead, the key differing characteristics are different paths and
   the presence of the SYN flag.

   MPTCP SYN packets on the first subflow of a connection contain the
   MP_CAPABLE option (Section 3.1).  If this is dropped, MPTCP SHOULD
   fall back to regular TCP.  If packets with the MP_JOIN option
   (Section 3.2) are dropped, the paths will simply not be used.

   If a middlebox strips options but otherwise passes the packets
   unchanged, MPTCP will behave safely.  If an MP_CAPABLE option is
   dropped on either the outgoing path or the return path, the
   initiating host can fall back to regular TCP, as illustrated in
   Figure 17 and discussed in Section 3.1.

                Host A                              Host B
                  |              Middlebox M            |
                  |                   |                 |
                  | SYN (MP_CAPABLE)  |        SYN      |
                  |-------------------|---------------->|
                  |                SYN/ACK              |
                  |<------------------------------------|
              a) MP_CAPABLE option stripped on outgoing path

                Host A                                Host B
                  |           SYN (MP_CAPABLE)            |
                  |-------------------------------------->|
                  |             Middlebox M               |
                  |                  |                    |
                  |    SYN/ACK       |SYN/ACK (MP_CAPABLE)|
                  |<-----------------|--------------------|
              b) MP_CAPABLE option stripped on return path

      Figure 17: Connection Setup with Middleboxes That Strip Options
                                from Packets

   Subflow SYNs contain the MP_JOIN option.  If this option is stripped
   on the outgoing path, the SYN will appear to be a regular SYN to
   Host B.  Depending on whether there is a listening socket on the
   target port, Host B will reply with either a SYN/ACK or a RST
   (subflow connection fails).  When Host A receives the SYN/ACK, it
   sends a RST because the SYN/ACK does not contain the MP_JOIN option
   and its token.  Either way, the subflow setup fails but otherwise
   does not affect the MPTCP connection as a whole.

   We now examine data flow with MPTCP, assuming that the flow is
   correctly set up, which implies that the options in the SYN packets
   were allowed through by the relevant middleboxes.  If options are
   allowed through and there is no resegmentation or coalescing to TCP
   segments, Multipath TCP flows can proceed without problems.

   The case when options get stripped on data packets is discussed in
   Section 3.7.  If only some MPTCP options are stripped, behavior is
   not deterministic.  If some Data Sequence Mappings are lost, the
   connection can continue so long as mappings exist for the subflow-
   level data (e.g., if multiple maps have been sent that reinforce each
   other).  If some subflow-level space is left unmapped, however, the
   subflow is treated as broken and is closed, using the process
   described in Section 3.7.  MPTCP should survive with a loss of some
   Data ACKs, but performance will degrade as the fraction of stripped
   options increases.  We do not expect such cases to appear in
   practice, though: most middleboxes will either strip all options or
   let them all through.

   We end this section with a list of middlebox classes, their behavior,
   and the elements in the MPTCP design that allow operation through
   such middleboxes.  Issues surrounding dropping packets with options
   or stripping options were discussed above and are not included here:

   *  NATs (Network Address (and port) Translators) [RFC3022] change the
      source address (and often the source port) of packets.  This means
      that a host will not know its public-facing address for signaling
      in MPTCP.  Therefore, MPTCP permits implicit address addition via
      the MP_JOIN option, and the handshake mechanism ensures that
      connection attempts to private addresses [RFC1918], since they are
      authenticated, will only set up subflows to the correct hosts.
      Explicit address removal is undertaken by an Address ID to allow
      no knowledge of the source address.

   *  Performance Enhancing Proxies (PEPs) [RFC3135] might proactively
      ACK data to increase performance.  MPTCP, however, relies on
      accurate congestion control signals from the end host, and
      non-MPTCP-aware PEPs will not be able to provide such signals.
      MPTCP will, therefore, fall back to single-path TCP or close the
      problematic subflow (see Section 3.7).

   *  Traffic normalizers [norm] may not allow holes in sequence
      numbers, and they may cache packets and retransmit the same data.
      MPTCP looks like standard TCP on the wire and will not retransmit
      different data on the same subflow sequence number.  In the event
      of a retransmission, the same data will be retransmitted on the
      original TCP subflow even if it is additionally retransmitted at
      the connection level on a different subflow.

   *  Firewalls [RFC2979] might perform Initial Sequence Number (ISN)
      randomization on TCP connections.  MPTCP uses relative sequence
      numbers in Data Sequence Mappings to cope with this.  Like NATs,
      firewalls will not permit many incoming connections, so MPTCP
      supports address signaling (ADD_ADDR) so that a multiaddressed
      host can invite its peer behind the firewall/NAT to connect out to
      its additional interface.

   *  Intrusion Detection Systems / Intrusion Prevention Systems
      (IDSs/IPSs) observe packet streams for patterns and content that
      could threaten a network.  MPTCP may require the instrumentation
      of additional paths, and an MPTCP-aware IDS or IPS would need to
      read MPTCP tokens to correlate data from multiple subflows to
      maintain comparable visibility into all of the traffic between
      devices.  Without such changes, an IDS would get an incomplete
      view of the traffic, increasing the risk of missing traffic of
      interest (false negatives) and increasing the chances of
      erroneously identifying a subflow as a risk due to only seeing
      partial data (false positives).

   *  Application-level middleboxes such as content-aware firewalls may
      alter the payload within a subflow -- for example, rewriting URIs
      in HTTP traffic.  MPTCP will detect such changes using the
      checksum and close the affected subflow(s), if there are other
      subflows that can be used.  If all subflows are affected, MPTCP
      will fall back to TCP, allowing such middleboxes to change the
      payload.  MPTCP-aware middleboxes should be able to adjust the
      payload and MPTCP metadata in order not to break the connection.

   In addition, all classes of middleboxes may affect TCP traffic in the
   following ways:

   *  TCP options may be removed, or packets with unknown options
      dropped, by many classes of middleboxes.  It is intended that the
      initial SYN exchange, with a TCP option, will be sufficient to
      identify the path's capabilities.  If such a packet does not get
      through, MPTCP will end up falling back to regular TCP.

   *  Segmentation/coalescing (e.g., TCP segmentation offloading) might
      copy options between packets and might strip some options.
      MPTCP's Data Sequence Mapping includes the relative subflow
      sequence number instead of using the sequence number in the
      segment.  In this way, the mapping is independent of the packets
      that carry it.

   *  The receive window may be shrunk by some middleboxes at the
      subflow level.  MPTCP will use the maximum window at the data
      level but will also obey subflow-specific windows.

7.  IANA Considerations

   This document obsoletes [RFC6824].  As such, IANA has updated several
   registries to point to this document.  In addition, this document
   creates one new registry.  These topics are described in the
   following subsections.

7.1.  TCP Option Kind Numbers

   IANA has updated the "TCP Option Kind Numbers" registry to point to
   this document for Multipath TCP, as shown in Table 1:

           +------+--------+-----------------------+-----------+
           | Kind | Length |        Meaning        | Reference |
           +======+========+=======================+===========+
           |  30  |   N    | Multipath TCP (MPTCP) |  RFC 8684 |
           +------+--------+-----------------------+-----------+

                      Table 1: TCP Option Kind Numbers

7.2.  MPTCP Option Subtypes

   The 4-bit MPTCP subtype in the "MPTCP Option Subtypes" subregistry
   under the "Transmission Control Protocol (TCP) Parameters" registry
   was defined in [RFC6824].  Since [RFC6824] is an Experimental RFC and
   not a Standards Track RFC, and since no further entries have occurred
   beyond those pointing to [RFC6824], IANA has replaced the existing
   registry with the contents of Table 2 and with the following
   explanatory note.

   Note: This registry specifies the MPTCP Option Subtypes for MPTCP v1,
   which obsoletes the Experimental MPTCP v0.  For the MPTCP v0
   subtypes, please refer to [RFC6824].

     +-------+-----------------+----------------------+-------------+
     | Value |      Symbol     |         Name         |  Reference  |
     +=======+=================+======================+=============+
     |  0x0  |    MP_CAPABLE   |  Multipath Capable   |  RFC 8684,  |
     |       |                 |                      | Section 3.1 |
     +-------+-----------------+----------------------+-------------+
     |  0x1  |     MP_JOIN     |   Join Connection    |  RFC 8684,  |
     |       |                 |                      | Section 3.2 |
     +-------+-----------------+----------------------+-------------+
     |  0x2  |       DSS       | Data Sequence Signal |  RFC 8684,  |
     |       |                 |  (Data ACK and Data  | Section 3.3 |
     |       |                 |  Sequence Mapping)   |             |
     +-------+-----------------+----------------------+-------------+
     |  0x3  |     ADD_ADDR    |     Add Address      |  RFC 8684,  |
     |       |                 |                      |   Section   |
     |       |                 |                      |    3.4.1    |
     +-------+-----------------+----------------------+-------------+
     |  0x4  |   REMOVE_ADDR   |    Remove Address    |  RFC 8684,  |
     |       |                 |                      |   Section   |
     |       |                 |                      |    3.4.2    |
     +-------+-----------------+----------------------+-------------+
     |  0x5  |     MP_PRIO     |    Change Subflow    |  RFC 8684,  |
     |       |                 |       Priority       |   Section   |
     |       |                 |                      |    3.3.8    |
     +-------+-----------------+----------------------+-------------+
     |  0x6  |     MP_FAIL     |       Fallback       |  RFC 8684,  |
     |       |                 |                      | Section 3.7 |
     +-------+-----------------+----------------------+-------------+
     |  0x7  |   MP_FASTCLOSE  |      Fast Close      |  RFC 8684,  |
     |       |                 |                      | Section 3.5 |
     +-------+-----------------+----------------------+-------------+
     |  0x8  |    MP_TCPRST    |    Subflow Reset     |  RFC 8684,  |
     |       |                 |                      | Section 3.6 |
     +-------+-----------------+----------------------+-------------+
     |  0xf  | MP_EXPERIMENTAL | Reserved for Private |             |
     |       |                 |         Use          |             |
     +-------+-----------------+----------------------+-------------+

                      Table 2: MPTCP Option Subtypes

   Values 0x9 through 0xe are currently unassigned.  Option 0xf is
   reserved for use by private experiments.  Its use may be formalized
   in a future specification.  Future assignments in this registry are
   to be defined by Standards Action as defined by [RFC8126].
   Assignments consist of the MPTCP subtype's symbolic name, its
   associated value, and a reference to its specification.

7.3.  MPTCP Handshake Algorithms

   The "MPTCP Handshake Algorithms" subregistry under the "Transmission
   Control Protocol (TCP) Parameters" registry was defined in [RFC6824].
   Since [RFC6824] is an Experimental RFC and not a Standards Track RFC,
   and since no further entries have occurred beyond those pointing to
   [RFC6824], IANA has replaced the existing registry with the contents
   of Table 3 and with the following explanatory note.

   Note: This registry specifies the MPTCP Handshake Algorithms for
   MPTCP v1, which obsoletes the Experimental MPTCP v0.  For the MPTCP
   v0 subtypes, please refer to [RFC6824].

       +----------+---------------------------------+-------------+
       | Flag Bit |             Meaning             |  Reference  |
       +==========+=================================+=============+
       |    A     |        Checksum required        |  RFC 8684,  |
       |          |                                 | Section 3.1 |
       +----------+---------------------------------+-------------+
       |    B     |          Extensibility          |  RFC 8684,  |
       |          |                                 | Section 3.1 |
       +----------+---------------------------------+-------------+
       |    C     | Do not attempt to establish new |  RFC 8684,  |
       |          | subflows to the source address. | Section 3.1 |
       +----------+---------------------------------+-------------+
       |   D-G    |            Unassigned           |             |
       +----------+---------------------------------+-------------+
       |    H     |           HMAC-SHA256           |  RFC 8684,  |
       |          |                                 | Section 3.2 |
       +----------+---------------------------------+-------------+

                   Table 3: MPTCP Handshake Algorithms

   Note that the meanings of bits "D" through "H" can be dependent upon
   bit "B", depending on how the Extensibility parameter is defined in
   future specifications; see Section 3.1 for more information.

   Future assignments in this registry are also to be defined by
   Standards Action as defined by [RFC8126].  Assignments consist of the
   value of the flags, a symbolic name for the algorithm, and a
   reference to its specification.

7.4.  MP_TCPRST Reason Codes

   IANA has created a further subregistry, "MPTCP MP_TCPRST Reason
   Codes" under the "Transmission Control Protocol (TCP) Parameters"
   registry, based on the reason code in the MP_TCPRST (Section 3.6)
   message.  Initial values for this registry are given in Table 4;
   future assignments are to be defined by Specification Required as
   defined by [RFC8126].  Assignments consist of the value of the code,
   a short description of its meaning, and a reference to its
   specification.  The maximum value is 0xff.

      +------+-----------------------------+-----------------------+
      | Code |           Meaning           |       Reference       |
      +======+=============================+=======================+
      | 0x00 |      Unspecified error      | RFC 8684, Section 3.6 |
      +------+-----------------------------+-----------------------+
      | 0x01 |     MPTCP-specific error    | RFC 8684, Section 3.6 |
      +------+-----------------------------+-----------------------+
      | 0x02 |      Lack of resources      | RFC 8684, Section 3.6 |
      +------+-----------------------------+-----------------------+
      | 0x03 | Administratively prohibited | RFC 8684, Section 3.6 |
      +------+-----------------------------+-----------------------+
      | 0x04 |  Too much outstanding data  | RFC 8684, Section 3.6 |
      +------+-----------------------------+-----------------------+
      | 0x05 |   Unacceptable performance  | RFC 8684, Section 3.6 |
      +------+-----------------------------+-----------------------+
      | 0x06 |    Middlebox interference   | RFC 8684, Section 3.6 |
      +------+-----------------------------+-----------------------+

                  Table 4: MPTCP MP_TCPRST Reason Codes

   As guidance to the designated expert [RFC8126], assignments should
   not normally be refused unless codepoint space is becoming scarce,
   provided that there is a clear distinction from other, already-
   existing codes and also provided that there is sufficient guidance
   for implementers both sending and receiving these codes.

8.  References

8.1.  Normative References

   [RFC0793]  Postel, J., "Transmission Control Protocol", STD 7,
              RFC 793, DOI 10.17487/RFC0793, September 1981,
              <https://www.rfc-editor.org/info/rfc793>.

   [RFC2104]  Krawczyk, H., Bellare, M., and R. Canetti, "HMAC: Keyed-
              Hashing for Message Authentication", RFC 2104,
              DOI 10.17487/RFC2104, February 1997,
              <https://www.rfc-editor.org/info/rfc2104>.

   [RFC2119]  Bradner, S., "Key words for use in RFCs to Indicate
              Requirement Levels", BCP 14, RFC 2119,
              DOI 10.17487/RFC2119, March 1997,
              <https://www.rfc-editor.org/info/rfc2119>.

   [RFC5961]  Ramaiah, A., Stewart, R., and M. Dalal, "Improving TCP's
              Robustness to Blind In-Window Attacks", RFC 5961,
              DOI 10.17487/RFC5961, August 2010,
              <https://www.rfc-editor.org/info/rfc5961>.

   [RFC6234]  Eastlake 3rd, D. and T. Hansen, "US Secure Hash Algorithms
              (SHA and SHA-based HMAC and HKDF)", RFC 6234,
              DOI 10.17487/RFC6234, May 2011,
              <https://www.rfc-editor.org/info/rfc6234>.

   [RFC8174]  Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC
              2119 Key Words", BCP 14, RFC 8174, DOI 10.17487/RFC8174,
              May 2017, <https://www.rfc-editor.org/info/rfc8174>.

8.2.  Informative References

   [deployments]
              Bonaventure, O. and S. Seo, "Multipath TCP Deployments",
              IETF Journal 2016, November 2016,
              <https://www.ietfjournal.org/multipath-tcp-deployments/>.

   [howhard]  Raiciu, C., Paasch, C., Barre, S., Ford, A., Honda, M.,
              Duchene, F., Bonaventure, O., and M. Handley, "How Hard
              Can It Be? Designing and Implementing a Deployable
              Multipath TCP", Usenix Symposium on Networked Systems
              Design and Implementation 2012, April 2012,
              <https://www.usenix.org/conference/nsdi12/technical-
              sessions/presentation/raiciu>.

   [norm]     Handley, M., Paxson, V., and C. Kreibich, "Network
              Intrusion Detection: Evasion, Traffic Normalization, and
              End-to-End Protocol Semantics", Usenix Security
              Symposium 2001, August 2001,
              <https://www.usenix.org/legacy/events/sec01/full_papers/
              handley/handley.pdf>.

-/
