/-! Rfc8684 text, part 4. -/

/- RFC 8684, verbatim:
      additional address(es).  In our example, A will send the ADD_ADDR
      option informing B of address/port A2.  The mix of using the
      SYN-based option and the ADD_ADDR option, including timeouts, is
      implementation specific and can be tailored to agree with local
      policy.

   *  If subflow A2-B1 is successfully set up, Host B can use the
      Address ID in the MP_JOIN option to correlate this source address
      with the ADD_ADDR option that will also arrive on an existing
      subflow; now B knows not to open A2-B1, ignoring the ADD_ADDR.
      Otherwise, if B has not received the A2-B1 MP_JOIN SYN but
      received the ADD_ADDR, it can try to initiate a new subflow from
      one or more of its addresses to address A2.  This permits new
      sessions to be opened if one host is behind a NAT.

   Other ways of using the two signaling mechanisms are possible; for
   instance, signaling addresses in other address families can only be
   done explicitly using the Add Address (ADD_ADDR) option.

3.4.1.  Address Advertisement

   The ADD_ADDR MPTCP option announces additional addresses (and,
   optionally, ports) on which a host can be reached (Figure 12).  This
   option can be used at any time during a connection, depending on when
   the sender wishes to enable multiple paths and/or when paths become
   available.  As with all MPTCP signals, the receiver MUST undertake
   standard TCP validity checks, e.g., per [RFC5961], before acting
   upon it.

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-------+---------------+
     |     Kind      |     Length    |Subtype|(rsv)|E|  Address ID   |
     +---------------+---------------+-------+-------+---------------+
     |           Address (IPv4: 4 octets / IPv6: 16 octets)          |
     +-------------------------------+-------------------------------+
     |   Port (2 octets, optional)   |                               |
     +-------------------------------+                               |
     |                Truncated HMAC (8 octets, if E=0)              |
     |                               +-------------------------------+
     |                               |
     +-------------------------------+

                  Figure 12: Add Address (ADD_ADDR) Option

   Every address has an Address ID that can be used for uniquely
   identifying the address within a connection for address removal.  The
   Address ID is also used to identify MP_JOIN options (see Section 3.2)
   relating to the same address, even when address translators are in
   use.  The Address ID MUST uniquely identify the address for the
   sender of the option (within the scope of the connection); the
   mechanism for allocating such IDs is implementation specific.

   All Address IDs learned via either MP_JOIN or ADD_ADDR SHOULD be
   stored by the receiver in a data structure that gathers all the
   Address-ID-to-address mappings for a connection (identified by a
   token pair).  In this way, there is a stored mapping between the
   Address ID, observed source address, and token pair for future
   processing of control information for a connection.  Note that an
   implementation MAY discard incoming address advertisements at will --
   for example, to avoid updating mapping state or because advertised
   addresses are of no use to it (for example, IPv6 addresses when it
   has IPv4 only).  Therefore, a host MUST treat address advertisements
   as soft state, and it MAY choose to refresh advertisements
   periodically.  Note also that an implementation MAY choose to cache
   these address advertisements even if they are not currently relevant
   but may be relevant in the future, such as IPv4 addresses when IPv6
   connectivity is available but IPv4 is awaiting DHCP.

   This option is shown in Figure 12.  The illustration is sized for
   IPv4 addresses.  For IPv6, the length of the address will be
   16 octets (instead of 4).

   The 2 octets that specify the TCP port number to use are optional,
   and their presence can be inferred from the length of the option.
   Although it is expected that the majority of use cases will use the
   same port pairs as those used for the initial subflow (e.g., port 80
   remains port 80 on all subflows, as does the ephemeral port at the
   client), there may be cases (such as port-based load balancing) where
   the explicit specification of a different port is required.  If no
   port is specified, MPTCP SHOULD attempt to connect to the specified
   address on the same port as the port that is already in use by the
   subflow on which the ADD_ADDR signal was sent; this is discussed in
   more detail in Section 3.9.

   The Truncated HMAC parameter present in this option is the rightmost
   64 bits of an HMAC, negotiated and calculated in the same way as for
   MP_JOIN as described in Section 3.2.  For this specification of
   MPTCP, as there is only one hash algorithm option specified, this
   will be HMAC as defined in [RFC2104], using the SHA-256 hash
   algorithm [RFC6234].  In the same way as for MP_JOIN, the key for the
   HMAC algorithm, in the case of the message transmitted by Host A,
   will be Key-A followed by Key-B, and in the case of Host B, Key-B
   followed by Key-A.  These are the keys that were exchanged in the
   original MP_CAPABLE handshake.  The message for the HMAC is the
   Address ID, IP address, and port that precede the HMAC in the
   ADD_ADDR option.  If the port is not present in the ADD_ADDR option,
   the HMAC message will nevertheless include 2 octets of value zero.
   The rationale for the HMAC is to prevent unauthorized entities from
   injecting ADD_ADDR signals in an attempt to hijack a connection.
   Note that, additionally, the presence of this HMAC prevents the
   address from being changed in flight unless the key is known by an
   intermediary.  If a host receives an ADD_ADDR option for which it
   cannot validate the HMAC, it SHOULD silently ignore the option.

   A set of four flags is present after the subtype and before the
   Address ID.  Only the rightmost bit -- labeled "E" -- is assigned in
   this specification.  The other bits are currently unassigned; they
   MUST be set to 0 by a sender and MUST be ignored by the receiver.

   The "E" flag exists to provide reliability for this option.  Because
   this option will often be sent on pure ACKs, there is no guarantee of
   reliability.  Therefore, a receiver receiving a fresh ADD_ADDR option
   (where E=0) will send the same option back to the sender, but not
   including the HMAC and with E=1, to indicate receipt.  According to
   local policy, the lack of this type of "echo" can indicate to the
   initial ADD_ADDR sender that the ADD_ADDR needs to be retransmitted.

   Due to the proliferation of NATs, it is reasonably likely that one
   host may attempt to advertise private addresses [RFC1918].  It is not
   desirable to prohibit this behavior, since there may be cases where
   both hosts have additional interfaces on the same private network,
   and a host MAY advertise such addresses.  The MP_JOIN handshake to
   create a new subflow (Section 3.2) provides mechanisms to minimize
   security risks.  The MP_JOIN message contains a 32-bit token that
   uniquely identifies the connection to the receiving host.  If the
   token is unknown, the host will respond with a RST.  In the unlikely
   event that the token is valid at the receiving host, subflow setup
   will continue, but the HMAC exchange must occur for authentication.
   The HMAC exchange will fail and will provide sufficient protection
   against two unconnected hosts accidentally setting up a new subflow
   upon the signal of a private address.  Further security
   considerations around the issue of ADD_ADDR messages that
   accidentally misdirect, or maliciously direct, new MP_JOIN attempts
   are discussed in Section 5.

   A host that receives an ADD_ADDR but finds that a connection set up
   to that IP address and port number is unsuccessful SHOULD NOT perform
   further connection attempts to this address/port combination for this
   connection.  A sender that wants to trigger a new incoming connection
   attempt on a previously advertised address/port combination can
   therefore refresh ADD_ADDR information by sending the option again.

   A host can therefore send an ADD_ADDR message with an already-
   assigned Address ID, but the address MUST be the same as the address
   previously assigned to this Address ID.  A new ADD_ADDR may have the
   same port number or a different port number.  If the port number is
   different, the receiving host SHOULD try to set up a new subflow to
   this new address/port combination.

   A host wishing to replace an existing Address ID MUST first remove
   the existing one (Section 3.4.2).

   During normal MPTCP operation, it is unlikely that there will be
   sufficient TCP option space for ADD_ADDR to be included along with
   those for data sequence numbering (Section 3.3.1).  Therefore, it is
   expected that an MPTCP implementation will send the ADD_ADDR option
   on separate ACKs.  As discussed earlier, however, an MPTCP
   implementation MUST NOT treat duplicate ACKs with any MPTCP option,
   with the exception of the DSS option, as indications of congestion
   [RFC5681], and an MPTCP implementation SHOULD NOT send more than two
   duplicate ACKs in a row for signaling purposes.

3.4.2.  Remove Address

   If, during the lifetime of an MPTCP connection, a previously
   announced address becomes invalid (e.g., if the interface disappears
   or an IPv6 address is no longer preferred), the affected host SHOULD
   announce this situation so that the peer can remove subflows related
   to this address.  Even if an address is not in use by an MPTCP
   connection, if it has been previously announced, an implementation
   SHOULD announce its removal.  A host MAY also choose to announce that
   a valid IP address should not be used any longer -- for example, for
   make-before-break session continuity.

   This is achieved through the Remove Address (REMOVE_ADDR) option
   (Figure 13), which will remove a previously added address (or list of
   addresses) from a connection and terminate any subflows currently
   using that address.

                        1                   2                   3
    0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
   +---------------+---------------+-------+-------+---------------+
   |     Kind      |Length = 3 + n |Subtype|(resvd)|   Address ID  | ...
   +---------------+---------------+-------+-------+---------------+
                              (followed by n-1 Address IDs, if required)

               Figure 13: Remove Address (REMOVE_ADDR) Option

   For security purposes, if a host receives a REMOVE_ADDR option, it
   must ensure that the affected path or paths are no longer in use
   before it instigates closure.  The receipt of REMOVE_ADDR SHOULD
   first trigger the sending of a TCP keepalive [RFC1122] on the path,
   and if a response is received, the path SHOULD NOT be removed.  If
   the path is found to still be alive, the receiving host SHOULD no
   longer use the specified address for future connections, but it is
   the responsibility of the host that sent the REMOVE_ADDR to shut down
   the subflow.  Before the address is removed, the requesting host MAY
   also use MP_PRIO (Section 3.3.8) to request that a path no longer be
   used.  Typical TCP validity tests on the subflow (e.g., ensuring that
   sequence and ACK numbers are correct) MUST also be undertaken.  An
   implementation can use indications of these test failures as part of
   intrusion detection or error logging.

   The sending and receipt (if no keepalive response was received) of
   this message SHOULD trigger the sending of RSTs by both hosts on the
   affected subflow(s) (if possible), as a courtesy, to allow the
   cleanup of middlebox state before cleaning up any local state.

   Address removal is undertaken according to the Address ID, so as to
   permit the use of NATs and other middleboxes that rewrite source
   addresses.  If an Address ID is not known, the receiver will silently
   ignore the request.

   A subflow that is still functioning MUST be closed with a FIN
   exchange as in regular TCP, rather than using this option.  For more
   information, see Section 3.3.3.

3.5.  Fast Close

   Regular TCP has the means of sending a RST signal to abruptly close a
   connection.  With MPTCP, a regular RST only has the scope of the
   subflow; it will only close the applicable subflow and will not
   affect the remaining subflows.  MPTCP's connection will stay alive at
   the data level, in order to permit break-before-make handover between
   subflows.  It is therefore necessary to provide an MPTCP-level
   "reset" to allow the abrupt closure of the whole MPTCP connection;
   this is done via the MP_FASTCLOSE option.

   MP_FASTCLOSE is used to indicate to the peer that the connection will
   be abruptly closed and no data will be accepted anymore.  The reasons
   for triggering an MP_FASTCLOSE are implementation specific.  Regular
   TCP does not allow the sending of a RST while the connection is in a
   synchronized state [RFC0793].  Nevertheless, implementations allow
   the sending of a RST in this state if, for example, the operating
   system is running out of resources.  In these cases, MPTCP should
   send the MP_FASTCLOSE.  This option is illustrated in Figure 14.

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-----------------------+
     |     Kind      |    Length     |Subtype|      (reserved)       |
     +---------------+---------------+-------+-----------------------+
     |                      Option Receiver's Key                    |
     |                            (64 bits)                          |
     |                                                               |
     +---------------------------------------------------------------+

                Figure 14: Fast Close (MP_FASTCLOSE) Option

   If Host A wants to force the closure of an MPTCP connection, it can
   do so via two options:

   *  Option A (ACK): Host A sends an ACK containing the MP_FASTCLOSE
      option on one subflow, containing the key of Host B as declared in
      the initial connection handshake.  On all the other subflows,
      Host A sends a regular TCP RST to close these subflows and tears
      them down.  Host A now enters FASTCLOSE_WAIT state.

   *  Option R (RST): Host A sends a RST containing the MP_FASTCLOSE
      option on all subflows, containing the key of Host B as declared
      in the initial connection handshake.  Host A can tear down the
      subflows and the connection immediately.

   If Host A decides to force the closure by using Option A and sending
   an ACK with the MP_FASTCLOSE option, the connection shall proceed as
   follows:

   *  Upon receipt of an ACK with MP_FASTCLOSE by Host B, containing the
      valid key, Host B answers on the same subflow with a TCP RST and
      tears down all subflows also through sending TCP RST signals.
      Host B can now close the whole MPTCP connection (it transitions
      directly to CLOSED state).

   *  As soon as Host A has received the TCP RST on the remaining
      subflow, it can close this subflow and tear down the whole
      connection (transition from FASTCLOSE_WAIT state to CLOSED state).
      If Host A receives an MP_FASTCLOSE instead of a TCP RST, both
      hosts attempted fast closure simultaneously.  Host A should reply
      with a TCP RST and tear down the connection.

   *  If Host A does not receive a TCP RST in reply to its MP_FASTCLOSE
      after one retransmission timeout (RTO) (the RTO of the subflow
      where the MP_FASTCLOSE has been sent), it SHOULD retransmit the
      MP_FASTCLOSE.  To keep this connection from being retained for a
      long time, the number of retransmissions SHOULD be limited; this
      limit is implementation specific.  A RECOMMENDED number is 3.  If
      no TCP RST is received in response, Host A SHOULD send a TCP RST
      with the MP_FASTCLOSE option itself when it releases state in
      order to clear any remaining state at middleboxes.

   If, however, Host A decides to force the closure by using Option R
   and sending a RST with the MP_FASTCLOSE option, Host B will act as
   follows: upon receipt of a RST with MP_FASTCLOSE, containing the
   valid key, Host B tears down all subflows by sending a TCP RST.
   Host B can now close the whole MPTCP connection (it transitions
   directly to CLOSED state).

3.6.  Subflow Reset

   An implementation of MPTCP may also need to send a regular TCP RST to
   force the closure of a subflow.  A host sends a TCP RST in order to
   close a subflow or reject an attempt to open a subflow (MP_JOIN).  In
   order to let the receiving host know why a subflow is being closed or
   rejected, the TCP RST packet MAY include the MP_TCPRST option
   (Figure 15).  The host MAY use this information to decide, for
   example, whether it tries to re-establish the subflow immediately,
   later, or never.

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-----------------------+
     |     Kind      |    Length     |Subtype|U|V|W|T|    Reason     |
     +---------------+---------------+-------+-----------------------+

                Figure 15: TCP RST Reason (MP_TCPRST) Option

   The MP_TCPRST option contains a reason code that allows the sender of
   the option to provide more information about the reason for the
   termination of the subflow.  Using 12 bits of option space, the first
   4 bits are reserved for flags (only one of which is currently
   defined), and the remaining octet is used to express a reason code
   for this subflow termination, from which a receiver MAY infer
   information about the usability of this path.

   The "T" flag is used by the sender to indicate whether the error
   condition that is reported is Transient ("T" bit set to 1) or
   Permanent ("T" bit set to 0).  If the error condition is considered
   to be Transient by the sender of the RST segment, the recipient of
   this segment MAY try to re-establish a subflow for this connection
   over the failed path.  The time at which a receiver may try to
   re-establish this subflow is implementation specific but SHOULD take
   into account the properties of the failure as defined by the provided
   reason code.  If the error condition is considered to be Permanent,
   the receiver of the RST segment SHOULD NOT try to re-establish a
   subflow for this connection over this path.  The "U", "V", and "W"
   flags are not defined by this specification and are reserved for
   future use.  An implementation of this specification MUST set these
   flags to 0, and a receiver MUST ignore them.

   "Reason" is an 8-bit field that indicates the reason code for the
   termination of the subflow.  The following codes are defined in this
   document:

   *  Unspecified error (code 0x00).  This is the default error; it
      implies that the subflow is no longer available.  The presence of
      this option shows that the RST was generated by an MPTCP-aware
      device.

   *  MPTCP-specific error (code 0x01).  An error has been detected in
      the processing of MPTCP options.  This is the usual reason code to
      return in the cases where a RST is being sent to close a subflow
      because of an invalid response.

   *  Lack of resources (code 0x02).  This code indicates that the
      sending host does not have enough resources to support the
      terminated subflow.

   *  Administratively prohibited (code 0x03).  This code indicates that
      the requested subflow is prohibited by the policies of the sending
      host.

   *  Too much outstanding data (code 0x04).  This code indicates that
      there is an excessive amount of data that needs to be transmitted
      over the terminated subflow while having already been acknowledged
      over one or more other subflows.  This may occur if a path has
      been unavailable for a short period and it is more efficient to
      reset and start again than it is to retransmit the queued data.

   *  Unacceptable performance (code 0x05).  This code indicates that
      the performance of this subflow was too low compared to the other
      subflows of this Multipath TCP connection.

   *  Middlebox interference (code 0x06).  Middlebox interference has
      been detected over this subflow, making MPTCP signaling invalid.
      For example, this may be sent if the checksum does not validate.

3.7.  Fallback

   Sometimes, middleboxes will exist on a path that could prevent the
   operation of MPTCP.  MPTCP has been designed to cope with many
   middlebox modifications (see Section 6), but there are still some
   cases where a subflow could fail to operate within the MPTCP
   requirements.  Notably, these cases are the following: the loss of
   MPTCP options on a path and the modification of payload data.  If
   such an event occurs, it is necessary to "fall back" to the previous,
   safe operation.  This may be either falling back to regular TCP or
   removing a problematic subflow.

   At the start of an MPTCP connection (i.e., the first subflow), it is
   important to ensure that the path is fully MPTCP capable and the
   necessary MPTCP options can reach each host.  The handshake as
   described in Section 3.1 SHOULD fall back to regular TCP if either of
   the SYN messages does not have the MPTCP options: this is the same,
   and desired, behavior in the case where a host is not MPTCP capable
   or the path does not support the MPTCP options.  When attempting to
   join an existing MPTCP connection (Section 3.2), if a path is not
   MPTCP capable and the MPTCP options do not get through on the SYNs,
   the subflow will be closed according to the MP_JOIN logic.

   There is, however, another corner case that should be addressed: the
   case where MPTCP options get through on the SYN but not on regular
   packets.  If the subflow is the first subflow and thus all data in
   flight is contiguous, this situation can be resolved by using the
   following rules:

   *  A sender MUST include a DSS option with Data Sequence Mapping in
      every segment until one of the sent segments has been acknowledged
      with a DSS option containing a Data ACK.  Upon reception of the
      acknowledgment, the sender has the confirmation that the DSS
      option passes in both directions and may choose to send fewer DSS
      options than once per segment.

   *  If, however, an ACK is received for data (not just for the SYN)
      without a DSS option containing a Data ACK, the sender determines
      that the path is not MPTCP capable.  In the case of this occurring
      on an additional subflow (i.e., one started with MP_JOIN), the
      host MUST close the subflow with a RST, which SHOULD contain an
      MP_TCPRST option (Section 3.6) with a "Middlebox interference"
      reason code.

   *  In the case of such an ACK being received on the first subflow
      (i.e., that started with MP_CAPABLE), before any additional
      subflows are added, the implementation MUST drop out of MPTCP mode
      and fall back to regular TCP.  The sender will send one final Data
      Sequence Mapping, with the Data-Level Length value of 0 indicating
      an infinite mapping (to inform the other end in case the path
      drops options in one direction only), and then revert to sending
      data on the single subflow without any MPTCP options.

   *  If a subflow breaks during operation, e.g., if it is rerouted and
      MPTCP options are no longer permitted, then once this is detected
      (by the subflow-level receive buffer filling up, since there is no
      mapping available in order to DATA_ACK this data), the subflow
      SHOULD be treated as broken and closed with a RST, since no data
      can be delivered to the application layer and no fallback signal
      can be reliably sent.  This RST SHOULD include the MP_TCPRST
      option (Section 3.6) with a "Middlebox interference" reason code.

   These rules should cover all cases where such a failure could happen
   -- whether it's on the forward or reverse path and whether the server
   or the client first sends data.

   So far, this section has discussed the loss of MPTCP options, either
   initially or during the course of the connection.  As described in
   Section 3.3, each portion of data for which there is a mapping is
   protected by a checksum, if checksums have been negotiated.  This
   mechanism is used to detect if middleboxes have made any adjustments
   to the payload (added, removed, or changed data).  A checksum will
   fail if the data has been changed in any way.  The use of a checksum
   will also detect whether the length of data on the subflow is
   increased or decreased, and this means the Data Sequence Mapping is
   no longer valid.  The sender no longer knows what subflow-level
   sequence number the receiver is genuinely operating at (the middlebox
   will be faking ACKs in return), and it cannot signal any further
   mappings.  Furthermore, in addition to the possibility of payload
   modifications that are valid at the application layer, it is possible
   that such modifications could be triggered across MPTCP segment
   boundaries, corrupting the data.  Therefore, all data from the start
   of the segment that failed the checksum onward is not trustworthy.

   Note that if checksum usage has not been negotiated, this fallback
   mechanism cannot be used unless there is some higher-layer or
   lower-layer signal to inform the MPTCP implementation that the
   payload has been tampered with.

   When multiple subflows are in use, the data in flight on a subflow
   will likely involve data that is not contiguously part of the
   connection-level stream, since segments will be spread across the
   multiple subflows.  Due to the problems identified above, it is not
   possible to determine what adjustments have been done to the data
   (notably, any changes to the subflow sequence numbering).  Therefore,
   it is not possible to recover the subflow, and the affected subflow
   must be immediately closed with a RST that includes an MP_FAIL option
   (Figure 16), which defines the data sequence number at the start of
   the segment (defined by the Data Sequence Mapping) that had the
   checksum failure.  Note that the MP_FAIL option requires the use of
   the full 64-bit sequence number, even if 32-bit sequence numbers are
   normally in use in the DSS signals on the path.

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+----------------------+
     |     Kind      |   Length=12   |Subtype|      (reserved)      |
     +---------------+---------------+-------+----------------------+
     |                                                              |
     |                 Data Sequence Number (8 octets)              |
     |                                                              |
     +--------------------------------------------------------------+

                    Figure 16: Fallback (MP_FAIL) Option

   The receiver of this option MUST discard all data following the data
   sequence number specified.  Failed data MUST NOT be DATA_ACKed and so
   will be retransmitted on other subflows (Section 3.3.6).

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.

   In the rare case that the data is not contiguous (which could happen
   when there is only one subflow but it is retransmitting data from a
   subflow that has recently been uncleanly closed), the receiver MUST
   close the subflow with a RST with MP_FAIL.  The receiver MUST discard
   all data that follows the data sequence number specified.  The sender
   MAY attempt to create a new subflow belonging to the same connection
   and, if it chooses to do so, SHOULD immediately place the single
   subflow in single-path mode by setting an infinite Data Sequence
   Mapping.  This mapping will begin from the data-level sequence number
   that was declared in the MP_FAIL.

   After a sender signals an infinite mapping, it MUST only use subflow
   ACKs to clear its send buffer.  This is because Data ACKs may become
   misaligned with the subflow ACKs when middleboxes insert or delete
   data.  The receiver SHOULD stop generating Data ACKs after it
   receives an infinite mapping.

   When a connection has fallen back with an infinite mapping, only one
   subflow can send data; otherwise, the receiver would not know how to
   reorder the data.  In practice, this means that all MPTCP subflows
   will have to be terminated except one.  Once MPTCP falls back to
   regular TCP, it MUST NOT revert to MPTCP later in the connection.

   It should be emphasized that MPTCP is not attempting to prevent the
   use of middleboxes that want to adjust the payload.  An MPTCP-aware
   middlebox could provide such functionality by also rewriting
   checksums.

3.8.  Error Handling

   In addition to the fallback mechanism described above, the standard
   classes of TCP errors may need to be handled in an MPTCP-specific
   way.  Note that changing semantics -- such as the relevance of a RST
   -- are covered in Section 4.  Where possible, we do not want to
   deviate from regular TCP behavior.

   The following list covers possible errors and the appropriate MPTCP
   behavior:

   *  Unknown token in MP_JOIN (or HMAC failure in MP_JOIN ACK, or
      missing MP_JOIN in SYN/ACK response): send RST (analogous to TCP's
      behavior on an unknown port)

   *  DSN out of window (during normal operation): drop the data; do not
      send Data ACKs

   *  Remove request for unknown Address ID: silently ignore

3.9.  Heuristics

   There are a number of heuristics that are needed for performance or
   deployment but that are not required for protocol correctness.  In
   this section, we detail such heuristics.  Note that discussions of
   buffering and certain sender and receiver window behaviors are
   presented in Sections 3.3.4 and 3.3.5, and retransmission is
   discussed in Section 3.3.6.

3.9.1.  Port Usage

   Under typical operation, an MPTCP implementation SHOULD use the same
   ports as the ports that are already in use.  In other words, the
   destination port of a SYN containing an MP_JOIN option SHOULD be the
   same as the remote port of the first subflow in the connection.  The
   local port for such SYNs SHOULD also be the same as the port for the
   first subflow (and as such, an implementation SHOULD reserve
   ephemeral ports across all local IP addresses), although there may be
   cases where this is infeasible.  This strategy is intended to
   maximize the probability of the SYN being permitted by a firewall or
   NAT at the recipient and to avoid confusing any network-monitoring
   software.

   There may also be cases, however, where a host wishes to signal that
   a specific port should be used; this facility is provided in the
   ADD_ADDR option as documented in Section 3.4.1.  It is therefore
   feasible to allow multiple subflows between the same two addresses
   but using different port pairs, and such a facility could be used to
   allow load balancing within the network based on 5-tuples (e.g., some
   ECMP implementations [RFC2992]).

3.9.2.  Delayed Subflow Start and Subflow Symmetry

   Many TCP connections are short-lived and consist only of a few
   segments, and so the overhead of using MPTCP outweighs any benefits.
   A heuristic is required, therefore, to decide when to start using
   additional subflows in an MPTCP connection.  Experimental deployments
   have shown that MPTCP can be applied in a range of scenarios, so an
   implementation will likely need to take into account such factors as
   the type of traffic being sent and the duration of the session; this
   information MAY be signaled by the application layer.

   However, for standard TCP traffic, a suggested general-purpose
   heuristic that an implementation MAY choose to employ is as follows.

   If a host has data buffered for its peer (which implies that the
   application has received a request for data), the host opens one
   subflow for each initial window's worth of data that is buffered.

   Consideration should also be given to limiting the rate of adding new
   subflows, as well as limiting the total number of subflows open for a
   particular connection.  A host may choose to vary these values based
   on its load or knowledge of traffic and path characteristics.

   Note that this heuristic alone is probably insufficient.  Traffic for
   many common applications, such as downloads, is highly asymmetric,
   and the host that is multihomed may well be the client that will
   never fill its buffers and thus never use MPTCP according to this
   heuristic.  Advanced APIs that allow an application to signal its
   traffic requirements would aid in these decisions.

   An additional time-based heuristic could be applied, opening
   additional subflows after a given period of time has passed.  This
   would alleviate the above issue and also provide resilience for
   low-bandwidth but long-lived applications.
-/
