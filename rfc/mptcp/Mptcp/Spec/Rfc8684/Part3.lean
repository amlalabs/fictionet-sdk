/-! Rfc8684 text, part 3. -/

/- RFC 8684, verbatim:
   5-tuples will be mapped to the local connection identifier (token).
   Note that Host A will know its local token for the subflow even
   though it is not sent on the wire -- only the responder's token is
   sent.

3.3.  MPTCP Operation and Data Transfer

   This section discusses the operation of MPTCP for data transfer.  At
   a high level, an MPTCP implementation will take one input data stream
   from an application and split it into one or more subflows, with
   sufficient control information to allow it to be reassembled and
   delivered reliably and in order to the recipient application.  The
   following subsections define this behavior in detail.

   The Data Sequence Mapping and the Data ACK are signaled in the DSS
   option (Figure 9).  Either or both can be signaled in one DSS,
   depending on the flags set.  The Data Sequence Mapping defines how
   the sequence space on the subflow maps to the connection level, and
   the Data ACK acknowledges receipt of data at the connection level.
   These functions are described in more detail in the following two
   subsections.

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+----------------------+
     |     Kind      |    Length     |Subtype| (reserved) |F|m|M|a|A|
     +---------------+---------------+-------+----------------------+
     |           Data ACK (4 or 8 octets, depending on flags)       |
     +--------------------------------------------------------------+
     |   Data Sequence Number (4 or 8 octets, depending on flags)   |
     +--------------------------------------------------------------+
     |              Subflow Sequence Number (4 octets)              |
     +-------------------------------+------------------------------+
     |  Data-Level Length (2 octets) |      Checksum (2 octets)     |
     +-------------------------------+------------------------------+

                Figure 9: Data Sequence Signal (DSS) Option

   The flags, when set, define the contents of this option, as follows:

   *  A = Data ACK present

   *  a = Data ACK is 8 octets (if not set, Data ACK is 4 octets)

   *  M = Data Sequence Number (DSN), Subflow Sequence Number (SSN),
      Data-Level Length, and Checksum (if negotiated) present

   *  m = Data Sequence Number is 8 octets (if not set, DSN is 4 octets)

   The flags "a" and "m" only have meaning if the corresponding "A" or
   "M" flags are set; otherwise, they will be ignored.  The maximum
   length of this option, with all flags set, is 28 octets.

   The "F" flag indicates "Data FIN".  If present, this means that this
   mapping covers the final data from the sender.  This is the
   connection-level equivalent of the FIN flag in single-path TCP.  A
   connection is not closed unless there has been a Data FIN exchange,
   an MP_FASTCLOSE (Section 3.5) message, or an implementation-specific
   connection-level send timeout.  The purpose of the Data FIN and the
   interactions between this flag, the subflow-level FIN flag, and the
   Data Sequence Mapping are described in Section 3.3.3.  The remaining
   reserved bits MUST be set to 0 by an implementation of this
   specification.

   Note that the checksum is only present in this option if the use of
   MPTCP checksumming has been negotiated at the MP_CAPABLE handshake
   (see Section 3.1).  The presence of the checksum can be inferred from
   the length of the option.  If a checksum is present but its use had
   not been negotiated in the MP_CAPABLE handshake, the receiver MUST
   close the subflow with a RST, as it is not behaving as negotiated.
   If a checksum is not present when its use has been negotiated, the
   receiver MUST close the subflow with a RST, as it is considered
   broken.  In both cases, this RST SHOULD be accompanied by an
   MP_TCPRST option (Section 3.6) with the reason code for an "MPTCP-
   specific error".

3.3.1.  Data Sequence Mapping

   The data stream as a whole can be reassembled through the use of the
   Data Sequence Mapping components of the DSS option (Figure 9), which
   define the mapping from the subflow sequence number to the data
   sequence number.  This is used by the receiver to ensure in-order
   delivery to the application layer.  Meanwhile, the subflow-level
   sequence numbers (i.e., the regular sequence numbers in the TCP
   header) are only relevant to the subflow.  It is expected (but not
   mandated) that SACK [RFC2018] will be used at the subflow level to
   improve efficiency.

   The Data Sequence Mapping specifies a mapping from the subflow
   sequence space to the data sequence space.  This is expressed in
   terms of starting sequence numbers for the subflow and the data
   level, and a length of bytes for which this mapping is valid.  This
   explicit mapping for a range of data, rather than per-packet
   signaling, was chosen to assist with compatibility with situations
   where TCP/IP segmentation or coalescing is undertaken separately from
   the stack that is generating the data flow (e.g., through the use of
   TCP segmentation offloading on network interface cards, or by
   middleboxes such as Performance Enhancing Proxies (PEPs) [RFC3135]).
   It also allows a single mapping to cover many packets; this may be
   useful in bulk-transfer situations.

   A mapping is fixed, in that the subflow sequence number is bound to
   the data sequence number after the mapping has been processed.  A
   sender MUST NOT change this mapping after it has been declared;
   however, the same data sequence number can be mapped to by different
   subflows for retransmission purposes (see Section 3.3.6).  This would
   also permit the same data to be sent simultaneously on multiple
   subflows for resilience or efficiency purposes, especially in the
   case of lossy links.  Although the detailed specification of such
   operation is outside the scope of this document, an implementation
   SHOULD treat the first data that is received at a subflow for the
   data sequence space as the data that should be delivered to the
   application, and any subsequent data for that sequence space SHOULD
   be ignored.

   The data sequence number is specified as an absolute value, whereas
   the subflow sequence numbering is relative (the SYN at the start of
   the subflow has a relative subflow sequence number of 0).  This is
   done to allow middleboxes to change the Initial Sequence Number (ISN)
   of a subflow, such as firewalls that undertake ISN randomization.

   The Data Sequence Mapping also contains a checksum of the data that
   this mapping covers, if the use of checksums has been negotiated at
   the MP_CAPABLE exchange.  Checksums are used to detect if the payload
   has been adjusted in any way by a non-MPTCP-aware middlebox.  If this
   checksum fails, it will trigger a failure of the subflow, or a
   fallback to regular TCP, as documented in Section 3.7, since MPTCP
   can no longer reliably know the subflow sequence space at the
   receiver to build Data Sequence Mappings.  Without checksumming
   enabled, corrupt data may be delivered to the application if a
   middlebox alters segment boundaries, alters content, or does not
   deliver all segments covered by a Data Sequence Mapping.  It is
   therefore RECOMMENDED that checksumming be used, unless it is known
   that the network path contains no such devices.

   The checksum algorithm used is the standard TCP checksum [RFC0793],
   operating over the data covered by this mapping, along with a
   pseudo-header as shown in Figure 10.

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +--------------------------------------------------------------+
     |                                                              |
     |                Data Sequence Number (8 octets)               |
     |                                                              |
     +--------------------------------------------------------------+
     |              Subflow Sequence Number (4 octets)              |
     +-------------------------------+------------------------------+
     |  Data-Level Length (2 octets) |        Zeros (2 octets)      |
     +-------------------------------+------------------------------+

                 Figure 10: Pseudo-Header for DSS Checksum

   Note that the data sequence number used in the pseudo-header is
   always the 64-bit value, irrespective of what length is used in the
   DSS option itself.  The standard TCP checksum algorithm has been
   chosen, since it will be calculated anyway for the TCP subflow, and
   if calculated first over the data before adding the pseudo-headers,
   it only needs to be calculated once.  Furthermore, since the TCP
   checksum is additive, the checksum for a DSN_MAP can be constructed
   by simply adding together the checksums for the data of each
   constituent TCP segment and adding the checksum for the DSS
   pseudo-header.

   Note that checksumming relies on the TCP subflow containing
   contiguous data; therefore, a TCP subflow MUST NOT use the Urgent
   Pointer to interrupt an existing mapping.  Further note, however,
   that if Urgent data is received on a subflow, it SHOULD be mapped to
   the data sequence space and delivered to the application, analogous
   to Urgent data in regular TCP.

   To avoid possible deadlock scenarios, subflow-level processing should
   be undertaken separately from processing at the connection level.
   Therefore, even if a mapping does not exist from the subflow space to
   the data-level space, the data SHOULD still be ACKed at the subflow
   (if it is in-window).  This data cannot, however, be acknowledged at
   the data level (Section 3.3.2) because its data sequence numbers are
   unknown.  Implementations MAY hold onto such unmapped data for a
   short while, in the expectation that a mapping will arrive shortly.
   Such unmapped data cannot be counted as being within the connection-
   level receive window because this is relative to the data sequence
   numbers, so if the receiver runs out of memory to hold this data, it
   will have to be discarded.  If a mapping for that subflow-level
   sequence space does not arrive within a receive window of data, that
   subflow SHOULD be treated as broken, closed with a RST, and any
   unmapped data silently discarded.

   Data sequence numbers are always 64-bit quantities and MUST be
   maintained as such in implementations.  If a connection is
   progressing at a slow rate, so protection against wrapped sequence
   numbers is not required, then an implementation MAY include just the
   lower 32 bits of the data sequence number in the Data Sequence
   Mapping and/or Data ACK as an optimization, and an implementation can
   make this choice independently for each packet.  An implementation
   MUST be able to receive and process both 64-bit and 32-bit sequence
   number values, but it is not required that an implementation be able
   to send both.

   An implementation MUST send the full 64-bit data sequence number if
   it is transmitting at a sufficiently high rate that the 32-bit value
   could wrap within the Maximum Segment Lifetime (MSL) [RFC7323].  The
   lengths of the DSNs used in these values (which may be different) are
   declared with flags in the DSS option.  Implementations MUST accept a
   32-bit DSN and implicitly promote it to a 64-bit quantity by
   incrementing the upper 32 bits of the sequence number each time the
   lower 32 bits wrap.  A sanity check MUST be implemented to ensure
   that a wrap occurs at an expected time (e.g., the sequence number
   jumps from a very high number to a very low number) and is not
   triggered by out-of-order packets.

   As with the standard TCP sequence number, the data sequence number
   should not start at zero, but at a random value to make blind session
   hijacking harder.  This specification requires setting the IDSN of
   each host to the least significant 64 bits of the SHA-256 hash of the
   host's key, as described in Section 3.1.  This is also required in
   order for the receiver to know what the expected IDSN is and thus
   determine if any initial connection-level packets are missing; this
   is particularly relevant if two subflows start transmitting
   simultaneously.

   The mapping provided by a Data Sequence Mapping MUST apply to some or
   all of the subflow sequence space in the TCP segment that carries the
   option.  It does not need to be included in every MPTCP packet, as
   long as the subflow sequence space in that packet is covered by a
   mapping known at the receiver.  This can be used to reduce overhead
   in cases where the mapping is known in advance.  One such case is
   when there is a single subflow between the hosts, and another is when
   segments of data are scheduled in larger-than-packet-sized chunks.

   An "infinite" mapping can be used to fall back to regular TCP by
   mapping the subflow-level data to the connection-level data for the
   remainder of the connection (see Section 3.7).  This is achieved by
   setting the Data-Level Length field of the DSS option to the reserved
   value of 0.  The checksum, in such a case, will also be set to 0.

3.3.2.  Data Acknowledgments

   To provide full end-to-end resilience, MPTCP provides a connection-
   level acknowledgment, to act as a cumulative ACK for the connection
   as a whole.  This is done via the "Data ACK" field of the DSS option
   (Figure 9).  The Data ACK is analogous to the behavior of the
   standard TCP cumulative ACK -- indicating how much data has been
   successfully received (with no holes).  This can be compared to the
   subflow-level ACK, which acts in a fashion analogous to TCP SACK,
   given that there may still be holes in the data stream at the
   connection level.  The Data ACK specifies the next data sequence
   number it expects to receive.

   The Data ACK, as for the DSN, can be sent as the full 64-bit value or
   as the lower 32 bits.  If data is received with a 64-bit DSN, it MUST
   be acknowledged with a 64-bit Data ACK.  If the DSN received is
   32 bits, an implementation can choose whether to send a 32-bit or
   64-bit Data ACK, and an implementation MUST accept either in this
   situation.

   The Data ACK proves that the data, and all required MPTCP signaling,
   have been received and accepted by the remote end.  One key use of
   the Data ACK signal is that it is used to indicate the left edge of
   the advertised receive window.  As explained in Section 3.3.4, the
   receive window is shared by all subflows and is relative to the Data
   ACK.  Because of this, an implementation MUST NOT use the RCV.WND
   field of a TCP segment at the connection level if it does not also
   carry a DSS option with a Data ACK field.  Furthermore, separating
   the connection-level acknowledgments from the subflow level allows
   processing to be done separately, and a receiver has the freedom to
   drop segments after acknowledgment at the subflow level -- for
   example, due to memory constraints when many segments arrive out of
   order.

   An MPTCP sender MUST NOT free data from the send buffer until it has
   been acknowledged by both a Data ACK received on any subflow and at
   the subflow level by all subflows on which the data was sent.  The
   former condition ensures liveness of the connection, and the latter
   condition ensures liveness and self-consistence of a subflow when
   data needs to be retransmitted.  Note, however, that if some data
   needs to be retransmitted multiple times over a subflow, there is a
   risk of blocking the send window.  In this case, the MPTCP sender can
   decide to terminate the subflow that is behaving badly by sending a
   RST, using an appropriate MP_TCPRST (Section 3.6) error code.

   The Data ACK MAY be included in all segments; however, optimizations
   SHOULD be considered in more advanced implementations, where the Data
   ACK is present in segments only when the Data ACK value advances, and
   this behavior MUST be treated as valid.  This behavior ensures that
   the send buffer is freed, while reducing overhead when the data
   transfer is unidirectional.

3.3.3.  Closing a Connection

   In regular TCP, a FIN announces to the receiver that the sender has
   no more data to send.  In order to allow subflows to operate
   independently and to keep the appearance of TCP over the wire, a FIN
   in MPTCP only affects the subflow on which it is sent.  This allows
   nodes to exercise considerable freedom over which paths are in use at
   any one time.  The semantics of a FIN remain as for regular TCP;
   i.e., it is not until both sides have ACKed each other's FINs that
   the subflow is fully closed.

   When an application calls close() on a socket, this indicates that it
   has no more data to send; for regular TCP, this would result in a FIN
   on the connection.  For MPTCP, an equivalent mechanism is needed;
   this is referred to as the DATA_FIN.

   A DATA_FIN is an indication that the sender has no more data to send,
   and as such it can be used to verify that all data has been
   successfully received.  A DATA_FIN, as with the FIN on a regular TCP
   connection, is a unidirectional signal.

   The DATA_FIN is signaled by setting the "F" flag in the DSS option
   (Figure 9) to 1.  A DATA_FIN occupies 1 octet (the final octet) of
   the connection-level sequence space.  Note that the DATA_FIN is
   included in the Data-Level Length but not at the subflow level: for
   example, a segment with a DSN value of 80 and a Data-Level Length of
   11, with DATA_FIN set, would map 10 octets from the subflow into data
   sequence space 80-89, and the DATA_FIN would be DSN 90; therefore,
   this segment, including DATA_FIN, would be acknowledged with a
   DATA_ACK of 91.

   Note that when the DATA_FIN is not attached to a TCP segment
   containing data, the DSS MUST have a subflow sequence number of 0, a
   Data-Level Length of 1, and the data sequence number that corresponds
   with the DATA_FIN itself.  The checksum in this case will only cover
   the pseudo-header.

   A DATA_FIN has the same semantics and behavior as a regular TCP FIN,
   but at the connection level.  Notably, it is only DATA_ACKed once all
   data has been successfully received at the connection level.  Note,
   therefore, that a DATA_FIN is decoupled from a subflow FIN.  It is
   only permissible to combine these signals on one subflow if there is
   no data outstanding on other subflows.  Otherwise, it may be
   necessary to retransmit data on different subflows.  Essentially, a
   host MUST NOT close all functioning subflows unless it is safe to do
   so, i.e., until all outstanding data has been DATA_ACKed or until the
   segment with the DATA_FIN flag set is the only outstanding segment.

   Once a DATA_FIN has been acknowledged, all remaining subflows MUST be
   closed with standard FIN exchanges.  Both hosts SHOULD send FINs on
   all subflows, as a courtesy, to allow middleboxes to clean up state
   even if an individual subflow has failed.  Reducing the timeouts
   (MSL) on subflows at end hosts after receiving a DATA_FIN is also
   encouraged.  In particular, any subflows where there is still
   outstanding data queued (which has been retransmitted on other
   subflows in order to get the DATA_FIN acknowledged) MAY be closed
   with a RST with an MP_TCPRST (Section 3.6) error code for "too much
   outstanding data".

   A connection is considered closed once both hosts' DATA_FINs have
   been acknowledged by DATA_ACKs.

   As specified above, a standard TCP FIN on an individual subflow only
   shuts down the subflow on which it was sent.  If all subflows have
   been closed with a FIN exchange but no DATA_FIN has been received and
   acknowledged, the MPTCP connection is treated as closed only after a
   timeout.  This implies that an implementation will have TIME_WAIT
   states at both the subflow level and the connection level (see
   Appendix D).  This permits "break-before-make" scenarios where
   connectivity is lost on all subflows before a new one can be
   re-established.

3.3.4.  Receiver Considerations

   Regular TCP advertises a receive window in each packet, telling the
   sender how much data the receiver is willing to accept past the
   cumulative ACK.  The receive window is used to implement flow
   control, throttling down fast senders when receivers cannot keep up.

   MPTCP also uses a unique receive window, shared between the subflows.
   The idea is to allow any subflow to send data as long as the receiver
   is willing to accept it.  The alternative -- maintaining per-subflow
   receive windows -- could end up stalling some subflows while others
   would not use up their window.

   The receive window is relative to the DATA_ACK.  As in TCP, a
   receiver MUST NOT shrink the right edge of the receive window (i.e.,
   DATA_ACK + receive window).  The receiver will use the data sequence
   number to tell if a packet should be accepted at the connection
   level.

   When deciding to accept packets at the subflow level, regular TCP
   checks the sequence number in the packet against the allowed receive
   window.  With MPTCP, such a check is done using only the connection-
   level window.  A sanity check SHOULD be performed at the subflow
   level to ensure that the subflow and mapped sequence numbers meet the
   following test: SSN - SUBFLOW_ACK <= DSN - DATA_ACK, where SSN is the
   subflow sequence number of the received packet and SUBFLOW_ACK is the
   RCV.NXT (next expected sequence number) of the subflow (with the
   equivalent connection-level definitions for DSN and DATA_ACK).

   In regular TCP, once a segment is deemed in-window, it is put in
   either the in-order receive queue or the out-of-order queue.  In
   Multipath TCP, the same thing happens, but at the connection level: a
   segment is placed in the connection-level in-order or out-of-order
   queue if it is in-window at both the connection level and the subflow
   level.  The stack still has to remember, for each subflow, which
   segments were received successfully so that it can ACK them at the
   subflow level appropriately.  Typically, this will be implemented by
   keeping per-subflow out-of-order queues (containing only message
   headers -- not the payloads) and remembering the value of the
   cumulative ACK.

   It is important for implementers to understand how large a receive
   buffer is appropriate.  The lower bound for full network utilization
   is the maximum bandwidth-delay product of any one of the paths.
   However, this might be insufficient when a packet is lost on a slower
   subflow and needs to be retransmitted (see Section 3.3.6).  A tight
   upper bound would be the maximum round-trip time (RTT) of any path
   multiplied by the total bandwidth available across all paths.  This
   permits all subflows to continue at full speed while a packet is
   fast-retransmitted on the maximum RTT path.  Even this might be
   insufficient to maintain full performance in the event of a
   retransmit timeout on the maximum RTT path.  Determining the
   relationship between retransmission strategies and receive buffer
   sizing is left for future study.

3.3.5.  Sender Considerations

   The sender remembers receive window advertisements from the receiver.
   It should only update its local receive window values when the
   largest sequence number allowed (i.e., DATA_ACK + receive window)
   increases on the receipt of a DATA_ACK.  This is important for
   allowing the use of paths with different RTTs and thus different
   feedback loops.

   MPTCP uses a single receive window across all subflows, and if the
   receive window was guaranteed to be unchanged end to end, a host
   could always read the most recent receive window value.  However,
   some classes of middleboxes may alter the TCP-level receive window.
   Typically, these will shrink the offered window, although for short
   periods of time it may be possible for the window to be larger
   (however, note that this would not continue for long periods, since
   ultimately the middlebox must keep up with delivering data to the
   receiver).  Therefore, if receive window sizes differ on multiple
   subflows, when sending data MPTCP SHOULD take the largest of the most
   recent window sizes as the one to use in calculations.  This rule is
   implicit in the requirement not to reduce the right edge of the
   window.

   The sender MUST also remember the receive windows advertised by each
   subflow.  The allowed window for subflow i is (ack_i, ack_i +
   rcv_wnd_i), where ack_i is the subflow-level cumulative ACK of
   subflow i.  This ensures that data will not be sent to a middlebox
   unless there is enough buffering for the data.

   Putting the two rules together, we get the following: a sender is
   allowed to send data segments with data-level sequence numbers
   between (DATA_ACK, DATA_ACK + receive_window).  Each of these
   segments will be mapped onto subflows, as long as subflow sequence
   numbers are in the allowed windows for those subflows.  Note that
   subflow sequence numbers do not generally affect flow control if the
   same receive window is advertised across all subflows.  They will
   perform flow control for those subflows with a smaller advertised
   receive window.

   The send buffer MUST, at a minimum, be as big as the receive buffer,
   to enable the sender to reach maximum throughput.

3.3.6.  Reliability and Retransmissions

   The Data Sequence Mapping allows senders to resend data with the same
   data sequence number on a different subflow.  When doing this, a host
   MUST still retransmit the original data on the original subflow, in
   order to preserve the subflow's integrity (middleboxes could replay
   old data and/or could reject holes in subflows), and a receiver will
   ignore these retransmissions.  While this is clearly suboptimal, for
   compatibility reasons this is sensible behavior.  Optimizations could
   be negotiated in future versions of this protocol.  Note also that
   this property would also permit a sender to always send the same
   data, with the same data sequence number, on multiple subflows, if
   desired for reliability reasons.

   This protocol specification does not mandate any mechanisms for
   handling retransmissions, and much will be dependent upon local
   policy (as discussed in Section 3.3.8).  One can imagine aggressive
   connection-level retransmission policies where every packet lost at
   the subflow level is retransmitted on a different subflow (hence
   wasting bandwidth but possibly reducing application-to-application
   delays) or conservative retransmission policies where connection-
   level retransmissions are only used after a few subflow-level
   retransmission timeouts occur.

   It is envisaged that a standard connection-level retransmission
   mechanism would be implemented around a connection-level data queue:
   all segments that haven't been DATA_ACKed are stored.  A timer is set
   when the head of the connection level is ACKed at the subflow level
   but is not DATA_ACKed at the data level.  This timer will guard
   against retransmission failures by middleboxes that proactively ACK
   data.

   The sender MUST keep data in its send buffer as long as the data has
   not been acknowledged both (1) at the connection level and (2) on all
   subflows on which it has been sent.  In this way, the sender can
   always retransmit the data if needed, on the same subflow or on a
   different one.  A special case is when a subflow fails: the sender
   will typically resend the data on other working subflows after a
   timeout and will keep trying to retransmit the data on the failed
   subflow too.  The sender will declare the subflow failed after a
   predefined upper bound on retransmissions is reached (which MAY be
   lower than the usual TCP limits of the MSL) or on the receipt of an
   ICMP error, and only then delete the outstanding data segments.

   If multiple retransmissions that indicate that a subflow is
   performing badly are triggered, this MAY lead to a host resetting the
   subflow with a RST.  However, additional research is required to
   understand the heuristics of how and when to reset underperforming
   subflows.  For example, a highly asymmetric path may be misdiagnosed
   as underperforming.  A RST for this purpose SHOULD be accompanied by
   an "Unacceptable performance" MP_TCPRST option (Section 3.6).

3.3.7.  Congestion Control Considerations

   Different subflows in an MPTCP connection have different congestion
   windows.  To achieve fairness at bottlenecks and resource pooling, it
   is necessary to couple the congestion windows in use on each subflow,
   in order to push most traffic to uncongested links.  One algorithm
   for achieving this is presented in [RFC6356]; the algorithm does not
   achieve perfect resource pooling but is "safe" in that it is readily
   deployable in the current Internet.  By this we mean that it does not
   take up more capacity on any one path than if it was a single path
   flow using only that route, so this ensures fair coexistence with
   single-path TCP at shared bottlenecks.

   It is foreseeable that different congestion controllers will be
   implemented for MPTCP, each aiming to achieve different properties in
   the resource pooling / fairness / stability design space, as well as
   those for achieving different properties in quality of service,
   reliability, and resilience.

   Regardless of the algorithm used, the design of MPTCP aims to provide
   the congestion control implementations with sufficient information to
   make the right decisions; this information includes, for each
   subflow, which packets were lost and when.

3.3.8.  Subflow Policy

   Within a local MPTCP implementation, a host may use any local policy
   it wishes to decide how to share the traffic to be sent over the
   available paths.

   In the typical use case, where the goal is to maximize throughput,
   all available paths will be used simultaneously for data transfer,
   using coupled congestion control as described in [RFC6356].  It is
   expected, however, that other use cases will appear.

   For instance, one possibility is an "all-or-nothing" approach, i.e.,
   have a second path ready for use in the event of failure of the first
   path, but alternatives could include entirely saturating one path
   before using an additional path (the "overflow" case).  Such choices
   would be most likely based on the monetary cost of links but may also
   be based on properties such as the delay or jitter of links, where
   stability (of delay or bandwidth) is more important than throughput.
   Application requirements such as these are discussed in detail in
   [RFC6897].

   The ability to make effective choices at the sender requires full
   knowledge of the path "cost", which is unlikely to be the case.  It
   would be desirable for a receiver to be able to signal their own
   preferences for paths, since they will often be the multihomed party
   and may have to pay for metered incoming bandwidth.

   To enable this behavior, the MP_JOIN option (see Section 3.2)
   contains the "B" bit, which allows a host to indicate to its peer
   that this path should be treated as a backup path to use only in the
   event of failure of other working subflows (i.e., a subflow where the
   receiver has indicated that B=1 SHOULD NOT be used to send data
   unless there are no usable subflows where B=0).

   In the event that the available set of paths changes, a host may wish
   to signal a change in priority of subflows to the peer (e.g., a
   subflow that was previously set as a backup should now take priority
   over all remaining subflows).  Therefore, the MP_PRIO option, shown
   in Figure 11, can be used to change the "B" flag of the subflow on
   which it is sent.

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-----+-+
     |     Kind      |     Length    |Subtype|(rsv)|B|
     +---------------+---------------+-------+-----+-+

            Figure 11: Change Subflow Priority (MP_PRIO) Option

   Another use of the MP_PRIO option is to set the "B" flag on a subflow
   to cleanly "retire" its use before closing it and removing it with
   REMOVE_ADDR (Section 3.4.2) -- for example, to support make-before-
   break session continuity, where new subflows are added before the
   previously used subflows are closed.

   It should be noted that the backup flag is a request from a data
   receiver to a data sender only, and the data sender SHOULD adhere to
   these requests.  A host cannot assume that the data sender will do
   so, however, since local policies -- or technical difficulties -- may
   override MP_PRIO requests.  Note also that this signal applies to a
   single direction, and so the sender of this option could choose to
   continue using the subflow to send data even if it has signaled B=1
   to the other host.

3.4.  Address Knowledge Exchange (Path Management)

   We use the term "path management" to refer to the exchange of
   information about additional paths between hosts, which in this
   design is managed by multiple addresses at hosts.  For more details
   regarding the architectural thinking behind this design, see the
   MPTCP architecture document [RFC6182].

   This design makes use of two methods of sharing such information, and
   both can be used on a connection.  The first is the direct setup of
   new subflows (described in Section 3.2), where the initiator has an
   additional address.  The second method (described in the following
   subsections) signals addresses explicitly to the other host to allow
   it to initiate new subflows.  The two mechanisms are complementary:
   the first is implicit and simple, while the second (explicit) is more
   complex but is more robust.  Together, these mechanisms allow
   addresses to change in flight (and thus support operation through
   NATs, since the source address need not be known); they also allow
   the signaling of previously unknown addresses and of addresses
   belonging to other address families (e.g., both IPv4 and IPv6).

   Here is an example of typical operation of the protocol:

   *  An MPTCP connection is initially set up between address/port A1 of
      Host A and address/port B1 of Host B.  If Host A is multihomed and
      multiaddressed, it can start an additional subflow from its
      address A2 to B1, by sending a SYN with an MP_JOIN option from A2
      to B1, using B's previously declared token for this connection.
      Alternatively, if B is multihomed, it can try to set up a new
      subflow from B2 to A1, using A's previously declared token.  In
      either case, the SYN will be sent to the port already in use for
      the original subflow on the receiving host.

   *  Simultaneously (or after a timeout), an ADD_ADDR option
      (Section 3.4.1) is sent on an existing subflow, informing the
      receiver of the sender's alternative address(es).  The recipient
      can use this information to open a new subflow to the sender's
-/
