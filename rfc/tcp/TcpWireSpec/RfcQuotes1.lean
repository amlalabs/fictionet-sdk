/-! Verbatim RFC quotes for `TcpWireSpec` (part 1). -/

/- RFC 9293 §3.1, verbatim:

  Control bits:  The control bits are also known as "flags".
    Assignment is managed by IANA from the "TCP Header Flags" registry
    [62].  The currently assigned control bits are CWR, ECE, URG, ACK,
    PSH, RST, SYN, and FIN.

    CWR:  1 bit

        Congestion Window Reduced (see [6]).

    ECE:  1 bit

        ECN-Echo (see [6]).

    URG:  1 bit

        Urgent pointer field is significant.

    ACK:  1 bit

        Acknowledgment field is significant.

    PSH:  1 bit

        Push function (see the Send Call description in Section 3.9.1).

    RST:  1 bit

        Reset the connection.

    SYN:  1 bit

        Synchronize sequence numbers.

    FIN:  1 bit

        No more data from sender.
-/

/- RFC 9293 §3.1, verbatim:

  Source Port:  16 bits

    The source port number.

  Destination Port:  16 bits

    The destination port number.

  Sequence Number:  32 bits

    The sequence number of the first data octet in this segment (except
    when the SYN flag is set).  If SYN is set, the sequence number is
    the initial sequence number (ISN) and the first data octet is
    ISN+1.

  Acknowledgment Number:  32 bits

    If the ACK control bit is set, this field contains the value of the
    next sequence number the sender of the segment is expecting to
    receive.  Once a connection is established, this is always sent.

  Data Offset (DOffset):  4 bits

    The number of 32-bit words in the TCP header.  This indicates where
    the data begins.  The TCP header (even one including options) is an
    integer multiple of 32 bits long.

  Reserved (Rsrvd):  4 bits

    A set of control bits reserved for future use.  Must be zero in
    generated segments and must be ignored in received segments if the
    corresponding future features are not implemented by the sending or
    receiving host.

  Control bits:  The control bits are also known as "flags".
    Assignment is managed by IANA from the "TCP Header Flags" registry
    [62].  The currently assigned control bits are CWR, ECE, URG, ACK,
    PSH, RST, SYN, and FIN.

    CWR:  1 bit

        Congestion Window Reduced (see [6]).

    ECE:  1 bit

        ECN-Echo (see [6]).

    URG:  1 bit

        Urgent pointer field is significant.

    ACK:  1 bit

        Acknowledgment field is significant.

    PSH:  1 bit

        Push function (see the Send Call description in Section 3.9.1).

    RST:  1 bit

        Reset the connection.

    SYN:  1 bit

        Synchronize sequence numbers.

    FIN:  1 bit

        No more data from sender.

  Window:  16 bits

    The number of data octets beginning with the one indicated in the
    acknowledgment field that the sender of this segment is willing to
    accept.  The value is shifted when the window scaling extension is
    used [47].

    The window size MUST be treated as an unsigned number, or else
    large window sizes will appear like negative windows and TCP will
    not work (MUST-1).  It is RECOMMENDED that implementations will
    reserve 32-bit fields for the send and receive window sizes in the
    connection record and do all window computations with 32 bits (REC-
    1).

  Checksum:  16 bits

    The checksum field is the 16-bit ones' complement of the ones'
    complement sum of all 16-bit words in the header and text.  The
    checksum computation needs to ensure the 16-bit alignment of the
    data being summed.  If a segment contains an odd number of header
    and text octets, alignment can be achieved by padding the last
    octet with zeros on its right to form a 16-bit word for checksum
    purposes.  The pad is not transmitted as part of the segment.
    While computing the checksum, the checksum field itself is replaced
    with zeros.

    The checksum also covers a pseudo-header (Figure 2) conceptually
    prefixed to the TCP header.  The pseudo-header is 96 bits for IPv4
    and 320 bits for IPv6.  Including the pseudo-header in the checksum
    gives the TCP connection protection against misrouted segments.
    This information is carried in IP headers and is transferred across
    the TCP/network interface in the arguments or results of calls by
    the TCP implementation on the IP layer.

                    +--------+--------+--------+--------+
                    |           Source Address          |
                    +--------+--------+--------+--------+
                    |         Destination Address       |
                    +--------+--------+--------+--------+
                    |  zero  |  PTCL  |    TCP Length   |
                    +--------+--------+--------+--------+

                        Figure 2: IPv4 Pseudo-header

    Pseudo-header components for IPv4:
      Source Address:  the IPv4 source address in network byte order

      Destination Address:  the IPv4 destination address in network
         byte order

      zero:  bits set to zero

      PTCL:  the protocol number from the IP header

      TCP Length:  the TCP header length plus the data length in octets
         (this is not an explicitly transmitted quantity but is
         computed), and it does not count the 12 octets of the pseudo-
         header.

    For IPv6, the pseudo-header is defined in Section 8.1 of RFC 8200
    [13] and contains the IPv6 Source Address and Destination Address,
    an Upper-Layer Packet Length (a 32-bit value otherwise equivalent
    to TCP Length in the IPv4 pseudo-header), three bytes of zero
    padding, and a Next Header value, which differs from the IPv6
    header value if there are extension headers present between IPv6
    and TCP.

    The TCP checksum is never optional.  The sender MUST generate it
    (MUST-2) and the receiver MUST check it (MUST-3).

  Urgent Pointer:  16 bits

    This field communicates the current value of the urgent pointer as
    a positive offset from the sequence number in this segment.  The
    urgent pointer points to the sequence number of the octet following
    the urgent data.  This field is only to be interpreted in segments
    with the URG control bit set.
-/

/- RFC 9293 §3.1, verbatim:

  Data Offset (DOffset):  4 bits

    The number of 32-bit words in the TCP header.  This indicates where
    the data begins.  The TCP header (even one including options) is an
    integer multiple of 32 bits long.
-/

/- RFC 9293 §3.1, verbatim:

  Options:  [TCP Option]; size(Options) == (DOffset-5)*32; present only
    when DOffset > 5.  Note that this size expression also includes any
    padding trailing the actual options present.
-/

/- RFC 9293 §3.1, verbatim:

  TCP Length:  the TCP header length plus the data length in octets
     (this is not an explicitly transmitted quantity but is
     computed), and it does not count the 12 octets of the pseudo-
     header.
-/

/- RFC 9293 §3.1, verbatim:

  The checksum field is the 16-bit ones' complement of the ones'
  complement sum of all 16-bit words in the header and text.  The
  checksum computation needs to ensure the 16-bit alignment of the
  data being summed.  If a segment contains an odd number of header
  and text octets, alignment can be achieved by padding the last
  octet with zeros on its right to form a 16-bit word for checksum
  purposes.  The pad is not transmitted as part of the segment.
  While computing the checksum, the checksum field itself is replaced
  with zeros.
-/

/- RFC 9293 §3.1, verbatim:

  The checksum also covers a pseudo-header (Figure 2) conceptually
  prefixed to the TCP header.  The pseudo-header is 96 bits for IPv4
  and 320 bits for IPv6.  Including the pseudo-header in the checksum
  gives the TCP connection protection against misrouted segments.
  This information is carried in IP headers and is transferred across
  the TCP/network interface in the arguments or results of calls by
  the TCP implementation on the IP layer.

                  +--------+--------+--------+--------+
                  |           Source Address          |
                  +--------+--------+--------+--------+
                  |         Destination Address       |
                  +--------+--------+--------+--------+
                  |  zero  |  PTCL  |    TCP Length   |
                  +--------+--------+--------+--------+

                      Figure 2: IPv4 Pseudo-header

  Pseudo-header components for IPv4:
    Source Address:  the IPv4 source address in network byte order

    Destination Address:  the IPv4 destination address in network
       byte order

    zero:  bits set to zero

    PTCL:  the protocol number from the IP header

    TCP Length:  the TCP header length plus the data length in octets
       (this is not an explicitly transmitted quantity but is
       computed), and it does not count the 12 octets of the pseudo-
       header.

  For IPv6, the pseudo-header is defined in Section 8.1 of RFC 8200
  [13] and contains the IPv6 Source Address and Destination Address,
  an Upper-Layer Packet Length (a 32-bit value otherwise equivalent
  to TCP Length in the IPv4 pseudo-header), three bytes of zero
  padding, and a Next Header value, which differs from the IPv6
  header value if there are extension headers present between IPv6
  and TCP.
-/

/- RFC 9293 §3.1, verbatim:

  The checksum field is the 16-bit ones' complement of the ones'
  complement sum of all 16-bit words in the header and text.  The
  checksum computation needs to ensure the 16-bit alignment of the
  data being summed.  If a segment contains an odd number of header
  and text octets, alignment can be achieved by padding the last
  octet with zeros on its right to form a 16-bit word for checksum
  purposes.  The pad is not transmitted as part of the segment.
  While computing the checksum, the checksum field itself is replaced
  with zeros.
-/

/- RFC 9293 §3.1, verbatim:

  The TCP checksum is never optional.  The sender MUST generate it
  (MUST-2) and the receiver MUST check it (MUST-3).
-/

/- RFC 2018 §3, verbatim:

  Each contiguous block of data queued at the data receiver is defined
  in the SACK option by two 32-bit unsigned integers in network byte
  order:

  *    Left Edge of Block

       This is the first sequence number of this block.

  *    Right Edge of Block

       This is the sequence number immediately following the last
       sequence number of this block.

  Each block represents received bytes of data that are contiguous and
  isolated; that is, the bytes just below the block, (Left Edge of
  Block - 1), and just above the block, (Right Edge of Block), have not
  been received.
-/

/- RFC 9293 §3.1, verbatim:

  A given TCP implementation can support any currently defined
  options, but the following options MUST be supported (MUST-4 --
  note Maximum Segment Size Option support is also part of MUST-14 in
  Section 3.7.1):

            +======+========+============================+
            | Kind | Length | Meaning                    |
            +======+========+============================+
            | 0    | -      | End of Option List Option. |
            +------+--------+----------------------------+
            | 1    | -      | No-Operation.              |
            +------+--------+----------------------------+
            | 2    | 4      | Maximum Segment Size.      |
            +------+--------+----------------------------+

                    Table 1: Mandatory Option Set

  These options are specified in detail in Section 3.2.
-/

/- RFC 9293 §3.2, verbatim:

  3.2.  Specific Option Definitions

     A TCP Option, in the mandatory option set, is one of an End of Option
     List Option, a No-Operation Option, or a Maximum Segment Size Option.

     An End of Option List Option is formatted as follows:

         0
         0 1 2 3 4 5 6 7
        +-+-+-+-+-+-+-+-+
        |       0       |
        +-+-+-+-+-+-+-+-+

     where:

     Kind:  1 byte; Kind == 0.

       This option code indicates the end of the option list.  This might
       not coincide with the end of the TCP header according to the Data
       Offset field.  This is used at the end of all options, not the end
       of each option, and need only be used if the end of the options
       would not otherwise coincide with the end of the TCP header.

     A No-Operation Option is formatted as follows:

         0
         0 1 2 3 4 5 6 7
        +-+-+-+-+-+-+-+-+
        |       1       |
        +-+-+-+-+-+-+-+-+

     where:

     Kind:  1 byte; Kind == 1.

       This option code can be used between options, for example, to align
       the beginning of a subsequent option on a word boundary.  There is
       no guarantee that senders will use this option, so receivers MUST
       be prepared to process options even if they do not begin on a word
       boundary (MUST-64).

     A Maximum Segment Size Option is formatted as follows:

         0                   1                   2                   3
         0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
        +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
        |       2       |     Length    |   Maximum Segment Size (MSS)  |
        +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+

     where:

     Kind:  1 byte; Kind == 2.

       If this option is present, then it communicates the maximum receive
       segment size at the TCP endpoint that sends this segment.  This
       value is limited by the IP reassembly limit.  This field may be
       sent in the initial connection request (i.e., in segments with the
       SYN control bit set) and MUST NOT be sent in other segments (MUST-
       65).  If this option is not used, any segment size is allowed.  A
       more complete description of this option is provided in
       Section 3.7.1.

     Length:  1 byte; Length == 4.

       Length of the option in bytes.

     Maximum Segment Size (MSS):  2 bytes.

       The maximum receive segment size at the TCP endpoint that sends
       this segment.
-/

/- RFC 7323 §2.2, verbatim:

  TCP Window Scale option (WSopt):

  Kind: 3

  Length: 3 bytes
-/

/- RFC 7323 §3.2, verbatim:

  Kind: 8

  Length: 10 bytes
-/

/- RFC 2018 §2, verbatim:

  TCP Sack-Permitted Option:

  Kind: 4

  +---------+---------+
  | Kind=4  | Length=2|
-/

/- RFC 9293 §3.1, verbatim:

  Options may occupy space at the end of the TCP header and are a
  multiple of 8 bits in length.  All options are included in the
  checksum.  An option may begin on any octet boundary.  There are
  two cases for the format of an option:

  Case 1:  A single octet of option-kind.

  Case 2:  An octet of option-kind (Kind), an octet of option-length,
     and the actual option-data octets.

  The option-length counts the two octets of option-kind and option-
  length as well as the option-data octets.
-/

/- RFC 9293 §3.1, verbatim:

  A TCP implementation MUST (MUST-6) ignore without error any TCP
  Option it does not implement, assuming that the option has a length
  field.  All TCP Options except End of Option List Option (EOL) and
  No-Operation (NOP) MUST have length fields, including all future
  options (MUST-68).  TCP implementations MUST be prepared to handle
  an illegal option length (e.g., zero); a suggested procedure is to
  reset the connection and log the error cause (MUST-7).
-/

/- RFC 9293 §3.1, verbatim:

  A TCP implementation MUST be able to receive a TCP Option in any
  segment (MUST-5).

  A TCP implementation MUST (MUST-6) ignore without error any TCP
  Option it does not implement, assuming that the option has a length
  field.  All TCP Options except End of Option List Option (EOL) and
-/

/- RFC 9293 §3.1, verbatim:

  Options may occupy space at the end of the TCP header and are a
  multiple of 8 bits in length.  All options are included in the
  checksum.  An option may begin on any octet boundary.  There are
  two cases for the format of an option:

  Case 1:  A single octet of option-kind.

  Case 2:  An octet of option-kind (Kind), an octet of option-length,
     and the actual option-data octets.

  The option-length counts the two octets of option-kind and option-
  length as well as the option-data octets.

  Note that the list of options may be shorter than the Data Offset
  field might imply.  The content of the header beyond the End of
  Option List Option MUST be header padding of zeros (MUST-69).
-/

/- RFC 9293 §3.1, verbatim:

  A TCP implementation MUST (MUST-6) ignore without error any TCP
  Option it does not implement, assuming that the option has a length
  field.  All TCP Options except End of Option List Option (EOL) and
  No-Operation (NOP) MUST have length fields, including all future
  options (MUST-68).  TCP implementations MUST be prepared to handle
  an illegal option length (e.g., zero); a suggested procedure is to
  reset the connection and log the error cause (MUST-7).
-/

/- RFC 9293 §3.2, verbatim:

  This option code can be used between options, for example, to align
  the beginning of a subsequent option on a word boundary.  There is
  no guarantee that senders will use this option, so receivers MUST
  be prepared to process options even if they do not begin on a word
  boundary (MUST-64).
-/

/- RFC 9293 §3.1, verbatim:

  A TCP implementation MUST (MUST-6) ignore without error any TCP
  Option it does not implement, assuming that the option has a length
  field.  All TCP Options except End of Option List Option (EOL) and
  No-Operation (NOP) MUST have length fields, including all future
  options (MUST-68).  TCP implementations MUST be prepared to handle
  an illegal option length (e.g., zero); a suggested procedure is to
  reset the connection and log the error cause (MUST-7).
-/

/- RFC 9293 §3.1, verbatim:

  The TCP checksum is never optional.  The sender MUST generate it
  (MUST-2) and the receiver MUST check it (MUST-3).
-/

/- RFC 9293 §3.1, verbatim:

  A TCP implementation MUST be able to receive a TCP Option in any
  segment (MUST-5).
-/

/- RFC 9293 §3.1, verbatim:

  The TCP checksum is never optional.  The sender MUST generate it
  (MUST-2) and the receiver MUST check it (MUST-3).
-/

/- RFC 9293 §3.1, verbatim:

  Note that the list of options may be shorter than the Data Offset
  field might imply.  The content of the header beyond the End of
  Option List Option MUST be header padding of zeros (MUST-69).
-/

/- RFC 9293 §3.1, verbatim:

  Checksum:  16 bits

    The checksum field is the 16-bit ones' complement of the ones'
    complement sum of all 16-bit words in the header and text.  The
    checksum computation needs to ensure the 16-bit alignment of the
    data being summed.  If a segment contains an odd number of header
    and text octets, alignment can be achieved by padding the last
    octet with zeros on its right to form a 16-bit word for checksum
    purposes.  The pad is not transmitted as part of the segment.
    While computing the checksum, the checksum field itself is replaced
    with zeros.
-/

/- RFC 9293 §3.8.5, verbatim:

  The method employs an urgent field that is carried in all segments
  transmitted.  The URG control flag indicates that the urgent field is
  meaningful and must be added to the segment sequence number to yield
  the urgent pointer.  The absence of this flag indicates that there is
  no urgent data outstanding.
-/

/- RFC 9293 §3.4, verbatim:

  SEG.LEN = the number of octets occupied by the data in the segment
  (counting SYN and FIN)
-/
