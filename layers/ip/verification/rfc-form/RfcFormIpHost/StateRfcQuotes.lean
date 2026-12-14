/-! Verbatim RFC quotes extracted from `State.lean` (part 1 of 1). -/

/- RFC text (verbatim):
RFC 4862 5.5.4:
  A deprecated address SHOULD continue to be used as a source address in
  existing communications, but SHOULD NOT be used to initiate new
  communications if an alternate (non-deprecated) address of sufficient
  scope can easily be used instead.
-/

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  (e)  Timestamp Option

       Implementation of originating and processing the
       Timestamp option is OPTIONAL.  If it is implemented,
       the following rules apply:

RFC 1122 3.2.2.8:
  A host MAY implement Timestamp and Timestamp Reply.  If they are
  implemented, the following rules MUST be followed.
-/

/- RFC text (verbatim):
RFC 1191 3:
  We do require that after receiving a Datagram Too Big message, a host
  MUST attempt to avoid eliciting more such messages in the near future.
  The host may either reduce the size of the datagrams it is sending
  along the path, or cease setting the Don't Fragment bit in the headers
  of those datagrams.

RFC 1122 3.2.2.6:
  Every host MUST implement an ICMP Echo server function that receives
  Echo Requests and sends corresponding Echo Replies.
-/

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  The IP and transport layer MUST each interpret those IP options
  that they understand and silently ignore the others.

RFC 1191 3:
  We do require that after receiving a Datagram Too Big message, a host
  MUST attempt to avoid eliciting more such messages in the near future.
  The host may either reduce the size of the datagrams it is sending
  along the path, or cease setting the Don't Fragment bit in the headers
  of those datagrams.
-/

/- RFC text (verbatim):
RFC 6980 5:
  Nodes MUST silently ignore the following Neighbor Discovery and
  SEcure Neighbor Discovery messages if the packets carrying them
  include an IPv6 Fragmentation Header:

  o  Neighbor Solicitation

  o  Neighbor Advertisement

  o  Router Solicitation

  o  Router Advertisement

  o  Redirect

  o  Certification Path Solicitation
-/

/- RFC text (verbatim):
RFC 8201 4:
  When a node receives a Packet Too Big message, it must reduce its
  estimate of the PMTU for the relevant path, based on the value of the
  MTU field in the message.
-/

