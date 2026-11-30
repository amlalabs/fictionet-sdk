import Quic.Spec.PacketRules
import Quic.Spec.Recovery

section

/-!
# QUIC connection rules (RFC 9000 7, 10, 13.2 and 18.2; RFC 9001 4)

The rules on a connection as a whole that the packet and frame rules of
`QuicPacketRules` do not state: the authentication of connection IDs (RFC
9000 7.3), transport parameter values (7.4, 18.2), CRYPTO buffering (7.5),
the idle timeout (10.1), immediate close with its closing and draining
states (10.2), when acknowledgments are sent (13.2.1, 13.2.2), handshake
confirmation and key discard (RFC 9001 4.1.2, 4.9), and the close the RFC
recommends before the AEAD limits are reached (RFC 9001 6.6).

Each rule takes the quantities it reads as arguments; it does not fix how an
endpoint stores them. Times are milliseconds.
-/

namespace QuicSpec.Connection

open QuicSpec

/-! ## Transport parameters (RFC 9000 7.3, 7.4, 18.1, 18.2) -/

/- RFC 9000 §18, verbatim:

   The extension_data field of the quic_transport_parameters extension
   defined in [QUIC-TLS] contains the QUIC transport parameters.  They
   are encoded as a sequence of transport parameters, as shown in
   Figure 20:

   Transport Parameters {
     Transport Parameter (..) ...,
   }

                Figure 20: Sequence of Transport Parameters

   Each transport parameter is encoded as an (identifier, length, value)
   tuple, as shown in Figure 21:

   Transport Parameter {
     Transport Parameter ID (i),
     Transport Parameter Length (i),
     Transport Parameter Value (..),
   }

                  Figure 21: Transport Parameter Encoding

   The Transport Parameter Length field contains the length of the
   Transport Parameter Value field in bytes.
-/
/-- A transport parameters extension as received, after the encoding of
section 18 (`TransportParametersEnc`): each parameter's identifier and value
bytes, in order. -/
abbrev ParameterList := List (Nat × Bytes)

/- RFC 9000 §18.2, verbatim:

   original_destination_connection_id (0x00):  This parameter is the
      value of the Destination Connection ID field from the first
      Initial packet sent by the client; see Section 7.3.  This
      transport parameter is only sent by a server.
-/
/-- 18.2: the identifiers of the parameters this document defines. -/
def originalDestinationConnectionId : Nat := 0x00
/- RFC 9000 §18.2, verbatim:

   max_idle_timeout (0x01):  The maximum idle timeout is a value in
      milliseconds that is encoded as an integer; see (Section 10.1).
      Idle timeout is disabled when both endpoints omit this transport
      parameter or specify a value of 0.
-/
def maxIdleTimeout : Nat := 0x01
/- RFC 9000 §18.2, verbatim:

   stateless_reset_token (0x02):  A stateless reset token is used in
      verifying a stateless reset; see Section 10.3.  This parameter is
      a sequence of 16 bytes.  This transport parameter MUST NOT be sent
      by a client but MAY be sent by a server.  A server that does not
      send this transport parameter cannot use stateless reset
      (Section 10.3) for the connection ID negotiated during the
      handshake.
-/
def statelessResetToken : Nat := 0x02
/- RFC 9000 §18.2, verbatim:

   max_udp_payload_size (0x03):  The maximum UDP payload size parameter
      is an integer value that limits the size of UDP payloads that the
      endpoint is willing to receive.  UDP datagrams with payloads
      larger than this limit are not likely to be processed by the
      receiver.

      The default for this parameter is the maximum permitted UDP
      payload of 65527.  Values below 1200 are invalid.
-/
def maxUdpPayloadSize : Nat := 0x03
/- RFC 9000 §18.2, verbatim:

   initial_max_data (0x04):  The initial maximum data parameter is an
      integer value that contains the initial value for the maximum
      amount of data that can be sent on the connection.  This is
      equivalent to sending a MAX_DATA (Section 19.9) for the connection
      immediately after completing the handshake.
-/
def initialMaxData : Nat := 0x04
/- RFC 9000 §18.2, verbatim:

   initial_max_stream_data_bidi_local (0x05):  This parameter is an
      integer value specifying the initial flow control limit for
      locally initiated bidirectional streams.  This limit applies to
      newly created bidirectional streams opened by the endpoint that
      sends the transport parameter.  In client transport parameters,
      this applies to streams with an identifier with the least
      significant two bits set to 0x00; in server transport parameters,
      this applies to streams with the least significant two bits set to
      0x01.
-/
def initialMaxStreamDataBidiLocal : Nat := 0x05
/- RFC 9000 §18.2, verbatim:

   initial_max_stream_data_bidi_remote (0x06):  This parameter is an
      integer value specifying the initial flow control limit for peer-
      initiated bidirectional streams.  This limit applies to newly
      created bidirectional streams opened by the endpoint that receives
      the transport parameter.  In client transport parameters, this
      applies to streams with an identifier with the least significant
      two bits set to 0x01; in server transport parameters, this applies
      to streams with the least significant two bits set to 0x00.
-/
def initialMaxStreamDataBidiRemote : Nat := 0x06
/- RFC 9000 §18.2, verbatim:

   initial_max_stream_data_uni (0x07):  This parameter is an integer
      value specifying the initial flow control limit for unidirectional
      streams.  This limit applies to newly created unidirectional
      streams opened by the endpoint that receives the transport
      parameter.  In client transport parameters, this applies to
      streams with an identifier with the least significant two bits set
      to 0x03; in server transport parameters, this applies to streams
      with the least significant two bits set to 0x02.
-/
def initialMaxStreamDataUni : Nat := 0x07
/- RFC 9000 §18.2, verbatim:

   initial_max_streams_bidi (0x08):  The initial maximum bidirectional
      streams parameter is an integer value that contains the initial
      maximum number of bidirectional streams the endpoint that receives
      this transport parameter is permitted to initiate.  If this
      parameter is absent or zero, the peer cannot open bidirectional
      streams until a MAX_STREAMS frame is sent.  Setting this parameter
      is equivalent to sending a MAX_STREAMS (Section 19.11) of the
      corresponding type with the same value.
-/
def initialMaxStreamsBidi : Nat := 0x08
/- RFC 9000 §18.2, verbatim:

   initial_max_streams_uni (0x09):  The initial maximum unidirectional
      streams parameter is an integer value that contains the initial
      maximum number of unidirectional streams the endpoint that
      receives this transport parameter is permitted to initiate.  If
      this parameter is absent or zero, the peer cannot open
      unidirectional streams until a MAX_STREAMS frame is sent.  Setting
      this parameter is equivalent to sending a MAX_STREAMS
      (Section 19.11) of the corresponding type with the same value.
-/
def initialMaxStreamsUni : Nat := 0x09
/- RFC 9000 §18.2, verbatim:

   ack_delay_exponent (0x0a):  The acknowledgment delay exponent is an
      integer value indicating an exponent used to decode the ACK Delay
      field in the ACK frame (Section 19.3).  If this value is absent, a
      default value of 3 is assumed (indicating a multiplier of 8).
      Values above 20 are invalid.
-/
def ackDelayExponent : Nat := 0x0a
/- RFC 9000 §18.2, verbatim:

   max_ack_delay (0x0b):  The maximum acknowledgment delay is an integer
      value indicating the maximum amount of time in milliseconds by
      which the endpoint will delay sending acknowledgments.  This value
      SHOULD include the receiver's expected delays in alarms firing.
      For example, if a receiver sets a timer for 5ms and alarms
      commonly fire up to 1ms late, then it should send a max_ack_delay
      of 6ms.  If this value is absent, a default of 25 milliseconds is
      assumed.  Values of 2^14 or greater are invalid.
-/
def maxAckDelay : Nat := 0x0b
/- RFC 9000 §18.2, verbatim:

   disable_active_migration (0x0c):  The disable active migration
      transport parameter is included if the endpoint does not support
      active connection migration (Section 9) on the address being used
      during the handshake.  An endpoint that receives this transport
      parameter MUST NOT use a new local address when sending to the
      address that the peer used during the handshake.  This transport
      parameter does not prohibit connection migration after a client
      has acted on a preferred_address transport parameter.  This
      parameter is a zero-length value.
-/
def disableActiveMigration : Nat := 0x0c
/- RFC 9000 §18.2, verbatim:

   preferred_address (0x0d):  The server's preferred address is used to
      effect a change in server address at the end of the handshake, as
      described in Section 9.6.  This transport parameter is only sent
      by a server.  Servers MAY choose to only send a preferred address
      of one address family by sending an all-zero address and port
      (0.0.0.0:0 or [::]:0) for the other family.  IP addresses are
      encoded in network byte order.
-/
def preferredAddress : Nat := 0x0d
/- RFC 9000 §18.2, verbatim:

   active_connection_id_limit (0x0e):  This is an integer value
      specifying the maximum number of connection IDs from the peer that
      an endpoint is willing to store.  This value includes the
      connection ID received during the handshake, that received in the
      preferred_address transport parameter, and those received in
      NEW_CONNECTION_ID frames.  The value of the
      active_connection_id_limit parameter MUST be at least 2.  An
      endpoint that receives a value less than 2 MUST close the
      connection with an error of type TRANSPORT_PARAMETER_ERROR.  If
      this transport parameter is absent, a default of 2 is assumed.  If
      an endpoint issues a zero-length connection ID, it will never send
      a NEW_CONNECTION_ID frame and therefore ignores the
      active_connection_id_limit value received from its peer.
-/
def activeConnectionIdLimit : Nat := 0x0e
/- RFC 9000 §18.2, verbatim:

   initial_source_connection_id (0x0f):  This is the value that the
      endpoint included in the Source Connection ID field of the first
      Initial packet it sends for the connection; see Section 7.3.
-/
def initialSourceConnectionId : Nat := 0x0f
/- RFC 9000 §18.2, verbatim:

   retry_source_connection_id (0x10):  This is the value that the server
      included in the Source Connection ID field of a Retry packet; see
      Section 7.3.  This transport parameter is only sent by a server.
-/
def retrySourceConnectionId : Nat := 0x10

/- RFC 9000 §18.2, verbatim:

   Many transport parameters listed here have integer values.  Those
   transport parameters that are identified as integers use a variable-
   length integer encoding; see Section 16.  Transport parameters have a
   default value of 0 if the transport parameter is absent, unless
   otherwise stated.
-/
/-- 18.2: "Those transport parameters that are identified as integers use a
variable-length integer encoding; see Section 16. Transport parameters have
a default value of 0 if the transport parameter is absent, unless otherwise
stated." `n` is the integer value of parameter `id`, or `default` when it
is absent. -/
def IntegerParameter (ps : ParameterList) (id default n : Nat) : Prop :=
  (parameterValue ps id = none ∧ n = default) ∨
  (∃ v, parameterValue ps id = some v ∧ IntegerValue n v)

/- RFC 9000 §18.2, verbatim:

      The default for this parameter is the maximum permitted UDP
      payload of 65527.  Values below 1200 are invalid.

   ack_delay_exponent (0x0a):  The acknowledgment delay exponent is an
      integer value indicating an exponent used to decode the ACK Delay
      field in the ACK frame (Section 19.3).  If this value is absent, a
      default value of 3 is assumed (indicating a multiplier of 8).
      Values above 20 are invalid.

   max_ack_delay (0x0b):  The maximum acknowledgment delay is an integer
      value indicating the maximum amount of time in milliseconds by
      which the endpoint will delay sending acknowledgments.  This value
      SHOULD include the receiver's expected delays in alarms firing.
      For example, if a receiver sets a timer for 5ms and alarms
      commonly fire up to 1ms late, then it should send a max_ack_delay
      of 6ms.  If this value is absent, a default of 25 milliseconds is
      assumed.  Values of 2^14 or greater are invalid.

   active_connection_id_limit (0x0e):  This is an integer value
      specifying the maximum number of connection IDs from the peer that
      an endpoint is willing to store.  This value includes the
      connection ID received during the handshake, that received in the
      preferred_address transport parameter, and those received in
      NEW_CONNECTION_ID frames.  The value of the
      active_connection_id_limit parameter MUST be at least 2.  An
      endpoint that receives a value less than 2 MUST close the
      connection with an error of type TRANSPORT_PARAMETER_ERROR.  If
      this transport parameter is absent, a default of 2 is assumed.  If
      an endpoint issues a zero-length connection ID, it will never send
      a NEW_CONNECTION_ID frame and therefore ignores the
      active_connection_id_limit value received from its peer.
-/
/-- 18.2, the defaults that differ from 0: max_udp_payload_size "The default
for this parameter is the maximum permitted UDP payload of 65527";
ack_delay_exponent "If this value is absent, a default value of 3 is
assumed"; max_ack_delay "If this value is absent, a default of 25
milliseconds is assumed"; active_connection_id_limit "If this transport
parameter is absent, a default of 2 is assumed". -/
def parameterDefault (id : Nat) : Nat :=
  if id = maxUdpPayloadSize then 65527
  else if id = ackDelayExponent then 3
  else if id = maxAckDelay then 25
  else if id = activeConnectionIdLimit then 2
  else 0

/- RFC 9000 §18.2, verbatim:

   Many transport parameters listed here have integer values.  Those
   transport parameters that are identified as integers use a variable-
   length integer encoding; see Section 16.  Transport parameters have a
   default value of 0 if the transport parameter is absent, unless
   otherwise stated.
-/
/-- 18.2: the parameters that carry an integer. -/
def IntegerParameterId (id : Nat) : Prop :=
  id ∈ [maxIdleTimeout, maxUdpPayloadSize, initialMaxData, initialMaxStreamDataBidiLocal,
    initialMaxStreamDataBidiRemote, initialMaxStreamDataUni, initialMaxStreamsBidi,
    initialMaxStreamsUni, ackDelayExponent, maxAckDelay, activeConnectionIdLimit]

/- RFC 9000 §18.2, verbatim:

   A client MUST NOT include any server-only transport parameter:
   original_destination_connection_id, preferred_address,
   retry_source_connection_id, or stateless_reset_token.  A server MUST
   treat receipt of any of these transport parameters as a connection
   error of type TRANSPORT_PARAMETER_ERROR.
-/
/-- 18.2: "A client MUST NOT include any server-only transport parameter:
original_destination_connection_id, preferred_address,
retry_source_connection_id, or stateless_reset_token." -/
def ServerOnly (id : Nat) : Prop :=
  id ∈ [originalDestinationConnectionId, preferredAddress, retrySourceConnectionId,
    statelessResetToken]

/- RFC 9000 §7.4, verbatim:

   An endpoint MUST treat receipt of a transport parameter with an
   invalid value as a connection error of type
   TRANSPORT_PARAMETER_ERROR.
-/
/- RFC 9000 §18.2, verbatim:

   stateless_reset_token (0x02):  A stateless reset token is used in
      verifying a stateless reset; see Section 10.3.  This parameter is
      a sequence of 16 bytes.  This transport parameter MUST NOT be sent
      by a client but MAY be sent by a server.  A server that does not
      send this transport parameter cannot use stateless reset
      (Section 10.3) for the connection ID negotiated during the
      handshake.

      The default for this parameter is the maximum permitted UDP
      payload of 65527.  Values below 1200 are invalid.

   ack_delay_exponent (0x0a):  The acknowledgment delay exponent is an
      integer value indicating an exponent used to decode the ACK Delay
      field in the ACK frame (Section 19.3).  If this value is absent, a
      default value of 3 is assumed (indicating a multiplier of 8).
      Values above 20 are invalid.

   max_ack_delay (0x0b):  The maximum acknowledgment delay is an integer
      value indicating the maximum amount of time in milliseconds by
      which the endpoint will delay sending acknowledgments.  This value
      SHOULD include the receiver's expected delays in alarms firing.
      For example, if a receiver sets a timer for 5ms and alarms
      commonly fire up to 1ms late, then it should send a max_ack_delay
      of 6ms.  If this value is absent, a default of 25 milliseconds is
      assumed.  Values of 2^14 or greater are invalid.

   disable_active_migration (0x0c):  The disable active migration
      transport parameter is included if the endpoint does not support
      active connection migration (Section 9) on the address being used
      during the handshake.  An endpoint that receives this transport
      parameter MUST NOT use a new local address when sending to the
      address that the peer used during the handshake.  This transport
      parameter does not prohibit connection migration after a client
      has acted on a preferred_address transport parameter.  This
      parameter is a zero-length value.

   active_connection_id_limit (0x0e):  This is an integer value
      specifying the maximum number of connection IDs from the peer that
      an endpoint is willing to store.  This value includes the
      connection ID received during the handshake, that received in the
      preferred_address transport parameter, and those received in
      NEW_CONNECTION_ID frames.  The value of the
      active_connection_id_limit parameter MUST be at least 2.  An
      endpoint that receives a value less than 2 MUST close the
      connection with an error of type TRANSPORT_PARAMETER_ERROR.  If
      this transport parameter is absent, a default of 2 is assumed.  If
      an endpoint issues a zero-length connection ID, it will never send
      a NEW_CONNECTION_ID frame and therefore ignores the
      active_connection_id_limit value received from its peer.
-/
/- RFC 9000 §4.6, verbatim:

   If a max_streams transport parameter or a MAX_STREAMS frame is
   received with a value greater than 2^60, this would allow a maximum
   stream ID that cannot be expressed as a variable-length integer; see
   Section 16.  If either is received, the connection MUST be closed
   immediately with a connection error of type TRANSPORT_PARAMETER_ERROR
   if the offending value was received in a transport parameter or of
   type FRAME_ENCODING_ERROR if it was received in a frame; see
   Section 10.2.
-/
/- RFC 9000 §18.2, verbatim:

      The Connection ID and Stateless Reset Token fields of a preferred
      address are identical in syntax and semantics to the corresponding
      fields of a NEW_CONNECTION_ID frame (Section 19.15).  A server
      that chooses a zero-length connection ID MUST NOT provide a
      preferred address.  Similarly, a server MUST NOT include a zero-
      length connection ID in this transport parameter.  A client MUST
      treat a violation of these requirements as a connection error of
      type TRANSPORT_PARAMETER_ERROR.
-/
/- RFC 9000 §17.2, verbatim:

   Destination Connection ID Length:  The byte following the version
      contains the length in bytes of the Destination Connection ID
      field that follows it.  This length is encoded as an 8-bit
      unsigned integer.  In QUIC version 1, this value MUST NOT exceed
      20 bytes.  Endpoints that receive a version 1 long header with a
      value larger than 20 MUST drop the packet.  In order to properly
      form a Version Negotiation packet, servers SHOULD be able to read
      longer connection IDs from other QUIC versions.

   Source Connection ID Length:  The byte following the Destination
      Connection ID contains the length in bytes of the Source
      Connection ID field that follows it.  This length is encoded as an
      8-bit unsigned integer.  In QUIC version 1, this value MUST NOT
      exceed 20 bytes.  Endpoints that receive a version 1 long header
      with a value larger than 20 MUST drop the packet.  In order to
      properly form a Version Negotiation packet, servers SHOULD be able
      to read longer connection IDs from other QUIC versions.
-/
/-- The values whose receipt is "a transport parameter with an invalid
value" (7.4: "An endpoint MUST treat receipt of a transport parameter with
an invalid value as a connection error of type TRANSPORT_PARAMETER_ERROR"),
by parameter, from 18.2 and 4.6:
* every integer parameter is one varint (18.2);
* stateless_reset_token "is a sequence of 16 bytes";
* max_udp_payload_size: "Values below 1200 are invalid";
* ack_delay_exponent: "Values above 20 are invalid";
* max_ack_delay: "Values of 2^14 or greater are invalid";
* disable_active_migration: "This parameter is a zero-length value";
* active_connection_id_limit: "An endpoint that receives a value less than 2
  MUST close the connection with an error of type TRANSPORT_PARAMETER_ERROR";
* initial_max_streams_bidi and initial_max_streams_uni: 4.6, "If a
  max_streams transport parameter or a MAX_STREAMS frame is received with a
  value greater than 2^60, ... the connection MUST be closed immediately with
  a connection error of type TRANSPORT_PARAMETER_ERROR";
* preferred_address: the layout of Figure 22 (`PreferredAddressEnc`), and
  "a server MUST NOT include a zero-length connection ID in this transport
  parameter";
* the connection ID parameters (0x00, 0x0f, 0x10): a connection ID, at most
  20 bytes (17.2: "In QUIC version 1, this value MUST NOT exceed 20 bytes").
-/
def InvalidValue (id : Nat) (v : Bytes) : Prop :=
  (IntegerParameterId id ∧ ¬ ∃ n, IntegerValue n v) ∨
  (id = statelessResetToken ∧ v.length ≠ 16) ∨
  (id = maxUdpPayloadSize ∧ ∃ n, IntegerValue n v ∧ n < 1200) ∨
  (id = ackDelayExponent ∧ ∃ n, IntegerValue n v ∧ 20 < n) ∨
  (id = maxAckDelay ∧ ∃ n, IntegerValue n v ∧ 2 ^ 14 ≤ n) ∨
  (id = disableActiveMigration ∧ v ≠ []) ∨
  (id = activeConnectionIdLimit ∧ ∃ n, IntegerValue n v ∧ n < 2) ∨
  ((id = initialMaxStreamsBidi ∨ id = initialMaxStreamsUni) ∧ ∃ n, IntegerValue n v ∧ 2 ^ 60 < n) ∨
  (id = preferredAddress ∧
    ((¬ ∃ a, PreferredAddressEnc a v) ∨ ∃ a, PreferredAddressEnc a v ∧ a.connectionId = [])) ∨
  ((id = originalDestinationConnectionId ∨ id = initialSourceConnectionId ∨
    id = retrySourceConnectionId) ∧ 20 < v.length)

/- RFC 9000 §7.4, verbatim:

   An endpoint MUST NOT send a parameter more than once in a given
   transport parameters extension.  An endpoint SHOULD treat receipt of
   duplicate transport parameters as a connection error of type
   TRANSPORT_PARAMETER_ERROR.
-/
/- RFC 9000 §18.2, verbatim:

      The Connection ID and Stateless Reset Token fields of a preferred
      address are identical in syntax and semantics to the corresponding
      fields of a NEW_CONNECTION_ID frame (Section 19.15).  A server
      that chooses a zero-length connection ID MUST NOT provide a
      preferred address.  Similarly, a server MUST NOT include a zero-
      length connection ID in this transport parameter.  A client MUST
      treat a violation of these requirements as a connection error of
      type TRANSPORT_PARAMETER_ERROR.

   A client MUST NOT include any server-only transport parameter:
   original_destination_connection_id, preferred_address,
   retry_source_connection_id, or stateless_reset_token.  A server MUST
   treat receipt of any of these transport parameters as a connection
   error of type TRANSPORT_PARAMETER_ERROR.
-/
/- RFC 9000 §7.3, verbatim:

   Each endpoint includes the value of the Source Connection ID field
   from the first Initial packet it sent in the
   initial_source_connection_id transport parameter; see Section 18.2.
   A server includes the Destination Connection ID field from the first
   Initial packet it received from the client in the
   original_destination_connection_id transport parameter; if the server
   sent a Retry packet, this refers to the first Initial packet received
   before sending the Retry packet.  If it sends a Retry packet, a
   server also includes the Source Connection ID field from the Retry
   packet in the retry_source_connection_id transport parameter.
-/
/-- 7.4: "An endpoint MUST NOT send a parameter more than once in a given
transport parameters extension." 18.2: "A client MUST NOT include any
server-only transport parameter". 18.2, preferred_address: "A server that
chooses a zero-length connection ID MUST NOT provide a preferred address."
7.3: "Each endpoint includes the value of the Source Connection ID field
from the first Initial packet it sent in the initial_source_connection_id
transport parameter". The parameters an endpoint sends in role `role`;
`ownCidEmpty`: it chose a zero-length connection ID. -/
def ParametersSendOk (role : Role) (ownCidEmpty : Bool) (firstInitialScid : Bytes)
    (ps : ParameterList) : Prop :=
  (ps.map (·.1)).Nodup ∧
  (∀ p ∈ ps, ¬ InvalidValue p.1 p.2) ∧
  (role = .client → ∀ p ∈ ps, ¬ ServerOnly p.1) ∧
  (ownCidEmpty = true → parameterValue ps preferredAddress = none) ∧
  parameterValue ps initialSourceConnectionId = some firstInitialScid

/- RFC 9000 §7.3, verbatim:

   Each endpoint includes the value of the Source Connection ID field
   from the first Initial packet it sent in the
   initial_source_connection_id transport parameter; see Section 18.2.
   A server includes the Destination Connection ID field from the first
   Initial packet it received from the client in the
   original_destination_connection_id transport parameter; if the server
   sent a Retry packet, this refers to the first Initial packet received
   before sending the Retry packet.  If it sends a Retry packet, a
   server also includes the Source Connection ID field from the Retry
   packet in the retry_source_connection_id transport parameter.

   The values provided by a peer for these transport parameters MUST
   match the values that an endpoint used in the Destination and Source
   Connection ID fields of Initial packets that it sent (and received,
   for servers).  Endpoints MUST validate that received transport
   parameters match received connection ID values.  Including connection
   ID values in transport parameters and verifying them ensures that an
   attacker cannot influence the choice of connection ID for a
   successful connection by injecting packets carrying attacker-chosen
   connection IDs during the handshake.
-/
/-- The connection IDs 7.3 has an endpoint check the peer's parameters
against. -/
structure HandshakeIds where
  /-- The Source Connection ID of the first Initial packet the peer sent
  (as this endpoint received it). -/
  peerInitialScid : Bytes
  /-- At a client: the Destination Connection ID of its first Initial packet. -/
  clientFirstDcid : Bytes
  /-- At a client: the Source Connection ID of the Retry it accepted, if any. -/
  retryScid : Option Bytes

/- RFC 9000 §7.4, verbatim:

   An endpoint MUST treat receipt of a transport parameter with an
   invalid value as a connection error of type
   TRANSPORT_PARAMETER_ERROR.
-/
/- RFC 9000 §18.2, verbatim:

   A client MUST NOT include any server-only transport parameter:
   original_destination_connection_id, preferred_address,
   retry_source_connection_id, or stateless_reset_token.  A server MUST
   treat receipt of any of these transport parameters as a connection
   error of type TRANSPORT_PARAMETER_ERROR.
-/
/- RFC 9000 §7.3, verbatim:

   An endpoint MUST treat the absence of the
   initial_source_connection_id transport parameter from either endpoint
   or the absence of the original_destination_connection_id transport
   parameter from the server as a connection error of type
   TRANSPORT_PARAMETER_ERROR.
-/
/- RFC 9000 §7.4, verbatim:

   An endpoint MUST NOT send a parameter more than once in a given
   transport parameters extension.  An endpoint SHOULD treat receipt of
   duplicate transport parameters as a connection error of type
   TRANSPORT_PARAMETER_ERROR.
-/
/- RFC 9000 §7.3, verbatim:

   The values provided by a peer for these transport parameters MUST
   match the values that an endpoint used in the Destination and Source
   Connection ID fields of Initial packets that it sent (and received,
   for servers).  Endpoints MUST validate that received transport
   parameters match received connection ID values.  Including connection
   ID values in transport parameters and verifying them ensures that an
   attacker cannot influence the choice of connection ID for a
   successful connection by injecting packets carrying attacker-chosen
   connection IDs during the handshake.

   An endpoint MUST treat the following as a connection error of type
   TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION:

   *  absence of the retry_source_connection_id transport parameter from
      the server after receiving a Retry packet,

   *  presence of the retry_source_connection_id transport parameter
      when no Retry packet was received, or

   *  a mismatch between values received from a peer in these transport
      parameters and the value sent in the corresponding Destination or
      Source Connection ID fields of Initial packets.
-/
/-- The required errors on the peer's transport parameters (7.3, 7.4, 18.2,
4.6), at an endpoint in role `receiver`. Each is a connection error; the code
is TRANSPORT_PARAMETER_ERROR, or the alternative the RFC names.
* 7.4: "An endpoint MUST treat receipt of a transport parameter with an
  invalid value as a connection error of type TRANSPORT_PARAMETER_ERROR."
* 18.2: "A server MUST treat receipt of any of these transport parameters as
  a connection error of type TRANSPORT_PARAMETER_ERROR."
* 7.3: "An endpoint MUST treat the absence of the initial_source_connection_id
  transport parameter from either endpoint or the absence of the
  original_destination_connection_id transport parameter from the server as
  a connection error of type TRANSPORT_PARAMETER_ERROR."
* 7.3: "An endpoint MUST treat the following as a connection error of type
  TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION: absence of the
  retry_source_connection_id transport parameter from the server after
  receiving a Retry packet, presence of the retry_source_connection_id
  transport parameter when no Retry packet was received, or a mismatch
  between values received from a peer in these transport parameters and the
  value sent in the corresponding Destination or Source Connection ID fields
  of Initial packets."
* 7.4: "An endpoint SHOULD treat receipt of duplicate transport parameters as
  a connection error of type TRANSPORT_PARAMETER_ERROR" (`ParametersRecommendedError`).
`allowed` is the set of codes for that error. -/
inductive ParametersError (receiver : Role) (ids : HandshakeIds) (ps : ParameterList) :
    List TransportError → Prop
  | invalid {p} : p ∈ ps → InvalidValue p.1 p.2 →
      ParametersError receiver ids ps [.transportParameterError]
  | serverOnly {p} : receiver = .server → p ∈ ps → ServerOnly p.1 →
      ParametersError receiver ids ps [.transportParameterError]
  | noInitialScid : parameterValue ps initialSourceConnectionId = none →
      ParametersError receiver ids ps [.transportParameterError]
  | noOriginalDcid : receiver = .client → parameterValue ps originalDestinationConnectionId = none →
      ParametersError receiver ids ps [.transportParameterError]
  | noRetryScid : receiver = .client → ids.retryScid ≠ none →
      parameterValue ps retrySourceConnectionId = none →
      ParametersError receiver ids ps [.transportParameterError, .protocolViolation]
  | unexpectedRetryScid : receiver = .client → ids.retryScid = none →
      parameterValue ps retrySourceConnectionId ≠ none →
      ParametersError receiver ids ps [.transportParameterError, .protocolViolation]
  | initialScidMismatch {v} : parameterValue ps initialSourceConnectionId = some v →
      v ≠ ids.peerInitialScid →
      ParametersError receiver ids ps [.transportParameterError, .protocolViolation]
  | originalDcidMismatch {v} : receiver = .client →
      parameterValue ps originalDestinationConnectionId = some v → v ≠ ids.clientFirstDcid →
      ParametersError receiver ids ps [.transportParameterError, .protocolViolation]
  | retryScidMismatch {v r} : receiver = .client → ids.retryScid = some r →
      parameterValue ps retrySourceConnectionId = some v → v ≠ r →
      ParametersError receiver ids ps [.transportParameterError, .protocolViolation]

/- RFC 9000 §7.4, verbatim:

   An endpoint MUST NOT send a parameter more than once in a given
   transport parameters extension.  An endpoint SHOULD treat receipt of
   duplicate transport parameters as a connection error of type
   TRANSPORT_PARAMETER_ERROR.
-/
/-- 7.4, the SHOULD on duplicates. -/
def ParametersRecommendedError (ps : ParameterList) : Prop :=
  ¬ (ps.map (·.1)).Nodup

/- RFC 9000 §18.1, verbatim:

   Transport parameters with an identifier of the form "31 * N + 27" for
   integer values of N are reserved to exercise the requirement that
   unknown transport parameters be ignored.  These transport parameters
   have no semantics and can carry arbitrary values.
-/
/-- An endpoint may proceed with the peer's transport parameters only when
no required error applies; on an error it closes with one of the codes that
error allows, or with a code RFC 9000 11 lets replace it. RFC 9000 18.1: "Transport
parameters with an identifier of the form "31 * N + 27" for integer values
of N are reserved to exercise the requirement that unknown transport
parameters be ignored": parameters this document does not define impose
nothing. -/
def ParametersOutcomeOk (receiver : Role) (ids : HandshakeIds) (ps : ParameterList)
    (closeWith : Option TransportError) : Prop :=
  match closeWith with
  | none => ∀ codes, ¬ ParametersError receiver ids ps codes
  | some e => ∃ codes specified, ParametersError receiver ids ps codes ∧ specified ∈ codes ∧
      ErrorCodeAllowed specified e

/-! ## CRYPTO buffering (RFC 9000 7.5) -/

/- RFC 9000 §7.5, verbatim:

   Implementations MUST support buffering at least 4096 bytes of data
   received in out-of-order CRYPTO frames.  Endpoints MAY choose to
   allow more data to be buffered during the handshake.  A larger limit
   during the handshake could allow for larger keys or credentials to be
   exchanged.  An endpoint's buffer size does not need to remain
   constant during the life of the connection.
-/
/-- 7.5: "Implementations MUST support buffering at least 4096 bytes of data
received in out-of-order CRYPTO frames." -/
def CryptoBufferOk (bufferBytes : Nat) : Prop := 4096 ≤ bufferBytes

/- RFC 9000 §7.5, verbatim:

   Being unable to buffer CRYPTO frames during the handshake can lead to
   a connection failure.  If an endpoint's buffer is exceeded during the
   handshake, it can expand its buffer temporarily to complete the
   handshake.  If an endpoint does not expand its buffer, it MUST close
   the connection with a CRYPTO_BUFFER_EXCEEDED error code.

   Once the handshake completes, if an endpoint is unable to buffer all
   data in a CRYPTO frame, it MAY discard that CRYPTO frame and all
   CRYPTO frames received in the future, or it MAY close the connection
   with a CRYPTO_BUFFER_EXCEEDED error code.  Packets containing
   discarded CRYPTO frames MUST be acknowledged because the packet has
   been received and processed by the transport even though the CRYPTO
   frame was discarded.
-/
/-- 7.5: "If an endpoint's buffer is exceeded during the handshake, it can
expand its buffer temporarily to complete the handshake. If an endpoint does
not expand its buffer, it MUST close the connection with a
CRYPTO_BUFFER_EXCEEDED error code." After the handshake: "it MAY discard
that CRYPTO frame and all CRYPTO frames received in the future, or it MAY
close the connection with a CRYPTO_BUFFER_EXCEEDED error code. Packets
containing discarded CRYPTO frames MUST be acknowledged". -/
inductive CryptoOverflowOutcome
  | expand
  | close
  | discardAndAcknowledge

/- RFC 9000 §7.5, verbatim:

   Being unable to buffer CRYPTO frames during the handshake can lead to
   a connection failure.  If an endpoint's buffer is exceeded during the
   handshake, it can expand its buffer temporarily to complete the
   handshake.  If an endpoint does not expand its buffer, it MUST close
   the connection with a CRYPTO_BUFFER_EXCEEDED error code.

   Once the handshake completes, if an endpoint is unable to buffer all
   data in a CRYPTO frame, it MAY discard that CRYPTO frame and all
   CRYPTO frames received in the future, or it MAY close the connection
   with a CRYPTO_BUFFER_EXCEEDED error code.  Packets containing
   discarded CRYPTO frames MUST be acknowledged because the packet has
   been received and processed by the transport even though the CRYPTO
   frame was discarded.
-/
def CryptoOverflowOk (handshakeComplete : Bool) : CryptoOverflowOutcome → Prop
  | .expand => handshakeComplete = false
  | .close => True
  | .discardAndAcknowledge => handshakeComplete = true

/-! ## Idle timeout (RFC 9000 10.1) -/

/- RFC 9000 §10.1, verbatim:

   Each endpoint advertises a max_idle_timeout, but the effective value
   at an endpoint is computed as the minimum of the two advertised
   values (or the sole advertised value, if only one endpoint advertises
   a non-zero value).  By announcing a max_idle_timeout, an endpoint
   commits to initiating an immediate close (Section 10.2) if it
   abandons the connection prior to the effective value.
-/
/- RFC 9000 §18.2, verbatim:

   max_idle_timeout (0x01):  The maximum idle timeout is a value in
      milliseconds that is encoded as an integer; see (Section 10.1).
      Idle timeout is disabled when both endpoints omit this transport
      parameter or specify a value of 0.
-/
/-- 10.1: "the effective value at an endpoint is computed as the minimum of
the two advertised values (or the sole advertised value, if only one
endpoint advertises a non-zero value)"; 18.2: "Idle timeout is disabled when
both endpoints omit this transport parameter or specify a value of 0." -/
def effectiveIdleTimeout (own peer : Nat) : Option Nat :=
  if own = 0 then (if peer = 0 then none else some peer)
  else if peer = 0 then some own else some (min own peer)

/- RFC 9000 §10.1, verbatim:

   To avoid excessively small idle timeout periods, endpoints MUST
   increase the idle timeout period to be at least three times the
   current Probe Timeout (PTO).  This allows for multiple PTOs to
   expire, and therefore multiple probes to be sent and lost, prior to
   idle timeout.
-/
/-- 10.1: "To avoid excessively small idle timeout periods, endpoints MUST
increase the idle timeout period to be at least three times the current
Probe Timeout (PTO)." The period an endpoint applies. -/
def IdlePeriodOk (effective : Option Nat) (currentPto : Rat) (period : Option Rat) : Prop :=
  match effective with
  | none => period = none
  | some e => period = some (max (e : Rat) (3 * currentPto))

/- RFC 9000 §10.1, verbatim:

   An endpoint restarts its idle timer when a packet from its peer is
   received and processed successfully.  An endpoint also restarts its
   idle timer when sending an ack-eliciting packet if no other ack-
   eliciting packets have been sent since last receiving and processing
   a packet.  Restarting this timer when sending a packet ensures that
   connections are not closed after new activity is initiated.
-/
/-- 10.1: "An endpoint restarts its idle timer when a packet from its peer is
received and processed successfully. An endpoint also restarts its idle
timer when sending an ack-eliciting packet if no other ack-eliciting packets
have been sent since last receiving and processing a packet." The events
that restart the timer. -/
inductive IdleRestart
  | received
  | firstAckElicitingSentSinceReceive

/- RFC 9000 §10.1, verbatim:

   If a max_idle_timeout is specified by either endpoint in its
   transport parameters (Section 18.2), the connection is silently
   closed and its state is discarded when it remains idle for longer
   than the minimum of the max_idle_timeout value advertised by both
   endpoints.
-/
/-- 10.1: "the connection is silently closed and its state is discarded when
it remains idle for longer than the minimum of the max_idle_timeout value
advertised by both endpoints." -/
def IdleExpired (period : Option Rat) (lastRestart now : Rat) : Prop :=
  ∃ p, period = some p ∧ lastRestart + p < now

/-! ## Immediate close (RFC 9000 10.2) -/

/- RFC 9000 §10.2, verbatim:

   After sending a CONNECTION_CLOSE frame, an endpoint immediately
   enters the closing state; see Section 10.2.1.  After receiving a
   CONNECTION_CLOSE frame, endpoints enter the draining state; see
   Section 10.2.2.
-/
/- RFC 9000 §10.2.3, verbatim:

   An endpoint that has not established state, such as a server that
   detects an error in an Initial packet, does not enter the closing
   state.  An endpoint that has no state for the connection does not
   enter a closing or draining period on sending a CONNECTION_CLOSE
   frame.
-/
/-- 10.2: "After sending a CONNECTION_CLOSE frame, an endpoint immediately
enters the closing state; see Section 10.2.1. After receiving a
CONNECTION_CLOSE frame, endpoints enter the draining state". 10.2.3: "An
endpoint that has not established state, such as a server that detects an
error in an Initial packet, does not enter the closing state." -/
inductive CloseState
  | open
  | closing
  | draining
  | discarded

/- RFC 9000 §10.2, verbatim:

   After sending a CONNECTION_CLOSE frame, an endpoint immediately
   enters the closing state; see Section 10.2.1.  After receiving a
   CONNECTION_CLOSE frame, endpoints enter the draining state; see
   Section 10.2.2.
-/
/- RFC 9000 §10.2.2, verbatim:

   An endpoint MAY enter the draining state from the closing state if it
   receives a CONNECTION_CLOSE frame, which indicates that the peer is
   also closing or draining.  In this case, the draining state ends when
   the closing state would have ended.  In other words, the endpoint
   uses the same end time but ceases transmission of any packets on this
   connection.
-/
/- RFC 9000 §10.2, verbatim:

   Once its closing or draining state ends, an endpoint SHOULD discard
   all connection state.  The endpoint MAY send a Stateless Reset in
   response to any further incoming packets belonging to this
   connection.
-/
/- RFC 9000 §10.3.1, verbatim:

   If the last 16 bytes of the datagram are identical in value to a
   stateless reset token, the endpoint MUST enter the draining period
   and not send any further packets on this connection.
-/
/-- What moves a connection between the states of 10.2. -/
inductive CloseEvent
  /-- The endpoint sent a packet carrying `frames`. -/
  | sent (frames : List Frame)
  /-- The endpoint received and processed a packet carrying `frames`. -/
  | received (frames : List Frame)
  /-- 10.3.1: a datagram whose last 16 bytes are identical in value to a
  stateless reset token arrived. -/
  | statelessReset
  /-- 10.1: the idle timer is read at time `now`; `period` is the idle
  timeout and `lastRestart` the last time the idle timer was restarted. -/
  | idle (period : Option Rat) (lastRestart now : Rat)
  /-- 10.2: "Once its closing or draining state ends": the closing or
  draining period is over. -/
  | periodEnds

/-- 10.2: the transitions into closing and draining, each taken on the event
that the RFC gives for it.
* "After sending a CONNECTION_CLOSE frame, an endpoint immediately enters the
  closing state": only a packet that carries a CONNECTION_CLOSE frame.
* "After receiving a CONNECTION_CLOSE frame, endpoints enter the draining
  state"; 10.2.2, "An endpoint MAY enter the draining state from the closing
  state if it receives a CONNECTION_CLOSE frame".
* 10.3.1: on a stateless reset "the endpoint MUST enter the draining period".
* 10.1: "the connection is silently closed and its state is discarded when it
  remains idle for longer than" the idle timeout (`IdleExpired`): no
  CONNECTION_CLOSE, no closing or draining state.
* 10.2: "Once its closing or draining state ends, an endpoint SHOULD discard
  all connection state." -/
inductive CloseStep : CloseState → CloseEvent → CloseState → Prop
  | sendClose {frames} (close : ∃ f ∈ frames, f.IsConnectionClose) :
      CloseStep .open (.sent frames) .closing
  | idleTimeout {period lastRestart now} (expired : IdleExpired period lastRestart now) :
      CloseStep .open (.idle period lastRestart now) .discarded
  | receiveClose {frames} (close : ∃ f ∈ frames, f.IsConnectionClose) :
      CloseStep .open (.received frames) .draining
  | closingToDraining {frames} (close : ∃ f ∈ frames, f.IsConnectionClose) :
      CloseStep .closing (.received frames) .draining
  | resetOpen : CloseStep .open .statelessReset .draining
  | resetClosing : CloseStep .closing .statelessReset .draining
  | endClosing : CloseStep .closing .periodEnds .discarded
  | endDraining : CloseStep .draining .periodEnds .discarded

/- RFC 9000 §10.1, verbatim:

   If a max_idle_timeout is specified by either endpoint in its
   transport parameters (Section 18.2), the connection is silently
   closed and its state is discarded when it remains idle for longer
   than the minimum of the max_idle_timeout value advertised by both
   endpoints.
-/
/-- 10.1: "the connection is silently closed and its state is discarded when
it remains idle for longer than" the idle timeout: at any time `now` past
the period since the last restart of the idle timer, the connection is no
longer open. Closing it is silent and discards the state
(`CloseStep.idleTimeout`). -/
def IdleClosedOk (period : Option Rat) (lastRestart now : Rat) (s : CloseState) : Prop :=
  IdleExpired period lastRestart now → s ≠ .open

/- RFC 9000 §10.2, verbatim:

   The closing and draining connection states exist to ensure that
   connections close cleanly and that delayed or reordered packets are
   properly discarded.  These states SHOULD persist for at least three
   times the current PTO interval as defined in [QUIC-RECOVERY].
-/
/- RFC 9000 §10.2.2, verbatim:

   An endpoint MAY enter the draining state from the closing state if it
   receives a CONNECTION_CLOSE frame, which indicates that the peer is
   also closing or draining.  In this case, the draining state ends when
   the closing state would have ended.  In other words, the endpoint
   uses the same end time but ceases transmission of any packets on this
   connection.
-/
/-- 10.2: "These states SHOULD persist for at least three times the current
PTO interval as defined in [QUIC-RECOVERY]." 10.2.2: "the draining state ends
when the closing state would have ended". `entered` is when the closing or
draining state began; `ended` when it ends. -/
def CloseDurationRecommended (currentPto entered ended : Rat) : Prop :=
  entered + 3 * currentPto ≤ ended

/- RFC 9000 §10.2.1, verbatim:

   In the closing state, an endpoint retains only enough information to
   generate a packet containing a CONNECTION_CLOSE frame and to identify
   packets as belonging to the connection.  An endpoint in the closing
   state sends a packet containing a CONNECTION_CLOSE frame in response
   to any incoming packet that it attributes to the connection.

   An endpoint MAY drop packet protection keys when entering the closing
   state and send a packet containing a CONNECTION_CLOSE frame in
   response to any UDP datagram that is received.  However, an endpoint
   that discards packet protection keys cannot identify and discard
   invalid packets.  To avoid being used for an amplification attack,
   such endpoints MUST limit the cumulative size of packets it sends to
   three times the cumulative size of the packets that are received and
   attributed to the connection.  To minimize the state that an endpoint
   maintains for a closing connection, endpoints MAY send the exact same
   packet in response to any received packet.

   While in the closing state, an endpoint could receive packets from a
   new source address, possibly indicating a connection migration; see
   Section 9.  An endpoint in the closing state MUST either discard
   packets received from an unvalidated address or limit the cumulative
   size of packets it sends to an unvalidated address to three times the
   size of packets it receives from that address.
-/
/- RFC 9000 §10.2.2, verbatim:

   The draining state is entered once an endpoint receives a
   CONNECTION_CLOSE frame, which indicates that its peer is closing or
   draining.  While otherwise identical to the closing state, an
   endpoint in the draining state MUST NOT send any packets.  Retaining
   packet protection keys is unnecessary once a connection is in the
   draining state.
-/
/-- 10.2.1 and 10.2.2: what an endpoint may send in the closing and draining
states.
* 10.2.1: "An endpoint in the closing state sends a packet containing a
  CONNECTION_CLOSE frame in response to any incoming packet that it
  attributes to the connection." Only such packets: "In the closing state, an
  endpoint retains only enough information to generate a packet containing a
  CONNECTION_CLOSE frame".
* 10.2.1: an endpoint that dropped its keys "MUST limit the cumulative size
  of packets it sends to three times the cumulative size of the packets that
  are received and attributed to the connection"; "An endpoint in the closing
  state MUST either discard packets received from an unvalidated address or
  limit the cumulative size of packets it sends to an unvalidated address to
  three times the size of packets it receives from that address."
* 10.2.2: "an endpoint in the draining state MUST NOT send any packets."
`frames` is the content of a packet sent; `sentBytes`/`receivedBytes` the
cumulative bytes the limits count. -/
def ClosingSendOk (s : CloseState) (frames : List Frame) (amplificationLimited : Bool)
    (sentBytes receivedBytes : Nat) : Prop :=
  match s with
  | .closing => (∀ f ∈ frames, match f with
        | .connectionCloseQuic .. | .connectionCloseApp .. | .padding => True
        | _ => False) ∧
      (amplificationLimited = true → sentBytes ≤ 3 * receivedBytes)
  | .draining => False
  | .discarded => False
  | .open => True

/- RFC 9000 §10.2.2, verbatim:

   An endpoint that receives a CONNECTION_CLOSE frame MAY send a single
   packet containing a CONNECTION_CLOSE frame before entering the
   draining state, using a NO_ERROR code if appropriate.  An endpoint
   MUST NOT send further packets.  Doing so could result in a constant
   exchange of CONNECTION_CLOSE frames until one of the endpoints exits
   the closing state.
-/
/-- 10.2.2: "An endpoint that receives a CONNECTION_CLOSE frame MAY send a
single packet containing a CONNECTION_CLOSE frame before entering the
draining state, using a NO_ERROR code if appropriate. An endpoint MUST NOT
send further packets." The packets sent between receiving the peer's close
and entering draining. -/
def CloseResponseOk (sent : List (List Frame)) : Prop :=
  sent.length ≤ 1 ∧ ∀ frames ∈ sent, ∃ f ∈ frames,
    match f with | .connectionCloseQuic .. | .connectionCloseApp .. => True | _ => False

/- RFC 9000 §10.2.1, verbatim:

   An endpoint SHOULD limit the rate at which it generates packets in
   the closing state.  For instance, an endpoint could wait for a
   progressively increasing number of received packets or amount of time
   before responding to received packets.
-/
/-- 10.2.1: "An endpoint SHOULD limit the rate at which it generates packets
in the closing state." `responses n`: the packets sent in response to the
first `n` packets received while closing. The RFC gives no rate; the rule is
that not every received packet is answered once enough have arrived: "an
endpoint could wait for a progressively increasing number of received
packets or amount of time before responding". -/
def ClosingRateRecommended (responses : Nat → Nat) : Prop :=
  ∃ n, responses n < n

/- RFC 9000 §10.2.3, verbatim:

   When sending a CONNECTION_CLOSE frame, the goal is to ensure that the
   peer will process the frame.  Generally, this means sending the frame
   in a packet with the highest level of packet protection to avoid the
   packet being discarded.  After the handshake is confirmed (see
   Section 4.1.2 of [QUIC-TLS]), an endpoint MUST send any
   CONNECTION_CLOSE frames in a 1-RTT packet.  However, prior to
   confirming the handshake, it is possible that more advanced packet
   protection keys are not available to the peer, so another
   CONNECTION_CLOSE frame MAY be sent in a packet that uses a lower
   packet protection level.  More specifically:

   *  A client will always know whether the server has Handshake keys
      (see Section 17.2.2.1), but it is possible that a server does not
      know whether the client has Handshake keys.  Under these
      circumstances, a server SHOULD send a CONNECTION_CLOSE frame in
      both Handshake and Initial packets to ensure that at least one of
      them is processable by the client.

   *  Prior to confirming the handshake, a peer might be unable to
      process 1-RTT packets, so an endpoint SHOULD send a
      CONNECTION_CLOSE frame in both Handshake and 1-RTT packets.  A
      server SHOULD also send a CONNECTION_CLOSE frame in an Initial
      packet.
-/
/-- 10.2.3: the packet types an endpoint puts its CONNECTION_CLOSE in.
* "After the handshake is confirmed ..., an endpoint MUST send any
  CONNECTION_CLOSE frames in a 1-RTT packet" (`FrameSendOk`).
* "a server SHOULD send a CONNECTION_CLOSE frame in both Handshake and
  Initial packets to ensure that at least one of them is processable by the
  client."
* "Prior to confirming the handshake, a peer might be unable to process 1-RTT
  packets, so an endpoint SHOULD send a CONNECTION_CLOSE frame in both
  Handshake and 1-RTT packets. A server SHOULD also send a CONNECTION_CLOSE
  frame in an Initial packet."
`keys pt`: the endpoint holds send keys for packet type `pt`; `types` are the
packet types the close was sent in. -/
def CloseLevelsRecommended (role : Role) (confirmed : Bool) (keys : PacketType → Bool)
    (types : List PacketType) : Prop :=
  confirmed = false →
    (keys .handshake = true → .handshake ∈ types) ∧
    (keys .oneRtt = true → .oneRtt ∈ types) ∧
    (role = .server → keys .initial = true → .initial ∈ types)

/-! ## Sending acknowledgments (RFC 9000 13.2.1, 13.2.2) -/

/- RFC 9000 §13.2.1, verbatim:

   An endpoint MUST acknowledge all ack-eliciting Initial and Handshake
   packets immediately and all ack-eliciting 0-RTT and 1-RTT packets
   within its advertised max_ack_delay, with the following exception.
   Prior to handshake confirmation, an endpoint might not have packet
   protection keys for decrypting Handshake, 0-RTT, or 1-RTT packets
   when they are received.  It might therefore buffer them and
   acknowledge them when the requisite keys become available.
-/
/-- 13.2.1: "An endpoint MUST acknowledge all ack-eliciting Initial and
Handshake packets immediately and all ack-eliciting 0-RTT and 1-RTT packets
within its advertised max_ack_delay, with the following exception. Prior to
handshake confirmation, an endpoint might not have packet protection keys
for decrypting Handshake, 0-RTT, or 1-RTT packets when they are received. It
might therefore buffer them and acknowledge them when the requisite keys
become available." The latest time an ack-eliciting packet of type `pt`,
processed at `processed`, is acknowledged. -/
def ackDeadline (pt : PacketType) (maxAckDelayMs processed : Rat) : Rat :=
  match pt with
  | .initial | .handshake => processed
  | .zeroRtt | .oneRtt => processed + maxAckDelayMs

/- RFC 9000 §13.2.1, verbatim:

   Every packet SHOULD be acknowledged at least once, and ack-eliciting
   packets MUST be acknowledged at least once within the maximum delay
   an endpoint communicated using the max_ack_delay transport parameter;
   see Section 18.2.  max_ack_delay declares an explicit contract: an
   endpoint promises to never intentionally delay acknowledgments of an
   ack-eliciting packet by more than the indicated value.  If it does,
   any excess accrues to the RTT estimate and could result in spurious
   or delayed retransmissions from the peer.  A sender uses the
   receiver's max_ack_delay value in determining timeouts for timer-
   based retransmission, as detailed in Section 6.2 of [QUIC-RECOVERY].
-/
/-- 13.2.1: "ack-eliciting packets MUST be acknowledged at least once within
the maximum delay an endpoint communicated using the max_ack_delay transport
parameter". `ackedAt`: when an ACK frame covering the packet was sent. -/
def AckSentInTime (pt : PacketType) (maxAckDelayMs processed : Rat) (ackedAt : Option Rat) : Prop :=
  ∃ t, ackedAt = some t ∧ t ≤ ackDeadline pt maxAckDelayMs processed

/- RFC 9000 §13.2.1, verbatim:

   Since packets containing only ACK frames are not congestion
   controlled, an endpoint MUST NOT send more than one such packet in
   response to receiving an ack-eliciting packet.

   An endpoint MUST NOT send a non-ack-eliciting packet in response to a
   non-ack-eliciting packet, even if there are packet gaps that precede
   the received packet.  This avoids an infinite feedback loop of
   acknowledgments, which could prevent the connection from ever
   becoming idle.  Non-ack-eliciting packets are eventually acknowledged
   when the endpoint sends an ACK frame in response to other events.
-/
/-- 13.2.1: "Since packets containing only ACK frames are not congestion
controlled, an endpoint MUST NOT send more than one such packet in response
to receiving an ack-eliciting packet." "An endpoint MUST NOT send a
non-ack-eliciting packet in response to a non-ack-eliciting packet, even if
there are packet gaps that precede the received packet." `responses`: the
packets sent in response to one received packet, each as its frames. -/
def AckResponseOk (receivedAckEliciting : Bool) (responses : List (List Frame)) : Prop :=
  let ackOnly := responses.filter fun fs => fs.all fun f => match f with
    | .ack .. | .padding => true | _ => false
  (receivedAckEliciting = true → ackOnly.length ≤ 1) ∧
  (receivedAckEliciting = false → ∀ fs ∈ responses, ∃ f ∈ fs, f.AckEliciting)

/- RFC 9000 §13.2.1, verbatim:

   An endpoint that is only sending non-ack-eliciting packets might
   choose to occasionally add an ack-eliciting frame to those packets to
   ensure that it receives an acknowledgment; see Section 13.2.4.  In
   that case, an endpoint MUST NOT send an ack-eliciting frame in all
   packets that would otherwise be non-ack-eliciting, to avoid an
   infinite feedback loop of acknowledgments.
-/
/-- 13.2.1: "an endpoint MUST NOT send an ack-eliciting frame in all packets
that would otherwise be non-ack-eliciting, to avoid an infinite feedback loop
of acknowledgments." `added n`: an ack-eliciting frame was added to the
`n`-th packet that would otherwise be non-ack-eliciting. -/
def AckElicitingAdditionOk (added : Nat → Bool) : Prop :=
  ∃ n, added n = false

/- RFC 9000 §13.2.1, verbatim:

   Every packet SHOULD be acknowledged at least once, and ack-eliciting
   packets MUST be acknowledged at least once within the maximum delay
   an endpoint communicated using the max_ack_delay transport parameter;
   see Section 18.2.  max_ack_delay declares an explicit contract: an
   endpoint promises to never intentionally delay acknowledgments of an
   ack-eliciting packet by more than the indicated value.  If it does,
   any excess accrues to the RTT estimate and could result in spurious
   or delayed retransmissions from the peer.  A sender uses the
   receiver's max_ack_delay value in determining timeouts for timer-
   based retransmission, as detailed in Section 6.2 of [QUIC-RECOVERY].

   Similarly, packets marked with the ECN Congestion Experienced (CE)
   codepoint in the IP header SHOULD be acknowledged immediately, to
   reduce the peer's response time to congestion events.
-/
/- RFC 9000 §13.2.2, verbatim:

   A receiver SHOULD send an ACK frame after receiving at least two ack-
   eliciting packets.  This recommendation is general in nature and
   consistent with recommendations for TCP endpoint behavior [RFC5681].
   Knowledge of network conditions, knowledge of the peer's congestion
   controller, or further research and experimentation might suggest
   alternative acknowledgment strategies with better performance
   characteristics.
-/
/- RFC 9000 §13.2.1, verbatim:

   In order to assist loss detection at the sender, an endpoint SHOULD
   generate and send an ACK frame without delay when it receives an ack-
   eliciting packet either:

   *  when the received packet has a packet number less than another
      ack-eliciting packet that has been received, or

   *  when the packet has a packet number larger than the highest-
      numbered ack-eliciting packet that has been received and there are
      missing packets between that packet and this packet.
-/
/-- 13.2.1 and 13.2.2, the SHOULDs on when to acknowledge:
* "Every packet SHOULD be acknowledged at least once";
* "an endpoint SHOULD generate and send an ACK frame without delay when it
  receives an ack-eliciting packet either: when the received packet has a
  packet number less than another ack-eliciting packet that has been
  received, or when the packet has a packet number larger than the
  highest-numbered ack-eliciting packet that has been received and there are
  missing packets between that packet and this packet."
* "packets marked with the ECN Congestion Experienced (CE) codepoint in the IP
  header SHOULD be acknowledged immediately";
* 13.2.2: "A receiver SHOULD send an ACK frame after receiving at least two
  ack-eliciting packets."
`highestAckEliciting`: the highest ack-eliciting packet number received
before this one; `gap`: packets are missing between it and this one;
`unackedAckEliciting`: ack-eliciting packets received and not yet
acknowledged, this one included. -/
def ImmediateAckRecommended (pn : Nat) (ackEliciting ce gap : Bool)
    (highestAckEliciting : Option Nat) (unackedAckEliciting : Nat) (immediate : Bool) : Prop :=
  ackEliciting = true →
    ((∃ h, highestAckEliciting = some h ∧ pn < h) ∨
     (∃ h, highestAckEliciting = some h ∧ h < pn ∧ gap = true) ∨
     ce = true ∨ 2 ≤ unackedAckEliciting) →
    immediate = true

/-! ## Handshake confirmation and key discard (RFC 9001 4.1.2, 4.9) -/

/- RFC 9001 §4.1.2, verbatim:

   In this document, the TLS handshake is considered confirmed at the
   server when the handshake completes.  The server MUST send a
   HANDSHAKE_DONE frame as soon as the handshake is complete.  At the
   client, the handshake is considered confirmed when a HANDSHAKE_DONE
   frame is received.

   Additionally, a client MAY consider the handshake to be confirmed
   when it receives an acknowledgment for a 1-RTT packet.  This can be
   implemented by recording the lowest packet number sent with 1-RTT
   keys and comparing it to the Largest Acknowledged field in any
   received 1-RTT ACK frame: once the latter is greater than or equal to
   the former, the handshake is confirmed.
-/
/-- RFC 9001 4.1.2: "the TLS handshake is considered confirmed at the server
when the handshake completes. ... At the client, the handshake is considered
confirmed when a HANDSHAKE_DONE frame is received." "Additionally, a client
MAY consider the handshake to be confirmed when it receives an
acknowledgment for a 1-RTT packet." -/
def Confirmed (role : Role) (handshakeComplete handshakeDoneReceived oneRttAcked : Bool) : Prop :=
  match role with
  | .server => handshakeComplete = true
  | .client => handshakeDoneReceived = true ∨ oneRttAcked = true

/- RFC 9001 §4.1.2, verbatim:

   In this document, the TLS handshake is considered confirmed at the
   server when the handshake completes.  The server MUST send a
   HANDSHAKE_DONE frame as soon as the handshake is complete.  At the
   client, the handshake is considered confirmed when a HANDSHAKE_DONE
   frame is received.
-/
/-- RFC 9001 4.1.2: "The server MUST send a HANDSHAKE_DONE frame as soon as
the handshake is complete." -/
def HandshakeDoneDue (role : Role) (handshakeComplete : Bool) : Prop :=
  role = .server ∧ handshakeComplete = true

/-- A 1-RTT packet a server sends once its handshake is complete: its frames,
whether the peer acknowledged it, and whether the server declared it lost. -/
structure OneRttSent where
  frames : List Frame
  acknowledged : Bool
  declaredLost : Bool

/- RFC 9001 §4.1.2, verbatim:

   In this document, the TLS handshake is considered confirmed at the
   server when the handshake completes.  The server MUST send a
   HANDSHAKE_DONE frame as soon as the handshake is complete.  At the
   client, the handshake is considered confirmed when a HANDSHAKE_DONE
   frame is received.
-/
/- RFC 9000 §13.3, verbatim:

   *  The HANDSHAKE_DONE frame MUST be retransmitted until it is
      acknowledged.
-/
/-- RFC 9001 4.1.2: "The server MUST send a HANDSHAKE_DONE frame as soon as
the handshake is complete."

RFC 9000 13.3: "The HANDSHAKE_DONE frame MUST be
retransmitted until it is acknowledged." `after` is every 1-RTT packet the
server sends from when its handshake completes, in order. When the frame is
due (`HandshakeDoneDue`), the first of them carries it, and while every packet
that carried it so far is unacknowledged, the loss of one is followed by a
later packet that carries it again. -/
def HandshakeDoneSent (role : Role) (handshakeComplete : Bool) (after : List OneRttSent) : Prop :=
  HandshakeDoneDue role handshakeComplete →
    (∃ p rest, after = p :: rest ∧ Frame.handshakeDone ∈ p.frames) ∧
    ∀ (i : Nat) (p : OneRttSent), after[i]? = some p → Frame.handshakeDone ∈ p.frames →
      p.declaredLost = true →
      (∀ (j : Nat) (q : OneRttSent), j < i → after[j]? = some q →
        Frame.handshakeDone ∈ q.frames → q.acknowledged = false) →
      ∃ (j : Nat) (q : OneRttSent), i < j ∧ after[j]? = some q ∧ Frame.handshakeDone ∈ q.frames

/- RFC 9001 §4.9.1, verbatim:

   The successful use of Handshake packets indicates that no more
   Initial packets need to be exchanged, as these keys can only be
   produced after receiving all CRYPTO frames from Initial packets.
   Thus, a client MUST discard Initial keys when it first sends a
   Handshake packet and a server MUST discard Initial keys when it first
   successfully processes a Handshake packet.  Endpoints MUST NOT send
   Initial packets after this point.
-/
/- RFC 9001 §4.9.2, verbatim:

   An endpoint MUST discard its Handshake keys when the TLS handshake is
   confirmed (Section 4.1.2).
-/
/-- RFC 9001 4.9.1: "a client MUST discard Initial keys when it first sends a
Handshake packet and a server MUST discard Initial keys when it first
successfully processes a Handshake packet. Endpoints MUST NOT send Initial
packets after this point."

RFC 9001 4.9.2: "An endpoint MUST discard its
Handshake keys when the TLS handshake is confirmed (Section 4.1.2)."
`handshakeSent`/`handshakeProcessed`: a Handshake packet was sent / was
successfully processed; `initialKeys`/`handshakeKeys`: the keys are still
held. -/
def KeysDiscardedOk (role : Role) (handshakeSent handshakeProcessed confirmed : Bool)
    (initialKeys handshakeKeys : Bool) : Prop :=
  (role = .client → handshakeSent = true → initialKeys = false) ∧
  (role = .server → handshakeProcessed = true → initialKeys = false) ∧
  (confirmed = true → handshakeKeys = false)

/-! ## Closing before the AEAD limits (RFC 9001 6.6) -/

/- RFC 9001 §6.6, verbatim:

   Endpoints MUST count the number of encrypted packets for each set of
   keys.  If the total number of encrypted packets with the same key
   exceeds the confidentiality limit for the selected AEAD, the endpoint
   MUST stop using those keys.  Endpoints MUST initiate a key update
   before sending more protected packets than the confidentiality limit
   for the selected AEAD permits.  If a key update is not possible or
   integrity limits are reached, the endpoint MUST stop using the
   connection and only send stateless resets in response to receiving
   packets.  It is RECOMMENDED that endpoints immediately close the
   connection with a connection error of type AEAD_LIMIT_REACHED before
   reaching a state where key updates are not possible.
-/
/-- RFC 9001 6.6: "If a key update is not possible or integrity limits are
reached, the endpoint MUST stop using the connection and only send
stateless resets in response to receiving packets. It is RECOMMENDED that
endpoints immediately close the connection with a connection error of type
AEAD_LIMIT_REACHED before reaching a state where key updates are not
possible." A key update is possible when 6.1 allows one (`OneRttGenOk`
admits the next generation); keys are spent when one more packet would
exceed the confidentiality limit (`ConfWithin`). The close must already have
happened when the endpoint reaches spent keys with no update possible.
`sentWithKey`: packets protected with the current 1-RTT key; `closed`: the
error the endpoint closed the connection with, if it did. -/
def AeadLimitCloseRecommended (k : KeySendState) (suite : Aead) (small : Bool)
    (sentWithKey : Nat) (closed : Option TransportError) : Prop :=
  ¬ ConfWithin suite small (sentWithKey + 1) → ¬ OneRttGenOk k (k.sendGen + 1) →
    closed = some .aeadLimitReached

/-! ## Version negotiation across connections (RFC 9368 2.1 to 2.4 and 6) -/

/- RFC 9368 §2.1, verbatim:

   Upon receiving the Version Negotiation packet, the client SHALL
   search for a version it supports in the list provided by the server.
   If it doesn't find one, it SHALL abort the connection attempt.
   Otherwise, it SHALL select a mutually supported version and send a
   new first flight with that version -- this version is now the
   Negotiated Version.
-/
/-- RFC 9368 2.1: "Upon receiving the Version Negotiation packet, the client
SHALL search for a version it supports in the list provided by the server.
If it doesn't find one, it SHALL abort the connection attempt. Otherwise, it
SHALL select a mutually supported version and send a new first flight with
that version -- this version is now the Negotiated Version."
(`VnMustDiscard` and `VnRecvAllowed` in `QuicPacketRules` state when the
packet is acted on at all.) `outcome`: none when the attempt is aborted, or
the version of the new first flight. -/
def IncompatibleNegotiationOk (supported : Version → Prop) (listed : List Nat)
    (outcome : Option Version) : Prop :=
  match outcome with
  | none => ∀ v, supported v → v.wire ∉ listed
  | some v => supported v ∧ v.wire ∈ listed

/- RFC 9368 §2.2, verbatim:

   When a new version of QUIC is defined, it is assumed to not be
   compatible with any other version unless otherwise specified.
   Similarly, no other version is compatible with the new version unless
   otherwise specified.  Implementations MUST NOT assume compatibility
   between versions unless explicitly specified.
-/
/- RFC 9369 §4, verbatim:

   Note that version 2 meets the definition in [QUIC-VN] of a compatible
   version with version 1, and version 1 is compatible with version 2.
   Therefore, servers can use compatible negotiation to switch a
   connection between the two versions.  Endpoints that support both
   versions SHOULD support compatible version negotiation to avoid a
   round trip.
-/
/-- RFC 9368 2.2: "Implementations MUST NOT assume compatibility between
versions unless explicitly specified."

RFC 9369 4: "version 2 meets the
definition in [QUIC-VN] of a compatible version with version 1, and version 1
is compatible with version 2." The compatibility this document's versions
have: every version with itself, and versions 1 and 2 with each other. -/
def Compatible (a b : Version) : Prop := a = b ∨ (a = .v1 ∧ b = .v2) ∨ (a = .v2 ∧ b = .v1)

/- RFC 9368 §2.3, verbatim:

   In order to perform compatible version negotiation, the server MUST
   select one of these versions that it (1) supports and (2) knows the
   client's Chosen Version is compatible with.  This selected version is
   now the Negotiated Version.  After selecting it, the server attempts
   to convert the client's first flight into that version and replies to
   the client as if it had received the converted first flight.

   If those formats are identical, as in cases where the Negotiated
   Version is the same as the client's Chosen Version, then this will be
   the identity transformation.  If the first flight is correctly
   formatted, then this conversion process cannot fail by definition of
   the first flight being compatible; if the server is unable to convert
   the first flight, it MUST abort the handshake.
-/
/-- RFC 9368 2.3: "In order to perform compatible version negotiation, the
server MUST select one of these versions that it (1) supports and (2) knows
the client's Chosen Version is compatible with." The versions are those of
the client's Available Versions. "if the server is unable to convert the
first flight, it MUST abort the handshake." `available`: the client's
Available Versions; `chosen`: its Chosen Version; `converted`: the server
converted the first flight into the negotiated version; `aborted`: it aborted
the handshake. -/
def CompatibleNegotiationOk (supported : Version → Prop) (available : List Nat)
    (chosen negotiated : Version) (converted aborted : Bool) : Prop :=
  supported negotiated ∧ (negotiated = chosen ∨ negotiated.wire ∈ available) ∧
  Compatible chosen negotiated ∧ (converted = false → aborted = true)

/- RFC 9368 §2.3, verbatim:

   Note that, after the first flight is converted to the Negotiated
   Version, the handshake completes in the Negotiated Version.  If the
   Negotiated Version has requirements that apply during the handshake,
   those requirements apply to the entire handshake, including the
   converted first flight.  In particular, if the Negotiated Version
   mandates that endpoints perform validations on Handshake packets,
   endpoints MUST also perform such validations on the converted first
   flight.  For instance, if the Negotiated Version requires that the
   5-tuple remain stable for the entire handshake (as QUIC version 1
   does), then both endpoints need to validate the 5-tuple of all
   packets received during the handshake, including the converted first
   flight.
-/
/-- RFC 9368 2.3: "if the Negotiated Version mandates that endpoints perform
validations on Handshake packets, endpoints MUST also perform such
validations on the converted first flight." `validated p`: the endpoint
applied the negotiated version's handshake validations to packet `p`. -/
def ConvertedFlightValidated (convertedFlight : List Nat) (validated : Nat → Prop) : Prop :=
  ∀ p ∈ convertedFlight, validated p

/- RFC 9368 §6, verbatim:

   When incompatible version negotiation is in use, the second
   connection that is created in response to the received Version
   Negotiation packet MUST restart its application-layer protocol
   negotiation process without taking into account the Original Version.
-/
/-- RFC 9368 6: "When incompatible version negotiation is in use, the second
connection that is created in response to the received Version Negotiation
packet MUST restart its application-layer protocol negotiation process
without taking into account the Original Version." `offeredAlpn v`: the
ALPN tokens the client offers when its connection uses version `v`; the
second connection's offer depends only on its own version. -/
def AlpnRestartOk (offeredAlpn : Version → List Bytes) (secondOffer : List Bytes)
    (negotiated : Version) : Prop :=
  secondOffer = offeredAlpn negotiated

end QuicSpec.Connection

end
