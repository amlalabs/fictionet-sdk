import Quic.Spec.PacketRules
import Quic.Spec.Recovery

import Quic.Spec.Recovery.Rules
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

end QuicSpec.Connection

end
