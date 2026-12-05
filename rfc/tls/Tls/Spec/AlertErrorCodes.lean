import Tls.Spec.AlertCodes

section
namespace Tls
namespace Alert

/- RFC text (verbatim):
RFC 8446 6:
  enum {
      close_notify(0),
      unexpected_message(10),
      bad_record_mac(20),
      record_overflow(22),
      handshake_failure(40),
      bad_certificate(42),
      unsupported_certificate(43),
      certificate_revoked(44),
      certificate_expired(45),
      certificate_unknown(46),
      illegal_parameter(47),
      unknown_ca(48),
      access_denied(49),
      decode_error(50),
      decrypt_error(51),
      protocol_version(70),
      insufficient_security(71),
      internal_error(80),
      inappropriate_fallback(86),
      user_canceled(90),
      missing_extension(109),
      unsupported_extension(110),
      unrecognized_name(112),
      bad_certificate_status_response(113),
      unknown_psk_identity(115),
      certificate_required(116),
      no_application_protocol(120),
      (255)
  } AlertDescription;
-/
def insufficientSecurity : UInt8 := 71
/- RFC text (verbatim):
RFC 8446 6:
  enum {
      close_notify(0),
      unexpected_message(10),
      bad_record_mac(20),
      record_overflow(22),
      handshake_failure(40),
      bad_certificate(42),
      unsupported_certificate(43),
      certificate_revoked(44),
      certificate_expired(45),
      certificate_unknown(46),
      illegal_parameter(47),
      unknown_ca(48),
      access_denied(49),
      decode_error(50),
      decrypt_error(51),
      protocol_version(70),
      insufficient_security(71),
      internal_error(80),
      inappropriate_fallback(86),
      user_canceled(90),
      missing_extension(109),
      unsupported_extension(110),
      unrecognized_name(112),
      bad_certificate_status_response(113),
      unknown_psk_identity(115),
      certificate_required(116),
      no_application_protocol(120),
      (255)
  } AlertDescription;
-/
def internalError : UInt8 := 80
/- RFC text (verbatim):
RFC 8446 6:
  enum {
      close_notify(0),
      unexpected_message(10),
      bad_record_mac(20),
      record_overflow(22),
      handshake_failure(40),
      bad_certificate(42),
      unsupported_certificate(43),
      certificate_revoked(44),
      certificate_expired(45),
      certificate_unknown(46),
      illegal_parameter(47),
      unknown_ca(48),
      access_denied(49),
      decode_error(50),
      decrypt_error(51),
      protocol_version(70),
      insufficient_security(71),
      internal_error(80),
      inappropriate_fallback(86),
      user_canceled(90),
      missing_extension(109),
      unsupported_extension(110),
      unrecognized_name(112),
      bad_certificate_status_response(113),
      unknown_psk_identity(115),
      certificate_required(116),
      no_application_protocol(120),
      (255)
  } AlertDescription;
-/
def inappropriateFallback : UInt8 := 86
/- RFC text (verbatim):
RFC 8446 6:
  enum {
      close_notify(0),
      unexpected_message(10),
      bad_record_mac(20),
      record_overflow(22),
      handshake_failure(40),
      bad_certificate(42),
      unsupported_certificate(43),
      certificate_revoked(44),
      certificate_expired(45),
      certificate_unknown(46),
      illegal_parameter(47),
      unknown_ca(48),
      access_denied(49),
      decode_error(50),
      decrypt_error(51),
      protocol_version(70),
      insufficient_security(71),
      internal_error(80),
      inappropriate_fallback(86),
      user_canceled(90),
      missing_extension(109),
      unsupported_extension(110),
      unrecognized_name(112),
      bad_certificate_status_response(113),
      unknown_psk_identity(115),
      certificate_required(116),
      no_application_protocol(120),
      (255)
  } AlertDescription;
-/
def userCanceled : UInt8 := 90
/- RFC text (verbatim):
RFC 8446 6:
  enum {
      close_notify(0),
      unexpected_message(10),
      bad_record_mac(20),
      record_overflow(22),
      handshake_failure(40),
      bad_certificate(42),
      unsupported_certificate(43),
      certificate_revoked(44),
      certificate_expired(45),
      certificate_unknown(46),
      illegal_parameter(47),
      unknown_ca(48),
      access_denied(49),
      decode_error(50),
      decrypt_error(51),
      protocol_version(70),
      insufficient_security(71),
      internal_error(80),
      inappropriate_fallback(86),
      user_canceled(90),
      missing_extension(109),
      unsupported_extension(110),
      unrecognized_name(112),
      bad_certificate_status_response(113),
      unknown_psk_identity(115),
      certificate_required(116),
      no_application_protocol(120),
      (255)
  } AlertDescription;
-/
def missingExtension : UInt8 := 109
/- RFC text (verbatim):
RFC 8446 6:
  enum {
      close_notify(0),
      unexpected_message(10),
      bad_record_mac(20),
      record_overflow(22),
      handshake_failure(40),
      bad_certificate(42),
      unsupported_certificate(43),
      certificate_revoked(44),
      certificate_expired(45),
      certificate_unknown(46),
      illegal_parameter(47),
      unknown_ca(48),
      access_denied(49),
      decode_error(50),
      decrypt_error(51),
      protocol_version(70),
      insufficient_security(71),
      internal_error(80),
      inappropriate_fallback(86),
      user_canceled(90),
      missing_extension(109),
      unsupported_extension(110),
      unrecognized_name(112),
      bad_certificate_status_response(113),
      unknown_psk_identity(115),
      certificate_required(116),
      no_application_protocol(120),
      (255)
  } AlertDescription;
-/
def unsupportedExtension : UInt8 := 110
/- RFC text (verbatim):
RFC 8446 6:
  enum {
      close_notify(0),
      unexpected_message(10),
      bad_record_mac(20),
      record_overflow(22),
      handshake_failure(40),
      bad_certificate(42),
      unsupported_certificate(43),
      certificate_revoked(44),
      certificate_expired(45),
      certificate_unknown(46),
      illegal_parameter(47),
      unknown_ca(48),
      access_denied(49),
      decode_error(50),
      decrypt_error(51),
      protocol_version(70),
      insufficient_security(71),
      internal_error(80),
      inappropriate_fallback(86),
      user_canceled(90),
      missing_extension(109),
      unsupported_extension(110),
      unrecognized_name(112),
      bad_certificate_status_response(113),
      unknown_psk_identity(115),
      certificate_required(116),
      no_application_protocol(120),
      (255)
  } AlertDescription;
-/
def unrecognizedName : UInt8 := 112
/- RFC text (verbatim):
RFC 8446 6:
  enum {
      close_notify(0),
      unexpected_message(10),
      bad_record_mac(20),
      record_overflow(22),
      handshake_failure(40),
      bad_certificate(42),
      unsupported_certificate(43),
      certificate_revoked(44),
      certificate_expired(45),
      certificate_unknown(46),
      illegal_parameter(47),
      unknown_ca(48),
      access_denied(49),
      decode_error(50),
      decrypt_error(51),
      protocol_version(70),
      insufficient_security(71),
      internal_error(80),
      inappropriate_fallback(86),
      user_canceled(90),
      missing_extension(109),
      unsupported_extension(110),
      unrecognized_name(112),
      bad_certificate_status_response(113),
      unknown_psk_identity(115),
      certificate_required(116),
      no_application_protocol(120),
      (255)
  } AlertDescription;
-/
def badCertificateStatusResponse : UInt8 := 113
/- RFC text (verbatim):
RFC 8446 6:
  enum {
      close_notify(0),
      unexpected_message(10),
      bad_record_mac(20),
      record_overflow(22),
      handshake_failure(40),
      bad_certificate(42),
      unsupported_certificate(43),
      certificate_revoked(44),
      certificate_expired(45),
      certificate_unknown(46),
      illegal_parameter(47),
      unknown_ca(48),
      access_denied(49),
      decode_error(50),
      decrypt_error(51),
      protocol_version(70),
      insufficient_security(71),
      internal_error(80),
      inappropriate_fallback(86),
      user_canceled(90),
      missing_extension(109),
      unsupported_extension(110),
      unrecognized_name(112),
      bad_certificate_status_response(113),
      unknown_psk_identity(115),
      certificate_required(116),
      no_application_protocol(120),
      (255)
  } AlertDescription;
-/
def unknownPskIdentity : UInt8 := 115
/- RFC text (verbatim):
RFC 8446 6:
  enum {
      close_notify(0),
      unexpected_message(10),
      bad_record_mac(20),
      record_overflow(22),
      handshake_failure(40),
      bad_certificate(42),
      unsupported_certificate(43),
      certificate_revoked(44),
      certificate_expired(45),
      certificate_unknown(46),
      illegal_parameter(47),
      unknown_ca(48),
      access_denied(49),
      decode_error(50),
      decrypt_error(51),
      protocol_version(70),
      insufficient_security(71),
      internal_error(80),
      inappropriate_fallback(86),
      user_canceled(90),
      missing_extension(109),
      unsupported_extension(110),
      unrecognized_name(112),
      bad_certificate_status_response(113),
      unknown_psk_identity(115),
      certificate_required(116),
      no_application_protocol(120),
      (255)
  } AlertDescription;
-/
def certificateRequired : UInt8 := 116
/- RFC text (verbatim):
RFC 8446 6:
  enum {
      close_notify(0),
      unexpected_message(10),
      bad_record_mac(20),
      record_overflow(22),
      handshake_failure(40),
      bad_certificate(42),
      unsupported_certificate(43),
      certificate_revoked(44),
      certificate_expired(45),
      certificate_unknown(46),
      illegal_parameter(47),
      unknown_ca(48),
      access_denied(49),
      decode_error(50),
      decrypt_error(51),
      protocol_version(70),
      insufficient_security(71),
      internal_error(80),
      inappropriate_fallback(86),
      user_canceled(90),
      missing_extension(109),
      unsupported_extension(110),
      unrecognized_name(112),
      bad_certificate_status_response(113),
      unknown_psk_identity(115),
      certificate_required(116),
      no_application_protocol(120),
      (255)
  } AlertDescription;
-/
def noApplicationProtocol : UInt8 := 120
/- RFC text (verbatim):
RFC 8446 6.1:
  The client and the server must share knowledge that the connection is
  ending in order to avoid a truncation attack.

RFC 8446 6.1:
  close_notify:  This alert notifies the recipient that the sender will
     not send any more messages on this connection.  Any data received
     after a closure alert has been received MUST be ignored.

RFC 8446 6.1:
  user_canceled:  This alert notifies the recipient that the sender is
     canceling the handshake for some reason unrelated to a protocol
     failure.  If a user cancels an operation after the handshake is
     complete, just closing the connection by sending a "close_notify"
     is more appropriate.  This alert SHOULD be followed by a
     "close_notify".  This alert generally has AlertLevel=warning.
-/
/-- §6.1: the closure alerts. -/
def IsClosure (d : UInt8) : Prop := d = closeNotify ∨ d = userCanceled
/- RFC text (verbatim):
RFC 8446 6:
  Alert messages convey a description of the alert and a legacy field
  that conveyed the severity level of the message in previous versions
  of TLS.  Alerts are divided into two classes: closure alerts and
  error alerts.  In TLS 1.3, the severity is implicit in the type of
  alert being sent, and the "level" field can safely be ignored.  The
  "close_notify" alert is used to indicate orderly closure of one
  direction of the connection.  Upon receiving such an alert, the TLS
  implementation SHOULD indicate end-of-data to the application.

RFC 8446 6:
  All the alerts listed in Section 6.2 MUST be sent with
  AlertLevel=fatal and MUST be treated as error alerts when received
  regardless of the AlertLevel in the message.  Unknown Alert types
  MUST be treated as error alerts.
-/
/-- §6: every alert of §6.2 "as well as all unknown alerts" is an error
alert ("Unknown Alert types MUST be treated as error alerts"). So an alert is
an error alert exactly when it is not a closure alert. -/
def IsError (d : UInt8) : Prop := ¬ IsClosure d
/- RFC text (verbatim):
RFC 8446 6:
  All the alerts listed in Section 6.2 MUST be sent with
  AlertLevel=fatal and MUST be treated as error alerts when received
  regardless of the AlertLevel in the message.  Unknown Alert types
  MUST be treated as error alerts.

RFC 8446 6.2:
  The following error alerts are defined:

  unexpected_message:  An inappropriate message (e.g., the wrong
     handshake message, premature Application Data, etc.) was received.
     This alert should never be observed in communication between
     proper implementations.

  bad_record_mac:  This alert is returned if a record is received which
     cannot be deprotected.  Because AEAD algorithms combine decryption
     and verification, and also to avoid side-channel attacks, this
     alert is used for all deprotection failures.  This alert should
     never be observed in communication between proper implementations,
     except when messages were corrupted in the network.

  record_overflow:  A TLSCiphertext record was received that had a
     length more than 2^14 + 256 bytes, or a record decrypted to a
     TLSPlaintext record with more than 2^14 bytes (or some other
     negotiated limit).  This alert should never be observed in
     communication between proper implementations, except when messages
     were corrupted in the network.

  handshake_failure:  Receipt of a "handshake_failure" alert message
     indicates that the sender was unable to negotiate an acceptable
     set of security parameters given the options available.

  bad_certificate:  A certificate was corrupt, contained signatures
     that did not verify correctly, etc.

  unsupported_certificate:  A certificate was of an unsupported type.

  certificate_revoked:  A certificate was revoked by its signer.

  certificate_expired:  A certificate has expired or is not currently
     valid.

  certificate_unknown:  Some other (unspecified) issue arose in
     processing the certificate, rendering it unacceptable.

  illegal_parameter:  A field in the handshake was incorrect or
     inconsistent with other fields.  This alert is used for errors
     which conform to the formal protocol syntax but are otherwise
     incorrect.

  unknown_ca:  A valid certificate chain or partial chain was received,
     but the certificate was not accepted because the CA certificate
     could not be located or could not be matched with a known trust
     anchor.

  access_denied:  A valid certificate or PSK was received, but when
     access control was applied, the sender decided not to proceed with
     negotiation.

  decode_error:  A message could not be decoded because some field was
     out of the specified range or the length of the message was
     incorrect.  This alert is used for errors where the message does
     not conform to the formal protocol syntax.  This alert should
     never be observed in communication between proper implementations,
     except when messages were corrupted in the network.

  decrypt_error:  A handshake (not record layer) cryptographic
     operation failed, including being unable to correctly verify a
     signature or validate a Finished message or a PSK binder.

  protocol_version:  The protocol version the peer has attempted to
     negotiate is recognized but not supported (see Appendix D).

  insufficient_security:  Returned instead of "handshake_failure" when
     a negotiation has failed specifically because the server requires
     parameters more secure than those supported by the client.

  internal_error:  An internal error unrelated to the peer or the
     correctness of the protocol (such as a memory allocation failure)
     makes it impossible to continue.

  inappropriate_fallback:  Sent by a server in response to an invalid
     connection retry attempt from a client (see [RFC7507]).

  missing_extension:  Sent by endpoints that receive a handshake
     message not containing an extension that is mandatory to send for
     the offered TLS version or other negotiated parameters.

  unsupported_extension:  Sent by endpoints receiving any handshake
     message containing an extension known to be prohibited for
     inclusion in the given handshake message, or including any
     extensions in a ServerHello or Certificate not first offered in
     the corresponding ClientHello or CertificateRequest.

  unrecognized_name:  Sent by servers when no server exists identified
     by the name provided by the client via the "server_name" extension
     (see [RFC6066]).

  bad_certificate_status_response:  Sent by clients when an invalid or
     unacceptable OCSP response is provided by the server via the
     "status_request" extension (see [RFC6066]).

  unknown_psk_identity:  Sent by servers when PSK key establishment is
     desired but no acceptable PSK identity is provided by the client.
     Sending this alert is OPTIONAL; servers MAY instead choose to send
     a "decrypt_error" alert to merely indicate an invalid PSK
     identity.

  certificate_required:  Sent by servers when a client certificate is
     desired but none was provided by the client.

  no_application_protocol:  Sent by servers when a client
     "application_layer_protocol_negotiation" extension advertises only
     protocols that the server does not support (see [RFC7301]).
-/
/-- The alerts listed in §6.2 (sent with AlertLevel=fatal). -/
def ListedInErrorSection : List UInt8 :=
  [unexpectedMessage, badRecordMac, recordOverflow, handshakeFailure,
   badCertificate, unsupportedCertificate, certificateRevoked,
   certificateExpired, certificateUnknown, illegalParameter, unknownCa,
   accessDenied, decodeError, decryptError, protocolVersion,
   insufficientSecurity, internalError, inappropriateFallback,
   missingExtension, unsupportedExtension, unrecognizedName,
   badCertificateStatusResponse, unknownPskIdentity, certificateRequired,
   noApplicationProtocol]
end Alert

end Tls
end
