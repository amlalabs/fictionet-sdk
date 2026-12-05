import Tls.Spec.AlertErrorCodes
import Tls.Spec.Presentation

section
namespace Tls

/-! ## Receiver outcomes -/

/- RFC text (verbatim):
RFC 8446 1.1:
   The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT",
   "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and
   "OPTIONAL" in this document are to be interpreted as described in
   BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all
   capitals, as shown here.

RFC 2119 1:
1. MUST   This word, or the terms "REQUIRED" or "SHALL", mean that the
   definition is an absolute requirement of the specification.

RFC 2119 3:
3. SHOULD   This word, or the adjective "RECOMMENDED", mean that there
   may exist valid reasons in particular circumstances to ignore a
   particular item, but the full implications must be understood and
   carefully weighed before choosing a different course.

RFC 2119 4:
4. SHOULD NOT   This phrase, or the phrase "NOT RECOMMENDED" mean that
   there may exist valid reasons in particular circumstances when the
   particular behavior is acceptable or even useful, but the full
   implications should be understood and the case carefully weighed
   before implementing any behavior described with this label.

RFC 2119 5:
5. MAY   This word, or the adjective "OPTIONAL", mean that an item is
   truly optional.  One vendor may choose to include the item because a
   particular marketplace requires it or because the vendor feels that
   it enhances the product while another vendor may omit the same item.
   An implementation which does not include a particular option MUST be
   prepared to interoperate with another implementation which does
   include the option, though perhaps with reduced functionality. In the
   same vein an implementation which does include a particular option
   MUST be prepared to interoperate with another implementation which
   does not include the option (except, of course, for the feature the
   option provides.)
-/
/-- How binding a receiver rule is (see the module header): what the RFC
says of the rejection, or of the alert, the rule describes. `Receive` is
conformance to the MUST rules, `ReceiveShould` (TlsShould) conformance to
the SHOULD rules as well. -/
inductive Strength where
  /- RFC text (verbatim):
RFC 2119 1:
1. MUST   This word, or the terms "REQUIRED" or "SHALL", mean that the
   definition is an absolute requirement of the specification.
  -/
  /-- MUST reject (or a value the RFC fixes, §6 "illegal_parameter"):
  never accepted. -/
  | must
  /- RFC text (verbatim):
RFC 2119 5:
5. MAY   This word, or the adjective "OPTIONAL", mean that an item is
   truly optional.  One vendor may choose to include the item because a
   particular marketplace requires it or because the vendor feels that
   it enhances the product while another vendor may omit the same item.
   An implementation which does not include a particular option MUST be
   prepared to interoperate with another implementation which does
   include the option, though perhaps with reduced functionality. In the
   same vein an implementation which does include a particular option
   MUST be prepared to interoperate with another implementation which
   does not include the option (except, of course, for the feature the
   option provides.)
  -/
  /-- MAY reject: accepting and rejecting both conform, at either level. -/
  | may
  /- RFC text (verbatim):
RFC 2119 3:
3. SHOULD   This word, or the adjective "RECOMMENDED", mean that there
   may exist valid reasons in particular circumstances to ignore a
   particular item, but the full implications must be understood and
   carefully weighed before choosing a different course.
  -/
  /-- SHOULD (RECOMMENDED) reject: rejecting conforms at either level;
  accepting conforms to the MUST rules but not to the SHOULD rules. -/
  | should
  /- RFC text (verbatim):
RFC 2119 4:
4. SHOULD NOT   This phrase, or the phrase "NOT RECOMMENDED" mean that
   there may exist valid reasons in particular circumstances when the
   particular behavior is acceptable or even useful, but the full
   implications should be understood and the case carefully weighed
   before implementing any behavior described with this label.
  -/
  /-- SHOULD NOT (NOT RECOMMENDED) reject with this alert: it conforms to
  the MUST rules but not to the SHOULD rules. Used where the RFC requires
  the abort but only recommends the alert (§6.2: "the implementation
  SHOULD send the alert indicated by the descriptions below"), and where
  it recommends against an abort it allows. -/
  | shouldNot

/- RFC text (verbatim):
RFC 8446 6.2:
  Error handling in TLS is very simple.  When an error is detected, the
  detecting party sends a message to its peer.  Upon transmission or
  receipt of a fatal alert message, both parties MUST immediately close
  the connection.

RFC 8446 6.2:
  Whenever an implementation encounters a fatal error condition, it
  SHOULD send an appropriate fatal alert and MUST close the connection
  without sending or receiving any additional data.  In the rest of
  this specification, when the phrases "terminate the connection" and
  "abort the handshake" are used without a specific alert it means that
  the implementation SHOULD send the alert indicated by the
  descriptions below.  The phrases "terminate the connection with an X
  alert" and "abort the handshake with an X alert" mean that the
  implementation MUST send alert X if it sends any alert.  All alerts
  defined below in this section, as well as all unknown alerts, are
  universally considered fatal as of TLS 1.3 (see Section 6).  The
  implementation SHOULD provide a way to facilitate logging the sending
  and receiving of alerts.
-/
/-- What a receiver does with one message. -/
inductive Outcome (α : Type) where
  /- No RFC rule: the receiver keeps the message; when this is allowed is stated by Receive -/
  | accept (v : α)
  /- RFC text (verbatim):
  RFC 8446 6:
    All the alerts listed in Section 6.2 MUST be sent with
    AlertLevel=fatal and MUST be treated as error alerts when received
    regardless of the AlertLevel in the message.  Unknown Alert types
    MUST be treated as error alerts.

  RFC 8446 6.2:
    Error handling in TLS is very simple.  When an error is detected, the
    detecting party sends a message to its peer.  Upon transmission or
    receipt of a fatal alert message, both parties MUST immediately close
    the connection.
  -/
  /-- Send this fatal alert and close the connection. -/
  | reject (alert : UInt8)
  /- RFC text (verbatim):
  RFC 8446 6.2:
    Whenever an implementation encounters a fatal error condition, it
    SHOULD send an appropriate fatal alert and MUST close the connection
    without sending or receiving any additional data.  In the rest of
    this specification, when the phrases "terminate the connection" and
    "abort the handshake" are used without a specific alert it means that
    the implementation SHOULD send the alert indicated by the
    descriptions below.  The phrases "terminate the connection with an X
    alert" and "abort the handshake with an X alert" mean that the
    implementation MUST send alert X if it sends any alert.  All alerts
    defined below in this section, as well as all unknown alerts, are
    universally considered fatal as of TLS 1.3 (see Section 6).  The
    implementation SHOULD provide a way to facilitate logging the sending
    and receiving of alerts.
  -/
  /-- Close the connection without sending an alert. -/
  | close

/- RFC text (verbatim):
RFC 8446 6:
  Note: TLS defines two generic alerts (see Section 6) to use upon
  failure to parse a message.  Peers which receive a message which
  cannot be parsed according to the syntax (e.g., have a length
  extending beyond the message boundary or contain an out-of-range
  length) MUST terminate the connection with a "decode_error" alert.
  Peers which receive a message which is syntactically correct but
  semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
  MUST terminate the connection with an "illegal_parameter" alert.

RFC 8446 6.2:
  decode_error:  A message could not be decoded because some field was
     out of the specified range or the length of the message was
     incorrect.  This alert is used for errors where the message does
     not conform to the formal protocol syntax.  This alert should
     never be observed in communication between proper implementations,
     except when messages were corrupted in the network.

RFC 8446 6.2:
  illegal_parameter:  A field in the handshake was incorrect or
     inconsistent with other fields.  This alert is used for errors
     which conform to the formal protocol syntax but are otherwise
     incorrect.

RFC 8446 6.2:
  Whenever an implementation encounters a fatal error condition, it
  SHOULD send an appropriate fatal alert and MUST close the connection
  without sending or receiving any additional data.  In the rest of
  this specification, when the phrases "terminate the connection" and
  "abort the handshake" are used without a specific alert it means that
  the implementation SHOULD send the alert indicated by the
  descriptions below.  The phrases "terminate the connection with an X
  alert" and "abort the handshake with an X alert" mean that the
  implementation MUST send alert X if it sends any alert.  All alerts
  defined below in this section, as well as all unknown alerts, are
  universally considered fatal as of TLS 1.3 (see Section 6).  The
  implementation SHOULD provide a way to facilitate logging the sending
  and receiving of alerts.

RFC 8446 6:
  All the alerts listed in Section 6.2 MUST be sent with
  AlertLevel=fatal and MUST be treated as error alerts when received
  regardless of the AlertLevel in the message.  Unknown Alert types
  MUST be treated as error alerts.
-/
/-- §6: the allowed outcomes of receiving the bytes `b` of a message with
grammar `parses` and receiver rules `fault`.

* Unparseable bytes: reject with "decode_error" only.
* Parsed value: accept exactly when no `must` rule fires; reject with alert
  `a` exactly when a rule with alert `a` fires (of any strength: `should`
  and `shouldNot` rules allow the rejection here, and `ReceiveShould` in
  TlsShould tightens both).
* Closing without an alert is allowed exactly when rejecting is allowed:
  §6.2 "Whenever an implementation encounters a fatal error condition, it
  SHOULD send an appropriate fatal alert and MUST close the connection",
  and "The phrases "terminate the connection with an X alert" and "abort
  the handshake with an X alert" mean that the implementation MUST send
  alert X if it sends any alert." So every rule fixes which alert may be
  sent, and none forces an alert to be sent.

Rules phrased "abort the handshake" with no named alert are stated with a
free alert argument: §6.2 says the implementation then only "SHOULD send
the alert indicated by the descriptions below", so the abort is required
and the alert is not. -/
def Receive {α : Type} (parses : Bytes → α → Prop)
    (fault : α → Strength → UInt8 → Prop) (b : Bytes) : Outcome α → Prop
  | .accept v => parses b v ∧ ∀ a, ¬ fault v .must a
  | .reject a =>
    Alert.IsError a ∧
      (((¬ ∃ v, parses b v) ∧ a = Alert.decodeError) ∨
       (∃ v, parses b v ∧ ∃ s, fault v s a))
  | .close =>
    (¬ ∃ v, parses b v) ∨ (∃ v, parses b v ∧ ∃ s a, fault v s a)

end Tls
end
