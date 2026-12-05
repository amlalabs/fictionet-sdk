import Tls.Spec.ExtensionBlockRules
import Tls.Spec.HandshakeMessages

section
namespace Tls

/-! ## §4.6.1 Receiving NewSessionTicket (client) -/

/- RFC text (verbatim):
RFC 8446 4.6.1:
      struct {
          uint32 ticket_lifetime;
          uint32 ticket_age_add;
          opaque ticket_nonce<0..255>;
          opaque ticket<1..2^16-1>;
          Extension extensions<0..2^16-2>;
      } NewSessionTicket;

RFC 8446 4.6.1:
   ticket_lifetime:  Indicates the lifetime in seconds as a 32-bit
      unsigned integer in network byte order from the time of ticket
      issuance.  Servers MUST NOT use any value greater than
      604800 seconds (7 days).  The value of zero indicates that the
      ticket should be discarded immediately.  Clients MUST NOT cache
      tickets for longer than 7 days, regardless of the ticket_lifetime,
      and MAY delete tickets earlier based on local policy.  A server
      MAY treat a ticket as valid for a shorter period of time than what
      is stated in the ticket_lifetime.

RFC 8446 4.6.1:
   extensions:  A set of extension values for the ticket.  The
      "Extension" format is defined in Section 4.2.  Clients MUST ignore
      unrecognized extensions.
-/
inductive NewSessionTicketFault (recog : Recognition) (t : NewSessionTicket) :
    Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 4.6.1:
     ticket_lifetime:  Indicates the lifetime in seconds as a 32-bit
        unsigned integer in network byte order from the time of ticket
        issuance.  Servers MUST NOT use any value greater than
        604800 seconds (7 days).  The value of zero indicates that the
        ticket should be discarded immediately.  Clients MUST NOT cache
        tickets for longer than 7 days, regardless of the ticket_lifetime,
        and MAY delete tickets earlier based on local policy.  A server
        MAY treat a ticket as valid for a shorter period of time than what
        is stated in the ticket_lifetime.

  RFC 8446 6:
     Note: TLS defines two generic alerts (see Section 6) to use upon
     failure to parse a message.  Peers which receive a message which
     cannot be parsed according to the syntax (e.g., have a length
     extending beyond the message boundary or contain an out-of-range
     length) MUST terminate the connection with a "decode_error" alert.
     Peers which receive a message which is syntactically correct but
     semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
     MUST terminate the connection with an "illegal_parameter" alert.
  -/
  /-- §4.6.1: "Servers MUST NOT use any value greater than 604800 seconds
  (7 days)." Semantically invalid (§6). -/
  | lifetime :
      604800 < t.ticketLifetime.toNat →
      NewSessionTicketFault recog t .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.6.1:
     extensions:  A set of extension values for the ticket.  The
        "Extension" format is defined in Section 4.2.  Clients MUST ignore
        unrecognized extensions.
  -/
  | block {s a} :
      ExtBlockFault recog .nst none t.extensions s a →
      NewSessionTicketFault recog t s a

/- RFC text (verbatim):
RFC 8446 4.6.1:
   At any time after the server has received the client Finished
   message, it MAY send a NewSessionTicket message.  This message
   creates a unique association between the ticket value and a secret
   PSK derived from the resumption master secret (see Section 7).

RFC 8446 4.6.1:
      struct {
          uint32 ticket_lifetime;
          uint32 ticket_age_add;
          opaque ticket_nonce<0..255>;
          opaque ticket<1..2^16-1>;
          Extension extensions<0..2^16-2>;
      } NewSessionTicket;
-/
def ClientReceivesNewSessionTicket (recog : Recognition) (b : Bytes) :
    Outcome NewSessionTicket → Prop :=
  Receive newSessionTicketG.Parses (NewSessionTicketFault recog) b

end Tls
end
