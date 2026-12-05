import Tls.Spec.MessageOrder

section
namespace Tls

/-! ## Application data and key changes by state -/

/- RFC text (verbatim):
RFC 8446 2:
   At this point, the handshake is complete, and the client and server
   derive the keying material required by the record layer to exchange
   application-layer data protected through authenticated encryption.
   Application Data MUST NOT be sent prior to sending the Finished
   message, except as specified in Section 2.3.  Note that while the
   server may send Application Data prior to receiving the client's
   Authentication messages, any data sent at that point is, of course,
   being sent to an unauthenticated peer.

RFC 8446 4.4.4:
   Once a side has sent its Finished message and has received and
   validated the Finished message from its peer, it may begin to send
   and receive Application Data over the connection.  There are two
   settings in which it is permitted to send data prior to receiving the
   peer's Finished:

   1.  Clients sending 0-RTT data as described in Section 4.2.10.

   2.  Servers MAY send data after sending their first flight, but
       because the handshake is not yet complete, they have no assurance
       of either the peer's identity or its liveness (i.e., the
       ClientHello might have been replayed).
-/
/-- Where a client accepts application data: after the server's Finished
(§4.4.4 "Once a side has sent its Finished message and has received and
validated the Finished message from its peer, it may begin to send and
receive Application Data"; a server's early data, sent after its first
flight, is protected under its application traffic keys and so arrives
after its Finished). -/
def ClientAcceptsAppData : ClientState → Prop
  | .connected _ => True
  | _ => False

/- RFC text (verbatim):
RFC 8446 2:
   At this point, the handshake is complete, and the client and server
   derive the keying material required by the record layer to exchange
   application-layer data protected through authenticated encryption.
   Application Data MUST NOT be sent prior to sending the Finished
   message, except as specified in Section 2.3.  Note that while the
   server may send Application Data prior to receiving the client's
   Authentication messages, any data sent at that point is, of course,
   being sent to an unauthenticated peer.

RFC 8446 2.3:
   When clients and servers share a PSK (either obtained externally or
   via a previous handshake), TLS 1.3 allows clients to send data on the
   first flight ("early data").  The client uses the PSK to authenticate
   the server and to encrypt the early data.

RFC 8446 4.4.4:
   Once a side has sent its Finished message and has received and
   validated the Finished message from its peer, it may begin to send
   and receive Application Data over the connection.  There are two
   settings in which it is permitted to send data prior to receiving the
   peer's Finished:

   1.  Clients sending 0-RTT data as described in Section 4.2.10.

   2.  Servers MAY send data after sending their first flight, but
       because the handshake is not yet complete, they have no assurance
       of either the peer's identity or its liveness (i.e., the
       ClientHello might have been replayed).

RFC 8446 4.2.10:
   A server which receives an "early_data" extension MUST behave in one
   of three ways:

   -  Ignore the extension and return a regular 1-RTT response.  The
      server then skips past early data by attempting to deprotect
      received records using the handshake traffic key, discarding
      records which fail deprotection (up to the configured
      max_early_data_size).  Once a record is deprotected successfully,
      it is treated as the start of the client's second flight and the
      server proceeds as with an ordinary 1-RTT handshake.

   -  Request that the client send another ClientHello by responding
      with a HelloRetryRequest.  A client MUST NOT include the
      "early_data" extension in its followup ClientHello.  The server
      then ignores early data by skipping all records with an external
      content type of "application_data" (indicating that they are
      encrypted), up to the configured max_early_data_size.

   -  Return its own "early_data" extension in EncryptedExtensions,
      indicating that it intends to process the early data.  It is not
      possible for the server to accept only a subset of the early data
      messages.  Even though the server sends a message accepting early
      data, the actual early data itself may already be in flight by the
      time the server generates this message.

RFC 8446 4.5:
   If the server sent an "early_data" extension in EncryptedExtensions,
   the client MUST send an EndOfEarlyData message after receiving the
   server Finished.  If the server does not send an "early_data"
   extension in EncryptedExtensions, then the client MUST NOT send an
   EndOfEarlyData message.  This message indicates that all 0-RTT
   application_data messages, if any, have been transmitted and that the

   following records are protected under handshake traffic keys.
   Servers MUST NOT send this message, and clients receiving it MUST
   terminate the connection with an "unexpected_message" alert.  This
   message is encrypted under keys derived from the
   client_early_traffic_secret.
-/
/-- Where a server accepts application data: accepted 0-RTT data before
EndOfEarlyData (§2.3, §4.2.10), and after the client's Finished. -/
def ServerAcceptsAppData : ServerState → Prop
  | .waitEndOfEarlyData _ => True
  | .connected (.idle _) => True
  | _ => False

/- RFC text (verbatim):
RFC 8446 6.2:
   unexpected_message:  An inappropriate message (e.g., the wrong
      handshake message, premature Application Data, etc.) was received.
      This alert should never be observed in communication between
      proper implementations.

RFC 8446 2:
   At this point, the handshake is complete, and the client and server
   derive the keying material required by the record layer to exchange
   application-layer data protected through authenticated encryption.
   Application Data MUST NOT be sent prior to sending the Finished
   message, except as specified in Section 2.3.  Note that while the
   server may send Application Data prior to receiving the client's
   Authentication messages, any data sent at that point is, of course,
   being sent to an unauthenticated peer.

RFC 8446 4.6.1:
   The sole extension currently defined for NewSessionTicket is
   "early_data", indicating that the ticket may be used to send 0-RTT
   data (Section 4.2.10).  It contains the following value:

   max_early_data_size:  The maximum amount of 0-RTT data that the
      client is allowed to send when using this ticket, in bytes.  Only
      Application Data payload (i.e., plaintext but not padding or the
      inner content type byte) is counted.  A server receiving more than
      max_early_data_size bytes of 0-RTT data SHOULD terminate the
      connection with an "unexpected_message" alert.  Note that servers
      that reject early data due to lack of cryptographic material will
      be unable to differentiate padding from content, so clients
      SHOULD NOT depend on being able to send large quantities of
      padding in early data records.
-/
/-- Rules on a received Application Data record. `accepts` is whether the
receiver's state accepts application data. `early` is, for 0-RTT data a
server accepted with a PSK from a NewSessionTicket, the 0-RTT Application
Data payload received so far including this record (plaintext without
padding or the inner content type byte) and that ticket's
max_early_data_size; `none` otherwise. -/
inductive AppDataFault (accepts : Prop) (early : Option (Nat × UInt32)) :
    Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 6.2:
     unexpected_message:  An inappropriate message (e.g., the wrong
        handshake message, premature Application Data, etc.) was received.
        This alert should never be observed in communication between
        proper implementations.

  RFC 8446 2:
     At this point, the handshake is complete, and the client and server
     derive the keying material required by the record layer to exchange
     application-layer data protected through authenticated encryption.
     Application Data MUST NOT be sent prior to sending the Finished
     message, except as specified in Section 2.3.  Note that while the
     server may send Application Data prior to receiving the client's
     Authentication messages, any data sent at that point is, of course,
     being sent to an unauthenticated peer.

  RFC 8446 4.4.4:
     Once a side has sent its Finished message and has received and
     validated the Finished message from its peer, it may begin to send
     and receive Application Data over the connection.  There are two
     settings in which it is permitted to send data prior to receiving the
     peer's Finished:

     1.  Clients sending 0-RTT data as described in Section 4.2.10.

     2.  Servers MAY send data after sending their first flight, but
         because the handshake is not yet complete, they have no assurance
         of either the peer's identity or its liveness (i.e., the
         ClientHello might have been replayed).
  -/
  /-- §6.2 "unexpected_message: An inappropriate message (e.g., the wrong
  handshake message, premature Application Data, etc.) was received." -/
  | premature : ¬ accepts → AppDataFault accepts early .must Alert.unexpectedMessage
  /- RFC text (verbatim):
  RFC 8446 4.6.1:
     The sole extension currently defined for NewSessionTicket is
     "early_data", indicating that the ticket may be used to send 0-RTT
     data (Section 4.2.10).  It contains the following value:

     max_early_data_size:  The maximum amount of 0-RTT data that the
        client is allowed to send when using this ticket, in bytes.  Only
        Application Data payload (i.e., plaintext but not padding or the
        inner content type byte) is counted.  A server receiving more than
        max_early_data_size bytes of 0-RTT data SHOULD terminate the
        connection with an "unexpected_message" alert.  Note that servers
        that reject early data due to lack of cryptographic material will
        be unable to differentiate padding from content, so clients
        SHOULD NOT depend on being able to send large quantities of
        padding in early data records.
  -/
  /-- §4.6.1: "A server receiving more than max_early_data_size bytes of
  0-RTT data SHOULD terminate the connection with an "unexpected_message"
  alert." A SHOULD: terminating conforms at either level, continuing only
  to the MUST rules. -/
  | tooMuchEarlyData (total : Nat) (max : UInt32) :
      early = some (total, max) → max.toNat < total →
      AppDataFault accepts early .should Alert.unexpectedMessage

end Tls
end
