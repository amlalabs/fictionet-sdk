import Tls.Spec.ReceiverOutcomes
import Tls.Spec.Transcript

section
namespace Tls

/-! ## §4.4.4 Receiving Finished -/

/- RFC text (verbatim):
RFC 8446 4.4:
   The computations for the Authentication messages all uniformly take
   the following inputs:

   -  The certificate and signing key to be used.

   -  A Handshake Context consisting of the set of messages to be
      included in the transcript hash.

   -  A Base Key to be used to compute a MAC key.

   Based on these inputs, the messages then contain:

   Certificate:  The certificate to be used for authentication, and any
      supporting certificates in the chain.  Note that certificate-based
      client authentication is not available in PSK handshake flows
      (including 0-RTT).

   CertificateVerify:  A signature over the value
      Transcript-Hash(Handshake Context, Certificate).

   Finished:  A MAC over the value Transcript-Hash(Handshake Context,
      Certificate, CertificateVerify) using a MAC key derived from the
      Base Key.

   The following table defines the Handshake Context and MAC Base Key
   for each scenario:

   +-----------+-------------------------+-----------------------------+
   | Mode      | Handshake Context       | Base Key                    |
   +-----------+-------------------------+-----------------------------+
   | Server    | ClientHello ... later   | server_handshake_traffic_   |
   |           | of EncryptedExtensions/ | secret                      |
   |           | CertificateRequest      |                             |
   |           |                         |                             |
   | Client    | ClientHello ... later   | client_handshake_traffic_   |
   |           | of server               | secret                      |
   |           | Finished/EndOfEarlyData |                             |
   |           |                         |                             |
   | Post-     | ClientHello ... client  | client_application_traffic_ |
   | Handshake | Finished +              | secret_N                    |
   |           | CertificateRequest      |                             |
   +-----------+-------------------------+-----------------------------+

RFC 8446 4.4.4:
   The verify_data value is computed as follows:

      verify_data =
          HMAC(finished_key,
               Transcript-Hash(Handshake Context,
                               Certificate*, CertificateVerify*))

      * Only included if present.
-/
/-- What a Finished is checked against. -/
structure FinishedCtx where
  /-- The Finished was sent by the server. -/
  fromServer : Bool
  /-- The hash algorithm of the handshake and its functions. -/
  alg : HashAlg
  fns : HashFns
  /- RFC text (verbatim):
  RFC 8446 4.4.4:
     HMAC [RFC2104] uses the Hash algorithm for the handshake.  As noted
     above, the HMAC input can generally be implemented by a running hash,
     i.e., just the handshake hash at this point.

  RFC 8446 4.4.4:
     In previous versions of TLS, the verify_data was always 12 octets
     long.  In TLS 1.3, it is the size of the HMAC output for the Hash
     used for the handshake.
  -/
  /-- §4.4.4: Finished uses the negotiated hash's actual output length. -/
  fnsValid : fns.Valid alg
  /- RFC text (verbatim):
  RFC 8446 4.4:
     The computations for the Authentication messages all uniformly take
     the following inputs:

     -  The certificate and signing key to be used.

     -  A Handshake Context consisting of the set of messages to be
        included in the transcript hash.

     -  A Base Key to be used to compute a MAC key.

     Based on these inputs, the messages then contain:

     Certificate:  The certificate to be used for authentication, and any
        supporting certificates in the chain.  Note that certificate-based
        client authentication is not available in PSK handshake flows
        (including 0-RTT).

     CertificateVerify:  A signature over the value
        Transcript-Hash(Handshake Context, Certificate).

     Finished:  A MAC over the value Transcript-Hash(Handshake Context,
        Certificate, CertificateVerify) using a MAC key derived from the
        Base Key.

     The following table defines the Handshake Context and MAC Base Key
     for each scenario:

     +-----------+-------------------------+-----------------------------+
     | Mode      | Handshake Context       | Base Key                    |
     +-----------+-------------------------+-----------------------------+
     | Server    | ClientHello ... later   | server_handshake_traffic_   |
     |           | of EncryptedExtensions/ | secret                      |
     |           | CertificateRequest      |                             |
     |           |                         |                             |
     | Client    | ClientHello ... later   | client_handshake_traffic_   |
     |           | of server               | secret                      |
     |           | Finished/EndOfEarlyData |                             |
     |           |                         |                             |
     | Post-     | ClientHello ... client  | client_application_traffic_ |
     | Handshake | Finished +              | secret_N                    |
     |           | CertificateRequest      |                             |
     +-----------+-------------------------+-----------------------------+

  RFC 8446 4.4.4:
     The key used to compute the Finished message is computed from the
     Base Key defined in Section 4.4 using HKDF (see Section 7.1).
     Specifically:

     finished_key =
         HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)
  -/
  /-- The traffic secrets (inputs from §7.1). -/
  keys : BaseKeys
  /- RFC text (verbatim):
  RFC 8446 4.4:
     The computations for the Authentication messages all uniformly take
     the following inputs:

     -  The certificate and signing key to be used.

     -  A Handshake Context consisting of the set of messages to be
        included in the transcript hash.

     -  A Base Key to be used to compute a MAC key.

     Based on these inputs, the messages then contain:

     Certificate:  The certificate to be used for authentication, and any
        supporting certificates in the chain.  Note that certificate-based
        client authentication is not available in PSK handshake flows
        (including 0-RTT).

     CertificateVerify:  A signature over the value
        Transcript-Hash(Handshake Context, Certificate).

     Finished:  A MAC over the value Transcript-Hash(Handshake Context,
        Certificate, CertificateVerify) using a MAC key derived from the
        Base Key.

     The following table defines the Handshake Context and MAC Base Key
     for each scenario:

     +-----------+-------------------------+-----------------------------+
     | Mode      | Handshake Context       | Base Key                    |
     +-----------+-------------------------+-----------------------------+
     | Server    | ClientHello ... later   | server_handshake_traffic_   |
     |           | of EncryptedExtensions/ | secret                      |
     |           | CertificateRequest      |                             |
     |           |                         |                             |
     | Client    | ClientHello ... later   | client_handshake_traffic_   |
     |           | of server               | secret                      |
     |           | Finished/EndOfEarlyData |                             |
     |           |                         |                             |
     | Post-     | ClientHello ... client  | client_application_traffic_ |
     | Handshake | Finished +              | secret_N                    |
     |           | CertificateRequest      |                             |
     +-----------+-------------------------+-----------------------------+
  -/
  /-- The client's current application traffic secret generation, for a
  post-handshake Finished (§4.4 table "client_application_traffic_secret_N"). -/
  generation : Nat
  /- RFC text (verbatim):
  RFC 8446 4.4:
     The computations for the Authentication messages all uniformly take
     the following inputs:

     -  The certificate and signing key to be used.

     -  A Handshake Context consisting of the set of messages to be
        included in the transcript hash.

     -  A Base Key to be used to compute a MAC key.

     Based on these inputs, the messages then contain:

     Certificate:  The certificate to be used for authentication, and any
        supporting certificates in the chain.  Note that certificate-based
        client authentication is not available in PSK handshake flows
        (including 0-RTT).

     CertificateVerify:  A signature over the value
        Transcript-Hash(Handshake Context, Certificate).

     Finished:  A MAC over the value Transcript-Hash(Handshake Context,
        Certificate, CertificateVerify) using a MAC key derived from the
        Base Key.

     The following table defines the Handshake Context and MAC Base Key
     for each scenario:

     +-----------+-------------------------+-----------------------------+
     | Mode      | Handshake Context       | Base Key                    |
     +-----------+-------------------------+-----------------------------+
     | Server    | ClientHello ... later   | server_handshake_traffic_   |
     |           | of EncryptedExtensions/ | secret                      |
     |           | CertificateRequest      |                             |
     |           |                         |                             |
     | Client    | ClientHello ... later   | client_handshake_traffic_   |
     |           | of server               | secret                      |
     |           | Finished/EndOfEarlyData |                             |
     |           |                         |                             |
     | Post-     | ClientHello ... client  | client_application_traffic_ |
     | Handshake | Finished +              | secret_N                    |
     |           | CertificateRequest      |                             |
     +-----------+-------------------------+-----------------------------+

  RFC 8446 4.4.4:
     The verify_data value is computed as follows:

        verify_data =
            HMAC(finished_key,
                 Transcript-Hash(Handshake Context,
                                 Certificate*, CertificateVerify*))

        * Only included if present.
  -/
  /-- The messages before the Finished: "Handshake Context, Certificate*,
  CertificateVerify*" (§4.4.4, `AuthContext`). -/
  context : AuthContext
  ordered : context.Ordered

/- RFC text (verbatim):
RFC 8446 4.4.4:
   The key used to compute the Finished message is computed from the
   Base Key defined in Section 4.4 using HKDF (see Section 7.1).
   Specifically:

   finished_key =
       HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)

RFC 8446 4.4.4:
   The verify_data value is computed as follows:

      verify_data =
          HMAC(finished_key,
               Transcript-Hash(Handshake Context,
                               Certificate*, CertificateVerify*))

      * Only included if present.

RFC 8446 4.4.4:
   HMAC [RFC2104] uses the Hash algorithm for the handshake.  As noted
   above, the HMAC input can generally be implemented by a running hash,
   i.e., just the handshake hash at this point.

RFC 8446 4.4:
   The computations for the Authentication messages all uniformly take
   the following inputs:

   -  The certificate and signing key to be used.

   -  A Handshake Context consisting of the set of messages to be
      included in the transcript hash.

   -  A Base Key to be used to compute a MAC key.

   Based on these inputs, the messages then contain:

   Certificate:  The certificate to be used for authentication, and any
      supporting certificates in the chain.  Note that certificate-based
      client authentication is not available in PSK handshake flows
      (including 0-RTT).

   CertificateVerify:  A signature over the value
      Transcript-Hash(Handshake Context, Certificate).

   Finished:  A MAC over the value Transcript-Hash(Handshake Context,
      Certificate, CertificateVerify) using a MAC key derived from the
      Base Key.

   The following table defines the Handshake Context and MAC Base Key
   for each scenario:

   +-----------+-------------------------+-----------------------------+
   | Mode      | Handshake Context       | Base Key                    |
   +-----------+-------------------------+-----------------------------+
   | Server    | ClientHello ... later   | server_handshake_traffic_   |
   |           | of EncryptedExtensions/ | secret                      |
   |           | CertificateRequest      |                             |
   |           |                         |                             |
   | Client    | ClientHello ... later   | client_handshake_traffic_   |
   |           | of server               | secret                      |
   |           | Finished/EndOfEarlyData |                             |
   |           |                         |                             |
   | Post-     | ClientHello ... client  | client_application_traffic_ |
   | Handshake | Finished +              | secret_N                    |
   |           | CertificateRequest      |                             |
   +-----------+-------------------------+-----------------------------+
-/
/-- §4.4.4 the correct verify_data: HMAC with the finished_key of the §4.4
Base Key over the transcript hash of the context. -/
def FinishedCtx.expected (ctx : FinishedCtx) : Bytes :=
  verifyData ctx.alg ctx.fns (baseKeyFor ctx.keys ctx.fromServer ctx.generation ctx.context)
    ctx.context.msgs

/- RFC text (verbatim):
RFC 8446 4.4.4:
   Recipients of Finished messages MUST verify that the contents are
   correct and if incorrect MUST terminate the connection with a
   "decrypt_error" alert.

RFC 8446 6.2:
   decrypt_error:  A handshake (not record layer) cryptographic
      operation failed, including being unable to correctly verify a
      signature or validate a Finished message or a PSK binder.
-/
/-- §4.4.4: "Recipients of Finished messages MUST verify that the contents
are correct and if incorrect MUST terminate the connection with a
"decrypt_error" alert." -/
inductive FinishedFault (ctx : FinishedCtx) (v : Bytes) : Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 4.4.4:
     Recipients of Finished messages MUST verify that the contents are
     correct and if incorrect MUST terminate the connection with a
     "decrypt_error" alert.
  -/
  | mismatch :
      v ≠ ctx.expected → FinishedFault ctx v .must Alert.decryptError

/- RFC text (verbatim):
RFC 8446 4.4.4:
   Structure of this message:

      struct {
          opaque verify_data[Hash.length];
      } Finished;

RFC 8446 4.4.4:
   In previous versions of TLS, the verify_data was always 12 octets
   long.  In TLS 1.3, it is the size of the HMAC output for the Hash
   used for the handshake.

RFC 8446 4.4.4:
   Recipients of Finished messages MUST verify that the contents are
   correct and if incorrect MUST terminate the connection with a
   "decrypt_error" alert.
-/
def ReceivesFinished (ctx : FinishedCtx) (b : Bytes) :
    Outcome Bytes → Prop :=
  Receive (finishedG ctx.alg).Parses (FinishedFault ctx) b

end Tls
end
