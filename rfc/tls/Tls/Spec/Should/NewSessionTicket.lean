import Tls.Spec.ClientHelloViews
import Tls.Spec.Should.Inputs

section
namespace Tls

/-! ## NewSessionTicket -/

/- RFC text (verbatim):
RFC 8446 4.2.9:
   A client MUST provide a "psk_key_exchange_modes" extension if it
   offers a "pre_shared_key" extension.  If clients offer
   "pre_shared_key" without a "psk_key_exchange_modes" extension,
   servers MUST abort the handshake.  Servers MUST NOT select a key
   exchange mode that is not listed by the client.  This extension also
   restricts the modes for use with PSK resumption.  Servers SHOULD NOT
   send NewSessionTicket with tickets that are not compatible with the
   advertised modes; however, if a server does so, the impact will just
   be that the client's attempts at resumption fail.
-/
/-- §4.2.9: a ticket can be used with a PSK mode the client advertised. -/
def TicketModesShould (ticketModes : NewSessionTicket → List UInt8) (ch : ClientHello)
    (t : NewSessionTicket) : Prop :=
  ∃ m ∈ ticketModes t, OffersPskMode ch m

/- RFC text (verbatim):
RFC 8446 4.6.1:
   Note that in principle it is possible to continue issuing new tickets
   which indefinitely extend the lifetime of the keying material
   originally derived from an initial non-PSK handshake (which was most
   likely tied to the peer's certificate).  It is RECOMMENDED that
   implementations place limits on the total lifetime of such keying
   material; these limits should take into account the lifetime of the
   peer's certificate, the likelihood of intervening revocation, and the
   time since the peer's online CertificateVerify signature.
-/
/-- §4.6.1: a ticket does not extend its keying material past the
server's total-lifetime limit. -/
def KeyingMaterialLifetimeShould (limitSec : Nat) (materialAgeSec : NewSessionTicket → Nat)
    (t : NewSessionTicket) : Prop :=
  materialAgeSec t + t.ticketLifetime.toNat ≤ limitSec

/- RFC text (verbatim):
RFC 8446 4.2.9:
   A client MUST provide a "psk_key_exchange_modes" extension if it
   offers a "pre_shared_key" extension.  If clients offer
   "pre_shared_key" without a "psk_key_exchange_modes" extension,
   servers MUST abort the handshake.  Servers MUST NOT select a key
   exchange mode that is not listed by the client.  This extension also
   restricts the modes for use with PSK resumption.  Servers SHOULD NOT
   send NewSessionTicket with tickets that are not compatible with the
   advertised modes; however, if a server does so, the impact will just
   be that the client's attempts at resumption fail.

RFC 8446 4.6.1:
   Note that in principle it is possible to continue issuing new tickets
   which indefinitely extend the lifetime of the keying material
   originally derived from an initial non-PSK handshake (which was most
   likely tied to the peer's certificate).  It is RECOMMENDED that
   implementations place limits on the total lifetime of such keying
   material; these limits should take into account the lifetime of the
   peer's certificate, the likelihood of intervening revocation, and the
   time since the peer's online CertificateVerify signature.
-/
/-- The SHOULD rules on a NewSessionTicket. -/
def NewSessionTicketShould (inp : ShouldInputs) (ch : ClientHello) (t : NewSessionTicket) : Prop :=
  TicketModesShould inp.ticketModes ch t ∧
  KeyingMaterialLifetimeShould inp.lifetimeLimitSec inp.materialAgeSec t

end Tls
end
