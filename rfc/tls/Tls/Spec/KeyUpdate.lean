import Tls.Spec.HandshakeMessages
import Tls.Spec.ReceiverOutcomes

section
namespace Tls

/-! ## §4.6.3 Receiving KeyUpdate -/

/- RFC text (verbatim):
RFC 8446 4.6.3:
      enum {
          update_not_requested(0), update_requested(1), (255)
      } KeyUpdateRequest;

      struct {
          KeyUpdateRequest request_update;
      } KeyUpdate;

RFC 8446 4.6.3:
   request_update:  Indicates whether the recipient of the KeyUpdate
      should respond with its own KeyUpdate.  If an implementation
      receives any other value, it MUST terminate the connection with an
      "illegal_parameter" alert.
-/
/-- §4.6.3: "If an implementation receives any other value, it MUST
terminate the connection with an "illegal_parameter" alert." -/
inductive KeyUpdateFault (r : UInt8) : Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 4.6.3:
     request_update:  Indicates whether the recipient of the KeyUpdate
        should respond with its own KeyUpdate.  If an implementation
        receives any other value, it MUST terminate the connection with an
        "illegal_parameter" alert.
  -/
  | badRequest :
      r ≠ KeyUpdateRequest.updateNotRequested → r ≠ KeyUpdateRequest.updateRequested →
      KeyUpdateFault r .must Alert.illegalParameter

/- RFC text (verbatim):
RFC 8446 4.6.3:
   The KeyUpdate handshake message is used to indicate that the sender
   is updating its sending cryptographic keys.  This message can be sent
   by either peer after it has sent a Finished message.  Implementations
   that receive a KeyUpdate message prior to receiving a Finished
   message MUST terminate the connection with an "unexpected_message"
   alert.  After sending a KeyUpdate message, the sender SHALL send all
   its traffic using the next generation of keys, computed as described
   in Section 7.2.  Upon receiving a KeyUpdate, the receiver MUST update
   its receiving keys.

RFC 8446 4.6.3:
      enum {
          update_not_requested(0), update_requested(1), (255)
      } KeyUpdateRequest;

      struct {
          KeyUpdateRequest request_update;
      } KeyUpdate;

RFC 8446 4.6.3:
   request_update:  Indicates whether the recipient of the KeyUpdate
      should respond with its own KeyUpdate.  If an implementation
      receives any other value, it MUST terminate the connection with an
      "illegal_parameter" alert.
-/
def ReceivesKeyUpdate (b : Bytes) : Outcome UInt8 → Prop :=
  Receive keyUpdateG.Parses KeyUpdateFault b

end Tls
end
