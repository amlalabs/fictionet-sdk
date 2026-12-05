import Tls.Spec.HandshakeMessages
import Tls.Spec.ReceiverOutcomes

section
namespace Tls

/-! ## §4.5 EndOfEarlyData -/

/- RFC text (verbatim):
RFC 8446 4.5:
      struct {} EndOfEarlyData;

RFC 8446 6.2:
   decode_error:  A message could not be decoded because some field was
      out of the specified range or the length of the message was
      incorrect.  This alert is used for errors where the message does
      not conform to the formal protocol syntax.  This alert should
      never be observed in communication between proper implementations,
      except when messages were corrupted in the network.
-/
/-- §4.5: the body is empty; any byte in it is a decode error. -/
def ReceivesEndOfEarlyData (b : Bytes) : Outcome Unit → Prop :=
  Receive endOfEarlyDataG.Parses (fun _ _ _ => False) b

end Tls
end
