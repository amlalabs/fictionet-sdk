import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited.AdvanceUnaColdKc

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopHandshakeSynRecvKeepsAwaited

section text
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A reset outside SYN-RECEIVED preserves the crossing marker. -/
theorem reset_cr (x d : conn.Conn B E) (hne : x.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM x = ok d) :
    d.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing :=
  (reset_marker_closed iR iM eR eM x d hne h).1

end text
end TcpLayerTopHandshakeSynRecvKeepsAwaited
