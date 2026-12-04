import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopAckStageGate

open TcpLayerArrive (ok_inj bind_ok_inv)

section Steps
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem Keeps.refl (x : conn.Conn B E) : Keeps x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem FastAcked.post_fields {x d e : conn.Conn B E} (h : FastAcked x d) (k : GateFields d e) :
    FastAcked x e :=
  h.post k.2.2.2.2.2.1 k.2.2.2.2.2.2.1 k.2.2.2.2.2.2.2.1 k.2.1 (by rw [k.2.2.2.1])

end Steps
end TcpLayerTopAckStageGate
