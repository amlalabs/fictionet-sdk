import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoSentBefore
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoMatch

section Keep

variable {B E : Type}

theorem SynRecvGoKeep.open_state {c c' : conn.Conn B E} {sg : arrive.Seg}
    (k : SynRecvGoKeep c c' sg false) :
    c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2 :=
  k.state.resolve_right (fun h => Bool.noConfusion h.1)

theorem SynRecvGoKeep.closed_fin {c c' : conn.Conn B E} {sg : arrive.Seg}
    (k : SynRecvGoKeep c c' sg false) (hne : c'.state ≠ .Established) :
    c.send.fin ≠ .None := by
  apply k.fin_of_close hne
  rcases k.open_state with h | h | h <;> rw [h] <;> intro h <;> cases h

end Keep
end TcpLayerTopHandshakeSynRecvGoMatch
