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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Compose
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.ProcRow.SynAckTextTakenOk
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerTopHandshakeSynSentEstText (TextShape note_urgent_early_fin)
open TcpLayerTopCloseArriveSpec (keepAliveVal userTimeoutVal)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextProcRow

variable {cookieKey : Option TcpCookieKey}

/-- `SynAckTextArriveOk`: the plain arrival of `synAckTextTakenOk`. -/
theorem synAckTextArriveOk [noCookie : NoCookieKey cookieKey] (facts : (TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk cookieKey))
    (react : (TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk cookieKey)) :
    (TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk cookieKey) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (TcpLayerTopHandshakeSynSentEstTextCompose.synAckTextArriveOk_of_taken
    (synAckTextTakenOk facts react))

#print axioms synAckTextArriveOk

end TcpLayerTopHandshakeSynSentEstTextProcRow
