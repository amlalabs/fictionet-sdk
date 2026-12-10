import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

/-! # TcpLayerTopRowsInvPlusPrepare: offer_tail_single_pass_plus -/

theorem lossDetected_of_trace {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {cfg : EndpointConfig}
    {agreed : Agreed} {history : List (Entry Msg)} {reopened : Bool}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg agreed history reopened offer handed cookie) :
    LossDetectedOk agreed history := by
  unfold EndpointTraceUntimed at trace
  repeat
    first
    | exact trace.1
    | replace trace := trace.2

end TcpLayerTopRowsInvPlusPrepare
