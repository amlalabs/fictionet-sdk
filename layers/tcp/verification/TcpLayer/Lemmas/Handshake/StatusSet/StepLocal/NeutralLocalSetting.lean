import RfcFormTcpUniq
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Log

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

/-! # TcpLayerTopHandshakeStatusSet: the TcpTopRel step for implementation-local Set calls -/

/-! ## `TcpTopRel` stepper for implementation-local `Set` calls (`CallsEv.localSetting`) -/

/-- An implementation-local setting adds no host event, moves no reset and
queues or pulls no report. -/
theorem neutral_localSetting (t : Nat) (nm : Nat) :
    TcpLayerTopCloseLog.Neutral (.localSetting t nm) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => nomatch h⟩

end TcpLayerTopHandshakeStatusSet
