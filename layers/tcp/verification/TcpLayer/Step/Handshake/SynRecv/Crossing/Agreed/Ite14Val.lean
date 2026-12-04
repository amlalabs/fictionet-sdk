import TcpProtoSpec.Progress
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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvCrossingAgreed

private theorem ite14_val (sh : U8) : (if sh > 14#u8 then 14#u8 else sh).val = min sh.val 14 := by
  split <;> rename_i hc <;> scalar_tac

end TcpLayerTopHandshakeSynRecvCrossingAgreed
