import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataOnTime

variable {Message : Type}

/-! ## `HostReads` extension by a `ValidFinishEntry` suffix -/

/-- Extending `c` by a list of `Ev`s. -/
def extendOwn (c : Inc Message) (evs : List (Ev Message)) : Inc Message :=
  { c with own := c.own ++ evs }

end TcpLayerTopDataOnTime
