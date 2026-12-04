import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core

/-! # Row emit: `PathMtuSendOk` for the segment a TCP row emits

`PathMtuSendOk` (RFC 7323 section 5.7) for the segment a row emits. The emit
sets `dontFragment := true` and no probe limit, so the clause reduces to the
size bound against `pathLimit`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

namespace TcpLayerTopEmitSendPathMtu

/-- The `PathMtuSendOk` clause from its size bound: an emitted segment with DF set and
no probe limit fits `pathLimit` once its IP options are counted. -/
theorem pathMtuSendOk_of_bound (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx)
    (hdf : x.dontFragment = true) (hnp : x.pathProbeLimit = none)
    (hb : x.bytes.length + x.loc.ipOptionSize ≤ pathLimit cfg p) :
    PathMtuSendOk cfg a p x := by
  intro _ _
  refine ⟨hdf, ?_⟩
  rw [hnp]
  exact hb

end TcpLayerTopEmitSendPathMtu
