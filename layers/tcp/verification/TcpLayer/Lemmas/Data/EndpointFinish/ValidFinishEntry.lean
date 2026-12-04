import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress TcpProtoSpec.WireRoundTrip
open TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataEndpointFinish

variable {Message : Type}

/-! ## Draining owed `<RST>` replies with `abortRstTx` until `pendingAbort = true` -/

/-- Each suffix entry produced by `endpoint_reclaim_finish` is `Own`, timed at `t`,
valid under `Ev.Ok net`, and fits `p` (`TagOk`). -/
def ValidFinishEntry (net : Network) (p : Lookup.Pair Address) (t : Nat) (e : Entry Message) : Prop :=
  (Ev.entry e).below = [] ∧
  (Ev.entry e).above = [] ∧
  e.time = t ∧
  (Ev.entry e).Ok net ∧
  (∀ x m, e = .sent x m →
    x.seg.header.srcPort = p.localSocket.port ∧
    x.seg.header.dstPort = p.remoteSocket.port ∧
    m.localAddress = p.localSocket.address ∧
    x.seg.header.flags.rst = true ∧
    x.seg.isSyn = false) ∧
  ((∃ t0, e = .reclaimed t0) ∨ (∃ tx m, e = .sent tx m) ∨
   (∃ t0 cl, e = .wire (.closed t0 cl)) ∨ (∃ t0 r, e = .report t0 r))

end TcpLayerTopDataEndpointFinish
