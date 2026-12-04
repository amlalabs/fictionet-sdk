import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcRx

variable {Message : Type}

private theorem rx_ne_refused (x : Rx) (m : RecvMore) (t : Nat) (c : UserCall) (e : CallError) :
    (Entry.received x m : Entry Message) ≠ .refused t c e := by intro h; cases h

end TcpLayerTopDataRfcRx
