import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.React.RecReadsSnocLastNonWireReact

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcReact

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcReactTrace

variable {Message : Type}

private theorem nwr_ne_refused {e : Entry Message} (he : IsNonWireReactEntry e)
    (t : Nat) (c : UserCall) (err : CallError) :
    e ≠ .refused t c err := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

end TcpLayerTopDataRfcReactTrace
