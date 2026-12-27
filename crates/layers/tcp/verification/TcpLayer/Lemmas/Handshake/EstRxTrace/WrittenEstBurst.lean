import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeTickTrace
open TcpLayerTopHandshakePreEstRxTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeEstRxTrace

theorem written_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    written (tr ++ estBurst M x m rtt cg urg) = written tr := by
  unfold written; rw [sendStream_estBurst]

end TcpLayerTopHandshakeEstRxTrace
