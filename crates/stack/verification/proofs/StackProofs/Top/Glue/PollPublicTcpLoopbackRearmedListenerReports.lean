import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptRearmed
import StackProofs.Top.Glue.PollPublicTcpLoopbackInitialReports
import StackProofs.Lemmas.StandardMessages

/-! Report state of the actual rearmed listener on the reached three-slot table. -/

open Aeneas Aeneas.Std
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
variable {id : U32} {tcpKey udpKey : Array U8 32#usize} {serverPort clientPort : U16}
variable {handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort}
variable {after : AppVecState 7172#usize standardMessages BareIpLoopbackState} {listening : LoopbackTcpRow}

/-- The rearm's actual native LISTEN and ACK-delay configuration preserve
the spare row's constructor-initialized report buffer. -/
theorem LoopbackReachedListenerContinuity.listening_reports_empty
    (continuity : LoopbackReachedListenerContinuity handshake after listening) :
    listening.reports = conn.Reports.EMPTY :=
  continuity.native.listeningReports.trans handshake.fixture.closed_reports

/-- The same reached listener has no report pending when the final poll
examines the native table. -/
theorem LoopbackReachedListenerContinuity.listening_reports_not_pending
    (continuity : LoopbackReachedListenerContinuity handshake after listening) :
    listening.reports.pending = false :=
  (congrArg conn.Reports.pending continuity.native.listeningReports).trans handshake.fixture.closedPending

end StackGlue.Poll
