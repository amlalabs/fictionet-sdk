import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! # TcpLayerTopHandshakeArriveListenSyn: RowMatchesInc for LISTEN + SYN to SYN-RECEIVED -/

/-! ## Part 3: Full `RowMatchesInc` for `Listen + SYN → SynReceived` -/

/-- A listener's log (`ListenClean`: user calls and refusals only) records no
congestion reduction (`lastReductionOffset = none`), so the incarnation a SYN
creates from LISTEN starts with no reduction for its reduction marker to cover
(RFC 3168 section 6.1.2). -/
theorem lro_none_of_listenClean {M : Type} {bound : conn.Bound} (a : Agreed)
    {tr : List (Entry M)} (clean : ∀ e ∈ tr, ListenEntryOk bound e) :
    lastReductionOffset a tr = none := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton rest e ih =>
    have allowed := clean e (by simp)
    rw [TcpLayerTopInv.lro_snoc_other a rest e
      (by cases e <;> trivial)]
    exact ih (fun x hx => clean x (by simp [hx]))

end TcpLayerTopHandshakeArriveListenSyn
