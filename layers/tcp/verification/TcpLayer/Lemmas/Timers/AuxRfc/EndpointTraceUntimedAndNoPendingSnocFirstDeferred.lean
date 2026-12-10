import TcpProtoSpec.Endpoint
import TcpProtoSpec.Progress
import RfcFormTcpHost
import TcpProtoSpec.WireRoundTrip
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocAux
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Cookie.NoRebuilt

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc timesOk_snoc agreedOk_of_validTraceUntimed)
open TcpLayerTopTimersUserTimeout (inResponse_append_of_lt)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersAuxRfc

/-- Recording a first handoff preserves the endpoint trace and its completed
obligations. The marker only introduces the retry clock for the next expiry. -/
theorem endpointTraceUntimed_and_noPending_snoc_firstDeferred
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (position : UInt32) (syn : Bool)
    (valid : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (done : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (times : ∀ entry ∈ tr, entry.time ≤ t)
    (noFlight : earliestOutstanding a (proj tr) = none)
    (noDeferred : deferredRtoOrigin a tr = none) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.lowerDeferred t position syn]) reopened offer handed cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ [.lowerDeferred t position syn]) reopened (cookie := cookie) := by
  have kept : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.lowerDeferred t position syn])) := by
    rw [proj_snoc_lowerDeferred]
    exact valid.2.2.2.2.1
  obtain ⟨trace, pending, _⟩ := endpointTraceUntimed_and_noPending_snoc_aux
    cfgOf secret net tolPpm cfg a tr reopened t
    (.lowerDeferred position syn) valid (TcpProtoSpec.NoPendingEndpointObligations.withCookie done _) times (fun impossible => by cases impossible)
    kept ⟨noFlight, noDeferred⟩ trivial
  exact ⟨trace, pending⟩

#print axioms endpointTraceUntimed_and_noPending_snoc_firstDeferred

end TcpLayerTopTimersAuxRfc
