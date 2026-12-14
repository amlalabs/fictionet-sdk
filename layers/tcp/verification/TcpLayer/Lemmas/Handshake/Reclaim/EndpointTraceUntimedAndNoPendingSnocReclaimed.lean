import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Reclaim.EndpointTraceUntimedAndNoPendingSnocReclaimOrAbort

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeReclaim

/-- Appending `.reclaimed t` preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`. -/
theorem endpointTraceUntimed_and_noPending_snoc_reclaimed
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [Entry.reclaimed t]) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ [Entry.reclaimed t]) reopened (cookie := cookie) :=
  endpointTraceUntimed_and_noPending_snoc_reclaim_or_abort cfgOf secret net tolPpm cfg a tr reopened t
    (.reclaimed t) (Or.inl rfl) htr hno ht
    (by rw [proj_snoc_reclaimed]; exact htr.2.2.2.2.1)
    (fun h => by cases h)

end TcpLayerTopHandshakeReclaim
