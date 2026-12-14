import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Close.User.Rfc.EndpointSnocUserOrAbortClose
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseUserRfc

/-- Corollary 1: appending `.user t .close` on a live, non-closing, `synReceived`/
`synchronized` connection preserves `EndpointTraceUntimed ∧ NoPendingEndpointObligations`. -/
theorem endpoint_snoc_close_sync {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.closeRequested t]))
    (hlv : connectionLive a tr reopened = true)
    (hnc : tr.any Entry.closeCall = false)
    (hns : phase a (proj tr) ≠ .start)
    (hnss : phase a (proj tr) ≠ .synSent) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.user t .close]) reopened
      staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ [.user t .close]) reopened (cookie := cookie) :=
  endpoint_snoc_user_or_abort_close cfgOf secret net tolPpm cfg a tr reopened t (.user t .close)
    (Or.inl rfl) htr hno ht
    (by rw [proj_snoc_close_user]; exact hvalid')
    (fun _ => ⟨hlv, hnc, hns, hnss⟩) (fun h => by cases h) (fun h => by cases h)

/-- Corollary 2: appending `.user t .abort` on any live connection preserves
`EndpointTraceUntimed ∧ NoPendingEndpointObligations`. -/
theorem endpoint_snoc_abort_user {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hlv : connectionLive a tr reopened = true) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.user t .abort]) reopened
      staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ [.user t .abort]) reopened (cookie := cookie) :=
  endpoint_snoc_user_or_abort_close cfgOf secret net tolPpm cfg a tr reopened t (.user t .abort)
    (Or.inr (Or.inl rfl)) htr hno ht
    (by rw [proj_snoc_user (hnc := by decide)]; exact htr.2.2.2.2.1)
    (fun h => by cases h) (fun _ => hlv) (fun h => by cases h)

/-- Corollary 3: appending `.wire (.closed t .abort)` after `.user t .abort` (with
no later `.icmp`) preserves `EndpointTraceUntimed ∧ NoPendingEndpointObligations`. -/
theorem endpoint_snoc_closed_after_abort {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (j_ab : Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.closed t .abort]))
    (hab_lt : j_ab < tr.length)
    (hab_at : tr[j_ab]? = some (.user t .abort))
    (hno_icmp : ∀ i t0 ie, j_ab < i → tr[i]? ≠ some (.icmp t0 ie)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t .abort)]) reopened
      staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ [.wire (.closed t .abort)]) reopened (cookie := cookie) :=
  endpoint_snoc_user_or_abort_close cfgOf secret net tolPpm cfg a tr reopened t
    (.wire (.closed t .abort)) (Or.inr (Or.inr rfl)) htr hno ht
    (by rw [proj_snoc_closed]; exact hvalid')
    (fun h => by cases h) (fun h => by cases h)
    (fun _ => ⟨j_ab, hab_lt, hab_at, hno_icmp⟩)

end TcpLayerTopCloseUserRfc

#print axioms TcpLayerTopCloseUserRfc.endpoint_snoc_close_sync
#print axioms TcpLayerTopCloseUserRfc.endpoint_snoc_abort_user
#print axioms TcpLayerTopCloseUserRfc.endpoint_snoc_closed_after_abort
