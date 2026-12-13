import TcpLayer.Lemmas.Row.Path.SizeRefusal.Trace.Endpoint
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Trace.Valid
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Trace.PathMtu
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Input.Trace

/-! # One size-refusal path reduction on a connection's endpoint trace

The endpoint trace and its obligations carry over IP's refusal
`.sizeRefusal t limit` and then the reduction `.wire (.pathMtuReduced t limit)`
when the reduction is a lawful event (`pathMtuReduced_eventOk`) and every entry
so far is no later than `t`. The refusal is an input, so the reduction follows
no ICMP entry, whose reaction rule reads the entry after it.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerSizeRefusal

theorem endpointTrace_snoc_size_reduction {Secret M : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t limit : Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ e ∈ tr, e.time ≤ t)
    (next : EventOk net (cfgOf secret) a (proj tr, .pathMtuReduced t limit)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      ((tr ++ [Entry.sizeRefusal t limit]) ++ [Entry.wire (.pathMtuReduced t limit)])
      reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a
      ((tr ++ [Entry.sizeRefusal t limit]) ++ [Entry.wire (.pathMtuReduced t limit)])
      reopened (cookie := cookie) := by
  obtain ⟨htr₁, hno₁⟩ := endpointTraceUntimed_and_noPending_snoc_size_input cfgOf secret net
    tolPpm cfg a tr reopened t limit htr hno ht
  let tr₁ : List (Entry M) := tr ++ [Entry.sizeRefusal t limit]
  have ht₁ : ∀ e ∈ tr₁, e.time ≤ t := by
    intro e member
    rcases List.mem_append.mp member with old | new
    · exact ht e old
    · rw [List.mem_singleton] at new
      subst new
      exact Nat.le_refl _
  have next₁ : EventOk net (cfgOf secret) a (proj tr₁, .pathMtuReduced t limit) := by
    change EventOk net (cfgOf secret) a (proj (tr ++ [Entry.sizeRefusal t limit]), _)
    rw [proj_snoc_input]
    exact next
  have notAfterIcmp : ∀ t' (ie : IcmpError M), tr₁.getLast? ≠ some (.icmp t' ie) := by
    intro t' ie
    change (tr ++ [Entry.sizeRefusal t limit]).getLast? ≠ _
    rw [List.getLast?_append, List.getLast?_singleton]
    simp
  obtain ⟨-, -, -, -, valid, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, pmtuOld⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id htr₁
  have ptime : ∀ ev ∈ proj tr₁, ev.time ≤ t :=
    TcpLayerTopHandshakeReclaim.entry_time_le_of_proj ht₁
  have pmtu : IcmpPathMtuOk (cfgOf secret) a (tr₁ ++ [Entry.wire (.pathMtuReduced t limit)]) :=
    icmpPathMtuOk_snoc_size t limit pmtuOld notAfterIcmp
  exact endpointTraceUntimed_and_noPending_snoc_size_reduction cfgOf secret net tolPpm cfg a
    tr₁ reopened t limit htr₁ hno₁ ht₁
    (validTraceUntimed_snoc_size_reduction t limit valid ptime next₁) pmtu

end TcpLayerSizeRefusal
