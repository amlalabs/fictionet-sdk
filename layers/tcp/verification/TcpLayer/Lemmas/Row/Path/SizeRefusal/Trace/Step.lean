import TcpLayer.Lemmas.Row.Path.SizeRefusal.Trace.Endpoint
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Trace.Valid
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Trace.PathMtu

/-! # One size-refusal path reduction on a connection's endpoint trace

The endpoint trace and its obligations carry over the appended
`.wire (.pathMtuReduced t limit)` when the reduction is a lawful event
(`pathMtuReduced_eventOk`), every entry so far is no later than `t`, and the
log does not end in an ICMP entry (whose reaction rule reads the entry after
it).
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
    (next : EventOk net (cfgOf secret) a (proj tr, .pathMtuReduced t limit))
    (notAfterIcmp : ∀ t' (ie : IcmpError M), tr.getLast? ≠ some (.icmp t' ie)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [Entry.wire (.pathMtuReduced t limit)]) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [Entry.wire (.pathMtuReduced t limit)]) reopened (cookie := cookie) := by
  have valid : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := htr.2.2.2.2.1
  have ptime : ∀ ev ∈ proj tr, ev.time ≤ t := by
    intro ev hev
    unfold proj at hev
    obtain ⟨x, hx, hxev⟩ := List.mem_filterMap.mp hev
    have hxt := ht x hx
    cases x <;> simp [Entry.event?] at hxev <;> subst hxev <;> exact hxt
  have pmtu : IcmpPathMtuOk (cfgOf secret) a (tr ++ [Entry.wire (.pathMtuReduced t limit)]) :=
    icmpPathMtuOk_snoc_size t limit htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
      notAfterIcmp
  exact endpointTraceUntimed_and_noPending_snoc_size_reduction cfgOf secret net tolPpm cfg a
    tr reopened t limit htr hno ht
    (validTraceUntimed_snoc_size_reduction t limit valid ptime next) pmtu

end TcpLayerSizeRefusal
