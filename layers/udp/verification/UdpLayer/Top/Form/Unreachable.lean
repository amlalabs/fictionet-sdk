import UdpLayer.Top.Form.Retained

/-! # UDP reports a port unreachable only for a datagram it took -/

set_option autoImplicit false

namespace UdpLayerTop

/-- The event that gives IP a port unreachable takes the datagram it is about. -/
theorem retainedUdpForm_unreachable {facts₀ : Udp.Host.Facts} {c₀ : UdpLayerSim.Cfg} {e : RetainedUdpEvent}
    {a : Udp.Host.Arrival} (gives : .portUnreachable a ∈ (retainedUdpForm facts₀ c₀).down e) :
    .inl (.arrival a) ∈ (retainedUdpForm facts₀ c₀).below e := by
  rcases e with ((e | _) | _) | _ | _ | _
  · rcases e with e | _ | _
    · have gives : Udp.Host.ToIp.portUnreachable a ∈ e.down := gives
      have takes : Udp.Host.FromIp.arrival a ∈ e.below := by
        unfold Udp.Host.Ev.down at gives
        split at gives <;> simp at gives
        subst gives
        exact List.mem_singleton_self _
      exact List.mem_map_of_mem takes
    all_goals cases gives
  all_goals simp [retainedUdpForm, RetainedUdpEvent.down, udpConfiguredForm, udpPullForm, Machines.Rfc.ofSteps] at gives

#print axioms retainedUdpForm_unreachable

end UdpLayerTop
