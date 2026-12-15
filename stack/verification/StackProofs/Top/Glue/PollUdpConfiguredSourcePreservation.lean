import StackProofs.Top.Glue.PollUdpConfiguredSyncSpec

/-! Source compatibility of queued datagrams under retained addresses. -/

open Aeneas Aeneas.Std fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

/-- Keep the queued source guard across a configuration update by retaining
the addresses used by queued datagrams and the defaults they actually use.
Explicitly addressed sends read no default. Bootstrap sends keep their
separate admission case. -/
theorem queueSourcesCompatible_of_retained_queued_sources
    {c c' : Cfg} {q : Udp.Host.Run}
    (retained : ∀ p ∈ q.sending, ∀ a, p.source = some a →
      a ∈ hostAddressesOf c → a ∈ hostAddressesOf c')
    (defaults : ∀ p ∈ q.sending, p.req.source = none →
      (sendFactsOf c' [] [] p.req).chosenSource = (sendFactsOf c [] [] p.req).chosenSource)
    (compatible : QueueSourcesCompatible c q) :
    QueueSourcesCompatible c' q := by
  intro packet queued
  obtain ⟨address, reported, bootstrap | ⟨held, used⟩⟩ := compatible packet queued
  · exact ⟨address, reported, .inl bootstrap⟩
  · refine ⟨address, reported, .inr ⟨retained packet queued address reported held, ?_⟩⟩
    cases source : packet.req.source with
    | none =>
      simpa only [Udp.Host.sendSource, source, defaults packet queued source] using used
    | some _ =>
      simpa only [Udp.Host.sendSource, source] using used

/-- With unchanged primary sources, admitting an expanded host address list
does not require rescanning the addresses used by each queued datagram. -/
theorem queueSourcesCompatible_of_extended_host_addresses
    {c c' : Cfg} {q : Udp.Host.Run}
    (hosts : ∀ a ∈ hostAddressesOf c, a ∈ hostAddressesOf c')
    (primary4 : c'.s4 = c.s4) (primary6 : c'.s6 = c.s6)
    (compatible : QueueSourcesCompatible c q) :
    QueueSourcesCompatible c' q :=
  queueSourcesCompatible_of_retained_queued_sources
    (fun _ _ a _ held => hosts a held)
    (fun _ _ _ => by simp only [sendFactsOf, primary4, primary6])
    compatible

/-- Extending the native secondary address lists preserves queued source
admission when the primary sources stay fixed. -/
theorem queueSourcesCompatible_of_extended_secondary_addresses
    {c c' : Cfg} {q : Udp.Host.Run}
    (v4 : ∀ a ∈ c.addrs.v4.val, a ∈ c'.addrs.v4.val)
    (v6 : ∀ a ∈ c.addrs.v6.val, a ∈ c'.addrs.v6.val)
    (primary4 : c'.s4 = c.s4) (primary6 : c'.s6 = c.s6)
    (compatible : QueueSourcesCompatible c q) :
    QueueSourcesCompatible c' q := by
  apply queueSourcesCompatible_of_extended_host_addresses ?_ primary4 primary6 compatible
  intro address held
  simp only [hostAddressesOf, primary4, primary6, List.mem_append, List.mem_map, List.mem_filter] at held ⊢
  rcases held with ((primary | primary) | ⟨address4, ⟨member, nonzero⟩, rfl⟩) |
    ⟨address6, ⟨member, nonzero⟩, rfl⟩
  · exact .inl (.inl (.inl primary))
  · exact .inl (.inl (.inr primary))
  · exact .inl (.inr ⟨address4, ⟨v4 address4 member, nonzero⟩, rfl⟩)
  · exact .inr ⟨address6, ⟨v6 address6 member, nonzero⟩, rfl⟩

#print axioms queueSourcesCompatible_of_retained_queued_sources
#print axioms queueSourcesCompatible_of_extended_host_addresses
#print axioms queueSourcesCompatible_of_extended_secondary_addresses

end StackGlue.Poll
