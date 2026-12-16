import StackProofs.Top.Glue.PollStandardOwnedUdpBind

/-! Selected public UDP bind and concrete duplicate rejection. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

/-- The native standard constructor admits the first wildcard bind and
refuses the duplicate while preserving the exact first binding. -/
theorem standard_owned_udp_duplicate_port_refused
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (port : U16) (nonzero : port ≠ 0#u16) :
    ∃ (ss s₁ s₂ s₃ : AppVecSockets) (a b : sockets.UdpHandle),
      StandardOwnedSocketStart id tcpKey udpKey 0#u32 ss ∧
      StandardOwnedUdpPair ss s₁ s₂ a b ∧
      ownedUdpBind s₂ a port = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b port = ok (.Err .InUse, s₃) := by
  obtain ⟨ss, start⟩ := standard_owned_socket_constructor_at_mtu id tcpKey udpKey 0#u32
  obtain ⟨a, b, s₁, s₂, pair⟩ := standard_owned_add_udp_pair start
  obtain ⟨s₃, _, _, first, second, _, _, _, _⟩ :=
    standard_owned_udp_pair_same_port_refused start pair port nonzero
  exact ⟨ss, s₁, s₂, s₃, a, b, start, pair, first, second⟩

#print axioms standard_owned_udp_duplicate_port_refused

end StackGlue.Poll
