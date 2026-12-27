import UdpLayer.Effect.Connected.Learned

/-! # The path MTU `ConnectedUdp` hands to IP -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp.connected
open fictionet_layer_udp.connected.ConnectedUdp.Insts.Fictionet_coreLayerLearnsTooBig (learned)

set_option autoImplicit false

namespace UdpLayerRfc

/-- `learned` always answers with the lesson the binding keeps, the one `Learnt`
names after an ICMP error (RFC 1191 3, RFC 8201 4), and changes nothing else.
It hands a lesson over once: asked again, it has none. -/
theorem connected_learned (binding : ConnectedUdp) :
    ∃ rest, learned binding = ok (binding.outer_lesson, rest) ∧
      rest = { binding with outer_lesson := none } ∧ learned rest = ok (none, rest) :=
  ⟨_, UdpEffect.learned_effect binding, rfl, UdpEffect.learned_effect _⟩

end UdpLayerRfc
