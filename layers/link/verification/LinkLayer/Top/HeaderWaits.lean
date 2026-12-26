import LinkLayer.Effect.Header

/-! # Where no header is ready, asking for one changes nothing -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

/-- A next hop that waits for its address, or that the link never reaches, leaves the link as it was. -/
theorem prepare_header_waits {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {s next : Link M A N O N6 R6 D6 Ow OU} {request : fictionet_interface_packets.Frame U32} {answer}
    (waits : ∀ header, answer ≠ .Now header) (ran : Link.prepare_header mem s request = ok (answer, next)) :
    next = s := by
  unfold Link.prepare_header at ran
  obtain ⟨decision, -, ran⟩ := Library.bind_ok_inv ran
  cases decision with
  | Later | Never _ => exact (Library.ok_pair_inj ran).2.symm
  | Now header =>
    obtain ⟨len, ⟨mac, slot⟩, least⟩ := header
    simp only [Std.uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      exact absurd (Library.ok_pair_inj ran).1.symm (waits _)
    · exact absurd (Library.ok_pair_inj ran).1.symm (waits _)

end LinkLayerTop
