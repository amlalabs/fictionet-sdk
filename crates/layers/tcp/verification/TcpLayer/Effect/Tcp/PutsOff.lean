import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerUnsent

/-! # A refused segment that is put off -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {now : U64}
  {why : fictionet_interface_datagrams.SendRefusal}

/-- `unsent` puts the chosen segment off: it is a row's, and IP refused it for want of a route or of
the source address. -/
def PutsOff (s : Tcp M Bf Rn Rw Ow) (why : fictionet_interface_datagrams.SendRefusal) : Prop :=
  (∃ i, s.prepared = .Row i) ∧ (why = .Arguments ∨ why = .NoRoute)

/-- A segment put off is one the layer below answered "later" for. -/
theorem Tcp.layer_unsent_puts_off (waits : PutsOff s why) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now why =
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem s now := by
  obtain ⟨⟨_, row⟩, refused⟩ := waits
  rw [Tcp.layer_unsent_eq, Tcp.layer_deferred_eq]
  rcases refused with rfl | rfl <;> simp only [row]

end TcpEffect
